/-
The homology of links of space, any number of colours, as a theory for the homology of the sphere.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.LinkTheory

/-!
# Link homology with a free degree

The maps of link cobordisms move the quantum degree by a multiple of the Euler characteristic that
vanishes for one colour.  With a free variable whose exponent counts that characteristic, the
homology of links of space is a `KhovanovStudies.RingMachine.SpaceTheory` for every number of colours
and every commutative ring.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.shiftMap`: the map of a cobordism, exponents counting.
* `FurtherTheorems.LinksInSpheres.shiftTheory`: the theory.
-/

open FoamCat Knot Lasagna Lasagna.GlTwo AlgebraicTopology
open KhovanovStudies.RingMachine FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n₀ n₁ n₂ : ℕ} {K : Link (𝓡 3) E₃ n₀}
  {K' : Link (𝓡 3) E₃ n₁} {K'' : Link (𝓡 3) E₃ n₂} (hM : HasLinkMaps N k)

/-- The map of a link cobordism on sums of classes with exponents, raising exponents by the Euler
characteristic. -/
def shiftMap (S : LinkCobordism K K') : (ℤ →₀ LinkKhR N k K) →ₗ[k] ℤ →₀ LinkKhR N k K' :=
  Finsupp.lmapDomain _ k (· + eulerCharacteristic S.surface) ∘ₗ
    Finsupp.mapRange.linearMap (KhovanovStudies.RingMachine.linkMap hM S)

/-- The map of a class with its exponent. -/
theorem shiftMap_single (S : LinkCobordism K K') (j : ℤ) (x : LinkKhR N k K) :
    shiftMap hM S (Finsupp.single j x) = Finsupp.single (j + eulerCharacteristic S.surface)
      (KhovanovStudies.RingMachine.linkMap hM S x) := by
  simp [shiftMap]

/-- Cobordisms of one Euler characteristic and one map have one map with exponents. -/
theorem shiftMap_congr {S T : LinkCobordism K K'}
    (h : KhovanovStudies.RingMachine.linkMap hM S = KhovanovStudies.RingMachine.linkMap hM T)
    (hχ : eulerCharacteristic S.surface = eulerCharacteristic T.surface) :
    shiftMap hM S = shiftMap hM T := by
  rw [shiftMap, shiftMap, h, hχ]

/-- A cobordism of Euler characteristic zero whose map is the identity acts as the identity. -/
theorem shiftMap_eq_id {S : LinkCobordism K K}
    (h : KhovanovStudies.RingMachine.linkMap hM S = LinearMap.id)
    (hχ : eulerCharacteristic S.surface = 0) : shiftMap hM S = LinearMap.id :=
  Finsupp.lhom_ext fun j x => by simp [shiftMap_single, h, hχ]

/-- Stacked cobordisms act one after the other. -/
theorem shiftMap_stack (S : LinkCobordism K K') (T : LinkCobordism K' K'') :
    shiftMap hM (S.stack T) = shiftMap hM T ∘ₗ shiftMap hM S :=
  Finsupp.lhom_ext fun j x => by
    rw [LinearMap.comp_apply, shiftMap_single, shiftMap_single, shiftMap_single,
      KhovanovStudies.RingMachine.linkMap_stack, LinkCobordism.eulerCharacteristic_surface_stack,
      add_assoc]
    rfl

/-- The track of a turn has Euler characteristic zero. -/
theorem eulerCharacteristic_turnTrack {L M : SpaceLink} {α : ℝ} {θ : ℝ → ℝ}
    {S : LinkCobordism L.2 M.2} (h : IsTurnTrack α θ S) : eulerCharacteristic S.surface = 0 := by
  obtain ⟨hθ, -, hS⟩ := h
  refine LinkCobordism.eulerCharacteristic_of_traced S (fun t => turnMotion.move L.2 (θ t))
    (fun i => ?_) fun t _ x => (hS t x).trans ?_
  · have := ((turnMotion.isLinkFamily_move L.2).comp hθ) i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  · simp only [Link.mem_carrier, Set.mem_image, SpaceMotion.move_apply]
    constructor
    · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, (turn_eq_axisTurn (θ t) _).symm⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨_, ⟨i, s, rfl⟩, turn_eq_axisTurn (θ t) _⟩

/-- **The homology of links of space, with exponents, as a link homology in space.** -/
def shiftTheory (hblind : ∀ n, SphereBlind (linkFunctor hM n))
    (hturn : ∀ n, ForgetsTurns (linkFunctor hM n)) : KhovanovStudies.RingMachine.SpaceTheory k where
  space L _ := ModuleCat.of k (ℤ →₀ LinkKhR N k L.2)
  part L _ j := LinearMap.range (Finsupp.lsingle j)
  part_isInternal' L _ := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_range_lsingle _ _ _) Finsupp.iSup_lsingle_range
  map S _ := shiftMap hM S
  map_isotopic' S S' e := funext fun _ => shiftMap_congr hM
    (KhovanovStudies.RingMachine.linkMap_isotopic hM e) (LinkCobordism.eulerCharacteristic_congr e)
  map_cylinder' L _ := shiftMap_eq_id hM (KhovanovStudies.RingMachine.linkMap_cylinder hM)
    (eulerCharacteristic_track (isTrackOf_cylinder L.2))
  map_stack' S S' _ := shiftMap_stack hM S S'
  map_part' {L M} S h j := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (shiftMap_single hM S j x).symm⟩
  map_toSphere' {_ _ _} f g {L M} S T hS hT hfg := funext fun _ => shiftMap_congr hM
    (KhovanovStudies.RingMachine.linkMap_eq_of_toSphere hM (hblind _) f g hfg hS hT)
    ((eulerCharacteristic_track hS).trans (eulerCharacteristic_track hT).symm)
  map_turn' {L} θ S e _ := shiftMap_eq_id hM
    (KhovanovStudies.RingMachine.linkMap_turn hM (hturn _) θ e) (eulerCharacteristic_turnTrack e)

end FurtherTheorems.LinksInSpheres

end
