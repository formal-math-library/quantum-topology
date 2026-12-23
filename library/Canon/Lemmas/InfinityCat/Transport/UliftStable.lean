import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.BandUniverse
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.UliftHomSpace

/-!
# Stability in larger universes

Zero objects, pushout squares and pullback squares of a quasicategory are those of its lift to a
larger universe, so the lift of a stable quasicategory is stable.

## Main results

* `InfinityCat.isZeroVertex_ulift`: zero objects.
* `InfinityCat.isStableCategory_ulift`: stability.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (squareUliftIso spanUliftIso)

noncomputable section

namespace InfinityCat

variable {X : SSet.{u}}

/-- A simplicial set is contractible when the one it is lifted from is. -/
theorem trivialFibrations_toUnit_ulift {K : SSet.{u}} {K' : SSet.{max u v}}
    (e : uliftFunctor.{v}.obj K ≅ K') (h : trivialFibrations (toUnit K)) :
    trivialFibrations (toUnit K') := by
  rw [trivialFibrations_toUnit_iff_boundary] at h ⊢
  intro n s
  obtain ⟨g, hg⟩ := (Ulift.forall_exists_extension_iff (Ulift.boundaryArrowIso.{v} n)).2
    (fun f => (h n f).imp fun _ hd => hd.symm) (s ≫ e.inv)
  exact ⟨g ≫ e.hom, by rw [← Category.assoc, ← hg, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

/-- The lift of a zero object is one. -/
theorem isZeroVertex_ulift {z : X _⦋0⦌} (hz : IsZeroVertex X z) :
    IsZeroVertex (uliftFunctor.{v}.obj X) (ULift.up z) := by
  refine ⟨fun ⟨w⟩ => ?_, fun ⟨w⟩ => ?_⟩
  · obtain ⟨e⟩ := Ulift.nonempty_homSpace_iso.{v} z w
    exact trivialFibrations_toUnit_ulift e (hz.1 w)
  · obtain ⟨e⟩ := Ulift.nonempty_homSpace_iso.{v} w z
    exact trivialFibrations_toUnit_ulift e (hz.2 w)

/-- The lift of a square. -/
def uliftSquare (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ uliftFunctor.{v}.obj X :=
  squareUliftIso.{v, u}.inv ≫ uliftFunctor.{v}.map z

/-- Every square of a lift is a lift. -/
theorem exists_uliftSquare_eq (z' : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ uliftFunctor.{v}.obj X) :
    ∃ z, uliftSquare.{v} z = z' := by
  obtain ⟨z, hz⟩ := Ulift.fullyFaithful.{v}.map_surjective (squareUliftIso.{v, u}.hom ≫ z')
  exact ⟨z, by rw [uliftSquare, hz, Iso.inv_hom_id_assoc]⟩

/-- The corners of a lifted square. -/
theorem uliftSquare_app_vertex (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i j : Fin 2) :
    (uliftSquare.{v} z).app _ (unitSquareVertex i j) =
      ULift.up (z.app _ (unitSquareVertex i j)) := by
  refine congrArg (fun s => ULift.up (z.app (op ⦋0⦌) s)) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The edges of a lifted square. -/
theorem uliftSquare_app_edge (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) {a b c d : Fin 2}
    (h₁ : a ≤ c := by decide) (h₂ : b ≤ d := by decide) :
    (uliftSquare.{v} z).app _ (unitSquareEdge a b c d h₁ h₂).edge =
      ULift.up (z.app _ (unitSquareEdge a b c d h₁ h₂).edge) := by
  refine congrArg (fun s => ULift.up (z.app (op ⦋1⦌) s)) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

variable [Quasicategory X]

/-- **A lifted square is a pushout square exactly when the square is.** -/
theorem isPushoutSquare_ulift_iff (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (uliftSquare.{v} z))
        ((unitSquareTriangle 1 0).map (uliftSquare.{v} z)) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  rw [isPushoutSquare_iff_isColimitCocone, isPushoutSquare_iff_isColimitCocone,
    ← isColimitCocone_ulift_iff.{v} (spanCollapse ≫ z), uliftSquare_app_vertex]
  have e : spanUliftIso.{v, u}.hom ▷ Δ[1] ≫ spanCollapse ≫ uliftSquare.{v} z =
      uliftCylinder.{v} (spanCollapse ≫ z) := by
    rw [uliftCylinder_comp, uliftSquare,
      ← reassoc_of% InfinityFoundations.uliftCylinder_spanCollapse, Iso.hom_inv_id_assoc]
  rw [← e]
  refine ⟨fun h => h.iso_comp spanUliftIso.{v, u}, fun h => ?_⟩
  have h' := h.iso_comp spanUliftIso.{v, u}.symm
  rwa [Iso.symm_hom, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp] at h'

/-- The opposite of a lift is the lift of the opposite. -/
def uliftOpIso (X : SSet.{u}) :
    (uliftFunctor.{v}.obj X).op ≅ uliftFunctor.{v}.obj X.op :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    (opObjEquiv.trans (Equiv.ulift.trans (opObjEquiv.symm.trans Equiv.ulift.symm))))
    fun _ => rfl

/-- **A lifted square is a pullback square exactly when the square is.** -/
theorem isPullbackSquare_ulift_iff (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (uliftSquare.{v} z))
        ((unitSquareTriangle 1 0).map (uliftSquare.{v} z)) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (uliftFunctor.{v}.obj X).op := SSet.JoyalHorn.quasicategory_op
  have e : opSquare (uliftSquare.{v} z) ≫ (uliftOpIso.{v} X).hom =
      uliftSquare.{v} (opSquare z) := by
    ext d ⟨s, t⟩
    refine congrArg (fun q => ULift.up (opObjEquiv.symm (z.app _ q))) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun _ => rfl
  rw [isPullbackSquare_iff_opSquare, isPullbackSquare_iff_opSquare,
    ← isPushoutSquare_comp_iso_iff _ (uliftOpIso.{v} X).hom, e]
  exact isPushoutSquare_ulift_iff _

/-- **The lift of a stable ∞-category is stable.** -/
theorem isStableCategory_ulift (hX : IsStableCategory X) :
    IsStableCategory (uliftFunctor.{v}.obj X) := by
  obtain ⟨v₀, hv⟩ := hX.exists_zero
  have hzero : ∀ {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X},
      IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
        IsZeroVertex _ ((uliftSquare.{v} z).app _ (unitSquareVertex 0 1)) := fun h => by
    rw [uliftSquare_app_vertex]
    exact isZeroVertex_ulift h
  refine isStableCategory_of_squares ⟨_, isZeroVertex_ulift hv⟩ (fun {x y} f => ?_)
    (fun {x'' x} g => ?_) fun z' hz => ?_
  · obtain ⟨x', y'', g', f', g'', h, τ₁, τ₂, hy, hpb'⟩ := hX.exists_fiber
      (x := x.down) (y := y.down)
      (Edge.mk f.edge.down (congrArg ULift.down f.src_eq) (congrArg ULift.down f.tgt_eq))
    obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hw, -⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂
    refine ⟨uliftSquare.{v} w, ?_, hzero (hw.symm ▸ hy),
      (isPullbackSquare_ulift_iff w).2 ((NerveSquare.isPullbackSquare_congr
        (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂).2 hpb')⟩
    rw [uliftSquare_app_edge]
    refine congrArg ULift.up (?_ : _ = f.edge.down)
    refine Eq.trans ?_ (τ₂.d₀)
    rw [← h₂]
    exact ((unitSquareTriangle 1 0).map w).d₀.symm
  · obtain ⟨w, hg, hw, hpo'⟩ := exists_nullPushout hX (x'' := x''.down) (x := x.down)
      (Edge.mk g.edge.down (congrArg ULift.down g.src_eq) (congrArg ULift.down g.tgt_eq))
    refine ⟨uliftSquare.{v} w, ?_, hzero hw, (isPushoutSquare_ulift_iff w).2 hpo'⟩
    rw [uliftSquare_app_edge, hg]
    rfl
  · obtain ⟨z, rfl⟩ := exists_uliftSquare_eq z'
    rw [isPullbackSquare_ulift_iff, isPushoutSquare_ulift_iff]
    refine isPullbackSquare_iff_isPushoutSquare_of_stable hX z

end InfinityCat

end
