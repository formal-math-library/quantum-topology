/-
The framed cohomology of rigid spaces in every degree.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CountRigid
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.PerverseUniqueness
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.PositiveDegrees
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedMarking

/-!
# The framed cohomology of rigid spaces in every degree

When the reducible representations are diagonalisable and the first-order deformations are
conjugations, the intersection of the framed Lagrangians is a union of orbits, one for each
character.  An orbit of dimension `d` contributes the cohomology of a point, of a quadric surface or
of `SL₂(ℂ)/±1`, shifted by `d`: a line in degree zero and, when `d` is not zero, one in degree `-d`.
So the rank in degree zero is the number of characters, and the rank in degree `-d` is the number of
characters whose orbits have dimension `d`.

## Main definitions

* `FurtherTheory.SkeinFloer.degreeCharacters G i`: the characters that contribute to degree `i`.

## Main results

* `FurtherTheory.SkeinFloer.rank_hypercohomology_of_rigid`
* `FurtherTheory.SkeinFloer.hasFramedFloerRank_of_rigid`
* `FurtherTheory.SkeinFloer.nonempty_iso_of_rigid_framedLagrangians`
-/

open CategoryTheory Limits TopologicalSpace Topology Opposite Set Manifold3 CharacterVariety
  Matrix TrivSqZeroExt AlgebraicTopology MicrolocalSheaf
  TopCat.Sheaf.Microlocal FarTopology FarTopology.SkeinFloer
open scoped MatrixGroups Manifold ContDiff

noncomputable section

namespace FurtherTheory.SkeinFloer

/-- The characters that contribute to the framed cohomology in degree `i`: all of them in degree
zero, and in degree `-d` those whose orbits have dimension `d`. -/
def degreeCharacters (G : Type*) [Group G] (i : ℤ) : Set (G → ℂ) :=
  {χ | ∃ ρ : G →* SL(2, ℂ), character ρ = χ ∧
    (i = 0 ∨ i = -(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ))}

/-- Isomorphic groups have as many characters for each degree. -/
theorem ncard_degreeCharacters_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (i : ℤ) :
    (degreeCharacters G i).ncard = (degreeCharacters H i).ncard := by
  have hset : degreeCharacters G i = (fun χ => χ ∘ e) '' degreeCharacters H i := by
    refine Subset.antisymm ?_ (image_subset_iff.2 ?_)
    · rintro _ ⟨ρ, rfl, hρ⟩
      refine ⟨_, ⟨ρ.comp e.symm.toMonoidHom, rfl, ?_⟩, funext fun γ => by simp [character]⟩
      have := finrank_range_commutatorMap_comp e.symm.toMonoidHom e.symm.surjective 1 ρ
      rw [show conjRep 1 ρ = ρ from MonoidHom.ext fun γ => by simp [conjRep]] at this
      rwa [this]
    · rintro _ ⟨ρ, rfl, hρ⟩
      refine ⟨ρ.comp e.toMonoidHom, rfl, ?_⟩
      have := finrank_range_commutatorMap_comp e.toMonoidHom e.surjective 1 ρ
      rw [show conjRep 1 ρ = ρ from MonoidHom.ext fun γ => by simp [conjRep]] at this
      rwa [this]
  rw [hset, ncard_image_of_injective _ e.surjective.injective_comp_right]

section Orbit

variable (k : Type) [CommRing k] (h2 : IsUnit (2 : k)) {G : Type} [Group G] [Countable G]
  (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
    ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0)
include h2 hd

/-- The shifted constant sheaf of an orbit of dimension `d` has hypercohomology of rank one in the
degrees `0` and `-d`, and none in the other degrees. -/
theorem hypercohomology_orbit (ρ : G →* SL(2, ℂ)) (Z : TopCat.{0})
    (e : @Homeomorph Z (conjOrbit ρ) _ (TopologicalSpace.induced Subtype.val (repTopology G)))
    (i : ℤ) :
    (i = 0 ∨ i = -(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ) →
      Nonempty ((ClassicalLanglands.hypercohomology k Z i).obj
        (singlePlus (-(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ))
          (CochainSheaf.unitSheaf k Z)) ≃ₗ[k] k)) ∧
    (¬ (i = 0 ∨ i = -(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ)) →
      Subsingleton ((ClassicalLanglands.hypercohomology k Z i).obj
        (singlePlus (-(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ))
          (CochainSheaf.unitSheaf k Z)))) := by
  let _ := repTopology G
  have := metrizableSpace_repTopology (G := G)
  have : MetrizableSpace Z := e.isEmbedding.metrizableSpace
  have hX := CochainSheaf.paracompactSpace_opens (X := Z)
  have hloc := exists_contractible_opens_le_conjOrbit hd ρ e
  obtain ⟨hone, hzero⟩ := singularCohomology_conjOrbit_of_diagonalisable hd k h2 ρ
  have hpath := pathConnectedSpace_conjOrbit ρ
  generalize Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = d at *
  -- in the degree `n - d` the hypercohomology is the cohomology of the orbit in degree `n`
  have key : ∀ n : ℕ, (d : ℤ) + i = n → Nonempty ((ClassicalLanglands.hypercohomology k Z i).obj
      (singlePlus (-(d : ℤ)) (CochainSheaf.unitSheaf k Z)) ≃ₗ[k]
        singularCohomologyB k (conjOrbit ρ) k n) := fun n hn => by
    obtain ⟨f⟩ := CochainSheaf.nonempty_hypercohomology_single_equiv (k := k) hX hloc d n hn
    exact ⟨f.trans (singularCohomologyB.equivOfHomotopyEquiv k k _ e.toHomotopyEquiv).symm⟩
  constructor
  · rintro (rfl | rfl)
    · obtain ⟨f⟩ := key d (add_zero _)
      obtain ⟨g⟩ := hone
      exact ⟨f.trans g⟩
    · obtain ⟨f⟩ := key 0 (by simp)
      exact ⟨f.trans (singularCohomologyZeroEquivOfPathConnected k (conjOrbit ρ) k)⟩
  · intro hi
    rcases lt_or_ge ((d : ℤ) + i) 0 with hlt | hge
    · exact subsingleton_hypercohomology_unitSingle_of_lt k hX hloc _ hlt
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hge
      obtain ⟨f⟩ := key n hn
      have := hzero n (by omega) (by omega)
      exact f.toEquiv.subsingleton

end Orbit

/-- On finitely many open pieces covering a space, a piecewise constant complex with rank one on
some pieces, and none on the others, has as rank the number of these pieces. -/
theorem rank_hypercohomology_eq_card_of_pieceGenerators {k : Type} [Field k]
    {X : TopCat.{0}} {ι : Type*} [Finite ι] {Z : ι → TopCat.{0}} {e : ∀ i, Z i ⟶ X}
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun a b => Disjoint (Set.range (e a)) (Set.range (e b)))
    (hc : ∀ x, ∃ i, x ∈ Set.range (e i))
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} k) X)) (d : ι → ℤ)
    (s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤))
    (hs : ∀ j, IsPieceGenerator (degreePiece (fun i => pieceOpens (he i)) d j)
      (K.obj.homology j) (s j)) (n : ℤ) (P : ι → Prop)
    (hF : ∀ i, P i → Nonempty ((ClassicalLanglands.hypercohomology k (Z i) n).obj
      (singlePlus (d i) (rankOneSheaf k (Z i))) ≃ₗ[k] k))
    (h₀ : ∀ i, ¬ P i → Subsingleton ((ClassicalLanglands.hypercohomology k (Z i) n).obj
      (singlePlus (d i) (rankOneSheaf k (Z i))))) :
    Module.rank k ((ClassicalLanglands.hypercohomology k X n).obj K) =
      (Nat.card {i // P i} : Cardinal) := by
  classical
  have := Fintype.ofFinite ι
  have hS : Pairwise fun a b => Disjoint (pieceOpens (he a)) (pieceOpens (he b)) := fun a b hab =>
    disjoint_iff.2 (pieceOpens_inf_eq_bot he hd hab)
  have hφ := fun i => nonempty_hypercohomologyIso_openRestrict_of_iso_single (he i) K
    (let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} k) X)
      let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} k) (Z i))
      nonempty_derivedInverseImage_iso_single_of_pieceGenerators hS (e i)
        (fun z => ⟨z, trivial, rfl⟩) hs) n
  obtain ⟨F⟩ := nonempty_hypercohomology_linearEquiv_pi he hd hc K n
  have hψ : ∀ i, Nonempty ((ClassicalLanglands.hypercohomology k (Z i) n).obj
      ((openRestrict (R := k) (he i)).mapCochainComplexPlus.obj K) ≃ₗ[k] (PLift (P i) → k)) :=
    fun i => by
    obtain ⟨φ⟩ := hφ i
    by_cases hi : P i
    · have : Unique (PLift (P i)) := ⟨⟨⟨hi⟩⟩, fun _ => rfl⟩
      exact ⟨φ.toLinearEquiv.trans ((hF i hi).some.trans (LinearEquiv.funUnique _ k k).symm)⟩
    · have := h₀ i hi
      have : IsEmpty (PLift (P i)) := ⟨fun h => hi h.down⟩
      exact ⟨φ.toLinearEquiv.trans (LinearEquiv.ofSubsingleton _ _)⟩
  let E := F.trans (LinearEquiv.piCongrRight fun i => (hψ i).some)
  have := Module.Finite.equiv E.symm
  rw [← Module.finrank_eq_rank, E.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card]
  rw [← Fintype.card_sigma, ← Nat.card_eq_fintype_card]
  exact congrArg _ (Nat.card_congr
    ⟨fun x => ⟨x.1, x.2.down⟩, fun x => ⟨x.1, ⟨x.2⟩⟩, fun _ => rfl, fun _ => rfl⟩)

section Count

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}

/-- The character of a representation is constant on a connected set of points of the intersection
of the framed Lagrangians, when there are finitely many characters. -/
theorem character_eq_of_isPreconnected {G : Type*} [Group G] [Finite (CharRing ℂ G →ₐ[ℂ] ℂ)]
    {S : Set (G →* SL(2, ℂ))} (hS : @IsPreconnected _ (repTopology G) S) {ρ η : G →* SL(2, ℂ)}
    (hρ : ρ ∈ S) (hη : η ∈ S) : character ρ = character η := by
  let _ := repTopology G
  have hfin : (characterSet G).Finite :=
    Set.finite_coe_iff.1 (characterPointsEquiv.finite_iff.1 inferInstance)
  funext γ
  refine hS.constant_of_mapsTo (hfin.image fun χ : G → ℂ => χ γ).isDiscrete
    (f := fun σ => character σ γ) (Continuous.continuousOn ?_)
    (fun σ _ => ⟨_, ⟨σ, rfl⟩, rfl⟩) hρ hη
  exact (continuous_apply_repTopology γ).matrix_trace

variable (k : Type) [Field k] [CharZero k] (h : IsHeegaardSplitting g U₀ U₁)
  (μ : SplittingMarking g U₀ U₁)
  (hd : ∀ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
    ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0)
  (hrig : ∀ (ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
    (σ : FundamentalGroup Y μ.base.1 →* SL(2, DualNumber ℂ)),
    (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A)
  [Finite (CharRing ℂ (FundamentalGroup Y μ.base.1) →ₐ[ℂ] ℂ)]
include h hd hrig

omit [CharZero k] in
/-- On disjoint open pieces of constant orbit dimension the vanishing cycles have generators. -/
theorem nonempty_stalkGenerators_of_rigid {ι : Type} (Z : ι → Opens μ.framedPair.intersection)
    (m : ι → ℕ) (hdis : Pairwise fun a b => Disjoint (Z a) (Z b))
    (hdim : ∀ j, ∀ x ∈ Z j, ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (μ.spaceGenerator s)).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m j) :
    Nonempty (StalkGenerators μ.framedPair k Z fun j => -(m j : ℤ)) :=
  μ.nonempty_stalkGenerators h k hrig Z m hdis hdim
    (fun j ⟨x, hx⟩ => by
      obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h x
      have hle : m j ≤ g * 3 := (hdim j x hx η hη).symm ▸
        finrank_range_commutatorMap_le h μ η fun σ hσ => (hrig η σ hσ).imp fun _ hA => hA.2
      let e : Fin μ.framedPair.halfDim ≃ Fin (g * 3 - m j) ⊕ Fin (m j) :=
        (finCongr (Nat.sub_add_cancel hle).symm).trans finSumFinEquiv.symm
      exact ⟨_, e, exists_isOrientingForm_framedPair h μ hd hrig e
        (Subtype.coe_image_subset _ _) (fun _ ⟨y, hy, hyx⟩ => hyx ▸ hdim j y hy)⟩)
    fun n l e ν c' c f z D => D.stalkHomologyMap_element k f

omit [CharZero k] in
/-- **The perverse sheaf of a rigid space is unique** up to isomorphism. -/
theorem nonempty_iso_of_rigid
    {K K' : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair μ.framedPair k K) (hK' : IsPerverseSheafOfPair μ.framedPair k K') :
    letI := HasDerivedCategory.standard (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) := by
  obtain ⟨Γ, _, _, ι, _, ρ, Z, hdΓ, hι, hcl, hdis, hcov, hdeg, he⟩ :=
    exists_intersection_orbits h μ hd hrig
  obtain ⟨-, c, S, hsurj, hopen, hconn⟩ := μ.exists_charts_of_rigid h hrig
  have hdis' : Pairwise fun a b => Disjoint (⟨Z a, (hcl a).isOpen⟩ : Opens _)
      ⟨Z b, (hcl b).isOpen⟩ := fun a b hab => Opens.coe_disjoint.1 (hdis hab)
  obtain ⟨G⟩ := nonempty_stalkGenerators_of_rigid k h μ hd hrig
    (fun j => ⟨Z j, (hcl j).isOpen⟩) _ hdis' hdeg
  exact G.nonempty_iso_of_isPerverseSheafOfPair hdis'
    (top_le_iff.1 fun x _ => Opens.mem_iSup.2 (hcov x)) c S hsurj hopen hconn hK hK'

/-- **The framed cohomology of a rigid space in every degree.**  When the reducible representations
are diagonalisable, the first-order deformations are conjugations and there are finitely many
characters, the rank in degree `i` is the number of characters that contribute to it. -/
theorem rank_hypercohomology_of_rigid
    {K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair μ.framedPair k K) (i : ℤ) :
    Module.rank k ((ClassicalLanglands.hypercohomology k μ.framedPair.intersection i).obj K) =
      ((degreeCharacters (FundamentalGroup Y μ.base.1) i).ncard : Cardinal) := by
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  obtain ⟨Γ, _, _, ι, _, ρ, Z, hdΓ, hι, hcl, hdis, hcov, hdeg, he⟩ :=
    exists_intersection_orbits h μ hd hrig
  let m : ι → ℕ := fun j => Module.finrank ℂ (LinearMap.range (commutatorMap (ρ j)))
  let e : ∀ j, TopCat.of (Z j) ⟶ μ.framedPair.intersection := fun j =>
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hrange : ∀ j, range (e j) = Z j := fun j => Subtype.range_coe
  have hopn : ∀ j, IsOpenEmbedding (e j) := fun j => (hcl j).isOpen.isOpenEmbedding_subtypeVal
  have hdisr : Pairwise fun a b => Disjoint (range (e a)) (range (e b)) := fun a b hab => by
    show Disjoint (range (e a)) (range (e b))
    rw [hrange a, hrange b]
    exact hdis hab
  have hcovr : ∀ x, ∃ j, x ∈ range (e j) := fun x =>
    (hcov x).imp fun j hj => (hrange j).symm ▸ hj
  -- generators on the pieces
  obtain ⟨-, c, S, hsurj, hopen, hconn⟩ := μ.exists_charts_of_rigid h hrig
  obtain ⟨G⟩ := nonempty_stalkGenerators_of_rigid k h μ hd hrig (fun j => pieceOpens (hopn j)) m
    (fun a b hab => disjoint_iff.2 (pieceOpens_inf_eq_bot hopn hdisr hab))
    fun j x hx => hdeg j x (by obtain ⟨z, -, rfl⟩ := hx; exact z.2)
  obtain ⟨s, hs⟩ := G.exists_pieceGenerators (top_le_iff.1 (le_iSup_pieceOpens hopn hcovr))
    c S hsurj hopen hconn hK
  have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
  rw [rank_hypercohomology_eq_card_of_pieceGenerators hopn hdisr hcovr K _ s hs i
    (fun j => i = 0 ∨ i = -(m j : ℤ))
    (fun j hj => (hypercohomology_orbit k h2 hdΓ (ρ j) (TopCat.of (Z j)) (he j).some i).1 hj)
    fun j hj => (hypercohomology_orbit k h2 hdΓ (ρ j) (TopCat.of (Z j)) (he j).some i).2 hj]
  -- the pieces and the characters
  obtain ⟨-, E, hE⟩ := exists_homeomorph_intersection μ h
  have hconst : ∀ j, ∀ σ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ), E σ ∈ Z j → E τ ∈ Z j →
      character σ = character τ := fun j σ τ hσ hτ => by
    let _ := repTopology Γ
    have := pathConnectedSpace_conjOrbit (ρ j)
    have hZ : IsPreconnected (Z j) := (isConnected_iff_connectedSpace.2
      ((he j).some.symm.surjective.connectedSpace (he j).some.symm.continuous)).isPreconnected
    refine character_eq_of_isPreconnected (S := E ⁻¹' Z j) ?_ hσ hτ
    rw [← E.image_symm]
    exact hZ.image _ E.symm.continuous.continuousOn
  have hpt : ∀ j, ∃ σ, E σ ∈ Z j := fun j => by
    let _ := repTopology Γ
    let z := (he j).some.symm ⟨conjRep 1 (ρ j), 1, rfl⟩
    exact ⟨E.symm z.1, (E.apply_symm_apply z.1).symm ▸ z.2⟩
  choose σ hσ using hpt
  let f : ι → characterSet (FundamentalGroup Y μ.base.1) := fun j => ⟨_, σ j, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, τ, rfl⟩
    obtain ⟨j, hj⟩ := hcov (E τ)
    exact ⟨j, Subtype.ext (hconst j _ _ (hσ j) hj)⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le hι.le
  have hm : ∀ j, Module.finrank ℂ (LinearMap.range (commutatorMap (σ j))) = m j := fun j =>
    hdeg j _ (hσ j) _ (hE (σ j))
  have hset : degreeCharacters (FundamentalGroup Y μ.base.1) i =
      (fun j => (f j).1) '' {j | i = 0 ∨ i = -(m j : ℤ)} := by
    refine Subset.antisymm ?_ (image_subset_iff.2 fun j hj => ⟨σ j, rfl, by rwa [hm j]⟩)
    rintro _ ⟨τ, rfl, hτ⟩
    obtain ⟨j, hj⟩ := hcov (E τ)
    exact ⟨j, by rwa [hdeg j _ hj _ (hE τ)] at hτ, hconst j _ _ (hσ j) hj⟩
  have hinj : Function.Injective fun j => (f j).1 := Subtype.val_injective.comp hbij.1
  rw [hset, ncard_image_of_injective _ hinj]
  rfl

end Count

/-- The perverse sheaf of the framed Lagrangians of a rigid space is unique up to isomorphism. -/
theorem nonempty_iso_of_rigid_framedLagrangians (k : Type) [Field k] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y} {h : IsHeegaardSplitting g U₀ U₁}
    (L : LagrangianFloer.FramedLagrangians h)
    (hd : ∀ τ : FundamentalGroup Y L.basePoint.1 →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0)
    (hrig : ∀ (ρ : FundamentalGroup Y L.basePoint.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y L.basePoint.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A)
    [Finite (CharRing ℂ (FundamentalGroup Y L.basePoint.1) →ₐ[ℂ] ℂ)]
    {K K' : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : LagrangianFloer.IsPerverseSheafOfPair k L.isIntersection K)
    (hK' : LagrangianFloer.IsPerverseSheafOfPair k L.isIntersection K') :
    letI := HasDerivedCategory.standard (L.intersection.Sheaf (ModuleCat.{0} k))
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) :=
  nonempty_iso_of_rigid k h L.marking hd hrig
    ((L.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK)
    ((L.isPerverseSheafOfPair_markingOfWords_iff _ _ k K').1 hK')

/-- **The framed cohomology of a rigid space.**  Its rank in degree `i` is the number of characters
that contribute to degree `i`. -/
theorem hasFramedFloerRank_of_rigid (k : Type) [Field k] [CharZero k] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [PathConnectedSpace Y]
    (hsplit : ∃ (g : ℕ) (U₀ U₁ : Set Y),
      IsHeegaardSplitting g U₀ U₁ ∧ Nonempty (SplittingMarking g U₀ U₁))
    (hrig : ∀ y : Y,
      (∀ τ : FundamentalGroup Y y →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
        ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0) ∧
      (∀ (ρ : FundamentalGroup Y y →* SL(2, ℂ)) (σ : FundamentalGroup Y y →* SL(2, DualNumber ℂ)),
        (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) ∧
      Finite (CharRing ℂ (FundamentalGroup Y y) →ₐ[ℂ] ℂ)) (y : Y) (i : ℤ) :
    HasFramedFloerRank k Y i (degreeCharacters (FundamentalGroup Y y) i).ncard := by
  have hcard : ∀ z : Y, (characterSet (FundamentalGroup Y z)).ncard =
      (characterSet (FundamentalGroup Y y)).ncard := fun z => by
    have := ncard_degreeCharacters_congr
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z y) 0
    have h0 : ∀ w : Y, degreeCharacters (FundamentalGroup Y w) 0 =
        characterSet (FundamentalGroup Y w) := fun w => by
      ext χ
      simp [degreeCharacters, characterSet]
    rwa [h0, h0] at this
  refine ⟨(hasFramedFloerRank_zero_of_rigid k _ hsplit fun z =>
    ⟨(hrig z).1, (hrig z).2.1, (hrig z).2.2, hcard z⟩).1, fun g U₀ U₁ h L K hK => ?_⟩
  obtain ⟨hd, hr, hf⟩ := hrig L.marking.base.1
  exact (rank_hypercohomology_of_rigid k h L.marking hd hr
    ((L.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK) i).trans
    (congrArg _ (ncard_degreeCharacters_congr
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected L.marking.base.1 y) i))

end FurtherTheory.SkeinFloer

end
