/-
The fixed and moving signatures of the pieces of a cut.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.FixedPart

/-!
# Fixed and moving parts of the pieces of a cut

Let all even invertible weights of a group `G` acting on a closed oriented manifold see the same
signature, as for a free action on a closed 4-manifold.  For a subgroup `K` the signature of
the moving part of `K` is then `(|K| - 1) [G : K]` times that of the classes fixed by `G`.  If the
manifold is cut into invariant pieces, the defects of this equation on the pieces add up to zero.
If the pieces but one have no invariant signature and at most `φ` on the moving part, this bounds
the defect of the exceptional one.

## Main results

* `LinearMap.BilinForm.signatureOn_weighted_reflection_of_invariant`.
* `LinearMap.BilinForm.signatureOn_iSup_inf`: additivity over orthogonal invariant subspaces.
-/

open Set Pointwise

noncomputable section

namespace FurtherProofs.RationalSurgery.LinearMap.BilinForm

open _root_.LinearMap.BilinForm
open _root_.MonoidAlgebra FurtherProofs.RationalSurgery.MonoidAlgebra

variable {G : Type*} [CommGroup G] [Fintype G] (K : Subgroup G) [Fintype K] {H : Type*}
  [AddCommGroup H]
  [Module ℚ H] {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H} {A : Submodule ℚ H}

/-- An invariant subspace is the sum of its traces on the two parts. -/
theorem inf_fixedPart_sup_inf_movingPart (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) :
    (A ⊓ fixedPart K ρ) ⊔ (A ⊓ movingPart K ρ) = A := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx => ?_
  have hm := ρ.asAlgebraHom_mem_of_invariant hA (subgroupAverage K) hx
  refine Submodule.mem_sup.2 ⟨_, ⟨hm, asAlgebraHom_average_mem K x⟩,
    x - ρ.asAlgebraHom (subgroupAverage K) x, ⟨A.sub_mem hx hm, ?_⟩, add_sub_cancel _ x⟩
  show ρ.asAlgebraHom (subgroupAverage K) _ = 0
  rw [map_sub, asAlgebraHom_average_of_mem K (asAlgebraHom_average_mem K x), sub_self]

variable [FiniteDimensional ℚ H]

/-- The signature of an invariant subspace splits over the two parts. -/
theorem signatureOn_inf_fixed_add_inf_moving (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) :
    B.signatureOn (A ⊓ fixedPart K ρ) + B.signatureOn (A ⊓ movingPart K ρ) = B.signatureOn A := by
  conv_rhs => rw [← inf_fixedPart_sup_inf_movingPart K hA]
  exact (signatureOn_sup hB fun x (hx : x ∈ A ⊓ fixedPart K ρ) y
    (hy : y ∈ A ⊓ movingPart K ρ) => apply_eq_zero_of_fixed_of_moving K hρ hx.2 hy.2).symm

/-- On an invariant subspace the reflection changes the sign on the fixed part. -/
theorem signatureOn_weighted_reflection_of_invariant (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) :
    (B.weighted ρ (subgroupReflection K)).signatureOn A =
      B.signatureOn (A ⊓ movingPart K ρ) - B.signatureOn (A ⊓ fixedPart K ρ) := by
  have hval : ∀ x y, B.weighted ρ (subgroupReflection K) x y =
      B x y - 2 * B x (ρ.asAlgebraHom (subgroupAverage K) y) := fun x y => by
    simp [weighted_apply, subgroupReflection]
  have h0 : ∀ y ∈ movingPart K ρ, ρ.asAlgebraHom (subgroupAverage K) y = 0 := fun y hy => hy
  have hfix : (B.weighted ρ (subgroupReflection K)).signatureOn (A ⊓ fixedPart K ρ) =
      (-B).signatureOn (A ⊓ fixedPart K ρ) :=
    signatureOn_eq_of_pullback _ _ (p := (A ⊓ fixedPart K ρ).subtype)
      (p' := (A ⊓ fixedPart K ρ).subtype) (Submodule.range_subtype _) (Submodule.range_subtype _)
      fun x => by
        rw [hval, Submodule.subtype_apply, asAlgebraHom_average_of_mem K x.2.2]
        simp
        ring
  have hmov : (B.weighted ρ (subgroupReflection K)).signatureOn (A ⊓ movingPart K ρ) =
      B.signatureOn (A ⊓ movingPart K ρ) :=
    signatureOn_eq_of_pullback _ _ (p := (A ⊓ movingPart K ρ).subtype)
      (p' := (A ⊓ movingPart K ρ).subtype) (Submodule.range_subtype _) (Submodule.range_subtype _)
      fun x => by
        rw [hval, Submodule.subtype_apply, h0 _ x.2.2]
        simp
  conv_lhs => rw [← inf_fixedPart_sup_inf_movingPart K hA]
  rw [signatureOn_sup (weighted_isSymm hB hρ (mapDomain_inv_subgroupReflection K))
      fun x hx y hy => by
        rw [hval, h0 y hy.2, apply_eq_zero_of_fixed_of_moving K hρ hx.2 hy.2]
        simp,
    hfix, hmov, signatureOn_neg]
  ring

omit [FiniteDimensional ℚ H] in
/-- Taking the fixed part commutes with sums of invariant subspaces. -/
theorem sup_inf_fixedPart {A' : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A)
    (hA' : ∀ g, ∀ x ∈ A', ρ g x ∈ A') :
    (A ⊔ A') ⊓ fixedPart K ρ = (A ⊓ fixedPart K ρ) ⊔ (A' ⊓ fixedPart K ρ) := by
  refine le_antisymm (fun x hx => ?_) (sup_le
    (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx.1
  rw [← asAlgebraHom_average_of_mem K hx.2, map_add]
  exact Submodule.add_mem_sup
    ⟨ρ.asAlgebraHom_mem_of_invariant hA _ ha, asAlgebraHom_average_mem K a⟩
    ⟨ρ.asAlgebraHom_mem_of_invariant hA' _ ha', asAlgebraHom_average_mem K a'⟩

omit [FiniteDimensional ℚ H] in
/-- Taking the moving part commutes with sums of invariant subspaces. -/
theorem sup_inf_movingPart {A' : Submodule ℚ H} (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A)
    (hA' : ∀ g, ∀ x ∈ A', ρ g x ∈ A') :
    (A ⊔ A') ⊓ movingPart K ρ = (A ⊓ movingPart K ρ) ⊔ (A' ⊓ movingPart K ρ) := by
  refine le_antisymm (fun x hx => ?_) (sup_le
    (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx.1
  set e := ρ.asAlgebraHom (subgroupAverage K)
  have h0 : e (a + a') = 0 := hx.2
  have hmem : ∀ {C : Submodule ℚ H}, (∀ g, ∀ x ∈ C, ρ g x ∈ C) → ∀ c ∈ C,
      c - e c ∈ C ⊓ movingPart K ρ := fun {C} hC c hc => by
    refine ⟨C.sub_mem hc (ρ.asAlgebraHom_mem_of_invariant hC _ hc), ?_⟩
    show e (c - e c) = 0
    rw [map_sub, asAlgebraHom_average_of_mem K (asAlgebraHom_average_mem K c), sub_self]
  rw [show a + a' = (a - e a) + (a' - e a') by
    rw [sub_add_sub_comm, ← map_add, h0, sub_zero]]
  exact Submodule.add_mem_sup (hmem hA a ha) (hmem hA' a' ha')

/-- Over orthogonal invariant subspaces the signatures of both parts add up. -/
theorem signatureOn_iSup_inf (hB : B.IsSymm) {ι : Type*} [Fintype ι] {A : ι → Submodule ℚ H}
    (hA : ∀ i g, ∀ x ∈ A i, ρ g x ∈ A i) (horth : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, B x y = 0) :
    B.signatureOn ((⨆ i, A i) ⊓ fixedPart K ρ) = ∑ i, B.signatureOn (A i ⊓ fixedPart K ρ) ∧
      B.signatureOn ((⨆ i, A i) ⊓ movingPart K ρ) =
        ∑ i, B.signatureOn (A i ⊓ movingPart K ρ) := by
  classical
  suffices h : ∀ s : Finset ι,
      B.signatureOn ((⨆ i ∈ s, A i) ⊓ fixedPart K ρ) =
          ∑ i ∈ s, B.signatureOn (A i ⊓ fixedPart K ρ) ∧
        B.signatureOn ((⨆ i ∈ s, A i) ⊓ movingPart K ρ) =
          ∑ i ∈ s, B.signatureOn (A i ⊓ movingPart K ρ) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [signatureOn_bot]
  | insert a s ha ih =>
    have hs : ∀ g, ∀ x ∈ ⨆ i ∈ s, A i, ρ g x ∈ ⨆ i ∈ s, A i := fun g x hx => by
      have h : (⨆ i ∈ s, A i).map (ρ g) ≤ ⨆ i ∈ s, A i := by
        simp only [Submodule.map_iSup]
        exact iSup₂_mono fun i _ => Submodule.map_le_iff_le_comap.2 (hA i g)
      exact h (Submodule.mem_map_of_mem hx)
    have ho : ∀ x ∈ A a, ∀ y ∈ ⨆ i ∈ s, A i, B x y = 0 := fun x hx y hy => by
      have : (⨆ i ∈ s, A i) ≤ LinearMap.ker (B x) :=
        iSup₂_le fun i hi z hz => horth a i (fun e => ha (e ▸ hi)) x hx z hz
      exact this hy
    rw [Finset.iSup_insert, sup_inf_fixedPart K (hA a) hs, sup_inf_movingPart K (hA a) hs,
      signatureOn_sup hB fun x (hx : x ∈ A a ⊓ fixedPart K ρ) y
        (hy : y ∈ (⨆ i ∈ s, A i) ⊓ fixedPart K ρ) => ho x hx.1 y hy.1,
      signatureOn_sup hB fun x (hx : x ∈ A a ⊓ movingPart K ρ) y
        (hy : y ∈ (⨆ i ∈ s, A i) ⊓ movingPart K ρ) => ho x hx.1 y hy.1, Finset.sum_insert ha,
      Finset.sum_insert ha, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

end FurtherProofs.RationalSurgery.LinearMap.BilinForm

namespace FurtherProofs.RationalSurgery.AlgebraicTopology.Oriented

open _root_.AlgebraicTopology
open _root_.LinearMap.BilinForm FurtherProofs.RationalSurgery.LinearMap.BilinForm
  _root_.MonoidAlgebra FurtherProofs.RationalSurgery.MonoidAlgebra

variable {G : Type} [CommGroup G] [Fintype G] {M : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M] {n k : ℕ}

omit [Fintype G] [T2Space M] [CompactSpace M] in
/-- The classes of an invariant set form an invariant subspace. -/
theorem cohomologyRep_mem_classesIn_self {V : Set M} (hV : ∀ g : G, g • V = V) (g : G)
    {x : singularCohomologyB ℚ M ℚ k} (hx : x ∈ classesIn V k) :
    cohomologyRep G M k g x ∈ classesIn V k := by
  have h := cohomologyRep_mem_classesIn g hx
  rwa [hV] at h

end FurtherProofs.RationalSurgery.AlgebraicTopology.Oriented
