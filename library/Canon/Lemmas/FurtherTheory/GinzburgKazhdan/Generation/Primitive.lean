/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Casimir
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Component
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.FiniteVector

/-!
# Primitive vectors in locally finite modules

A locally finite module is the sum of its weight spaces and the sum of the generalised eigenspaces
of its Casimir operator.  A subspace stable under the positive root vectors contains a primitive
vector, whose weight determines the eigenvalue.

## Main definitions

* `weightPart H A μ`: the vectors of weight `μ`.
* `casimirComponent hA c`: the component in a generalised eigenspace of the Casimir operator.

## Main results

* `iSup_maxGenEigenspace_casimirEnd`: the generalised eigenspaces of the Casimir operator span.
* `exists_primitive`: primitive vectors in stable subspaces.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {θ : H}

section Weight

variable (H) (A : Type*) [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]

/-- The vectors of weight `μ`. -/
def weightPart (μ : Dual K H) : Submodule K A := ⨅ h : H, (toEnd K L A h).eigenspace (μ h)

variable {H A}

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
theorem mem_weightPart {μ : Dual K H} {a : A} :
    a ∈ weightPart H A μ ↔ ∀ h : H, ⁅(h : L), a⁆ = μ h • a := by
  simp [weightPart, Submodule.mem_iInf]

variable (H A) in
omit [CharZero K] [IsTriangularizable K H L] in
theorem iSupIndep_weightPart : iSupIndep (weightPart H A) := by
  have hcomm : ∀ i j : H, Commute (toEnd K L A i) (toEnd K L A j) := fun i j => by
    refine LinearMap.ext fun v => ?_
    have hij : ⁅(i : L), (j : L)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H i j)
    have h := leibniz_lie (i : L) (j : L) v
    rw [hij, zero_lie, zero_add] at h
    exact h
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun h : H => toEnd K L A h)
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ
  refine iSupIndep.mono (h.comp (f := fun μ : Dual K H => (μ : H → K)) DFunLike.coe_injective)
    fun μ => iInf_mono fun i => Module.End.eigenspace_le_maxGenEigenspace

theorem iSup_weightPart (hA : IsLocallyFinite b θ A) : ⨆ μ, weightPart H A μ = ⊤ := by
  rw [eq_top_iff, ← hA]
  refine Submodule.span_le.2 ?_
  rintro a ⟨⟨μ, hμ⟩, -⟩
  exact Submodule.mem_iSup_of_mem μ (mem_weightPart.2 hμ)

theorem exists_mem_killedBy_of_isLocallyFinite (hA : IsLocallyFinite b θ A) {F : Set L}
    (hF : F ∈ nilpotentFamilies b θ) (a : A) : ∃ k, a ∈ killedBy K F A k := by
  refine Submodule.span_induction (p := fun a _ => ∃ k, a ∈ killedBy K F A k)
    (fun a ha => ha.2 F hF) ⟨0, zero_mem _⟩ ?_ (fun c a _ ⟨k, hk⟩ => ⟨k, Submodule.smul_mem _ c hk⟩)
    (hA ▸ Submodule.mem_top : a ∈ Submodule.span K {a : A | IsFiniteVector b θ a})
  rintro a a' _ _ ⟨k, hk⟩ ⟨k', hk'⟩
  exact ⟨max k k', add_mem (killedBy_mono (le_max_left k k') hk)
    (killedBy_mono (le_max_right k k') hk')⟩

open Polynomial in
/-- The generalised eigenspaces of the Casimir operator of a locally finite module span. -/
theorem iSup_maxGenEigenspace_casimirEnd [IsAlgClosed K] (hA : IsLocallyFinite b θ A) :
    ⨆ c, (casimirEnd H A).maxGenEigenspace c = ⊤ := by
  let S : LieSubmodule K L A :=
    { carrier := {a | ∃ p : K[X], p ≠ 0 ∧ aeval (casimirEnd H A) p a = 0}
      zero_mem' := ⟨1, one_ne_zero, map_zero _⟩
      add_mem' := by
        rintro a a' ⟨p, hp, ha⟩ ⟨q, hq, ha'⟩
        refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
        have h1 : aeval (casimirEnd H A) (p * q) a = 0 := by
          rw [mul_comm, map_mul, Module.End.mul_apply, ha, map_zero]
        have h2 : aeval (casimirEnd H A) (p * q) a' = 0 := by
          rw [map_mul, Module.End.mul_apply, ha', map_zero]
        rw [map_add, h1, h2, add_zero]
      smul_mem' := fun c a ⟨p, hp, ha⟩ => ⟨p, hp, by rw [map_smul, ha, smul_zero]⟩
      lie_mem := fun {y a} ⟨p, hp, ha⟩ => ⟨p, hp, by
        have h := map_aeval_apply (f := casimirEnd H A) (f' := casimirEnd H A) (g := toEnd K L A y)
          (fun a => (casimirEnd_lie H y a).symm) p a
        rw [ha, map_zero] at h
        exact h.symm⟩ }
  have hS : ∀ a : A, a ∈ S ↔ ∃ p : K[X], p ≠ 0 ∧ aeval (casimirEnd H A) p a = 0 := fun a => Iff.rfl
  have key : ∀ k, ∀ μ, ∀ a ∈ weightPart H A μ, a ∈ killedBy K (positiveVectors b) A k → a ∈ S := by
    intro k
    induction k with
    | zero =>
      intro μ a _ ha
      rw [mem_killedBy_zero.1 ha]
      exact zero_mem _
    | succ k ih =>
      intro μ a hμ ha
      have hprim : casimirEnd H (A ⧸ S) (LieSubmodule.Quotient.mk' S a) =
          casimirValue b μ • LieSubmodule.Quotient.mk' S a := by
        refine casimirEnd_of_primitive b (fun h => ?_) fun α hα x hx => ?_
        · rw [← LieModuleHom.map_lie, mem_weightPart.1 hμ, map_smul]
        · rw [← LieModuleHom.map_lie, LieSubmodule.Quotient.mk_eq_zero]
          exact ih _ _ (mem_weightPart.2 (exists_weight_lie hx (mem_weightPart.1 hμ)))
            (mem_killedBy_succ.1 ha x ⟨α, hα, hx⟩)
      have hmem : casimirEnd H A a - casimirValue b μ • a ∈ S := by
        rw [← LieSubmodule.Quotient.mk_eq_zero, map_sub, map_smul, sub_eq_zero]
        exact (map_casimirEnd H (LieSubmodule.Quotient.mk' S : A →ₗ[K] A ⧸ S)
          (fun y a => LieModuleHom.map_lie _ y a) a).trans hprim
      obtain ⟨p, hp, hpa⟩ := (hS _).1 hmem
      refine (hS a).2 ⟨p * (X - C (casimirValue b μ)), mul_ne_zero hp (X_sub_C_ne_zero _), ?_⟩
      rw [map_mul, Module.End.mul_apply]
      simpa [Algebra.algebraMap_eq_smul_one] using hpa
  refine iSup_maxGenEigenspace_of_forall_aeval fun a => (hS a).1 ?_
  have hle : Submodule.span K {a : A | IsFiniteVector b θ a} ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro a ⟨⟨μ, hμ⟩, ha⟩
    obtain ⟨k, hk⟩ := ha _ (Set.mem_insert _ _)
    exact key k μ a (mem_weightPart.2 hμ) hk
  exact hle (hA ▸ Submodule.mem_top)

/-- The component of a vector of a locally finite module in the generalised eigenspace of the
Casimir operator for `c`. -/
def casimirComponent [IsAlgClosed K] (hA : IsLocallyFinite b θ A) (c : K) : Module.End K A :=
  component (Module.End.independent_maxGenEigenspace (casimirEnd H A))
    (iSup_maxGenEigenspace_casimirEnd hA) c

theorem casimirComponent_mem [IsAlgClosed K] (hA : IsLocallyFinite b θ A) (c : K) (a : A) :
    casimirComponent hA c a ∈ (casimirEnd H A).maxGenEigenspace c := component_mem _ _ _ _

theorem casimirComponent_of_mem [IsAlgClosed K] (hA : IsLocallyFinite b θ A) {c : K} {a : A}
    (ha : a ∈ (casimirEnd H A).maxGenEigenspace c) : casimirComponent hA c a = a :=
  component_of_mem _ _ ha

/-- The components are natural in maps of modules. -/
theorem map_casimirComponent [IsAlgClosed K] (hA : IsLocallyFinite b θ A) {A' : Type*}
    [AddCommGroup A'] [Module K A'] [LieRingModule L A'] [LieModule K L A']
    (hA' : IsLocallyFinite b θ A') {f : A →ₗ[K] A'} (hf : ∀ (y : L) a, f ⁅y, a⁆ = ⁅y, f a⁆) (c : K)
    (a : A) : f (casimirComponent hA c a) = casimirComponent hA' c (f a) :=
  map_component _ _ _ _ (fun _ _ ha => map_mem_maxGenEigenspace hf ha) c a

/-- The components are maps of modules. -/
theorem lie_casimirComponent [IsAlgClosed K] (hA : IsLocallyFinite b θ A) (c : K) (y : L) (a : A) :
    ⁅y, casimirComponent hA c a⁆ = casimirComponent hA c ⁅y, a⁆ :=
  map_component _ _ _ _ (f := toEnd K L A y) (fun _ _ ha => lie_mem_maxGenEigenspace y ha) c a

omit [IsKilling K L] [FiniteDimensional K L] in
/-- The eigenvalue of a primitive vector on which the lowering element is nilpotent is a natural
number. -/
theorem exists_nat_of_killedBy {h e f : L} (t : IsSl2Triple h e f) {a : A} {c : K}
    (ha0 : a ≠ 0) (ha : ⁅h, a⁆ = c • a) (he : ⁅e, a⁆ = 0) {k : ℕ} (hk : a ∈ killedBy K {f} A k) :
    ∃ n : ℕ, c = n := by
  have P : t.HasPrimitiveVectorWith a c := ⟨ha0, ha, he⟩
  have hz : ∃ n : ℕ, (toEnd K L A f ^ n) a = 0 := by
    refine ⟨k, ?_⟩
    clear ha0 ha he P
    induction k generalizing a with
    | zero => exact mem_killedBy_zero.1 hk
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply]
      exact ih (mem_killedBy_succ.1 hk f rfl)
  obtain ⟨n, hn₁, hn₂⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (toEnd K L A f ^ n) a = 0) P.ne_zero hz
  refine ⟨n, ?_⟩
  have := P.lie_e_pow_succ_toEnd_f n
  rw [hn₂, lie_zero, eq_comm, smul_eq_zero_iff_left hn₁, mul_eq_zero, sub_eq_zero] at this
  exact this.resolve_left <| Nat.cast_add_one_ne_zero n

/-- A subspace of a locally finite module that is stable under the positive root vectors and
spanned by weight vectors contains a primitive vector. -/
theorem exists_primitive (hA : IsLocallyFinite b θ A) {W : Set (Dual K H)} {X : Submodule K A}
    (hX : ∀ x ∈ positiveVectors b, ∀ a ∈ X, ⁅x, a⁆ ∈ X)
    (hXW : X ≤ ⨆ μ ∈ W, X ⊓ weightPart H A μ) (hX0 : X ≠ ⊥) {c : K}
    (hc : X ≤ (casimirEnd H A).maxGenEigenspace c) :
    ∃ μ ∈ W, casimirValue b μ = c ∧
      ∀ α : H.root, (rootSystem H).root α θ = 0 → b.IsPos α → ∃ n : ℕ, μ (coroot α.1) = n := by
  classical
  have hex : ∃ k : ℕ, ∃ a ∈ X, a ≠ 0 ∧ (∃ μ, a ∈ weightPart H A μ) ∧
      a ∈ killedBy K (positiveVectors b) A k := by
    by_contra! hcon
    refine hX0 (le_bot_iff.1 (hXW.trans (iSup₂_le fun μ _ a ha => ?_)))
    by_contra ha0
    obtain ⟨k, hk⟩ := exists_mem_killedBy_of_isLocallyFinite hA (Set.mem_insert _ _) a
    exact hcon k a ha.1 ha0 ⟨μ, ha.2⟩ hk
  obtain ⟨a, haX, ha0, ⟨μ, hμ⟩, hk⟩ := Nat.find_spec hex
  have hmin := fun {m} => Nat.find_min (m := m) hex
  have hprim : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, a⁆ = 0 := by
    intro α hα x hx
    rcases hn : Nat.find hex with _ | n
    · rw [hn] at hk
      exact absurd (mem_killedBy_zero.1 hk) ha0
    by_contra hne
    rw [hn] at hk
    exact hmin (m := n) (by omega) ⟨⁅x, a⁆, hX x ⟨α, hα, hx⟩ a haX, hne,
      ⟨_, mem_weightPart.2 (exists_weight_lie hx (mem_weightPart.1 hμ))⟩,
      mem_killedBy_succ.1 hk x ⟨α, hα, hx⟩⟩
  refine ⟨μ, ?_, ?_, fun α hθ hα => ?_⟩
  · by_contra hμW
    refine ha0 (((iSupIndep_weightPart H A) μ).le_bot ⟨hμ, ?_⟩)
    refine (hXW.trans (iSup₂_le fun ν hν => ?_)) haX
    exact inf_le_right.trans (le_iSup₂_of_le ν (fun h => hμW (h ▸ hν)) le_rfl)
  · by_contra hne
    have h1 : a ∈ (casimirEnd H A).maxGenEigenspace (casimirValue b μ) :=
      Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.2 (casimirEnd_of_primitive b (mem_weightPart.1 hμ) hprim))
    exact ha0 (((Module.End.independent_maxGenEigenspace (casimirEnd H A)).pairwiseDisjoint
      hne).le_bot ⟨h1, hc haX⟩)
  · obtain ⟨e, f, t, he, hf⟩ := exists_sl2_of_root α
    have hneg : (rootSystem H).root ((rootSystem H).reflectionPerm α α) θ = 0 := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, LinearMap.neg_apply,
        hθ, neg_zero]
    obtain ⟨k, hk⟩ := exists_mem_killedBy_of_isLocallyFinite hA
      (Set.mem_insert_of_mem _ ⟨_, hneg, f, hf, rfl⟩) a
    exact exists_nat_of_killedBy t ha0 (mem_weightPart.1 hμ _) (hprim α hα e he) hk

end Weight

end FurtherTheory.GinzburgKazhdan.Generation
