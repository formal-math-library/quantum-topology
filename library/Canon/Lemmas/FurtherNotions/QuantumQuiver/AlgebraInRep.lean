/-
Algebras in the category Rep_q(G) of a reductive group, as module algebras over the quantum group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying

/-!
# Algebras in `Rep_q(G)`

A module algebra over Lusztig's quantum group of a connected reductive group `G` is an algebra in
`Rep_q(G)` as soon as it is locally finite and graded by the weights of `G`, and every algebra in
`Rep_q(G)` is such a module algebra.

* `FurtherNotions.QuantumQuiver.IsWeightGrading M 𝒜`: `𝒜` is a grading of the module algebra by weights.
* `FurtherNotions.QuantumQuiver.gradedRep`, `FurtherNotions.QuantumQuiver.gradedMonObj`: the algebra in
  `Rep_q(G)` of a locally finite module algebra with such a grading.
* `FurtherNotions.QuantumQuiver.moduleAlgebraOfMonObj`: the module algebra of an algebra in `Rep_q(G)`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization Coalgebra

noncomputable section

namespace FurtherNotions.QuantumQuiver

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A grading of the algebra `A` by the weight lattice, for which the pieces are the weight spaces
of an action of the quantum group: the `K_μ` and the binomial elements multiply by their values at
the weight, and the divided powers shift the weight. -/
structure IsWeightGrading {A : Type*} [Ring A] [Algebra ℂ A]
    (M : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A)
    (𝒜 : Λ → Submodule ℂ A) : Prop where
  indep : iSupIndep 𝒜
  iSup_eq_top : ⨆ x, 𝒜 x = ⊤
  one_mem : (1 : A) ∈ 𝒜 0
  mul_mem : ∀ x y, ∀ a ∈ 𝒜 x, ∀ b ∈ 𝒜 y, a * b ∈ 𝒜 (x + y)
  K_apply : ∀ (μ : Λ →+ ℤ) x, ∀ a ∈ 𝒜 x,
    M.act (RestrictedUq.K G.latticeDatum ℂ q μ) a = ((q ^ μ x : ℂˣ) : ℂ) • a
  kBinomial_apply : ∀ (i : I) (c : ℤ) (t : ℕ) x, ∀ a ∈ 𝒜 x,
    M.act (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) a =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • a
  E_mem : ∀ (i : I) (r : ℕ) x, ∀ a ∈ 𝒜 x,
    M.act (RestrictedUq.E G.latticeDatum ℂ q i r) a ∈ 𝒜 (x + r • G.root i)
  F_mem : ∀ (i : I) (r : ℕ) x, ∀ a ∈ 𝒜 x,
    M.act (RestrictedUq.F G.latticeDatum ℂ q i r) a ∈ 𝒜 (x - r • G.root i)

/-- A grading by weights passes along an isomorphism of module algebras. -/
theorem IsWeightGrading.map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {M : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A}
    {M' : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) B} {𝒜 : Λ → Submodule ℂ A}
    (h : IsWeightGrading M 𝒜) (e : A ≃ₗ[ℂ] B) (he : ∀ u a, e (M.act u a) = M'.act u (e a))
    (h1 : e 1 = 1) (hm : ∀ a b, e (a * b) = e a * e b) :
    IsWeightGrading M' fun x => (𝒜 x).map e.toLinearMap where
  indep := h.indep.map_orderIso (Submodule.orderIsoMapComap e)
  iSup_eq_top := by
    rw [← Submodule.map_iSup, h.iSup_eq_top, Submodule.map_top]
    exact LinearEquiv.range e
  one_mem := ⟨1, h.one_mem, h1⟩
  mul_mem := by
    rintro x y _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, h.mul_mem x y a ha b hb, hm a b⟩
  K_apply := by
    rintro μ x _ ⟨a, ha, rfl⟩
    exact (he _ a).symm.trans ((congrArg e (h.K_apply μ x a ha)).trans (map_smul e _ a))
  kBinomial_apply := by
    rintro i c t x _ ⟨a, ha, rfl⟩
    exact (he _ a).symm.trans ((congrArg e (h.kBinomial_apply i c t x a ha)).trans
      (map_smul e _ a))
  E_mem := by
    rintro i r x _ ⟨a, ha, rfl⟩
    exact ⟨_, h.E_mem i r x a ha, he _ a⟩
  F_mem := by
    rintro i r x _ ⟨a, ha, rfl⟩
    exact ⟨_, h.F_mem i r x a ha, he _ a⟩

/-- Elements of different pieces of a grading that lie in one subspace of finite dimension are
almost all zero. -/
theorem finite_setOf_ne_zero {A ι : Type*} [AddCommGroup A] [Module ℂ A] {𝒜 : ι → Submodule ℂ A}
    (h : iSupIndep 𝒜) {W : Submodule ℂ A} [Module.Finite ℂ W] {a : ℕ → A} {x : ℕ → ι}
    (hx : Function.Injective x) (hW : ∀ r, a r ∈ W) (ha : ∀ r, a r ∈ 𝒜 (x r)) :
    {r | a r ≠ 0}.Finite := by
  have h1 : LinearIndependent ℂ fun r : {r | a r ≠ 0} => a r :=
    (h.comp (hx.comp Subtype.val_injective)).linearIndependent _ (fun r => ha r) fun r => r.2
  have h2 : LinearIndependent ℂ fun r : {r | a r ≠ 0} => (⟨a r, hW r⟩ : W) :=
    LinearIndependent.of_comp W.subtype h1
  have := h2.finite
  exact Set.toFinite _

/-- The multiples of a simple root are different. -/
theorem injective_add_nsmul_root (i : I) (x : Λ) :
    Function.Injective fun r : ℕ => x + r • G.root i := fun r s h => by
  have h1 := congrArg (G.coroot i) (add_left_cancel h)
  rw [map_nsmul, map_nsmul, G.coroot_root, G.cartan.cartan_diag, nsmul_eq_mul, nsmul_eq_mul] at h1
  exact_mod_cast mul_right_cancel₀ two_ne_zero h1

section ToRep

variable {A : Type} [Ring A] [Algebra ℂ A]
  {M : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A} {𝒜 : Λ → Submodule ℂ A}
  (h : IsWeightGrading M 𝒜)
  (hfin : ∀ a : A, ∃ W : Submodule ℂ A, a ∈ W ∧ Module.Finite ℂ W ∧
    ∀ u, ∀ b ∈ W, M.act u b ∈ W)

include h hfin in
/-- Almost all elements of a sequence that shifts the weights by different amounts kill a given
element. -/
theorem finite_setOf_act_ne_zero {u : ℕ → RestrictedUq G.latticeDatum ℂ q} {s : ℕ → Λ}
    (hs : Function.Injective s) (hu : ∀ r x, ∀ a ∈ 𝒜 x, M.act (u r) a ∈ 𝒜 (x + s r)) (a : A) :
    {r | M.act (u r) a ≠ 0}.Finite := by
  have ha : a ∈ ⨆ x, 𝒜 x := h.iSup_eq_top ▸ Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | zero => simp
  | mem x a ha =>
    obtain ⟨W, haW, _, hW⟩ := hfin a
    exact finite_setOf_ne_zero h.indep ((add_right_injective x).comp hs) (fun r => hW _ a haW)
      fun r => hu r x a ha
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun r hr => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hr (by rw [map_add, hcon.1, hcon.2, add_zero])

/-- A module algebra that is locally finite and graded by weights, as an object of `Rep_q(G)`. -/
def gradedLusztigRep : LusztigRep G ℂ q where
  V := A
  ρ := M.act
  weight := 𝒜
  iSupIndep_weight := h.indep
  iSup_weight := h.iSup_eq_top
  K_apply := h.K_apply
  kBinomial_apply := h.kBinomial_apply
  E_mem := h.E_mem
  F_mem := h.F_mem
  finite_E i := finite_setOf_act_ne_zero h hfin (s := fun r => r • G.root i)
    (fun _ _ hrs => injective_add_nsmul_root i (0 : Λ) (congrArg _ hrs)) fun r x => h.E_mem i r x
  finite_F i := finite_setOf_act_ne_zero h hfin (s := fun r => -(r • G.root i))
    (fun _ _ hrs => injective_add_nsmul_root i (0 : Λ) (congrArg _ (neg_injective hrs)))
    fun r x a ha => by rw [← sub_eq_add_neg]; exact h.F_mem i r x a ha

include h in
/-- The sum of the homogeneous parts of a stable subspace is stable. -/
theorem act_mem_iSup_inf {N : Submodule ℂ A} (hN : ∀ u, ∀ b ∈ N, M.act u b ∈ N)
    (u : RestrictedUq G.latticeDatum ℂ q) {b : A} (hb : b ∈ ⨆ x, N ⊓ 𝒜 x) :
    M.act u b ∈ ⨆ x, N ⊓ 𝒜 x := by
  have key : ∀ v : RestrictedUq G.latticeDatum ℂ q,
      (∀ x, ∀ a ∈ 𝒜 x, ∃ y, M.act v a ∈ 𝒜 y) → ∀ b ∈ ⨆ x, N ⊓ 𝒜 x, M.act v b ∈ ⨆ x, N ⊓ 𝒜 x := by
    intro v hv b hb
    induction hb using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mem x a ha =>
      obtain ⟨y, hy⟩ := hv x a ha.2
      exact Submodule.mem_iSup_of_mem y ⟨hN v a ha.1, hy⟩
  have hu : u ∈ Algebra.adjoin ℂ (_ : Set (RestrictedUq G.latticeDatum ℂ q)) :=
    (RestrictedUq.adjoin_generators G.latticeDatum ℂ q).ge Algebra.mem_top
  induction hu using Algebra.adjoin_induction generalizing b with
  | mem v hv =>
    refine key v (fun x a ha => ?_) b hb
    rcases hv with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
    · exact ⟨_, h.E_mem i n x a ha⟩
    · exact ⟨_, h.F_mem i n x a ha⟩
    · exact ⟨x, by rw [h.K_apply μ x a ha]; exact (𝒜 x).smul_mem _ ha⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact Submodule.smul_mem _ c hb
  | add v w _ _ hv hw => rw [map_add]; exact add_mem (hv hb) (hw hb)
  | mul v w _ _ hv hw => rw [map_mul]; exact hv (hw hb)

include h hfin in
/-- Every element lies in a subspace of finite dimension that is stable and graded. -/
theorem exists_finite_graded (a : A) : ∃ N : Submodule ℂ A, a ∈ N ∧ Module.Finite ℂ N ∧
    (∀ u, ∀ b ∈ N, M.act u b ∈ N) ∧ N ≤ ⨆ x, N ⊓ 𝒜 x := by
  have ha : a ∈ ⨆ x, 𝒜 x := h.iSup_eq_top ▸ Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | zero => exact ⟨⊥, zero_mem _, inferInstance, fun u b hb => by simp_all, bot_le⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, haN, _, hN, hN'⟩ := ha
    obtain ⟨P, hbP, _, hP, hP'⟩ := hb
    refine ⟨N ⊔ P, Submodule.add_mem_sup haN hbP, inferInstance, fun u d hd => ?_,
      sup_le (hN'.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_left))
        (hP'.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_right))⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hd
    rw [map_add]
    exact Submodule.add_mem_sup (hN u s hs) (hP u t ht)
  | mem x a ha =>
    obtain ⟨W, haW, _, hW⟩ := hfin a
    let e : RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] A := (LinearMap.applyₗ a) ∘ₗ M.act.toLinearMap
    have he : ∀ u, e u = M.act u a := fun u => rfl
    have haN : a ∈ LinearMap.range e := ⟨1, by rw [he, map_one, Module.End.one_apply]⟩
    have hN : ∀ u, ∀ b ∈ LinearMap.range e, M.act u b ∈ LinearMap.range e := by
      rintro u _ ⟨v, rfl⟩
      exact ⟨u * v, by rw [he, he, map_mul, Module.End.mul_apply]⟩
    have hle : LinearMap.range e ≤ W := by
      rintro _ ⟨u, rfl⟩
      exact hW u a haW
    refine ⟨LinearMap.range e, haN, Submodule.finiteDimensional_of_le hle, hN, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact act_mem_iSup_inf h hN u (Submodule.mem_iSup_of_mem x ⟨haN, ha⟩)

/-- A module algebra that is locally finite and graded by weights, as an object of the category of
locally finite representations. -/
def gradedRep : LocallyFiniteLusztigRep G ℂ q :=
  ⟨gradedLusztigRep h hfin, fun a => exists_finite_graded (A := A) h hfin a⟩

/-- The product commutes with the quantum group. -/
theorem mul'_tensorObj (u : RestrictedUq G.latticeDatum ℂ q) (t : A ⊗[ℂ] A) :
    LinearMap.mul' ℂ A ((LusztigRep.tensorObj (gradedLusztigRep h hfin)
      (gradedLusztigRep h hfin)).ρ u t) = M.act u (LinearMap.mul' ℂ A t) := by
  have key : LinearMap.mul' ℂ A ((∑ i ∈ (ℛ ℂ u).index, TensorProduct.map
      (M.act ((ℛ ℂ u).left i)) (M.act ((ℛ ℂ u).right i))) t) = M.act u (LinearMap.mul' ℂ A t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
      rw [M.act_mul, ← (ℛ ℂ u).eq]
      simp [TensorProduct.sum_tmul]
  exact (congrArg (LinearMap.mul' ℂ A) (LinearMap.congr_fun
    (tensorObj_rho_apply (gradedLusztigRep h hfin) (gradedLusztigRep h hfin) u) t)).trans key

/-- The unit as a morphism of `Rep_q(G)`. -/
def gradedOne : 𝟙_ (LocallyFiniteLusztigRep G ℂ q) ⟶ gradedRep h hfin :=
  ObjectProperty.homMk ⟨Algebra.linearMap ℂ A, fun u => LinearMap.ext fun c => by
      refine (congrArg (algebraMap ℂ A) (trivial_rho_apply u c)).trans ?_
      change _ = M.act u (algebraMap ℂ A (show ℂ from c))
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, M.act_one,
        smul_smul, mul_comm],
    fun x c hc => by
      by_cases hx : x = 0
      · subst hx
        exact (congrArg (· ∈ 𝒜 0) (Algebra.algebraMap_eq_smul_one (show ℂ from c))).mpr
          ((𝒜 0).smul_mem _ h.one_mem)
      · have h0 : c = (0 : ℂ) := eq_zero_of_mem_singleDegree ℂ ℂ hx hc
        exact (congrArg (fun c : ℂ => algebraMap ℂ A c ∈ 𝒜 x) h0).mpr (by simp)⟩

/-- The product as a morphism of `Rep_q(G)`. -/
def gradedMul : gradedRep h hfin ⊗ gradedRep h hfin ⟶ gradedRep h hfin :=
  ObjectProperty.homMk ⟨LinearMap.mul' ℂ A,
    fun u => LinearMap.ext fun t => mul'_tensorObj h hfin u t,
    fun x t ht => by
      refine Submodule.tensorGrading_induction (p := fun t => LinearMap.mul' ℂ A t ∈ 𝒜 x)
        ?_ (fun y z hyz a ha b hb => ?_) (fun s t hs ht => ?_) (fun c t ht => ?_) ht
      · rw [map_zero]; exact zero_mem _
      · rw [← hyz]; exact h.mul_mem y z a ha b hb
      · rw [map_add]; exact add_mem hs ht
      · rw [map_smul]; exact Submodule.smul_mem _ c ht⟩

/-- It is an algebra in `Rep_q(G)`. -/
@[instance_reducible]
def gradedMonObj : MonObj (gradedRep h hfin) where
  one := gradedOne h hfin
  mul := gradedMul h hfin
  one_mul := ModuliAlgebra.lin_ext (TensorProduct.ext' fun (r : ℂ) (a : A) => by
    change algebraMap ℂ A r * a = r • a
    rw [Algebra.smul_def])
  mul_one := ModuliAlgebra.lin_ext (TensorProduct.ext' fun (a : A) (r : ℂ) => by
    change a * algebraMap ℂ A r = r • a
    rw [Algebra.smul_def, Algebra.commutes])
  mul_assoc := ModuliAlgebra.lin_ext (TensorProduct.ext_threefold fun (a b c : A) =>
    mul_assoc a b c)

end ToRep

section OfRep

open MonObj

variable (X : LocallyFiniteLusztigRep G ℂ q) [MonObj X]

/-- The module algebra under an algebra in `Rep_q(G)`. -/
def moduleAlgebraOfMonObj : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q)
    (ModuliAlgebra.Carrier X) where
  act := X.obj.ρ
  act_mul u a b := by
    let m : X.obj.V ⊗[ℂ] X.obj.V →ₗ[ℂ] X.obj.V := ModuliAlgebra.lin μ[X]
    have h1 : X.obj.ρ u (m (a ⊗ₜ[ℂ] b)) =
        m ((∑ i ∈ (ℛ ℂ u).index, TensorProduct.map (X.obj.ρ ((ℛ ℂ u).left i))
          (X.obj.ρ ((ℛ ℂ u).right i))) (a ⊗ₜ[ℂ] b)) :=
      (LinearMap.congr_fun (μ[X].hom.2.1 u) (a ⊗ₜ[ℂ] b : X.obj.V ⊗[ℂ] X.obj.V)).symm.trans
        (congrArg m (LinearMap.congr_fun (tensorObj_rho_apply X.obj X.obj u) (a ⊗ₜ[ℂ] b)))
    refine h1.trans ?_
    rw [← (ℛ ℂ u).eq]
    simp [TensorProduct.sum_tmul]
    rfl
  act_one u := by
    let e : ℂ →ₗ[ℂ] X.obj.V := ModuliAlgebra.lin η[X]
    have h1 : e (Coalgebra.counit (R := ℂ) u * 1) = X.obj.ρ u (e 1) :=
      (congrArg e (trivial_rho_apply u (1 : ℂ)).symm).trans
        (LinearMap.congr_fun (η[X].hom.2.1 u) (1 : ℂ))
    exact h1.symm.trans (map_smul e (Coalgebra.counit (R := ℂ) u) 1)

/-- The weights of an algebra in `Rep_q(G)` are a grading of this module algebra. -/
theorem isWeightGrading_weight : IsWeightGrading (moduleAlgebraOfMonObj X) X.obj.weight where
  indep := X.obj.iSupIndep_weight
  iSup_eq_top := X.obj.iSup_weight
  one_mem := η[X].hom.2.2 0 (1 : ℂ) ((singleDegree_self ℂ ℂ (0 : Λ)).ge Submodule.mem_top)
  mul_mem x y a ha b hb := μ[X].hom.2.2 (x + y) (a ⊗ₜ[ℂ] b : X.obj.V ⊗[ℂ] X.obj.V)
    (Submodule.tmul_mem_tensorGrading ha hb)
  K_apply := X.obj.K_apply
  kBinomial_apply := X.obj.kBinomial_apply
  E_mem := X.obj.E_mem
  F_mem := X.obj.F_mem

end OfRep

end FurtherNotions.QuantumQuiver

end
