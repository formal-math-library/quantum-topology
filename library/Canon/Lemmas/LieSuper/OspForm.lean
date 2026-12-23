import Canon.Lemmas.Checks.LagrangianSubspace
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LinearAlgebra.OrthonormalBasisForm

/-!
# The orthosymplectic Lie superalgebras by arbitrary forms

`LieSuperalgebraB.IsOsp` takes the standard even supersymmetric form. Over an algebraically closed
field whose characteristic is not two every non-degenerate one is standard in a homogeneous basis,
so the operators that preserve it in the graded sense are the same Lie superalgebra.

## Main results

* `LieSuperalgebraB.exists_basis_ospForm`: the homogeneous basis.
* `LieSuperalgebraB.isOsp_iff_exists_preserving`: `osp(m|n)` is the Lie superalgebra of the
  operators that preserve any such form.
-/

open Module Matrix

namespace LieSuperalgebraB

variable {K V L : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup L] [Module K L]
  {𝒱 : ZMod 2 → Submodule K V} {B : LinearMap.BilinForm K V}

/-- An even supersymmetric non-degenerate bilinear form on a super vector space of finite
dimension, over an algebraically closed field whose characteristic is not two, is the standard one
in a homogeneous basis, and the dimension of the odd part is even. -/
theorem exists_basis_ospForm [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]
    (h𝒱 : IsCompl (𝒱 0) (𝒱 1)) (hB : B.Nondegenerate)
    (heven : ∀ v ∈ 𝒱 0, ∀ w ∈ 𝒱 1, B v w = 0)
    (hsymm : ∀ i j, ∀ v ∈ 𝒱 i, ∀ w ∈ 𝒱 j, B w v = (-1 : K) ^ (i.val * j.val) * B v w) :
    ∃ (k : ℕ) (b : Basis (Fin (finrank K (𝒱 0)) ⊕ (Fin k ⊕ Fin k)) K V),
      finrank K (𝒱 1) = 2 * k ∧
      (∀ a, b a ∈ 𝒱 (blockParity (Fin (finrank K (𝒱 0))) (Fin k ⊕ Fin k) a)) ∧
      ∀ a c, B (b a) (b c) = ospForm K (finrank K (𝒱 0)) k a c := by
  have hodd : ∀ v ∈ 𝒱 1, ∀ w ∈ 𝒱 0, B v w = 0 := fun v hv w hw => by
    simpa [heven w hw v hv] using hsymm 0 1 w hw v hv
  have hsum : ∀ w : V, ∃ w₀ ∈ 𝒱 0, ∃ w₁ ∈ 𝒱 1, w₀ + w₁ = w := fun w =>
    Submodule.mem_sup.1 (h𝒱.sup_eq_top ▸ Submodule.mem_top)
  have h0 : (B.restrict (𝒱 0)).Nondegenerate := by
    have hs : LinearMap.IsSymm (B.restrict (𝒱 0)) := ⟨fun v w => by
      simpa using hsymm 0 0 v v.2 w w.2 |>.symm⟩
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hs.isRefl).2 fun v hv => ?_
    refine Subtype.ext (hB.1 v fun w => ?_)
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := hsum w
    rw [map_add, heven v v.2 w₁ hw₁, add_zero]
    exact hv ⟨w₀, hw₀⟩
  have halt : (B.restrict (𝒱 1)).IsAlt := fun v => by
    have h : B v v = -B v v := (hsymm 1 1 v v.2 v v.2).trans (by simp [ZMod.val_one])
    have h2 : (2 : K) * B v v = 0 := by linear_combination h
    simpa using (mul_eq_zero.1 h2).resolve_left (NeZero.ne _)
  have h1 : (B.restrict (𝒱 1)).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).2 fun v hv => ?_
    refine Subtype.ext (hB.1 v fun w => ?_)
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := hsum w
    rw [map_add, hodd v v.2 w₀ hw₀, zero_add]
    exact hv ⟨w₁, hw₁⟩
  have := invertibleOfNonzero (NeZero.ne (2 : K))
  obtain ⟨b₀, hb₀⟩ := LinearMap.BilinForm.exists_orthonormal_basis h0
    ⟨fun v w => by simpa using hsymm 0 0 v v.2 w w.2 |>.symm⟩
  obtain ⟨k, -, b₁, hb₁, -⟩ := Checks.LagrangianSubspace.exists_isSymplecticBasis_extending halt h1
    (W := ⊥) (m := 0) (by rintro a ha b -; simp [(Submodule.mem_bot K).1 ha]) (Basis.empty _)
  refine ⟨k, (b₀.prod (b₁.reindex (Equiv.sumComm _ _))).map (Submodule.prodEquivOfIsCompl _ _ h𝒱),
    ?_, ?_, ?_⟩
  · rw [finrank_eq_card_basis b₁, Fintype.card_sum, Fintype.card_fin, two_mul]
  · rintro (i | i)
    · simp [blockParity]
    · simp [blockParity]
  · have hJ : ∀ i j : Fin k ⊕ Fin k, B (b₁ i.swap) (b₁ j.swap) = J (Fin k) K i j := by
      rintro (i | i) (j | j)
      · simpa [J] using hb₁.inr_inr i j
      · refine (hsymm 1 1 _ (b₁ (.inl j)).2 _ (b₁ (.inr i)).2).trans ?_
        rw [show B (b₁ (.inl j)) (b₁ (.inr i)) = _ from hb₁.inl_inr j i]
        simp only [ZMod.val_one, mul_one, pow_one, J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
          Matrix.one_apply, eq_comm (a := j)]
        split_ifs <;> simp
      · simpa [J, Matrix.one_apply] using hb₁.inl_inr i j
      · simpa [J] using hb₁.inl_inl i j
    rintro (i | i) (j | j)
    · simpa [ospForm, Matrix.one_apply] using hb₀ i j
    · simpa [ospForm] using heven _ (b₀ i).2 _ (b₁ j.swap).2
    · simpa [ospForm] using hodd _ (b₁ i.swap).2 _ (b₀ j).2
    · simpa [ospForm] using hJ i j

section Homogeneous

variable {I : Type*} [Fintype I] [DecidableEq I] {b : Basis I K V} {ε : I → ZMod 2}

omit [DecidableEq I] in
/-- The coordinates of a homogeneous vector in a homogeneous basis. -/
theorem repr_eq_zero_of_mem (h𝒱 : IsCompl (𝒱 0) (𝒱 1)) (hb : ∀ a, b a ∈ 𝒱 (ε a)) {j : ZMod 2}
    {v : V} (hv : v ∈ 𝒱 j) {a : I} (ha : ε a ≠ j) : b.repr v a = 0 := by
  let c : I → K := fun a => if ε a = j then 0 else b.repr v a
  have hc : ∑ a, c a • b a ∈ 𝒱 (j + 1) := Submodule.sum_mem _ fun a _ => by
    by_cases h : ε a = j
    · simp [c, h]
    · refine Submodule.smul_mem _ _ ?_
      exact (show ∀ x y : ZMod 2, x ≠ y → x = y + 1 by decide) _ _ h ▸ hb a
  have hc' : v - ∑ a, c a • b a ∈ 𝒱 j := by
    rw [show v - ∑ a, c a • b a = ∑ a, (b.repr v a - c a) • b a by simp [sub_smul, b.sum_repr]]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases h : ε a = j
    · simpa [c, h] using Submodule.smul_mem _ _ (h ▸ hb a)
    · simp [c, h]
  have h0 : ∑ a, c a • b a = 0 := by
    have h1 : ∑ a, c a • b a ∈ 𝒱 j := by simpa using Submodule.sub_mem _ hv hc'
    have h2 : ∑ a, c a • b a ∈ 𝒱 0 ⊓ 𝒱 1 := by
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl
      · exact ⟨h1, by simpa using hc⟩
      · exact ⟨by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hc, h1⟩
    simpa [h𝒱.inf_eq_bot] using h2
  have h3 := b.repr_sum_self c
  rw [h0] at h3
  simpa [c, ha] using (congrFun h3 a).symm

/-- A matrix in a homogeneous basis has degree `i` exactly when its operator adds `i` to the
degrees. -/
theorem mem_parityPart_iff_forall_mem (h𝒱 : IsCompl (𝒱 0) (𝒱 1)) (hb : ∀ a, b a ∈ 𝒱 (ε a))
    {i : ZMod 2} {X : Matrix I I K} :
    X ∈ parityPart ε i ↔ ∀ j, ∀ v ∈ 𝒱 j, toLinAlgEquiv b X v ∈ 𝒱 (i + j) := by
  have h2 : ∀ x y z : ZMod 2, x + y = z ↔ x = z + y := by decide
  refine ⟨fun hX j v hv => ?_, fun h a c hac => ?_⟩
  · rw [← b.sum_repr v, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_smul, toLinAlgEquiv_self]
    by_cases ha : ε a = j
    · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
      by_cases hd : ε d + ε a = i
      · exact Submodule.smul_mem _ _ (ha ▸ (h2 _ _ _).1 hd ▸ hb d)
      · simp [hX d a hd]
    · simp [repr_eq_zero_of_mem h𝒱 hb hv ha]
  · have h3 := repr_eq_zero_of_mem h𝒱 hb (h (ε c) (b c) (hb c)) (a := a)
      fun h4 => hac ((h2 _ _ _).2 h4)
    rwa [toLinAlgEquiv_self, b.repr_sum_self] at h3

/-- The matrix of degree `i` preserves a form in the graded sense exactly when its operator
does. -/
theorem superSkew_iff_forall_mem (h𝒱 : IsCompl (𝒱 0) (𝒱 1)) (hb : ∀ a, b a ∈ 𝒱 (ε a))
    {G : Matrix I I K} (hG : ∀ a c, ε a ≠ ε c → G a c = 0) (hbG : ∀ a c, B (b a) (b c) = G a c)
    {i : ZMod 2} {X : Matrix I I K} (hX : X ∈ parityPart ε i) :
    (∀ a c, (Xᵀ * G) a c + (-1 : K) ^ ((ε a + ε c).val * (ε a).val) * (G * X) a c = 0) ↔
      ∀ j, ∀ v ∈ 𝒱 j, ∀ w, B (toLinAlgEquiv b X v) w +
        (-1 : K) ^ (i.val * j.val) * B v (toLinAlgEquiv b X w) = 0 := by
  have key : ∀ a c, B (toLinAlgEquiv b X (b a)) (b c) + (-1 : K) ^ (i.val * (ε a).val) *
      B (b a) (toLinAlgEquiv b X (b c)) = (Xᵀ * G + paritySign K ε i * G * X) a c := fun a c => by
    rw [toLinAlgEquiv_self, toLinAlgEquiv_self, Matrix.add_apply, Matrix.mul_assoc, paritySign,
      Matrix.diagonal_mul]
    simp [Matrix.mul_apply, hbG, mul_comm]
  rw [superSkew_iff ε hG hX]
  refine ⟨fun h j v hv w => ?_, fun h => ?_⟩
  · have h1 : ∀ a, B (toLinAlgEquiv b X (b a)) w + (-1 : K) ^ (i.val * (ε a).val) *
        B (b a) (toLinAlgEquiv b X w) = 0 := fun a => by
      have h2 : B (toLinAlgEquiv b X (b a)) + (-1 : K) ^ (i.val * (ε a).val) •
          (B (b a)).comp (toLinAlgEquiv b X) = 0 := b.ext fun c => (key a c).trans (by rw [h]; rfl)
      exact LinearMap.congr_fun h2 w
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : ε a = j
    · subst ha
      linear_combination b.repr v a * h1 a
    · simp [repr_eq_zero_of_mem h𝒱 hb hv ha]
  · ext a c
    rw [← key, h _ _ (hb a)]
    rfl

end Homogeneous

/-- **The orthosymplectic Lie superalgebra of any form**: let `V` be a super vector space of finite
dimension over an algebraically closed field whose characteristic is not two, with an even
supersymmetric non-degenerate bilinear form. A Lie superalgebra is `osp(m|n)`, for `m` and `n` the
dimensions of the even and the odd part of `V`, exactly when it is isomorphic to that of the
operators on `V` which preserve the form in the graded sense. -/
theorem isOsp_iff_exists_preserving [IsAlgClosed K] [NeZero (2 : K)] [FiniteDimensional K V]
    (h𝒱 : IsCompl (𝒱 0) (𝒱 1)) (hB : B.Nondegenerate)
    (heven : ∀ v ∈ 𝒱 0, ∀ w ∈ 𝒱 1, B v w = 0)
    (hsymm : ∀ i j, ∀ v ∈ 𝒱 i, ∀ w ∈ 𝒱 j, B w v = (-1 : K) ^ (i.val * j.val) * B v w)
    (g : LieSuperalgebraB K L) :
    g.IsOsp (finrank K (𝒱 0)) (finrank K (𝒱 1)) ↔
      ∃ ρ : L →ₗ[K] Module.End K V, Function.Injective ρ ∧
        (∀ i j, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
          ρ (g.bracket x y) = ρ x * ρ y - (-1 : K) ^ (i.val * j.val) • (ρ y * ρ x)) ∧
        ∀ i (X : Module.End K V), (∃ x ∈ g.part i, ρ x = X) ↔
          ∀ j, ∀ v ∈ 𝒱 j, X v ∈ 𝒱 (i + j) ∧
            ∀ w, B (X v) w + (-1 : K) ^ (i.val * j.val) * B v (X w) = 0 := by
  obtain ⟨k, b, hk, hb, hbB⟩ := exists_basis_ospForm h𝒱 hB heven hsymm
  rw [hk, isOsp_two_mul_iff]
  generalize finrank K (𝒱 0) = m at b hb hbB ⊢
  let ε := blockParity (Fin m) (Fin k ⊕ Fin k)
  let e := toLinAlgEquiv b
  have hG := ospForm_apply_of_ne K m k
  -- the homogeneous matrices of `osp` and the operators which preserve the form
  have key : ∀ i X, X ∈ ospSubmodule K m k ⊓ parityPart ε i ↔
      ∀ j, ∀ v ∈ 𝒱 j, e X v ∈ 𝒱 (i + j) ∧
        ∀ w, B (e X v) w + (-1 : K) ^ (i.val * j.val) * B v (e X w) = 0 := fun i X => by
    refine ⟨fun h j v hv => ⟨(mem_parityPart_iff_forall_mem h𝒱 hb).1 h.2 j v hv,
      (superSkew_iff_forall_mem h𝒱 hb hG hbB h.2).1 h.1 j v hv⟩, fun h => ?_⟩
    have hX := (mem_parityPart_iff_forall_mem h𝒱 hb).2 fun j v hv => (h j v hv).1
    exact ⟨(superSkew_iff_forall_mem h𝒱 hb hG hbB hX).2 fun j v hv => (h j v hv).2, hX⟩
  constructor
  · rintro ⟨hcl, hgr, φ, hφs, hφk, hφp, hφb⟩
    have hφi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx =>
      Subtype.ext ((Submodule.mem_bot K).1 ((hφk x).1 hx))
    let ψ := LinearEquiv.ofBijective φ ⟨hφi, hφs⟩
    have hψ : ∀ i, ∀ x ∈ g.part i, (ψ.symm x : Matrix _ _ K) ∈ parityPart ε i := fun i x hx => by
      obtain ⟨y, hy, rfl⟩ := g.exists_homogeneous_preimage hgr hφs hφp hx
      rwa [show ψ.symm (φ y) = y from ψ.symm_apply_apply y]
    refine ⟨e.toLinearMap ∘ₗ (ospSubmodule K m k).subtype ∘ₗ ψ.symm.toLinearMap,
      e.injective.comp (Subtype.val_injective.comp ψ.symm.injective), fun i j x hx y hy => ?_,
      fun i X => ⟨?_, fun h => ?_⟩⟩
    · have h := hφb (ψ.symm x) (ψ.symm y) ⟨_, hcl _ (ψ.symm x).2 _ (ψ.symm y).2⟩ rfl
      rw [show φ (ψ.symm x) = x from ψ.apply_symm_apply x,
        show φ (ψ.symm y) = y from ψ.apply_symm_apply y] at h
      have h' := (congrArg Subtype.val (ψ.symm_apply_eq.2 h.symm)).trans
        (LieSuper.superCommutator_of_mem (hψ i x hx) (hψ j y hy))
      exact (congrArg e h').trans (by simp only [map_sub, map_mul, map_smul]; rfl)
    · rintro ⟨x, hx, rfl⟩
      exact (key i _).1 ⟨(ψ.symm x).2, hψ i x hx⟩
    · have h1 := (key i (e.symm X)).2 (by simpa only [AlgEquiv.apply_symm_apply] using h)
      refine ⟨φ ⟨_, h1.1⟩, hφp i _ h1.2, ?_⟩
      change e (ψ.symm (ψ ⟨_, h1.1⟩)).1 = X
      rw [ψ.symm_apply_apply, AlgEquiv.apply_symm_apply]
  · rintro ⟨ρ, hρi, hρb, hρ⟩
    let σ : L →ₗ[K] Matrix _ _ K := e.symm.toLinearMap ∘ₗ ρ
    have hσ : ∀ i X, (∃ x ∈ g.part i, σ x = X) ↔ X ∈ ospSubmodule K m k ⊓ parityPart ε i :=
      fun i X => by
        rw [key, ← hρ]
        exact exists_congr fun x => and_congr_right fun _ => e.toEquiv.symm_apply_eq
    have hσi : Function.Injective σ := e.symm.injective.comp hρi
    have hsum : ∀ x : L, ∃ x₀ ∈ g.part 0, ∃ x₁ ∈ g.part 1, x₀ + x₁ = x := fun x =>
      Submodule.mem_sup.1 (g.isCompl.sup_eq_top ▸ Submodule.mem_top)
    have hσb : ∀ i j, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
        σ (g.bracket x y) = LieSuper.superCommutator (parityPart ε) (σ x) (σ y) :=
      fun i j x hx y hy => by
        rw [LieSuper.superCommutator_of_mem ((hσ i _).1 ⟨x, hx, rfl⟩).2
          ((hσ j _).1 ⟨y, hy, rfl⟩).2]
        refine (congrArg e.symm (hρb i j x hx y hy)).trans ?_
        simp only [map_sub, map_mul, map_smul]
        rfl
    have hσB : ∀ x y, σ (g.bracket x y) = LieSuper.superCommutator (parityPart ε) (σ x) (σ y) :=
      fun x y => by
        obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hsum x
        obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hsum y
        simp only [map_add, LinearMap.add_apply, hσb 0 0 _ hx₀ _ hy₀, hσb 0 1 _ hx₀ _ hy₁,
          hσb 1 0 _ hx₁ _ hy₀, hσb 1 1 _ hx₁ _ hy₁]
    have hS : ∀ x, σ x ∈ ospSubmodule K m k := fun x => by
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hsum x
      rw [map_add]
      exact Submodule.add_mem _ ((hσ 0 _).1 ⟨x₀, hx₀, rfl⟩).1 ((hσ 1 _).1 ⟨x₁, hx₁, rfl⟩).1
    have hSs : Function.Surjective (σ.codRestrict _ hS) := fun X => by
      obtain ⟨X₀, hX₀, X₁, hX₁, hX⟩ := Submodule.mem_sup.1 (ospSubmodule_graded K m k X.2)
      obtain ⟨x₀, -, rfl⟩ := (hσ 0 _).2 hX₀
      obtain ⟨x₁, -, rfl⟩ := (hσ 1 _).2 hX₁
      exact ⟨x₀ + x₁, Subtype.ext ((map_add σ _ _).trans hX)⟩
    let τ := LinearEquiv.ofBijective (σ.codRestrict _ hS)
      ⟨fun x y h => hσi (congrArg Subtype.val h), hSs⟩
    have hτ : ∀ X, σ (τ.symm X) = X := fun X => congrArg Subtype.val (τ.apply_symm_apply X)
    refine ⟨ospSubmodule_closed K m k, ospSubmodule_graded K m k, τ.symm.toLinearMap,
      τ.symm.surjective, fun X => ?_, fun i X hX => ?_, fun X Y Z hZ => ?_⟩
    · simp
    · obtain ⟨x, hx, h⟩ := (hσ i X).2 ⟨X.2, hX⟩
      rwa [show τ.symm.toLinearMap X = x from hσi ((hτ X).trans h.symm)]
    · refine hσi ((hτ Z).trans (hZ.trans ?_))
      rw [hσB, LinearEquiv.coe_coe, hτ, hτ]

end LieSuperalgebraB
