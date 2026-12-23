import Canon.Lemmas.LanglandsSatake.ExteriorProduct.BaseChangeTor
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Modules over a tensor product of commutative algebras

Let `R` and `S` be algebras over `k`. The tensor product over `k` of an `R`-module and an
`S`-module is flat over `R ⊗ S` if both are flat.
-/

universe u

noncomputable section

open TensorProduct Module

namespace ClassicalLanglands

section Germs

variable {k A B H ι : Type*} [CommRing k] [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] [AddCommGroup H] {F G : ι → ModuleCat k} {f : ∀ i, F i →ₗ[k] A}
  {g : ∀ i, G i →ₗ[k] B}
  {h : ∀ i, F i ⊗[k] G i →+ H}
  (hd : Directed (· ≤ ·) fun i => (LinearMap.range (f i), LinearMap.range (g i)))
  (hf : ∀ a, ∃ i m, f i m = a) (hg : ∀ b, ∃ i n, g i n = b)

include hd hf hg

/-- Germs have sections over one index. -/
theorem exists_sections (a a' : A) (b b' : B) :
    ∃ i m m' n n', f i m = a ∧ f i m' = a' ∧ g i n = b ∧ g i n' = b' := by
  obtain ⟨i₁, a, rfl⟩ := hf a
  obtain ⟨i₂, a', rfl⟩ := hf a'
  obtain ⟨i₃, b, rfl⟩ := hg b
  obtain ⟨i₄, b', rfl⟩ := hg b'
  obtain ⟨j, h₁, h₂⟩ := hd i₁ i₂
  obtain ⟨j', h₃, h₄⟩ := hd i₃ i₄
  obtain ⟨l, hj, hj'⟩ := hd j j'
  obtain ⟨m, hm⟩ := (h₁.trans hj).1 ⟨a, rfl⟩
  obtain ⟨m', hm'⟩ := (h₂.trans hj).1 ⟨a', rfl⟩
  obtain ⟨n, hn⟩ := (h₃.trans hj').2 ⟨b, rfl⟩
  obtain ⟨n', hn'⟩ := (h₄.trans hj').2 ⟨b', rfl⟩
  exact ⟨l, m, m', n, n', hm, hm', hn, hn'⟩

/-- Tensors of germs are those of sections. -/
theorem exists_map_eq (t : A ⊗[k] B) : ∃ i z, TensorProduct.map (f i) (g i) z = t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    obtain ⟨i, -⟩ := hf 0
    exact ⟨i, 0, map_zero _⟩
  | tmul a b =>
    obtain ⟨i, m, -, n, -, rfl, -, rfl, -⟩ := exists_sections hd hf hg a a b b
    exact ⟨i, m ⊗ₜ n, rfl⟩
  | add s t hs ht =>
    obtain ⟨⟨i, z, rfl⟩, j, w, rfl⟩ := hs, ht
    obtain ⟨l, hi, hj⟩ := hd i j
    have key : ∀ {i}, (LinearMap.range (f i), LinearMap.range (g i)) ≤
        (LinearMap.range (f l), LinearMap.range (g l)) →
        ∀ z, ∃ w, TensorProduct.map (f l) (g l) w = TensorProduct.map (f i) (g i) z := fun h z => by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp only [map_zero]⟩
      | tmul m n =>
        obtain ⟨⟨m', hm⟩, n', hn⟩ := h.1 ⟨m, rfl⟩, h.2 ⟨n, rfl⟩
        exact ⟨m' ⊗ₜ n', congrArg₂ (· ⊗ₜ[k] ·) hm hn⟩
      | add z z' hz hz' =>
        obtain ⟨⟨w, hw⟩, w', hw'⟩ := hz, hz'
        exact ⟨w + w', by rw [map_add, map_add, hw, hw']⟩
    obtain ⟨⟨z', hz⟩, w', hw⟩ := key hi z, key hj w
    exact ⟨l, z' + w', by rw [map_add, hz, hw]⟩

variable
  (hh : ∀ i j m m' n n', f i m = f j m' → g i n = g j n' → h i (m ⊗ₜ n) = h j (m' ⊗ₜ n'))

include hh

/-- Maps on the tensor products of sections that depend only on the germs come from one map. -/
theorem exists_addHom_of_germs :
    ∃ e : A ⊗[k] B →+ H, ∀ i z, e (TensorProduct.map (f i) (g i) z) = h i z := by
  have hfg := exists_sections hd hf hg
  have h₀ : ∀ a b, ∃ y, ∀ i m n, f i m = a → g i n = b → h i (m ⊗ₜ n) = y := fun a b =>
    let ⟨i, m, _, n, _, hm, _, hn, _⟩ := hfg a a b b
    ⟨h i (m ⊗ₜ n), fun j p q hp hq => hh _ _ _ _ _ _ (hp.trans hm.symm) (hq.trans hn.symm)⟩
  choose β hβ using h₀
  refine ⟨TensorProduct.liftAddHom (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (β a)
    fun b b' => ?_) fun a a' => AddMonoidHom.ext fun b => ?_) fun c a b => ?_, fun i z => ?_⟩
  · obtain ⟨i, m, -, n, n', rfl, -, rfl, rfl⟩ := hfg a a b b'
    rw [← hβ _ _ i m n rfl rfl, ← hβ _ _ i m n' rfl rfl, ← hβ _ _ i m (n + n') rfl (map_add _ _ _),
      tmul_add, map_add]
  · obtain ⟨i, m, m', n, -, rfl, rfl, rfl, -⟩ := hfg a a' b b
    change β _ _ = β _ _ + β _ _
    rw [← hβ _ _ i m n rfl rfl, ← hβ _ _ i m' n rfl rfl, ← hβ _ _ i (m + m') n (map_add _ _ _) rfl,
      add_tmul, map_add]
  · obtain ⟨i, m, -, n, -, rfl, -, rfl, -⟩ := hfg a a b b
    change β _ _ = β _ _
    rw [← hβ _ _ i (c • m) n (map_smul _ _ _) rfl, ← hβ _ _ i m (c • n) rfl (map_smul _ _ _),
      smul_tmul]
  · induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul m n => exact (hβ _ _ i m n rfl rfl).symm

/-- The tensor product of two modules of germs is the module of germs of the tensor products. -/
theorem exists_addEquiv_of_germs
    (h₀ : ∀ i z, h i z = 0 → TensorProduct.map (f i) (g i) z = 0) (h₁ : ∀ y, ∃ i z, h i z = y) :
    ∃ e : A ⊗[k] B ≃+ H, ∀ i z, e (TensorProduct.map (f i) (g i) z) = h i z := by
  obtain ⟨e, he⟩ := exists_addHom_of_germs hd hf hg hh
  refine ⟨AddEquiv.ofBijective e ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩, he⟩
  · obtain ⟨i, z, rfl⟩ := exists_map_eq hd hf hg t
    exact h₀ i z ((he i z).symm.trans ht)
  · obtain ⟨i, z, rfl⟩ := h₁ y
    exact ⟨_, he i z⟩

end Germs

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Pair

variable {k R S : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {M N Q : Type u} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [AddCommGroup N] [Module k N] [Module S N] [IsScalarTower k S N]
  [AddCommGroup Q] [Module (R ⊗[k] S) Q]

variable (k R S M N) in
/-- The tensor product of the two modules extended to `R ⊗ S`. -/
abbrev ExtendedPair : Type u :=
  ((R ⊗[k] S) ⊗[S] N) ⊗[R ⊗[k] S] ((R ⊗[k] S) ⊗[R] M)

omit [Module k M] [IsScalarTower k R M] [Module k N] [IsScalarTower k S N] in
/-- Scalars of the factors in an extended pair. -/
theorem tmul_tmul_eq (r : R) (s : S) (m : M) (n : N) :
    (((1 : R ⊗[k] S) ⊗ₜ[S] (s • n)) ⊗ₜ[R ⊗[k] S] ((1 : R ⊗[k] S) ⊗ₜ[R] (r • m)) :
      ExtendedPair k R S M N) =
    ((1 : R ⊗[k] S) ⊗ₜ[S] n) ⊗ₜ[R ⊗[k] S] ((r ⊗ₜ[k] s) ⊗ₜ[R] m) := by
  have h₁ : (1 : R ⊗[k] S) ⊗ₜ[R] (r • m) = (r ⊗ₜ[k] (1 : S)) ⊗ₜ[R] m := by
    rw [← smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have h₂ : (1 : R ⊗[k] S) ⊗ₜ[S] (s • n) = ((1 : R) ⊗ₜ[k] s) • ((1 : R ⊗[k] S) ⊗ₜ[S] n) := by
    rw [← smul_tmul, Algebra.smul_def, mul_one, smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [h₁, h₂, smul_tmul, smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]

/-- `m ⊗ n ↦ (1 ⊗ n) ⊗ (1 ⊗ m)`. -/
def toExtendedPair : M ⊗[k] N →+ ExtendedPair k R S M N :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => ((1 : R ⊗[k] S) ⊗ₜ[S] n) ⊗ₜ
      ((1 : R ⊗[k] S) ⊗ₜ[R] m)) fun n n' => by rw [tmul_add, add_tmul])
      fun m m' => AddMonoidHom.ext fun n => by simp [tmul_add])
    fun c m n => by
      have h₁ := tmul_tmul_eq (k := k) (algebraMap k R c) (1 : S) m n
      have h₂ := tmul_tmul_eq (k := k) (1 : R) (algebraMap k S c) m n
      rw [algebraMap_smul, one_smul] at h₁ h₂
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]

theorem toExtendedPair_tmul (m : M) (n : N) :
    toExtendedPair (m ⊗ₜ[k] n) = (((1 : R ⊗[k] S) ⊗ₜ[S] n) ⊗ₜ[R ⊗[k] S]
      ((1 : R ⊗[k] S) ⊗ₜ[R] m) : ExtendedPair k R S M N) :=
  rfl

theorem surjective_toExtendedPair :
    Function.Surjective (toExtendedPair : M ⊗[k] N →+ ExtendedPair k R S M N) := fun z => by
  have key : ∀ (e : R ⊗[k] S) (m : M) (n : N), ((1 : R ⊗[k] S) ⊗ₜ[S] n) ⊗ₜ[R ⊗[k] S] (e ⊗ₜ[R] m) ∈
      (toExtendedPair : M ⊗[k] N →+ ExtendedPair k R S M N).range := fun e m n => by
    induction e using TensorProduct.induction_on with
    | zero => rw [zero_tmul, tmul_zero]; exact zero_mem _
    | add a b ha hb => rw [add_tmul, tmul_add]; exact add_mem ha hb
    | tmul r s => exact ⟨(r • m) ⊗ₜ (s • n), tmul_tmul_eq r s m n⟩
  change z ∈ (toExtendedPair : M ⊗[k] N →+ ExtendedPair k R S M N).range
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul a b =>
    induction a using TensorProduct.induction_on with
    | zero => rw [zero_tmul]; exact zero_mem _
    | add a a' ha hb => rw [add_tmul]; exact add_mem ha hb
    | tmul e n =>
      induction b using TensorProduct.induction_on with
      | zero => rw [tmul_zero]; exact zero_mem _
      | add b b' ha hb => rw [tmul_add]; exact add_mem ha hb
      | tmul e' m =>
        have h : e ⊗ₜ[S] n = e • ((1 : R ⊗[k] S) ⊗ₜ[S] n) := by
          rw [smul_tmul', smul_eq_mul, mul_one]
        rw [h, smul_tmul, smul_tmul', smul_eq_mul]
        exact key _ m n

/-- **A module identified with the tensor product over `k` is that of the extended modules.** -/
theorem nonempty_extendedPair_equiv (b : M ⊗[k] N ≃+ Q)
    (hb : ∀ (r : R) (s : S) m n, (r ⊗ₜ[k] s) • b (m ⊗ₜ n) = b ((r • m) ⊗ₜ (s • n))) :
    Nonempty (ExtendedPair k R S M N ≃ₗ[R ⊗[k] S] Q) := by
  let _ : Module R Q := Module.compHom Q (algebraMap R (R ⊗[k] S))
  let _ : Module S Q := Module.compHom Q (algebraMap S (R ⊗[k] S))
  have : IsScalarTower R (R ⊗[k] S) Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S (R ⊗[k] S) Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let F (n : N) : M →ₗ[R] Q :=
    { toFun := fun m => b (m ⊗ₜ n)
      map_add' := fun m m' => by rw [add_tmul, map_add]
      map_smul' := fun r m => ((hb r 1 m n).trans (by rw [one_smul])).symm }
  let G : N →ₗ[S] (R ⊗[k] S) ⊗[R] M →ₗ[R ⊗[k] S] Q :=
    { toFun := fun n => (F n).liftBaseChange (R ⊗[k] S)
      map_add' := fun n n' => AlgebraTensorModule.ext fun a m =>
        (congrArg (a • ·) ((congrArg b (tmul_add m n n')).trans (map_add b _ _))).trans
          (smul_add a _ _)
      map_smul' := fun s n => AlgebraTensorModule.ext fun a m =>
        (congrArg (a • ·) ((hb 1 s m n).trans (by rw [one_smul]; rfl)).symm).trans
          (smul_comm a ((1 : R) ⊗ₜ[k] s) (b (m ⊗ₜ n))) }
  let L : ExtendedPair k R S M N →ₗ[R ⊗[k] S] Q :=
    TensorProduct.lift (G.liftBaseChange (R ⊗[k] S))
  have hL : ∀ t, L (toExtendedPair t) = b t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul m n => exact (one_smul _ _).trans (one_smul _ (b (m ⊗ₜ n)))
  refine ⟨LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun q => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := surjective_toExtendedPair z
    rw [hL, EmbeddingLike.map_eq_zero_iff] at hz
    rw [hz, map_zero]
  · obtain ⟨t, rfl⟩ := b.surjective q
    exact ⟨_, hL t⟩

/-- The tensor product over `k` of flat modules is flat. -/
theorem flat_of_pair (b : M ⊗[k] N ≃+ Q)
    (hb : ∀ (r : R) (s : S) m n, (r ⊗ₜ[k] s) • b (m ⊗ₜ n) = b ((r • m) ⊗ₜ (s • n)))
    [Flat R M] [Flat S N] : Flat (R ⊗[k] S) Q :=
  let ⟨e⟩ := nonempty_extendedPair_equiv b hb
  Flat.of_linearEquiv e.symm

omit [AddCommGroup Q] [Module (R ⊗[k] S) Q]

variable {C : Type u} [AddCommGroup C] [Module (R ⊗[k] S) C] {P : ℕ → Type u}
  [∀ i, AddCommGroup (P i)] [∀ i, Module (R ⊗[k] S) (P i)] [∀ i, Flat (R ⊗[k] S) (P (i + 1))]
  {d : ∀ i, P (i + 1) →ₗ[R ⊗[k] S] P i} (h₀ : Function.Surjective (d 0))
  (h : ∀ i, Function.Exact (d (i + 1)) (d i)) (b : M ⊗[k] N ≃+ P 0)
  (hb : ∀ (r : R) (s : S) m n, (r ⊗ₜ[k] s) • b (m ⊗ₜ n) = b ((r • m) ⊗ₜ (s • n)))

include h₀ h hb

/-- A resolution of `M ⊗ N`, with `N` flat, stays exact after tensoring with a module flat over the
first factor. -/
theorem exact_lTensor_of_pair_left [Flat k S] [Flat S N] [Module R C] [Flat R C]
    (hC : ∀ (r : R) (c : C), (r ⊗ₜ[k] (1 : S)) • c = r • c) (i : ℕ) :
    Function.Exact ((d (i + 1)).lTensor C) ((d i).lTensor C) := by
  have : IsScalarTower R (R ⊗[k] S) C := IsScalarTower.of_algebraMap_smul hC
  obtain ⟨e⟩ := nonempty_extendedPair_equiv b hb
  have hP := (LanglandsSatake.IsBaseChangeAcyclic.tensor_baseChange (R := R) (A := R ⊗[k] S)
    ((R ⊗[k] S) ⊗[S] N) M).of_linearEquiv e.symm
  exact hP.exact_lTensor C P d h₀ h i

/-- The same with the factors exchanged. -/
theorem exact_lTensor_of_pair_right [Flat k R] [Flat R M] [Module S C] [Flat S C]
    (hC : ∀ (s : S) (c : C), ((1 : R) ⊗ₜ[k] s) • c = s • c) (i : ℕ) :
    Function.Exact ((d (i + 1)).lTensor C) ((d i).lTensor C) := by
  have : IsScalarTower S (R ⊗[k] S) C := IsScalarTower.of_algebraMap_smul hC
  have : Flat S (R ⊗[k] S) := Flat.of_linearEquiv (M := S ⊗[k] R)
    ((TensorProduct.comm k R S).toAddEquiv.toLinearEquiv fun s z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
      | tmul r s' =>
        change TensorProduct.comm k R S (((1 : R) ⊗ₜ s) * (r ⊗ₜ s')) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl)
  obtain ⟨e⟩ := nonempty_extendedPair_equiv b hb
  have hP := (LanglandsSatake.IsBaseChangeAcyclic.tensor_baseChange (R := S) (A := R ⊗[k] S)
    ((R ⊗[k] S) ⊗[R] M) N).of_linearEquiv (e.symm.trans (TensorProduct.comm _ _ _))
  exact hP.exact_lTensor C P d h₀ h i

end Pair

end ClassicalLanglands
