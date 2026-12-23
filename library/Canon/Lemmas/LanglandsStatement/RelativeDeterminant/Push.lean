import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.BaseChange
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Transfer

/-!
# Maps of determinants and extension of scalars

## Main results

* `LanglandsStatement.RelativeDet.existsUnique_isPush`: a map of determinants extends over
  new scalars in one way.
* `LanglandsStatement.RelativeDet.IsPush.corresponds`: the extension commutes with wedging.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ : R →+* R'}

section

variable {M N M' N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module R' N']

/-- Maps of exterior algebras of maps that commute. -/
theorem exteriorMap_map {i : M →ₗ[R] N} {i' : M' →ₗ[R'] N'} {a : M →ₛₗ[σ] M'} {b : N →ₛₗ[σ] N'}
    (h : ∀ v, b (i v) = i' (a v)) (x : ExteriorAlgebra R M) :
    exteriorMap b (map i x) = map i' (exteriorMap a x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [exteriorMap_algebraMap, AlgHom.commutes, AlgHom.commutes, exteriorMap_algebraMap]
  | ι v => rw [exteriorMap_ι, map_apply_ι, map_apply_ι, exteriorMap_ι, h]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A map of determinants over new scalars sends images to images. -/
def IsPush (f : M →ₛₗ[σ] M') (g : N →ₛₗ[σ] N') (φ : determinant R M →ₗ[R] determinant R N)
    (φ' : determinant R' M' →ₗ[R'] determinant R' N') : Prop :=
  ∀ x y, SendsTo φ x y → SendsTo φ' (exteriorMap f x) (exteriorMap g y)

end

/-- **A map of determinants extends over new scalars in one way.** -/
theorem existsUnique_isPush [Algebra R R'] {M N M' N' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module R' N']
    [Module.Finite R M] [Module.Projective R M] {f : M →ₛₗ[algebraMap R R'] M'}
    (Λ : R' ⊗[R] M →ₗ[R'] M') (hΛ : Function.Bijective Λ) (hΛf : ∀ v, Λ (1 ⊗ₜ v) = f v)
    {g : N →ₛₗ[algebraMap R R'] N'} (hg : Submodule.span R' (Set.range g) = ⊤)
    (φ : determinant R M →ₗ[R] determinant R N) : ∃! φ', IsPush f g φ φ' := by
  have hf := span_range_eq_top Λ hΛ hΛf
  obtain ⟨n, a, h, hah⟩ := exists_frame R M
  choose h' hh' using fun s => exists_functional_baseChange Λ hΛ hΛf (h s)
  let φ' : determinant R' M' →ₗ[R'] determinant R' N' :=
    ∑ s, ((h' s).comp (Submodule.subtype _)).smulRight
      ⟨exteriorMap g (φ (a s)), exteriorMap_mem g hg (φ (a s)).2⟩
  have hφ' : IsPush f g φ φ' := fun x y ⟨hx, hxy⟩ => ⟨exteriorMap_mem f hf hx, by
    have e : ∑ s, h s x • φ (a s) = φ ⟨x, hx⟩ := by
      simp only [← map_smul]
      rw [← map_sum]
      exact congrArg φ (sum_apply_smul hah ⟨x, hx⟩)
    rw [← hxy, ← e]
    simp only [φ', LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (congrArg (· • exteriorMap g (φ (a s)).1) (hh' s x)).trans
      (exteriorMap_smul g _ _).symm⟩
  refine ⟨φ', hφ', fun ψ hψ => ?_⟩
  · refine LinearMap.ext fun ⟨y, hy⟩ => ?_
    have hy' := (span_exteriorMap Λ hΛ hΛf).ge hy
    induction hy' using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨x, hx, rfl⟩ := hy'
      obtain ⟨_, h₁⟩ := hψ x _ ⟨hx, rfl⟩
      obtain ⟨_, h₂⟩ := hφ' x _ ⟨hx, rfl⟩
      exact Subtype.ext (h₁.trans h₂.symm)
    | zero => exact (map_zero ψ).trans (map_zero φ').symm
    | add y z hy' hz' hy'' hz'' =>
      have hy₁ := (span_exteriorMap Λ hΛ hΛf).le hy'
      have hz₁ := (span_exteriorMap Λ hΛ hΛf).le hz'
      exact (map_add ψ ⟨y, hy₁⟩ ⟨z, hz₁⟩).trans ((congrArg₂ (· + ·) (hy'' hy₁) (hz'' hz₁)).trans
        (map_add φ' ⟨y, hy₁⟩ ⟨z, hz₁⟩).symm)
    | smul r y hy' hy'' =>
      have hy₁ := (span_exteriorMap Λ hΛ hΛf).le hy'
      exact (map_smul ψ r ⟨y, hy₁⟩).trans ((congrArg (r • ·) (hy'' hy₁)).trans
        (map_smul φ' r ⟨y, hy₁⟩).symm)

/-- **Extension of maps of determinants over new scalars** is a semilinear map whose values span. -/
theorem exists_pushHom [Algebra R R'] {M N M' N' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module R' N']
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    {f : M →ₛₗ[algebraMap R R'] M'} (Λ : R' ⊗[R] M →ₗ[R'] M') (hΛ : Function.Bijective Λ)
    (hΛf : ∀ v, Λ (1 ⊗ₜ v) = f v) {g : N →ₛₗ[algebraMap R R'] N'} (Λ₁ : R' ⊗[R] N →ₗ[R'] N')
    (hΛ₁ : Function.Bijective Λ₁) (hΛg : ∀ v, Λ₁ (1 ⊗ₜ v) = g v) :
    ∃ P : (determinant R M →ₗ[R] determinant R N) →ₛₗ[algebraMap R R']
        (determinant R' M' →ₗ[R'] determinant R' N'),
      Submodule.span R' (Set.range P) = ⊤ ∧ ∀ φ φ', IsPush f g φ φ' ↔ φ' = P φ := by
  have hg := span_range_eq_top Λ₁ hΛ₁ hΛg
  choose P hP hu using existsUnique_isPush Λ hΛ hΛf hg
  have e (φ φ') : IsPush f g φ φ' ↔ φ' = P φ := ⟨hu φ φ', fun h => h ▸ hP φ⟩
  refine ⟨{ toFun := P, map_add' := fun φ ψ => ?_, map_smul' := fun r φ => ?_ }, ?_, e⟩
  · refine ((e _ _).1 ?_).symm
    rintro x y ⟨hx, rfl⟩
    obtain ⟨hx', h₁⟩ := hP φ x _ ⟨hx, rfl⟩
    obtain ⟨_, h₂⟩ := hP ψ x _ ⟨hx, rfl⟩
    exact ⟨hx', (congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm⟩
  · refine ((e _ _).1 ?_).symm
    rintro x y ⟨hx, rfl⟩
    obtain ⟨hx', h₁⟩ := hP φ x _ ⟨hx, rfl⟩
    exact ⟨hx', (congrArg (algebraMap R R' r • ·) h₁).trans (exteriorMap_smul g r _).symm⟩
  · obtain ⟨n, a, h, hah⟩ := exists_frame R M
    choose h' hh' using fun s => exists_functional_baseChange Λ hΛ hΛf (h s)
    have hf := span_range_eq_top Λ hΛ hΛf
    have e₁ : ∑ s, h' s (exteriorMap f (a s)) = 1 := by
      simp only [hh']
      rw [← map_sum, hah, map_one]
    let T (s) (z : determinant R' N') : determinant R' M' →ₗ[R'] determinant R' N' :=
      ((h' s).comp (Submodule.subtype _)).smulRight z
    have hT (s) (z : ExteriorAlgebra R' N') (hz : z ∈ determinant R' N') :
        T s ⟨z, hz⟩ ∈ Submodule.span R' (Set.range P) := by
      have hz' := (span_exteriorMap Λ₁ hΛ₁ hΛg).ge hz
      induction hz' using Submodule.span_induction with
      | mem z hz' =>
        obtain ⟨b, hb, rfl⟩ := hz'
        refine Submodule.subset_span ⟨((h s).comp (Submodule.subtype _)).smulRight ⟨b, hb⟩,
          ((e _ _).1 ?_).symm⟩
        rintro x y ⟨hx, rfl⟩
        exact ⟨exteriorMap_mem f hf hx, (congrArg (· • exteriorMap g b) (hh' s x)).trans
          (exteriorMap_smul g _ _).symm⟩
      | zero =>
        exact (LinearMap.ext fun _ => smul_zero _ : T s 0 = 0) ▸ zero_mem _
      | add y z hy' hz' hy'' hz'' =>
        have hy₁ := (span_exteriorMap Λ₁ hΛ₁ hΛg).le hy'
        have hz₁ := (span_exteriorMap Λ₁ hΛ₁ hΛg).le hz'
        exact (LinearMap.ext fun _ => smul_add _ _ _ :
          T s (⟨y, hy₁⟩ + ⟨z, hz₁⟩) = T s ⟨y, hy₁⟩ + T s ⟨z, hz₁⟩) ▸ add_mem (hy'' hy₁) (hz'' hz₁)
      | smul r y hy' hy'' =>
        have hy₁ := (span_exteriorMap Λ₁ hΛ₁ hΛg).le hy'
        exact (LinearMap.ext fun _ => smul_comm _ _ _ :
          T s (r • ⟨y, hy₁⟩) = r • T s ⟨y, hy₁⟩) ▸ Submodule.smul_mem _ r (hy'' hy₁)
    refine eq_top_iff.2 fun φ' _ => ?_
    have : φ' = ∑ s, T s (φ' ⟨_, exteriorMap_mem f hf (a s).2⟩) := LinearMap.ext fun y => by
      conv_lhs => rw [← sum_apply_smul (R := R')
        (a := fun s => ⟨_, exteriorMap_mem f hf (a s).2⟩) (h := h') e₁ y]
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun s _ => map_smul φ' _ _
    rw [this]
    exact sum_mem fun s _ => hT s _ _

/-- The same for modules identified with the modules of maps of determinants. -/
theorem exists_pushMap_of_bijective [Algebra R R'] {M N M' N' X X' : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R' M'] [AddCommGroup N']
    [Module R' N'] [AddCommMonoid X] [Module R X] [AddCommMonoid X'] [Module R' X']
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    {f : M →ₛₗ[algebraMap R R'] M'} (Λ : R' ⊗[R] M →ₗ[R'] M') (hΛ : Function.Bijective Λ)
    (hΛf : ∀ v, Λ (1 ⊗ₜ v) = f v) {g : N →ₛₗ[algebraMap R R'] N'} (Λ₁ : R' ⊗[R] N →ₗ[R'] N')
    (hΛ₁ : Function.Bijective Λ₁) (hΛg : ∀ v, Λ₁ (1 ⊗ₜ v) = g v)
    {E : X →ₗ[R] determinant R M →ₗ[R] determinant R N} (hE : Function.Bijective E)
    {E' : X' →ₗ[R'] determinant R' M' →ₗ[R'] determinant R' N'} (hE' : Function.Bijective E') :
    ∃ p : X →ₛₗ[algebraMap R R'] X', Submodule.span R' (Set.range p) = ⊤ ∧
      ∀ ω z, IsPush f g (E ω) (E' z) ↔ z = p ω := by
  obtain ⟨P, hP, h⟩ := exists_pushHom Λ hΛ hΛf Λ₁ hΛ₁ hΛg
  let e := LinearEquiv.ofBijective E' hE'
  refine ⟨e.symm.toLinearMap.comp (P.comp E), ?_, fun ω z => (h _ _).trans (e.eq_symm_apply).symm⟩
  refine eq_top_iff.2 fun z _ => ?_
  have hz := Submodule.mem_map_of_mem (f := e.symm.toLinearMap)
    (hP.ge (Submodule.mem_top (x := e z)))
  rw [Submodule.map_span] at hz
  refine (Submodule.span_mono ?_) ((e.symm_apply_apply z) ▸ hz)
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  obtain ⟨ω, rfl⟩ := hE.2 φ
  exact ⟨ω, rfl⟩

section

variable {L M₀ M₁ N₀ N₁ L' M₀' M₁' N₀' N₁' : Type u} [AddCommGroup L] [Module R L]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₀] [Module R N₀]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup L'] [Module R' L'] [AddCommGroup M₀']
  [Module R' M₀'] [AddCommGroup M₁'] [Module R' M₁'] [AddCommGroup N₀'] [Module R' N₀']
  [AddCommGroup N₁'] [Module R' N₁'] {i₀ : L →ₗ[R] M₀} {q₀ : M₀ →ₗ[R] N₀} {i₁ : L →ₗ[R] M₁}
  {q₁ : M₁ →ₗ[R] N₁} {i₀' : L' →ₗ[R'] M₀'} {q₀' : M₀' →ₗ[R'] N₀'} {i₁' : L' →ₗ[R'] M₁'}
  {q₁' : M₁' →ₗ[R'] N₁'} {a : L →ₛₗ[σ] L'} {f₀ : M₀ →ₛₗ[σ] M₀'} {f₁ : M₁ →ₛₗ[σ] M₁'}
  {g₀ : N₀ →ₛₗ[σ] N₀'} {g₁ : N₁ →ₛₗ[σ] N₁'}

/-- **Extension over new scalars commutes with wedging with a common kernel.** -/
theorem IsPush.corresponds [Module.Finite R L] [Module.Projective R L] [Module.Finite R N₀]
    [Module.Projective R N₀] (hi₀ : Function.Injective i₀) (h₀ : Function.Exact i₀ q₀)
    (hq₀ : Function.Surjective q₀) (hq₁ : Function.Surjective q₁)
    (ha : Submodule.span R' (Set.range a) = ⊤) (hi₀' : ∀ v, f₀ (i₀ v) = i₀' (a v))
    (hi₁' : ∀ v, f₁ (i₁ v) = i₁' (a v)) (hq₀' : ∀ v, g₀ (q₀ v) = q₀' (f₀ v))
    (hq₁' : ∀ v, g₁ (q₁ v) = q₁' (f₁ v)) {φ φ' ψ ψ'} (h : IsPush g₀ g₁ φ φ')
    (hψ : Corresponds i₀ q₀ i₁ q₁ φ ψ) (hψ' : Corresponds i₀' q₀' i₁' q₁' φ' ψ') :
    IsPush f₀ f₁ ψ ψ' := by
  rintro x y ⟨hx, rfl⟩
  obtain ⟨μ, hμ⟩ := exists_wedgeEquiv hi₀ h₀ hq₀
  obtain ⟨t, ht⟩ := μ.surjective ⟨x, hx⟩
  obtain rfl : (μ t).1 = x := congrArg Subtype.val ht
  clear ht
  have e : SendsTo ψ' (exteriorMap f₀ (μ t)) (exteriorMap f₁ (ψ (μ t))) := by
    clear hx
    induction t with
    | zero =>
      rw [map_zero, map_zero, ZeroMemClass.coe_zero, map_zero, ZeroMemClass.coe_zero, map_zero]
      exact SendsTo.zero ψ'
    | add a b ha hb =>
      rw [map_add, map_add, Submodule.coe_add, map_add, Submodule.coe_add, map_add]
      exact ha.add hb
    | tmul b u =>
      obtain ⟨b, hb⟩ := b
      obtain ⟨b, rfl⟩ := map_surjective_iff.2 hq₀ b
      obtain ⟨c, hc⟩ := map_surjective_iff.2 hq₁ (φ ⟨_, hb⟩).1
      obtain ⟨hbu, e⟩ := hψ b c u u.2 ⟨hb, hc.symm⟩
      have e' : μ (⟨_, hb⟩ ⊗ₜ u) = ⟨_, hbu⟩ := Subtype.ext (hμ b hb u)
      rw [e', e, map_mul, map_mul, exteriorMap_map hi₀', exteriorMap_map hi₁']
      refine hψ' _ _ _ (exteriorMap_mem a ha u.2) ?_
      rw [← exteriorMap_map hq₀', ← exteriorMap_map hq₁']
      exact h _ _ ⟨hb, hc.symm⟩
  exact e

end

section

variable [Algebra R R'] {L M₀ M₁ N₀ N₁ L' M₀' M₁' N₀' N₁' : Type u} [AddCommGroup L] [Module R L]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₀] [Module R N₀]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup L'] [Module R' L'] [AddCommGroup M₀']
  [Module R' M₀'] [AddCommGroup M₁'] [Module R' M₁'] [AddCommGroup N₀'] [Module R' N₀']
  [AddCommGroup N₁'] [Module R' N₁'] {i₀ : L →ₗ[R] M₀} {q₀ : M₀ →ₗ[R] N₀} {i₁ : L →ₗ[R] M₁}
  {q₁ : M₁ →ₗ[R] N₁} {i₀' : L' →ₗ[R'] M₀'} {q₀' : M₀' →ₗ[R'] N₀'} {i₁' : L' →ₗ[R'] M₁'}
  {q₁' : M₁' →ₗ[R'] N₁'} {a : L →ₛₗ[algebraMap R R'] L'} {f₀ : M₀ →ₛₗ[algebraMap R R'] M₀'}
  {f₁ : M₁ →ₛₗ[algebraMap R R'] M₁'} {g₀ : N₀ →ₛₗ[algebraMap R R'] N₀'}
  {g₁ : N₁ →ₛₗ[algebraMap R R'] N₁'}
  (Λf : R' ⊗[R] M₀ →ₗ[R'] M₀') (hΛf : Function.Bijective Λf) (hf₀ : ∀ v, Λf (1 ⊗ₜ v) = f₀ v)
  (Λg : R' ⊗[R] N₀ →ₗ[R'] N₀') (hΛg : Function.Bijective Λg) (hg₀ : ∀ v, Λg (1 ⊗ₜ v) = g₀ v)

include hΛf hf₀ hΛg hg₀ in
/-- When scalars are extended in a module and in a quotient, the kernel is generated by images. -/
theorem span_range_kernel (h₀ : Function.Exact i₀ q₀) (hq₀ : Function.Surjective q₀)
    (hi₀' : Function.Injective i₀') (h₀' : Function.Exact i₀' q₀') (hif : ∀ v,
      f₀ (i₀ v) = i₀' (a v))
    (hqf : ∀ v, g₀ (q₀ v) = q₀' (f₀ v)) : Submodule.span R' (Set.range a) = ⊤ := by
  have hr (r : R') (v : M₀) : Λf (r ⊗ₜ v) = r • f₀ v := by
    rw [← hf₀, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hc (t : R' ⊗[R] M₀) : q₀' (Λf t) = Λg (q₀.lTensor R' t) := by
    induction t with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul r v =>
      rw [LinearMap.lTensor_tmul, hr, map_smul, ← hqf, ← hg₀, ← map_smul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨t, ht⟩ := hΛf.2 (i₀' v)
  have ht₀ : q₀.lTensor R' t = 0 := hΛg.1 (by rw [← hc, ht, map_zero]; exact (h₀' _).2 ⟨v, rfl⟩)
  obtain ⟨s, rfl⟩ := (lTensor_exact R' h₀ hq₀ t).1 ht₀
  clear ht₀
  suffices ∃ w ∈ Submodule.span R' (Set.range a), i₀' w = Λf (i₀.lTensor R' s) by
    obtain ⟨w, hw, e⟩ := this
    exact hi₀' (e.trans ht) ▸ hw
  clear ht
  induction s with
  | zero => exact ⟨0, zero_mem _, by simp only [map_zero]⟩
  | add s t hs ht =>
    obtain ⟨x, hx, ex⟩ := hs
    obtain ⟨y, hy, ey⟩ := ht
    exact ⟨x + y, add_mem hx hy, by simp only [map_add, ex, ey]⟩
  | tmul r v =>
    refine ⟨r • a v, Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩), ?_⟩
    rw [LinearMap.lTensor_tmul, hr, map_smul, hif]

include hΛf hf₀ hΛg hg₀ in
/-- **Maps for a quotient and for the module extend over new scalars together.** -/
theorem isPush_iff_of_corresponds [Module.Finite R L] [Module.Projective R L] [Module.Finite R N₀]
    [Module.Projective R N₀] [Module.Finite R M₀] [Module.Projective R M₀]
    [Module.Finite R' L'] [Module.Projective R' L'] [Module.Finite R' N₀']
      [Module.Projective R' N₀']
    [Module.Finite R' N₁'] [Module.Projective R' N₁']
    (hi₀ : Function.Injective i₀) (h₀ : Function.Exact i₀ q₀) (hq₀ : Function.Surjective q₀)
    (hq₁ : Function.Surjective q₁)
    (hi₀' : Function.Injective i₀') (h₀' : Function.Exact i₀' q₀') (hq₀' : Function.Surjective q₀')
    (hi₁' : Function.Injective i₁') (h₁' : Function.Exact i₁' q₁') (hq₁' : Function.Surjective q₁')
    (hif₀ : ∀ v, f₀ (i₀ v) = i₀' (a v)) (hif₁ : ∀ v, f₁ (i₁ v) = i₁' (a v))
    (hqf₀ : ∀ v, g₀ (q₀ v) = q₀' (f₀ v)) (hqf₁ : ∀ v, g₁ (q₁ v) = q₁' (f₁ v))
    (hf₁ : Submodule.span R' (Set.range f₁) = ⊤) (hg₁ : Submodule.span R' (Set.range g₁) = ⊤)
    {φ φ' ψ ψ'} (hψ : Corresponds i₀ q₀ i₁ q₁ φ ψ) (hψ' : Corresponds i₀' q₀' i₁' q₁' φ' ψ') :
    IsPush g₀ g₁ φ φ' ↔ IsPush f₀ f₁ ψ ψ' := by
  have ha := span_range_kernel Λf hΛf hf₀ Λg hΛg hg₀ h₀ hq₀ hi₀' h₀' hif₀ hqf₀
  have down {φ'' ψ''} (h : IsPush g₀ g₁ φ φ'') (hψ'' : Corresponds i₀' q₀' i₁' q₁' φ'' ψ'') :
      IsPush f₀ f₁ ψ ψ'' := h.corresponds hi₀ h₀ hq₀ hq₁ ha hif₀ hif₁ hqf₀ hqf₁ hψ hψ''
  refine ⟨fun h => down h hψ', fun h => ?_⟩
  obtain ⟨φ'', hφ'', -⟩ := existsUnique_isPush Λg hΛg hg₀ hg₁ φ
  obtain ⟨T, hT⟩ := exists_correspondence hi₀' h₀' hq₀' hi₁' h₁' hq₁'
  have e := (existsUnique_isPush Λf hΛf hf₀ hf₁ ψ).unique (down hφ'' ((hT _ _).2 rfl)) h
  rw [(hT _ _).1 hψ'] at e
  exact T.injective e ▸ hφ''

end

end LanglandsStatement.RelativeDet
