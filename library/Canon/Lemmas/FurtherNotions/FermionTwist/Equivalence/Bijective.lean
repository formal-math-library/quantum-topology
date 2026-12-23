import Canon.Lemmas.FurtherNotions.FermionTwist.Equivalence.Action

/-!
# The linear maps between the algebras of an invertible twist

For an invertible twist every linear map between the algebras of the ends of a bordism is a sum of
actions of linear forms and vectors in exactly one way.

## Main results

* `FurtherNotions.FlatTwist.IsInvertible.bijective_act`
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions

section LinearAlgebra

variable {F M A V W : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem lift_compl₂_add (f : F →ₗ[ℝ] M →ₗ[ℝ] A) (E E' : Module.End ℝ M) (w : F ⊗[ℝ] M) :
    lift (f.compl₂ (E + E')) w = lift (f.compl₂ E) w + lift (f.compl₂ E') w :=
  LinearMap.congr_fun (f := lift (f.compl₂ (E + E'))) (g := lift (f.compl₂ E) + lift (f.compl₂ E'))
    (TensorProduct.ext' fun φ _ => map_add (f φ) _ _) w

theorem eq_zero_of_forall_end [Module.Finite ℝ M] {f : F →ₗ[ℝ] M →ₗ[ℝ] A}
    (hf : Function.Injective f) {w : F ⊗[ℝ] M}
    (h : ∀ E : Module.End ℝ M, lift (f.compl₂ E) w = 0) : w = 0 := by
  let m := Module.finBasis ℝ M
  have h₁ j y : f (TensorProduct.rid ℝ F ((m.coord j).lTensor F w)) y =
      lift (f.compl₂ ((m.coord j).smulRight y)) w := by
    clear h
    induction w with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul φ x =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
        lift.tmul, LinearMap.compl₂_apply, LinearMap.smulRight_apply]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  have h₂ : ∑ j, TensorProduct.rid ℝ F ((m.coord j).lTensor F w) ⊗ₜ m j = w := by
    clear h h₁
    induction w with
    | zero => simp only [map_zero, zero_tmul, Finset.sum_const_zero]
    | tmul φ x =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_tmul, ← tmul_sum,
        Module.Basis.coord_apply, m.sum_repr]
    | add z z' hz hz' => simp only [map_add, add_tmul, Finset.sum_add_distrib, hz, hz']
  rw [← h₂]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hf (LinearMap.ext fun y => (h₁ j y).trans ((h _).trans
    (congrArg (· y) (map_zero f)).symm)), zero_tmul]

theorem eq_top_of_comp_mem [Module.Finite ℝ V] {I : Submodule ℝ (V →ₗ[ℝ] W)}
    (h₁ : ∀ f ∈ I, ∀ E : Module.End ℝ W, E.comp f ∈ I)
    (h₀ : ∀ f ∈ I, ∀ E : Module.End ℝ V, f.comp E ∈ I) {f : V →ₗ[ℝ] W} (hf : f ∈ I) (hf₀ : f ≠ 0) :
    I = ⊤ := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf₀
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let m := Module.finBasis ℝ V
  refine Submodule.eq_top_iff'.2 fun g => ?_
  have e : g = ∑ j, (l.smulRight (g (m j))).comp (f.comp ((m.coord j).smulRight v)) := by
    refine m.ext fun i => ?_
    have h j : (l.smulRight (g (m j))).comp (f.comp ((m.coord j).smulRight v)) (m i) =
        m.repr (m i) j • g (m j) := by
      simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul, hl, one_smul,
        Module.Basis.coord_apply]
    simp only [LinearMap.sum_apply, h, ← map_smul]
    rw [← map_sum, m.sum_repr]
  exact e ▸ I.sum_mem fun j _ => h₁ _ (h₀ f hf _) _

end LinearAlgebra

namespace FlatTwist

open Supermanifold LineBordism LocalSystem

variable {T : FlatTwist.{u}} {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
  {s : S.space}

theorem twoSided_apply {b : (T.obj Y₁.refl).fibre s} {c : (T.obj Y₀.refl).fibre s}
    {x : (T.obj B).fibre s} {p q : ℕ} (hc : (T.obj Y₀.refl).parity s c = (-1 : ℤ) ^ p • c)
    (hx : (T.obj B).parity s x = (-1 : ℤ) ^ q • x) : T.twoSided B s b c x =
      (-1 : ℤ) ^ (p * q) • (T.left B).app s b ((T.right B).app s x c) :=
  (congrArg ((T.left B).app s b) (signed_apply hc hx ((T.right B).app s).flip)).trans
    (map_zsmul _ _ _)

theorem act_pow_eq_zero {z : ((T.forms B).tensor (T.obj B)).fibre s} (h : (T.act B).app s z = 0)
    (n : ℕ) : (T.act B).app s ((((T.forms B).tensor (T.obj B)).parity s ^ n) z) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine LinearMap.ext (((T.obj Y₀.refl).parityEquiv s).surjective.forall.2 fun a => ?_)
    rw [pow_succ', Module.End.mul_apply]
    refine ((T.act B).app_parity s _ a).symm.trans ?_
    rw [ih]
    exact map_zero _

/-- A sum of linear forms and vectors that acts by zero is zero. -/
theorem IsInvertible.injective_act (hT : T.IsInvertible) (B : LineBordism Y₀ Y₁) (s : S.space) :
    Function.Injective ((T.act B).app s) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let V (E : Module.End ℝ ((T.obj B).fibre s)) : ((T.forms B).tensor (T.obj B)).fibre s →ₗ[ℝ]
      (T.obj Y₁.refl).fibre s := (lift (((T.ev B).app s).flip.compl₂ E)).comp
    (signTwist ((T.forms B).parity s) ((T.obj B).parity s))
  have key (b : (T.obj Y₁.refl).fibre s) {r : ℕ} {c : (T.obj Y₀.refl).fibre s}
      (hc : (T.obj Y₀.refl).parity s c = (-1 : ℤ) ^ r • c)
      (z : ((T.forms B).tensor (T.obj B)).fibre s) : V (T.twoSided B s b c) z =
        (T.left Y₁.refl).app s b
          ((T.act B).app s ((((T.forms B).tensor (T.obj B)).parity s ^ r) z) c) := by
    induction z using tensor_induction with
    | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | h p q φ x hφ hx =>
    refine (congrArg (lift _) (signTwist_tmul hφ hx)).trans ((map_zsmul _ _ _).trans ?_)
    rw [pow_apply_homogeneous ((LocalSystem.tmul _ _).parity_app hφ hx), map_zsmul,
      LinearMap.smul_apply, act_tmul hφ hx hc, map_zsmul, map_zsmul, ← ev_left]
    refine (congrArg (fun x => _ • (T.ev B).app s x φ) (twoSided_apply hc hx)).trans ?_
    rw [map_zsmul, LinearMap.smul_apply, smul_smul, smul_smul, ← pow_add, ← pow_add,
      show (p + q) * r + p * (q + r) = p * q + r * q + 2 * (p * r) by ring, neg_one_pow_add_two_mul]
  have hV (E : Module.End ℝ ((T.obj B).fibre s)) : V E z = 0 := by
    obtain ⟨u, rfl⟩ := (hT B s).2 E
    refine induction_tmul ((T.obj Y₁.refl).parity_parity s) ((T.obj Y₀.refl).parity_parity s)
      (C := fun u => V (lift (T.twoSided B s) u) z = 0) (fun u v hu hv => ?_)
      (fun p r b c _ hc => (key b hc z).trans ?_) u
    · rw [map_add]
      refine (lift_compl₂_add _ _ _ _).trans ((congrArg₂ (· + ·) hu hv).trans (add_zero 0))
    · rw [act_pow_eq_zero hz, LinearMap.zero_apply, map_zero]
  have h := eq_zero_of_forall_end (f := ((T.ev B).app s).flip)
    (fun φ ψ h => ev_ext (LinearMap.congr_fun h)) hV
  exact (signTwist_signTwist ((T.forms B).parity_parity s) ((T.obj B).parity_parity s) z).symm.trans
    ((congrArg _ h).trans (map_zero _))

theorem parity_slice {Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}
    (g : IsGluing g₁ g₂) {y : (T.obj B₁).fibre s} {φ : (T.forms B).fibre s} {p q : ℕ}
    (hφ : (T.forms B).parity s φ = (-1 : ℤ) ^ p • φ)
    (hy : (T.obj B₁).parity s y = (-1 : ℤ) ^ q • y) :
    (T.forms B₂).parity s (slice g y φ) = (-1 : ℤ) ^ (p + q) • slice g y φ := by
  refine ev_ext (((T.obj B₂).parityEquiv s).surjective.forall.2 fun x => ?_)
  refine ((T.ev B₂).app_parity s x _).symm.trans ?_
  rw [ev_slice, (T.ev B).app_parity, (T.glue g).app_parity, hφ, hy, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, LinearMap.smul_apply, ev_slice, smul_smul, pow_add]
  rfl

/-- Composites with endomorphisms of the algebra of the outgoing end. -/
theorem IsInvertible.comp_act_mem (hT : T.IsInvertible) (E : Module.End ℝ ((T.obj Y₁.refl).fibre s))
    (z : ((T.forms B).tensor (T.obj B)).fibre s) :
    E.comp ((T.act B).app s z) ∈ LinearMap.range ((T.act B).app s) := by
  obtain ⟨u, rfl⟩ := (hT Y₁.refl s).2 E
  refine induction_tmul ((T.obj Y₁.refl).parity_parity s) ((T.obj Y₁.refl).parity_parity s)
    (C := fun u => (lift (T.twoSided Y₁.refl s) u).comp ((T.act B).app s z) ∈
      LinearMap.range ((T.act B).app s)) (fun u v hu hv => ?_) (fun i r b c hb hc => ?_) u
  · rw [map_add, LinearMap.add_comp]
    exact add_mem hu hv
  induction z using tensor_induction with
  | hadd x y hx hy =>
    rw [map_add, LinearMap.comp_add]
    exact add_mem hx hy
  | h p q φ x hφ hx =>
  refine ⟨(-1 : ℤ) ^ (r * p + p * i + r * i) •
    (LocalSystem.tmul _ _).app s (mulForm φ c) ((T.left B).app s b x), LinearMap.ext fun a => ?_⟩
  induction a using induction_homogeneous ((T.obj Y₀.refl).parity_parity s) with
  | hadd a a' ha ha' => rw [map_add, ha, ha', map_add]
  | h k a ha =>
  refine Eq.trans ?_ (twoSided_apply hc
    ((T.act B).parity_app ((LocalSystem.tmul _ _).parity_app hφ hx) ha)).symm
  rw [map_zsmul, LinearMap.smul_apply, act_tmul (parity_mulForm hφ hc)
    ((T.left B).parity_app hb hx) ha, ev_mulForm, right_left, ev_left, act_tmul hφ hx ha,
    right_refl]
  simp only [map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, left_left]
  rw [show r * p + p * i + r * i + (p + r) * (i + q + k) =
    r * (p + q + k) + p * (q + k) + 2 * (p * i + r * i) by ring, neg_one_pow_add_two_mul]

/-- Composites with endomorphisms of the algebra of the incoming end. -/
theorem IsInvertible.act_comp_mem (hT : T.IsInvertible) (E : Module.End ℝ ((T.obj Y₀.refl).fibre s))
    (z : ((T.forms B).tensor (T.obj B)).fibre s) :
    ((T.act B).app s z).comp E ∈ LinearMap.range ((T.act B).app s) := by
  obtain ⟨u, rfl⟩ := (hT Y₀.refl s).2 E
  refine induction_tmul ((T.obj Y₀.refl).parity_parity s) ((T.obj Y₀.refl).parity_parity s)
    (C := fun u => ((T.act B).app s z).comp (lift (T.twoSided Y₀.refl s) u) ∈
      LinearMap.range ((T.act B).app s)) (fun u v hu hv => ?_) (fun i r b c hb hc => ?_) u
  · rw [map_add, LinearMap.comp_add]
    exact add_mem hu hv
  induction z using tensor_induction with
  | hadd x y hx hy =>
    rw [map_add, LinearMap.add_comp]
    exact add_mem hx hy
  | h p q φ x hφ hx =>
  refine ⟨(-1 : ℤ) ^ (p * r + r * q + r * i) • (LocalSystem.tmul _ _).app s
    (slice (isGluing_reflLeft B) c φ) ((T.right B).app s x b), LinearMap.ext fun a => ?_⟩
  induction a using induction_homogeneous ((T.obj Y₀.refl).parity_parity s) with
  | hadd a a' ha ha' => rw [map_add, ha, ha', map_add]
  | h k a ha =>
  refine Eq.trans ?_ (congrArg ((T.act B).app s ((LocalSystem.tmul _ _).app s φ x))
    (twoSided_apply (b := b) hc ha)).symm
  rw [map_zsmul, LinearMap.smul_apply, act_tmul (parity_slice _ hφ hc)
    ((T.right B).parity_app hx hb) ha, ev_slice, map_zsmul, act_tmul hφ hx
      ((T.left Y₀.refl).parity_app hb ((T.right Y₀.refl).parity_app ha hc))]
  have e : (T.right B).app s ((T.right B).app s ((T.right B).app s x b) a) c =
      (T.right B).app s x ((T.left Y₀.refl).app s b ((T.right Y₀.refl).app s a c)) := by
    rw [right_right, right_right, right_refl, left_left]
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add, ← e,
    show p * r + r * q + r * i + (p + r) * (q + i + k) =
      r * k + p * (q + (i + (k + r))) + 2 * (r * q + r * i) by ring, neg_one_pow_add_two_mul]
  rfl

/-- Every linear map between the algebras of the ends of a bordism is a sum of actions. -/
theorem IsInvertible.surjective_act (hT : T.IsInvertible) (B : LineBordism Y₀ Y₁) (s : S.space) :
    Function.Surjective ((T.act B).app s) := by
  by_cases h : ∃ f ∈ LinearMap.range ((T.act B).app s), f ≠ 0
  · obtain ⟨f, hf, hf₀⟩ := h
    refine LinearMap.range_eq_top.1 (eq_top_of_comp_mem ?_ ?_ hf hf₀)
    · rintro _ ⟨z, rfl⟩ E
      exact hT.comp_act_mem E z
    · rintro _ ⟨z, rfl⟩ E
      exact hT.act_comp_mem E z
  simp only [not_exists, not_and, not_not] at h
  have hx (x : (T.obj B).fibre s) : x = 0 := by
    obtain ⟨n, d, φ, y, hφ, -, hy⟩ := hT.exists_dualBasis B s
    induction x using induction_homogeneous ((T.obj B).parity_parity s) with
    | hadd x x' hx hx' => rw [hx, hx', add_zero]
    | h q x hx =>
    refine (hy x).symm.trans (Finset.sum_eq_zero fun j _ => ?_)
    have h₁ : (T.obj Y₀.refl).parity s ((T.one Y₀).1 ⟨s, trivial⟩) =
        (-1 : ℤ) ^ 0 • (T.one Y₀).1 ⟨s, trivial⟩ := by rw [T.parity_one, pow_zero, one_smul]
    have e := (act_tmul (hφ j) hx h₁).symm.trans (LinearMap.congr_fun (h _ ⟨_, rfl⟩) _)
    have e' : (T.right B).app s x ((T.one Y₀).1 ⟨s, trivial⟩) = x := T.glue_one B s x
    rw [e', LinearMap.zero_apply] at e
    have e₀ : (T.ev B).app s x (φ j) = 0 := by
      rcases neg_one_pow_eq_or ℤ (d j * (q + 0)) with h | h
      · rwa [h, one_smul] at e
      · rwa [h, neg_one_smul, neg_eq_zero] at e
    rw [e₀, map_zero, LinearMap.zero_apply]
  refine fun g => ⟨0, (map_zero _).trans (LinearMap.ext fun a => ?_)⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, map_zero]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ ha
  have h₀ : g a ⊗ₜ[ℝ] a = 0 := (hT B s).1 (LinearMap.ext fun x => (hx _).trans (hx _).symm)
  have := congrArg (fun z => TensorProduct.rid ℝ _ (LinearMap.lTensor _ l z)) h₀
  simpa [hl] using this.symm

/-- The sums of linear forms and vectors are the linear maps between the algebras. -/
theorem IsInvertible.bijective_act (hT : T.IsInvertible) (B : LineBordism Y₀ Y₁) (s : S.space) :
    Function.Bijective ((T.act B).app s) :=
  ⟨hT.injective_act B s, hT.surjective_act B s⟩

end FlatTwist

end FurtherNotions

end
