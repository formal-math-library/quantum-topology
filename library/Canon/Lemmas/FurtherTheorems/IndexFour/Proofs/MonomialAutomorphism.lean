import Canon.Lemmas.FurtherTheorems.IndexFour.Implementation
import Canon.Lemmas.FurtherTheorems.IndexFour.Twist
import Canon.Subfactor.SmallIndex.Proofs.GroupSubgroupExistence
import Canon.Subfactor.Witnesses.SubgroupIndex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Automorphisms of a group von Neumann algebra from automorphisms and characters of the group

An automorphism `φ` and a character `χ` of a group `G` give the automorphism of the group von
Neumann algebra `L(G)` that takes the translation by `g` to `χ g` times the translation by `φ g`.

## Main results

* `FurtherTheorems.IndexFour.monomialAut`: the automorphism of `φ` and `χ`.
* `FurtherTheorems.IndexFour.monomialAut_mul`, `FurtherTheorems.IndexFour.monomialAut_pow`: composites.
* `FurtherTheorems.IndexFour.monomialAut_conj_apply`: conjugation by a group element is inner.
* `FurtherTheorems.IndexFour.isFree_monomialAut`: an automorphism with infinite twisted conjugacy
  classes is free.
-/

open GroupVonNeumann SmallIndexSubfactors

namespace FurtherTheorems.IndexFour

variable {G : Type} [Group G]

/-- The operator on `ℓ²(G)` that takes the basis vector of `g` to `χ g` times that of `φ g`. -/
noncomputable def monomialOp (φ : MulAut G) (χ : G →* Circle) : GroupL2 G ≃ₗᵢ[ℂ] GroupL2 G where
  toFun f := ⟨fun k => (χ (φ.symm k) : ℂ) * f (φ.symm k), by
    refine (memℓp_two_comp_equiv φ.toEquiv f).mono' fun k => ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
    rfl⟩
  invFun f := ⟨fun k => (χ k : ℂ)⁻¹ * f (φ k), by
    refine (memℓp_two_comp_equiv φ.toEquiv.symm f).mono' fun k => ?_
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    rfl⟩
  map_add' f g := by
    ext k
    exact mul_add _ _ _
  map_smul' c f := by
    ext k
    exact mul_left_comm _ _ _
  left_inv f := by
    ext k
    simp
  right_inv f := by
    ext k
    simp
  norm_map' f := by
    rw [← (lpReindex φ.toEquiv).norm_map f]
    refine le_antisymm ?_ ?_ <;> refine lp.norm_mono (by norm_num) fun k => ?_
    · change ‖(χ (φ.symm k) : ℂ) * f (φ.symm k)‖ ≤ ‖f (φ.symm k)‖
      rw [norm_mul, Circle.norm_coe, one_mul]
    · change ‖f (φ.symm k)‖ ≤ ‖(χ (φ.symm k) : ℂ) * f (φ.symm k)‖
      rw [norm_mul, Circle.norm_coe, one_mul]

/-- Coordinates of the image. -/
theorem monomialOp_apply (φ : MulAut G) (χ : G →* Circle) (f : GroupL2 G) (k : G) :
    monomialOp φ χ f k = (χ (φ.symm k) : ℂ) * f (φ.symm k) :=
  rfl

/-- Composites. -/
theorem monomialOp_monomialOp (φ ψ : MulAut G) (χ η : G →* Circle) (f : GroupL2 G) :
    monomialOp φ χ (monomialOp ψ η f) = monomialOp (φ * ψ) (χ.comp ψ.toMonoidHom * η) f := by
  ext k
  have h : (φ * ψ).symm k = ψ.symm (φ.symm k) := rfl
  simp [monomialOp_apply, h, mul_assoc]

/-- The trivial automorphism and the trivial character give the identity. -/
theorem monomialOp_one (f : GroupL2 G) : monomialOp 1 1 f = f := by
  ext k
  rw [monomialOp_apply, MonoidHom.one_apply, Circle.coe_one, one_mul]
  rfl

/-- The operator carries the right translations to multiples of right translations. -/
theorem rightRegular_monomialOp (φ : MulAut G) (χ : G →* Circle) (g : G) (f : GroupL2 G) :
    rightRegular G (φ g) (monomialOp φ χ f) =
      (χ g : ℂ) • monomialOp φ χ (rightRegular G g f) := by
  ext k
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, monomialOp_apply, rightRegular_apply,
    rightRegular_apply, monomialOp_apply, map_mul, φ.symm_apply_apply, map_mul, Circle.coe_mul,
    mul_assoc, mul_left_comm]

/-- Conjugation by the operator keeps `L(G)`. -/
theorem conj_monomialOp_mem_iff (φ : MulAut G) (χ : G →* Circle) (x : GroupL2 G →L[ℂ] GroupL2 G) :
    (monomialOp φ χ).conjStarAlgEquiv x ∈ groupVN (⊤ : Subgroup G) ↔
      x ∈ groupVN (⊤ : Subgroup G) := by
  rw [mem_groupVN_top_iff, mem_groupVN_top_iff, φ.surjective.forall]
  refine forall_congr' fun g => ?_
  have h₁ : ∀ f, ((monomialOp φ χ).conjStarAlgEquiv x * rightRegular G (φ g)) (monomialOp φ χ f) =
      (χ g : ℂ) • monomialOp φ χ ((x * rightRegular G g) f) := fun f => by
    change monomialOp φ χ (x ((monomialOp φ χ).symm (rightRegular G (φ g) (monomialOp φ χ f)))) = _
    rw [rightRegular_monomialOp, map_smul, LinearIsometryEquiv.symm_apply_apply, map_smul, map_smul]
    rfl
  have h₂ : ∀ f, (rightRegular G (φ g) * (monomialOp φ χ).conjStarAlgEquiv x) (monomialOp φ χ f) =
      (χ g : ℂ) • monomialOp φ χ ((rightRegular G g * x) f) := fun f => by
    change rightRegular G (φ g)
      (monomialOp φ χ (x ((monomialOp φ χ).symm (monomialOp φ χ f)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, rightRegular_monomialOp]
    rfl
  constructor
  · refine fun h => ContinuousLinearMap.ext fun f => (monomialOp φ χ).injective ?_
    have h₃ := (h₁ f).symm.trans ((congrArg (fun T => T (monomialOp φ χ f)) h).trans (h₂ f))
    exact smul_right_injective _ (Circle.coe_ne_zero _) h₃
  · refine fun h => ContinuousLinearMap.ext fun f => ?_
    obtain ⟨f, rfl⟩ := (monomialOp φ χ).surjective f
    rw [h₁, h, ← h₂]

/-- The automorphism of `L(G)` that takes the translation by `g` to `χ g` times the translation
by `φ g`. -/
noncomputable def monomialAut (φ : MulAut G) (χ : G →* Circle) :
    (groupVN (⊤ : Subgroup G)).toStarSubalgebra ≃⋆ₐ[ℂ]
      (groupVN (⊤ : Subgroup G)).toStarSubalgebra :=
  conjRestrict (monomialOp φ χ) (conj_monomialOp_mem_iff φ χ)

/-- The automorphism is implemented by the operator of `φ` and `χ`. -/
theorem isImplementedBy_monomialAut (φ : MulAut G) (χ : G →* Circle) :
    IsImplementedBy (monomialAut φ χ) (monomialOp φ χ : GroupL2 G →L[ℂ] GroupL2 G) where
  star_mul_self := by
    rw [LinearIsometryEquiv.star_eq_symm]
    exact ContinuousLinearMap.ext fun f => (monomialOp φ χ).symm_apply_apply f
  mul_star_self := by
    rw [LinearIsometryEquiv.star_eq_symm]
    exact ContinuousLinearMap.ext fun f => (monomialOp φ χ).apply_symm_apply f
  coe_apply x := by
    rw [LinearIsometryEquiv.star_eq_symm]
    rfl

/-- Composites of the automorphisms. -/
theorem monomialAut_mul (φ ψ : MulAut G) (χ η : G →* Circle) :
    monomialAut φ χ * monomialAut ψ η = monomialAut (φ * ψ) (χ.comp ψ.toMonoidHom * η) := by
  refine StarAlgEquiv.ext fun x => Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  obtain ⟨f, rfl⟩ := (monomialOp ψ η).trans (monomialOp φ χ) |>.surjective f
  have h : (monomialOp ψ η).trans (monomialOp φ χ) =
      monomialOp (φ * ψ) (χ.comp ψ.toMonoidHom * η) :=
    LinearIsometryEquiv.ext (monomialOp_monomialOp φ ψ χ η)
  change ((monomialOp ψ η).trans (monomialOp φ χ)).conjStarAlgEquiv x _ = _
  rw [h]
  rfl

/-- The trivial automorphism and the trivial character give the identity. -/
theorem monomialAut_one : monomialAut (1 : MulAut G) 1 = 1 := by
  have h : ∀ f : GroupL2 G, (monomialOp 1 1).symm f = f := fun f => by
    rw [LinearIsometryEquiv.symm_apply_eq, monomialOp_one]
  refine StarAlgEquiv.ext fun x => Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  change monomialOp 1 1 ((x : GroupL2 G →L[ℂ] GroupL2 G) ((monomialOp 1 1).symm f)) =
    (x : GroupL2 G →L[ℂ] GroupL2 G) f
  rw [monomialOp_one, h]

/-- Powers, for a character that the automorphism fixes. -/
theorem monomialAut_pow {φ : MulAut G} {χ : G →* Circle} (h : ∀ g, χ (φ g) = χ g) (n : ℕ) :
    monomialAut φ χ ^ n = monomialAut (φ ^ n) (χ ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, monomialAut_one]
  | succ n ih =>
    have h' : (χ ^ n).comp φ.toMonoidHom = χ ^ n := MonoidHom.ext fun g => by
      change χ (φ g) ^ n = χ g ^ n
      rw [h]
    rw [pow_succ, ih, monomialAut_mul, h', ← pow_succ, ← pow_succ]

/-- The translation by a group element, as an element of `L(G)`. -/
noncomputable def translation (g : G) : (groupVN (⊤ : Subgroup G)).toStarSubalgebra :=
  ⟨leftRegular G g, leftRegular_mem_groupVN (Subgroup.mem_top g)⟩

/-- Translations compose as the group elements multiply. -/
theorem translation_mul (g h : G) : translation (g * h) = translation g * translation h :=
  Subtype.ext (leftRegular_mul g h)

/-- The translation by the identity. -/
theorem translation_one : translation (1 : G) = 1 :=
  Subtype.ext leftRegular_one

/-- The adjoint of a translation. -/
theorem star_translation (g : G) : star (translation g) = translation g⁻¹ :=
  Subtype.ext (star_leftRegular g)

/-- The automorphism of `φ` and `χ` on translations. -/
theorem monomialAut_translation (φ : MulAut G) (χ : G →* Circle) (g : G) :
    monomialAut φ χ (translation g) = (χ g : ℂ) • translation (φ g) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  obtain ⟨f, rfl⟩ := (monomialOp φ χ).surjective f
  change monomialOp φ χ (leftRegular G g ((monomialOp φ χ).symm (monomialOp φ χ f))) =
    (χ g : ℂ) • leftRegular G (φ g) (monomialOp φ χ f)
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext k
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, monomialOp_apply, leftRegular_apply,
    leftRegular_apply, monomialOp_apply, map_mul, ← map_inv, φ.symm_apply_apply, ← mul_assoc,
    ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]

/-- Conjugation by a group element is implemented by the translation. -/
theorem monomialAut_conj_apply (g : G) (x : (groupVN (⊤ : Subgroup G)).toStarSubalgebra) :
    monomialAut (MulAut.conj g) 1 x = translation g * x * star (translation g) := by
  have h : ∀ f : GroupL2 G,
      monomialOp (MulAut.conj g) 1 f = leftRegular G g (rightRegular G g f) := fun f => by
    ext k
    rw [monomialOp_apply, MonoidHom.one_apply, Circle.coe_one, one_mul, leftRegular_apply,
      rightRegular_apply]
    rfl
  refine Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  obtain ⟨f, rfl⟩ := (monomialOp (MulAut.conj g) 1).surjective f
  change monomialOp (MulAut.conj g) 1 ((x : GroupL2 G →L[ℂ] GroupL2 G)
      ((monomialOp (MulAut.conj g) 1).symm (monomialOp (MulAut.conj g) 1 f))) =
    leftRegular G g ((x : GroupL2 G →L[ℂ] GroupL2 G)
      ((star (translation g) : (groupVN (⊤ : Subgroup G)).toStarSubalgebra).1
        (monomialOp (MulAut.conj g) 1 f)))
  have h₁ : (leftRegular G g⁻¹) (leftRegular G g (rightRegular G g f)) = rightRegular G g f := by
    rw [← mul_apply_eq_comp, ← leftRegular_mul, inv_mul_cancel, leftRegular_one]
    rfl
  have h₂ := congrArg (fun T => T f) (mul_rightRegular_of_mem_groupVN x.2 g)
  rw [LinearIsometryEquiv.symm_apply_apply, h, h, star_translation]
  change _ = leftRegular G g ((x : GroupL2 G →L[ℂ] GroupL2 G)
    (leftRegular G g⁻¹ (leftRegular G g (rightRegular G g f))))
  rw [h₁]
  exact congrArg (leftRegular G g) h₂.symm

/-- The automorphism of `φ` and `χ` is free if the classes of twisted conjugation by `φ` are
infinite. -/
theorem isFree_monomialAut (φ : MulAut G) (χ : G →* Circle)
    (h : ∀ k, {j | ∃ g, j = g * k * (φ g)⁻¹}.Infinite) : IsFree (monomialAut φ χ) := by
  intro a ha
  have hρ := mul_rightRegular_of_mem_groupVN a.2
  refine Subtype.ext (eq_zero_of_comm_of_apply_delta_one hρ (lp.ext (funext fun k => ?_)))
  let f : GroupL2 G := ⟨fun k => (‖a.1 (delta 1) k‖ : ℂ), (lp.memℓp (a.1 (delta 1))).mono'
    fun k => by rw [Complex.norm_real, norm_norm]⟩
  have hf := eq_zero_of_infinite_of_forall_eq f (h k) (c := (‖a.1 (delta 1) k‖ : ℂ)) ?_
  · exact norm_eq_zero.1 (Complex.ofReal_eq_zero.1 hf)
  · rintro _ ⟨g, rfl⟩
    have h₁ := congrArg (fun T => T.1 (delta 1) (g * k)) (ha (translation g))
    rw [monomialAut_translation] at h₁
    change leftRegular G g (a.1 (delta 1)) (g * k) =
      a.1 ((χ g : ℂ) • leftRegular G (φ g) (delta 1)) (g * k) at h₁
    rw [leftRegular_apply, inv_mul_cancel_left, leftRegular_delta, mul_one, map_smul,
      lp.coeFn_smul, Pi.smul_apply, apply_delta_of_comm hρ (φ g)] at h₁
    change (‖a.1 (delta 1) (g * k * (φ g)⁻¹)‖ : ℂ) = _
    rw [h₁, norm_smul, Circle.norm_coe, one_mul]

/-- Two automorphisms `ρ` and `s` of a group, of which `s` is an involution that inverts `ρ`, two
characters `χ` and `ψ` and two elements `h` and `c` of the group that give two involutions of
`L(G)` with a product of outer period `m` and obstruction `χ h`, implemented by unitaries. -/
theorem exists_isDihedralTwist_groupVN {ρ s : MulAut G} {χ ψ : G →* Circle} {h c : G} {m : ℕ}
    (hm : 2 ≤ m) (hs : s * s = 1) (hρs : ρ * s * (ρ * s) = 1) (hρ : ρ ^ m = MulAut.conj h)
    (hχρ : ∀ g, χ (ρ g) = χ g) (hχs : ∀ g, χ (s g) = (χ g)⁻¹) (hψρ : ∀ g, ψ (ρ g) = ψ g)
    (hψs : ∀ g, ψ (s g) = ψ g) (hψ : ∀ g, ψ g * ψ g = 1) (hχ : ∀ g, χ g ^ m = 1)
    (hh : ρ h = h) (hsh : s h = h⁻¹) (hψh : ψ h = 1) (hc : s c = c) (hψc : (ψ c : ℂ) = -1)
    (hfree : ∀ k, 0 < k → k < m → ∀ η, IsFree (monomialAut (ρ ^ k) η))
    (hs' : ∀ η, IsFree (monomialAut s η)) (hρs' : ∀ η, IsFree (monomialAut (ρ * s) η)) :
    ∃ (σ τ : (groupVN (⊤ : Subgroup G)).toStarSubalgebra ≃⋆ₐ[ℂ]
      (groupVN (⊤ : Subgroup G)).toStarSubalgebra)
      (u w : (groupVN (⊤ : Subgroup G)).toStarSubalgebra) (S T : GroupL2 G →L[ℂ] GroupL2 G),
      IsDihedralTwist σ τ m u w (χ h) ∧ σ u * u = 1 ∧ IsImplementedBy σ S ∧
        IsImplementedBy τ T ∧ T * T = 1 := by
  have hσ : monomialAut s ψ * monomialAut s ψ = 1 := by
    have h₁ : ψ.comp s.toMonoidHom * ψ = 1 := MonoidHom.ext fun g => by
      change ψ (s g) * ψ g = 1
      rw [hψs, hψ]
    rw [monomialAut_mul, hs, h₁, monomialAut_one]
  have h₁ : (χ.comp s.toMonoidHom * ψ).comp (ρ * s).toMonoidHom *
      (χ.comp s.toMonoidHom * ψ) = 1 := MonoidHom.ext fun g => by
    change χ (s (ρ (s g))) * ψ (ρ (s g)) * (χ (s g) * ψ g) = 1
    rw [hχs, hχρ, hχs, inv_inv, hψρ, hψs, mul_mul_mul_comm, mul_inv_cancel, hψ, one_mul]
  have hτ : monomialAut ρ χ * monomialAut s ψ * (monomialAut ρ χ * monomialAut s ψ) = 1 := by
    rw [monomialAut_mul, monomialAut_mul, hρs, h₁, monomialAut_one]
  have hθ : monomialAut ρ χ * monomialAut s ψ * monomialAut s ψ = monomialAut ρ χ := by
    rw [mul_assoc, hσ, mul_one]
  refine ⟨monomialAut s ψ, monomialAut ρ χ * monomialAut s ψ, translation h, translation c,
    monomialOp s ψ, monomialOp ρ χ * monomialOp s ψ,
    ⟨⟨fun x => congrArg (fun t => t x) hσ, fun x => congrArg (fun t => t x) hτ, hs' ψ, ?_, ?_, ?_,
      ?_⟩, ?_, hm⟩, ?_, isImplementedBy_monomialAut _ _,
    (isImplementedBy_monomialAut _ _).mul (isImplementedBy_monomialAut _ _),
    ContinuousLinearMap.ext fun f => ?_⟩
  · rw [monomialAut_mul]
    exact hρs' _
  · rw [star_translation, ← translation_mul, inv_mul_cancel, translation_one]
  · rw [star_translation, ← translation_mul, mul_inv_cancel, translation_one]
  · rw [monomialAut_translation, hψc, hc, neg_one_smul]
  · rw [hθ]
    refine ⟨by omega, ?_, ?_, fun x => ?_, fun k hk hkm => ?_, ?_⟩
    · rw [star_translation, ← translation_mul, inv_mul_cancel, translation_one]
    · rw [star_translation, ← translation_mul, mul_inv_cancel, translation_one]
    · have h₁ : χ ^ m = 1 := MonoidHom.ext hχ
      rw [monomialAut_pow hχρ, hρ, h₁, monomialAut_conj_apply]
    · rw [monomialAut_pow hχρ]
      exact hfree k hk hkm _
    · rw [monomialAut_translation, hh]
  · rw [monomialAut_translation, hψh, hsh, Circle.coe_one, one_smul, ← translation_mul,
      inv_mul_cancel, translation_one]
  · change monomialOp ρ χ (monomialOp s ψ (monomialOp ρ χ (monomialOp s ψ f))) = f
    rw [monomialOp_monomialOp ρ s χ ψ f, monomialOp_monomialOp ρ s χ ψ, monomialOp_monomialOp,
      hρs, h₁, monomialOp_one]

end FurtherTheorems.IndexFour
