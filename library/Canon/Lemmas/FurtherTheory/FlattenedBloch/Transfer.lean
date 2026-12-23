/-
What the transfer relations kill beyond the lifted five-term relations.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Chi
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Components

/-!
# The transfer relations kill one element of order two

In the quotient of the free group on the flattenings by the lifted five-term relations alone the
element `[z; 1, 1] + [z; 0, 0] - [z; 1, 0] - [z; 0, 1]` is the same for all shapes `z`, has order
two, and has all transfer relations for multiples. So that quotient is the extended pre-Bloch group
times a group of order two, and the second coordinate of `(z; p, q)` is the parity of `p q`.

## Main results

* `FurtherTheory.FlattenedBlochGroup.card_map_transferRelations`: the transfer relations have two
  classes modulo the lifted five-term relations.
* `FurtherTheory.FlattenedBlochGroup.exists_equiv_preBlochGroup_prod`: the quotient by the lifted
  five-term relations alone.
* `FurtherTheory.FlattenedBlochGroup.exists_equiv_blochGroup_prod`: the kernel of `ν` in it.
-/

noncomputable section

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Complex

open scoped Real

/-- The class of a flattening modulo the lifted five-term relations alone. -/
def fiveClass (F : Flattening) : (Flattening →₀ ℤ) ⧸ fiveTermRelations :=
  QuotientAddGroup.mk' _ (Finsupp.single F 1)

/-- The mixed second difference of the classes of the flattenings of one shape. -/
def mixedStep (z : PreBloch.Shape) (p q : ℤ) : (Flattening →₀ ℤ) ⧸ fiveTermRelations :=
  fiveClass ⟨z, p + 1, q + 1⟩ - fiveClass ⟨z, p + 1, q⟩ - fiveClass ⟨z, p, q + 1⟩ +
    fiveClass ⟨z, p, q⟩

/-- The alternating sum of the classes of a lifted five-term configuration is zero. -/
theorem fiveClass_eq_zero {F : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F) :
    fiveClass (F 0) - fiveClass (F 1) + fiveClass (F 2) - fiveClass (F 3) +
      fiveClass (F 4) = 0 := by
  have h : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • fiveClass (F i) = 0 := by
    simp only [fiveClass, ← map_zsmul, ← map_sum]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨F, hF, rfl⟩)
  rw [← h]
  simp [Fin.sum_univ_five]
  abel

/-- Two different shapes are the third and the fourth of a lifted five-term configuration. -/
theorem exists_third_fourth {u v : PreBloch.Shape} (huv : u ≠ v) :
    ∃ x y : PreBloch.Shape, x ≠ y ∧ u.1 = y.1 / x.1 ∧ v.1 = (1 - x.1⁻¹) / (1 - y.1⁻¹) := by
  obtain ⟨u, hu₀, hu₁⟩ := u
  obtain ⟨v, hv₀, hv₁⟩ := v
  have huv : u - v ≠ 0 := sub_ne_zero.2 fun h => huv (Subtype.ext h)
  have hv : 1 - v ≠ 0 := sub_ne_zero.2 hv₁.symm
  have hu : 1 - u ≠ 0 := sub_ne_zero.2 hu₁.symm
  have hx₀ : (u - v) / (u * (1 - v)) ≠ 0 := div_ne_zero huv (mul_ne_zero hu₀ hv)
  have hy₀ : (u - v) / (1 - v) ≠ 0 := div_ne_zero huv hv
  have hx₁ : (u - v) / (u * (1 - v)) - 1 = -(v * (1 - u) / (u * (1 - v))) := by
    field_simp
    ring
  have hy₁ : (u - v) / (1 - v) - 1 = -((1 - u) / (1 - v)) := by
    field_simp
    ring
  refine ⟨⟨_, hx₀, fun h => ?_⟩, ⟨_, hy₀, fun h => ?_⟩, fun h => ?_, ?_, ?_⟩
  · rw [h, sub_self, zero_eq_neg] at hx₁
    exact div_ne_zero (mul_ne_zero hv₀ hu) (mul_ne_zero hu₀ hv) hx₁
  · rw [h, sub_self, zero_eq_neg] at hy₁
    exact div_ne_zero hu hv hy₁
  · have h := congrArg Subtype.val h
    simp only at h
    rw [div_eq_div_iff (mul_ne_zero hu₀ hv) hv] at h
    exact mul_ne_zero (mul_ne_zero huv hv) hu (by linear_combination h)
  · simp only
    field_simp
  · simp only
    have e₁ : 1 - ((u - v) / (u * (1 - v)))⁻¹ = -(v * (1 - u)) / (u - v) := by
      field_simp
      ring
    have e₂ : 1 - ((u - v) / (1 - v))⁻¹ = -(1 - u) / (u - v) := by
      field_simp
      ring
    rw [e₁, e₂]
    field_simp

/-- The relation of the lifted five-term configurations over two shapes, in free integers. -/
theorem fiveClass_relation {x y : PreBloch.Shape} (hxy : x ≠ y) {u v : PreBloch.Shape}
    (hu : u.1 = y.1 / x.1) (hv : v.1 = (1 - x.1⁻¹) / (1 - y.1⁻¹)) :
    ∃ (w : PreBloch.Shape) (k : Fin 5 → ℤ), ∀ a b c d e : ℤ,
      fiveClass ⟨x, a, c⟩ - fiveClass ⟨y, b, d⟩ + fiveClass ⟨u, b - a + k 0, e⟩ -
        fiveClass ⟨v, b - a + d - c + k 1, e - d + k 2⟩ +
        fiveClass ⟨w, d - c + k 3, e - d - a + k 4⟩ = 0 := by
  obtain ⟨u', v', w, k, hu', hv', -, h⟩ := exists_configuration x y hxy
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : v = v' := Subtype.ext (hv.trans hv'.symm)
  exact ⟨w, k, fun a b c d e => by
    simpa only [Matrix.cons_val] using fiveClass_eq_zero (h a b c d e)⟩

/-- The mixed second difference is the same for all flattenings of all shapes. -/
theorem mixedStep_eq (u v : PreBloch.Shape) (p q p' q' : ℤ) :
    mixedStep u p q = mixedStep v p' q' := by
  have key : ∀ {u v : PreBloch.Shape} (_ : u ≠ v) (p q p' q' : ℤ),
      mixedStep u p q = mixedStep v p' q' := by
    intro u v huv p q p' q'
    obtain ⟨x, y, hxy, hu, hv⟩ := exists_third_fourth huv
    obtain ⟨w, k, h⟩ := fiveClass_relation hxy hu hv
    have h' : ∀ i j : ℤ, fiveClass ⟨u, p + i, q + j⟩ - fiveClass ⟨v, p' + i, q' + j⟩ =
        fiveClass ⟨y, p - k 0 + i, q - q' + k 2⟩ -
          fiveClass ⟨x, 0, p - k 0 + (q - q' + k 2) + k 1 - p'⟩ -
          fiveClass ⟨w, p' - p + k 0 - k 1 + k 3, q' - k 2 + k 4 + j⟩ := fun i j => by
      have := h 0 (p - k 0 + i) (p - k 0 + (q - q' + k 2) + k 1 - p') (q - q' + k 2) (q + j)
      ring_nf at this ⊢
      linear_combination (norm := abel) this
    have h₀ := h' 0 0
    have h₁ := h' 0 1
    have h₂ := h' 1 0
    have h₃ := h' 1 1
    simp only [add_zero] at h₀ h₁ h₂ h₃
    rw [mixedStep, mixedStep]
    linear_combination (norm := abel) h₃ - h₂ - h₁ + h₀
  obtain ⟨z, hu, hv⟩ := exists_shape_ne u v
  exact (key hu.symm p q 0 0).trans (key hv 0 0 p' q')

/-- Twice the mixed second difference is zero. -/
theorem mixedStep_add_self (z : PreBloch.Shape) (p q : ℤ) :
    mixedStep z p q + mixedStep z p q = 0 := by
  obtain ⟨v, hv, -⟩ := exists_shape_ne z z
  obtain ⟨x, y, hxy, hu, hv⟩ := exists_third_fourth hv.symm
  obtain ⟨w, k, h⟩ := fiveClass_relation hxy hu hv
  have h₁ : ∀ b d : ℤ, fiveClass ⟨v, b + d, 1 - d⟩ = fiveClass ⟨x, 0, k 1⟩ - fiveClass ⟨y, b, d⟩ +
      fiveClass ⟨z, b + k 0, 1 - k 2⟩ + fiveClass ⟨w, d - k 1 + k 3, 1 - k 2 - d + k 4⟩ :=
    fun b d => by
      have := h 0 b (k 1) d (1 - k 2)
      ring_nf at this ⊢
      linear_combination (norm := abel) -this
  have h₂ : ∀ a c : ℤ, fiveClass ⟨v, 2 - a - c, 0⟩ = fiveClass ⟨x, a, c⟩ -
      fiveClass ⟨y, 2 - k 1, 0⟩ + fiveClass ⟨z, 2 - k 1 - a + k 0, - k 2⟩ +
        fiveClass ⟨w, k 3 - c, k 4 - k 2 - a⟩ := fun a c => by
      have := h a (2 - k 1) c 0 (- k 2)
      ring_nf at this ⊢
      linear_combination (norm := abel) -this
  have e := mixedStep_eq y v 0 0 0 0
  have g₁ := h₁ 0 0
  have g₂ := h₁ 0 1
  have g₃ := h₁ 1 0
  have g₄ := h₁ 1 1
  have f₁ := h₂ 0 0
  have f₂ := h₂ 0 1
  have f₃ := h₂ 1 0
  have f₄ := h₂ 1 1
  have key : mixedStep x 0 0 + mixedStep w (k 3 - 1) (k 4 - k 2 - 1) = 0 := by
    rw [mixedStep, mixedStep] at e ⊢
    ring_nf at e g₁ g₂ g₃ g₄ f₁ f₂ f₃ f₄ ⊢
    linear_combination (norm := abel) g₁ - g₂ - g₃ + g₄ - f₁ + f₂ + f₃ - f₄ - e
  rwa [mixedStep_eq x z 0 0 p q, mixedStep_eq w z _ _ p q] at key

/-- The class of a flattening in classes of flattenings with an integer zero and the mixed second
difference. -/
theorem fiveClass_eq (z : PreBloch.Shape) (p q : ℤ) : fiveClass ⟨z, p, q⟩ = fiveClass ⟨z, 0, q⟩ +
    fiveClass ⟨z, p, 0⟩ - fiveClass ⟨z, 0, 0⟩ + (p * q) • mixedStep z 0 0 := by
  set κ := mixedStep z 0 0 with hκ
  have h₁ : ∀ q, Function.Periodic
      (fun p : ℤ => fiveClass ⟨z, p, q + 1⟩ - fiveClass ⟨z, p, q⟩ - p • κ) 1 := fun q p => by
    have := mixedStep_eq z z p q 0 0
    rw [← hκ, mixedStep] at this
    simp only [add_zsmul, one_zsmul]
    linear_combination (norm := abel) this
  have h₂ : Function.Periodic
      (fun q : ℤ => fiveClass ⟨z, p, q⟩ - fiveClass ⟨z, 0, q⟩ - (p * q) • κ) 1 := fun q => by
    have := (h₁ q).int_mul_eq p
    simp only [Int.cast_id, mul_one, zero_zsmul, sub_zero] at this
    simp only [mul_add, mul_one, add_zsmul]
    linear_combination (norm := abel) this
  have := h₂.int_mul_eq q
  simp only [Int.cast_id, mul_one, mul_zero, zero_zsmul, sub_zero] at this
  linear_combination (norm := abel) this

/-- The parities of the last three flattenings of a lifted five-term configuration. -/
theorem parity_of_isLiftedFiveTerm {F : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F) :
    ((F 2).p : ZMod 2) = (F 1).p - (F 0).p ∧
      ((F 3).p : ZMod 2) = (F 1).p - (F 0).p + (F 1).q - (F 0).q ∧
      ((F 3).q : ZMod 2) = (F 2).q - (F 1).q ∧ ((F 4).p : ZMod 2) = (F 1).q - (F 0).q ∧
      ((F 4).q : ZMod 2) = (F 2).q - (F 1).q - (F 0).p := by
  obtain ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, hz⟩, h₂, h₃, k₃, h₄, k₄⟩ := hF
  have key : ∀ {m n : ℤ} {w : ℂ}, m * π * I = n * π * I + w → exp w = 1 → (m : ZMod 2) = n :=
    fun h hw => (exp_half_period_eq_iff _ _).1 (by rw [h, exp_add, hw, mul_one])
  have e : ∀ i, exp (log (F i).z.1) = (F i).z.1 ∧ exp (log (1 - (F i).z.1)) = 1 - (F i).z.1 :=
    fun i => ⟨exp_log (F i).z.2.1, exp_log (sub_ne_zero.2 (F i).z.2.2.symm)⟩
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx₁.symm
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy₁.symm
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  have ix : (1 : ℂ) - x⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hx₁ (inv_eq_one.1 e.symm)
  have iy : (1 : ℂ) - y⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hy₁ (inv_eq_one.1 e.symm)
  have z₀ : (F 0).z.1 = x := hz 0
  have z₁ : (F 1).z.1 = y := hz 1
  have z₂ : (F 2).z.1 = y / x := hz 2
  have z₃ : (F 3).z.1 = (1 - x⁻¹) / (1 - y⁻¹) := hz 3
  have z₄ : (F 4).z.1 = (1 - x) / (1 - y) := hz 4
  simp only [Flattening.logParam, Matrix.cons_val] at h₂ h₃ k₃ h₄ k₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (key (n := (F 1).p - (F 0).p) (w := log (F 1).z.1 - log (F 0).z.1 - log (F 2).z.1)
      (by push_cast; linear_combination h₂) ?_).trans (by push_cast; rfl)
    rw [exp_sub, exp_sub, (e 0).1, (e 1).1, (e 2).1, z₀, z₁, z₂]
    field_simp
  · refine (key (n := (F 1).p - (F 0).p + (F 1).q - (F 0).q) (w := log (F 1).z.1 -
      log (F 0).z.1 - log (1 - (F 1).z.1) + log (1 - (F 0).z.1) - log (F 3).z.1)
      (by push_cast; linear_combination h₃) ?_).trans (by push_cast; rfl)
    rw [exp_sub, exp_add, exp_sub, exp_sub, (e 0).1, (e 1).1, (e 3).1, (e 0).2, (e 1).2, z₀, z₁, z₃]
    field_simp
    ring
  · refine (key (n := (F 2).q - (F 1).q) (w := log (1 - (F 3).z.1) - log (1 - (F 2).z.1) +
      log (1 - (F 1).z.1)) (by push_cast; linear_combination k₃) ?_).trans (by push_cast; rfl)
    rw [exp_add, exp_sub, (e 3).2, (e 2).2, (e 1).2, z₁, z₂, z₃]
    field_simp
    ring
  · refine (key (n := (F 1).q - (F 0).q) (w := log (1 - (F 0).z.1) - log (1 - (F 1).z.1) -
      log (F 4).z.1) (by push_cast; linear_combination h₄) ?_).trans (by push_cast; rfl)
    rw [exp_sub, exp_sub, (e 0).2, (e 1).2, (e 4).1, z₀, z₁, z₄]
    field_simp
  · refine (key (n := (F 2).q - (F 1).q - (F 0).p) (w := log (1 - (F 4).z.1) -
      log (1 - (F 2).z.1) + log (1 - (F 1).z.1) - log (F 0).z.1)
      (by push_cast; linear_combination k₄) ?_).trans (by push_cast; rfl)
    rw [exp_sub, exp_add, exp_sub, (e 4).2, (e 2).2, (e 1).2, (e 0).1, z₀, z₁, z₂, z₄]
    field_simp
    ring

/-- The parity of `p q`, as a homomorphism on the quotient by the lifted five-term relations. -/
def parityHom : (Flattening →₀ ℤ) ⧸ fiveTermRelations →+ ZMod 2 :=
  QuotientAddGroup.lift _ (Finsupp.liftAddHom fun F : Flattening =>
    zmultiplesHom (ZMod 2) ((F.p : ZMod 2) * F.q)) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨h₂, h₃, k₃, h₄, k₄⟩ := parity_of_isLiftedFiveTerm hF
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    simp only [map_zsmul, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul,
      Fin.sum_univ_five, h₂, h₃, k₃, h₄, k₄]
    generalize ((F 0).p : ZMod 2) = a, ((F 1).p : ZMod 2) = b, ((F 0).q : ZMod 2) = c,
      ((F 1).q : ZMod 2) = d, ((F 2).q : ZMod 2) = e
    revert a b c d e
    decide

/-- The parity at the class of a flattening. -/
theorem parityHom_fiveClass (F : Flattening) : parityHom (fiveClass F) = F.p * F.q :=
  (Finsupp.liftAddHom_apply_single _ F 1).trans (one_zsmul _)

/-- The mixed second difference is odd. -/
theorem parityHom_mixedStep (z : PreBloch.Shape) (p q : ℤ) : parityHom (mixedStep z p q) = 1 := by
  simp only [mixedStep, map_add, map_sub, parityHom_fiveClass, Int.cast_add, Int.cast_one]
  ring

/-- The transfer relations are the multiples of the mixed second difference, modulo the lifted
five-term relations. -/
theorem map_transferRelations (z : PreBloch.Shape) :
    transferRelations.map (QuotientAddGroup.mk' fiveTermRelations) =
      AddSubgroup.zmultiples (mixedStep z 0 0) := by
  rw [transferRelations, AddMonoidHom.map_closure]
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨_, ⟨w, p, q, p', q', rfl⟩, rfl⟩
    refine ⟨(p - p') * (q - q'), ?_⟩
    simp only [map_sub, map_add]
    change _ = fiveClass ⟨w, p, q⟩ + fiveClass ⟨w, p', q'⟩ - fiveClass ⟨w, p, q'⟩ -
      fiveClass ⟨w, p', q⟩
    rw [fiveClass_eq w p q, fiveClass_eq w p' q', fiveClass_eq w p q', fiveClass_eq w p' q,
      mixedStep_eq w z 0 0 0 0]
    simp only [sub_mul, mul_sub, sub_zsmul]
    abel
  · rw [AddSubgroup.zmultiples_le]
    refine AddSubgroup.subset_closure ⟨_, ⟨z, 1, 1, 0, 0, rfl⟩, ?_⟩
    simp only [map_sub, map_add]
    change fiveClass _ + fiveClass _ - fiveClass _ - fiveClass _ = _
    rw [mixedStep, zero_add]
    abel

/-- The transfer relations kill exactly one element beyond the lifted five-term relations. -/
theorem card_map_transferRelations :
    Nat.card (transferRelations.map (QuotientAddGroup.mk' fiveTermRelations)) = 2 := by
  obtain ⟨z⟩ : Nonempty PreBloch.Shape := ⟨⟨2, by norm_num, by norm_num⟩⟩
  rw [map_transferRelations z, Nat.card_zmultiples]
  refine addOrderOf_eq_prime ((two_nsmul _).trans (mixedStep_add_self z 0 0)) fun h => ?_
  have := parityHom_mixedStep z 0 0
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- Without the transfer relations the extended pre-Bloch group gets a factor of order two, in which
the coordinate of `(z; p, q)` is the parity of `p q`. -/
theorem exists_equiv_preBlochGroup_prod :
    ∃ e : ((Flattening →₀ ℤ) ⧸ fiveTermRelations) ≃+ PreBlochGroup × ZMod 2,
      ∀ F : Flattening, e (QuotientAddGroup.mk (Finsupp.single F 1)) =
        (PreBlochGroup.symbol F, (F.p * F.q : ZMod 2)) := by
  obtain ⟨z⟩ : Nonempty PreBloch.Shape := ⟨⟨2, by norm_num, by norm_num⟩⟩
  let r : (Flattening →₀ ℤ) ⧸ fiveTermRelations →+ PreBlochGroup :=
    QuotientAddGroup.map _ _ (AddMonoidHom.id _) le_sup_left
  have hκ : r (mixedStep z 0 0) = 0 := by
    simp only [mixedStep, map_add, map_sub]
    change PreBlochGroup.symbol _ - PreBlochGroup.symbol _ - PreBlochGroup.symbol _ +
      PreBlochGroup.symbol _ = 0
    linear_combination (norm := abel) transfer z (0 + 1) (0 + 1) 0 0
  refine ⟨AddEquiv.ofBijective (r.prod parityHom) ⟨?_, ?_⟩, fun F => Prod.ext rfl
    (parityHom_fiveClass F)⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hx
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 ((QuotientAddGroup.eq_zero_iff x).1 h₁)
    have e : ((a + b : Flattening →₀ ℤ) : (Flattening →₀ ℤ) ⧸ fiveTermRelations) = b := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff a).2 ha, zero_add]
    obtain ⟨n, hn⟩ := (map_transferRelations z).le (AddSubgroup.mem_map_of_mem _ hb)
    have hn : n • mixedStep z 0 0 = b := hn
    rw [e, ← hn] at h₂ ⊢
    rw [map_zsmul, parityHom_mixedStep, zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h₂
    obtain ⟨m, rfl⟩ := h₂
    rw [Nat.cast_ofNat, mul_comm, mul_zsmul, two_zsmul, mixedStep_add_self, zsmul_zero]
  · rintro ⟨y, t⟩
    induction y using QuotientAddGroup.induction_on with | H x => ?_
    refine ⟨QuotientAddGroup.mk x + (t - parityHom x).val • mixedStep z 0 0, Prod.ext ?_ ?_⟩
    · change r _ = _
      rw [map_add, map_nsmul, hκ, nsmul_zero, add_zero]
      rfl
    · change parityHom _ = _
      rw [map_add, map_nsmul, parityHom_mixedStep, nsmul_one, ZMod.natCast_zmod_val,
        add_sub_cancel]

/-- Without the transfer relations the extended Bloch group gets the same factor of order two. -/
theorem exists_equiv_blochGroup_prod {ν : (Flattening →₀ ℤ) ⧸ fiveTermRelations →+ ⋀[ℤ]^2 ℂ}
    (hν : ∀ F : Flattening, ν (QuotientAddGroup.mk (Finsupp.single F 1)) =
      nu (PreBlochGroup.symbol F)) : Nonempty (ν.ker ≃+ blochGroup × ZMod 2) := by
  obtain ⟨e, he⟩ := exists_equiv_preBlochGroup_prod
  have h : ν = (nu.comp (AddMonoidHom.fst _ _)).comp e.toAddMonoidHom := by
    ext F : 3
    exact (hν F).trans (congrArg (fun x => nu x.1) (he F)).symm
  have h' : ν.ker.map e.toAddMonoidHom = blochGroup.prod ⊤ := by
    ext x
    refine AddSubgroup.mem_map_equiv.trans ?_
    rw [AddMonoidHom.mem_ker, h, AddSubgroup.mem_prod, and_iff_left (AddSubgroup.mem_top _)]
    exact (congrArg (fun x => nu x.1 = 0) (e.apply_symm_apply x)).to_iff
  exact ⟨(e.addSubgroupMap _).trans <| (AddEquiv.addSubgroupCongr h').trans <|
    (AddSubgroup.prodEquiv _ _).trans <| (AddEquiv.refl _).prodCongr AddSubgroup.topEquiv⟩

end FurtherTheory.FlattenedBlochGroup
