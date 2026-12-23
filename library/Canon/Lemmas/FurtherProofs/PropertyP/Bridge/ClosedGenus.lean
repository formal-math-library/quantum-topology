/-
The genus of a surface which is closed by an annulus.
-/
import Canon.Lemmas.Port.Topology.SingularHomology.EulerCover
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CapHeight
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The genus of a closed surface

The zeros of `capHeight (t, log ‖ζ‖)` are a torus.  If over a disc the surface `Φ = 0` is connected
of Euler characteristic `-1`, and elsewhere it is the annulus `t = 0`, then the closed surface is the
torus with a disc replaced by that part, so it is connected of Euler characteristic `-2`.

## Main results

* `FurtherProofs.PropertyP.isConnected_and_hasEulerChar_closedUp`
-/

open Metric Port Set Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Covers by two open sets -/

section Cover

variable {X : Type} [TopologicalSpace X] {M U V : Set X}

/-- Inclusion and exclusion for the parts of a set in two open sets. -/
private theorem hasEulerChar_cover (hU : IsOpen U) (hV : IsOpen V) (hM : M ⊆ U ∪ V) {c : ℤ}
    (hc : HasEulerChar ↥(M ∩ (U ∩ V)) c) :
    (∀ {a b : ℤ}, HasEulerChar ↥(M ∩ U) a → HasEulerChar ↥(M ∩ V) b → HasEulerChar M (a + b - c)) ∧
      ∀ {a : ℤ}, HasEulerChar M a → ∃ b, HasEulerChar ↥(M ∩ V) b := by
  have e (W : Set X) : ↥(M ∩ W) ≃ₜ ↥(Subtype.val ⁻¹' W : Set M) :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hU' := hU.preimage (continuous_subtype_val (p := (· ∈ M)))
  have hV' := hV.preimage (continuous_subtype_val (p := (· ∈ M)))
  have hcov : (Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' V : Set M) = univ :=
    eq_univ_of_forall fun x => hM x.2
  refine ⟨fun ha hb => .of_cover hU' hV' hcov (ha.of_homeomorph (e U)) (hb.of_homeomorph (e V))
    (hc.of_homeomorph (e (U ∩ V))), fun ha => ?_⟩
  obtain ⟨b, hb⟩ := HasEulerChar.exists_of_cover hV' hU' (union_comm _ _ ▸ hcov) ha
    ((hc.of_homeomorph (e (U ∩ V))).of_homeomorph (Homeomorph.setCongr (inter_comm _ _)))
  exact ⟨b, hb.of_homeomorph (e V).symm⟩

/-- If a connected set is the union of two relatively open parts with connected intersection, then
the parts are connected. -/
private theorem isPreconnected_part (hU : IsOpen U) (hV : IsOpen V) (hM : M ⊆ U ∪ V)
    (h : IsPreconnected M) (hI : IsPreconnected (M ∩ (U ∩ V))) : IsPreconnected (M ∩ V) := by
  rw [isPreconnected_iff_subset_of_disjoint] at hI ⊢
  intro O O' hO hO' hc hd
  wlog h1 : M ∩ (U ∩ V) ⊆ O generalizing O O'
  · refine (this O' O hO' hO (union_comm O O' ▸ hc) (inter_comm O O' ▸ hd) ?_).symm
    exact (hI O O' hO hO' (fun x hx => hc ⟨hx.1, hx.2.2⟩)
      (subset_empty_iff.1 (hd ▸ fun x hx => ⟨⟨hx.1.1, hx.1.2.2⟩, hx.2⟩))).resolve_left h1
  have h2 := isPreconnected_iff_subset_of_disjoint.1 h (U ∪ V ∩ O) (V ∩ O')
    (hU.union (hV.inter hO)) (hV.inter hO') (fun x hx => ?_) (eq_empty_of_forall_notMem ?_)
  · exact h2.imp (fun h2 x hx => (h2 hx.1).elim (fun h3 => h1 ⟨hx.1, h3, hx.2⟩) fun h3 => h3.2)
      fun h2 x hx => (h2 hx.1).2
  · rcases hM hx with h2 | h2
    · exact Or.inl (Or.inl h2)
    · exact (hc ⟨hx, h2⟩).imp (fun h3 => Or.inr ⟨h2, h3⟩) fun h3 => ⟨h2, h3⟩
  · rintro x ⟨hx, h2, h3, h4⟩
    have h5 : x ∈ O := h2.elim (fun h2 => h1 ⟨hx, h2, h3⟩) fun h2 => h2.2
    exact (hd ▸ ⟨⟨hx, h3⟩, h5, h4⟩ : x ∈ (∅ : Set X))

end Cover

/-! ### Products with the circle -/

/-- A product with a contractible space has the homotopy type of the first factor. -/
private def prodHomotopyEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] : ContinuousMap.HomotopyEquiv X (X × Y) :=
  (Homeomorph.prodUnique X Unit).symm.toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
      (ContractibleSpace.hequiv (X := Unit) (Y := Y)).some)

/-- Over an arc of the circle a product has the Euler characteristic of the first factor. -/
private theorem hasEulerChar_prod_arc {X : Type} [TopologicalSpace X] {χ : ℤ}
    (h : HasEulerChar X χ) {a b : ℝ} (hab : a < b) (h2 : b - a ≤ 2 * Real.pi) :
    HasEulerChar ↥((univ : Set X) ×ˢ (Circle.exp '' Ioo a b)) χ := by
  have : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  have h3 : IsOpenEmbedding fun t : Ioo a b => Circle.exp t :=
    .of_continuous_injective_isOpenMap (by fun_prop)
      (fun s t h => Subtype.ext (Circle.exp_injOn_Ioc h2 (Ioo_subset_Ioc_self s.2)
        (Ioo_subset_Ioc_self t.2) h))
      (isLocalHomeomorph_circleExp.isOpenMap.comp isOpen_Ioo.isOpenMap_subtype_val)
  have h4 := (IsEmbedding.id (X := X)).prodMap h3.isEmbedding
  refine (h.of_homotopyEquiv (prodHomotopyEquiv X (Ioo a b))).of_homeomorph
    (h4.toHomeomorph.trans (Homeomorph.setCongr ?_))
  rw [range_prodMap, range_id, image_eq_range]

/-- The product of a space with the circle has Euler characteristic zero. -/
private theorem hasEulerChar_prod_circle {X : Type} [TopologicalSpace X] {χ : ℤ}
    (h : HasEulerChar X χ) : HasEulerChar (X × Circle) 0 := by
  have hπ := Real.pi_pos
  have ho (a b : ℝ) : IsOpen ((univ : Set X) ×ˢ (Circle.exp '' Ioo a b)) :=
    isOpen_univ.prod (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo)
  have hinj := Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith)
  have h1 := (hasEulerChar_prod_arc h hπ (by linarith)).union (ho _ _) (ho _ _) ?_
    (hasEulerChar_prod_arc h (neg_lt_zero.2 hπ) (by linarith))
  · have h2 := (hasEulerChar_prod_arc h (by linarith : 0 < 2 * Real.pi) (by linarith)).of_cover
      (ho _ _) (ho _ _) ?_ (hasEulerChar_prod_arc h (by linarith : -Real.pi < Real.pi)
        (by linarith)) (h1.of_homeomorph (Homeomorph.setCongr ?_))
    · simpa using h2
    · refine eq_univ_of_forall fun p => ?_
      obtain ⟨h2, h3⟩ := Complex.arg_mem_Ioc p.2
      rcases h3.lt_or_eq with h3 | h3
      · exact Or.inr ⟨mem_univ _, _, ⟨h2, h3⟩, Circle.exp_arg _⟩
      · exact Or.inl ⟨mem_univ _, _, ⟨h3 ▸ hπ, by rw [h3]; linarith⟩, Circle.exp_arg _⟩
    · rw [← prod_union, prod_inter_prod, univ_inter]
      congr 1
      ext z
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩, t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩
        · exact ⟨⟨t + 2 * Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            Circle.exp_add_two_pi t⟩, t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
      · rintro ⟨⟨s, hs, h2⟩, t, ht, rfl⟩
        rcases lt_trichotomy t 0 with h3 | rfl | h3
        · exact Or.inr ⟨t, ⟨ht.1, h3⟩, rfl⟩
        · have h4 := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
            ⟨hs.1.le, hs.2⟩ ⟨le_rfl, by linarith⟩ h2
          exact absurd h4 hs.1.ne'
        · exact Or.inl ⟨t, ⟨h3, ht.2⟩, rfl⟩
  · refine disjoint_left.2 ?_
    rintro p ⟨-, s, hs, h1⟩ ⟨-, t, ht, h2⟩
    have h3 := hinj ⟨by linarith [hs.1], hs.2.le⟩ ⟨ht.1, by linarith [ht.2]⟩ (h1.trans h2.symm)
    linarith [hs.1, ht.2]

/-! ### The torus -/

/-- The boundary of a square has Euler characteristic zero. -/
private theorem hasEulerChar_square : HasEulerChar (sphere (0 : ℝ × ℝ) 1) 0 := by
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace nonempty_Ioi
  let e : ({0}ᶜ : Set ℂ) ≃ₜ ({0}ᶜ : Set (ℝ × ℝ)) :=
    Complex.equivRealProdCLM.toHomeomorph.subtype fun z => not_congr
      (Complex.equivRealProdCLM.map_eq_zero_iff (x := z)).symm
  exact (hasEulerChar_circle.of_homotopyEquiv (prodHomotopyEquiv (sphere (0 : ℂ) 1) (Ioi (0 : ℝ)))
    |>.of_homeomorph (((homeomorphUnitSphereProd ℂ).symm.trans e).trans
      (homeomorphUnitSphereProd (ℝ × ℝ)))).of_homotopyEquiv (prodHomotopyEquiv _ _).symm

/-- On the closed curve the height determines the distance from the vertical axis. -/
private theorem capHeight_eq_zero_iff {a : ℝ × ℝ} : capHeight a = 0 ↔
    a.1 * (1 - Real.exp 1 * expNegInvGlue (a.1 - 1)) =
      2 * Real.exp 1 * expNegInvGlue (|a.2| - 2) := by
  rw [capHeight, sub_eq_zero]
  rcases le_total 0 a.2 with h | h
  · rw [abs_of_nonneg h, expNegInvGlue.zero_of_nonpos (by linarith : -a.2 - 2 ≤ 0), add_zero]
  · rw [abs_of_nonpos h, expNegInvGlue.zero_of_nonpos (by linarith : a.2 - 2 ≤ 0), zero_add]

private theorem expNegInvGlue_injOn : InjOn expNegInvGlue (Ici 0) := by
  intro u hu v hv h
  rcases (mem_Ici.1 hu).eq_or_lt with rfl | hu
  · rw [expNegInvGlue.zero, eq_comm, expNegInvGlue.zero_iff_nonpos] at h
    exact le_antisymm hv h
  · rcases (mem_Ici.1 hv).eq_or_lt with rfl | hv
    · rw [expNegInvGlue.zero, expNegInvGlue.zero_iff_nonpos] at h
      exact absurd h hu.not_ge
    · rw [expNegInvGlue, expNegInvGlue, if_neg hu.not_ge, if_neg hv.not_ge, Real.exp_eq_exp,
        neg_inj, inv_inj] at h
      exact h

private theorem mem_Icc_of_capHeight_eq_zero {a : ℝ × ℝ} (h : capHeight a = 0) : a.1 ∈ Icc 0 2 := by
  have h1 := h ▸ capHeight_le a
  refine ⟨h1, ?_⟩
  by_contra! h2
  have h3 : 1 - Real.exp 1 * expNegInvGlue (a.1 - 1) < 0 := by
    refine lt_of_le_of_ne ?_ fun h3 => h2.ne' (capFactor_eq_zero_iff.1 h3)
    have h4 := capFactor_eq_zero_iff.2 (rfl : (2 : ℝ) = 2)
    have h5 := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith : 2 - 1 ≤ a.1 - 1))
      (Real.exp_pos 1).le
    linarith
  have h4 := mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le)
    (expNegInvGlue.nonneg (|a.2| - 2))
  rw [← capHeight_eq_zero_iff.1 h] at h4
  nlinarith

/-- The zeros of `capHeight` are a closed curve. -/
private theorem nonempty_homeomorph_capHeight :
    Nonempty ({a | capHeight a = 0} ≃ₜ sphere (0 : ℝ × ℝ) 1) := by
  have hC : IsCompact {a | capHeight a = 0} := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Icc (-(1 / 8) : ℝ) 3 ×ˢ Icc (-(7 / 2) : ℝ) (7 / 2))).of_isClosed_subset
        (isClosed_eq contDiff_capHeight.continuous continuous_const) fun a (ha : _ = _) => ?_
    obtain ⟨h1, h2, h3⟩ := lt_of_le_capHeight (by rw [ha]; norm_num)
    exact ⟨⟨h1, h2.le⟩, (abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩
  have := isCompact_iff_compactSpace.1 hC
  let f (a : ℝ × ℝ) : ℝ × ℝ := (a.1 - 1, max (-1) (min 1 (a.2 / 2)))
  have hmem (a : ℝ × ℝ) (h : capHeight a = 0) : f a ∈ sphere (0 : ℝ × ℝ) 1 := by
    obtain ⟨h1, h2⟩ := mem_Icc_of_capHeight_eq_zero h
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt |a.2| 2 with h3 | h3
    · rw [capHeight_eq_zero_iff, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h3), mul_zero,
        mul_eq_zero, capFactor_eq_zero_iff] at h
      have h4 : |a.1 - 1| = 1 := by rcases h with h | h <;> norm_num [h]
      rw [h4]
      exact max_eq_left (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    · have h4 : |max (-1) (min 1 (a.2 / 2))| = 1 := by
        rcases lt_abs.1 h3 with h4 | h4
        · rw [min_eq_left (by linarith)]
          norm_num
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          norm_num
      rw [h4]
      exact max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)
  let F : {a | capHeight a = 0} → sphere (0 : ℝ × ℝ) 1 := fun a => ⟨f a, hmem a a.2⟩
  have hF : Continuous F := Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective F := by
    rintro ⟨⟨t, x⟩, ha : capHeight _ = 0⟩ ⟨⟨s, y⟩, hb : capHeight _ = 0⟩ h
    have h0 : f (t, x) = f (s, y) := congrArg Subtype.val h
    have h1 : t - 1 = s - 1 := congrArg Prod.fst h0
    have h2 : max (-1) (min 1 (x / 2)) = max (-1) (min 1 (y / 2)) := congrArg Prod.snd h0
    obtain rfl : t = s := by linarith
    have h3 : expNegInvGlue (|x| - 2) = expNegInvGlue (|y| - 2) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero (Real.exp_ne_zero 1))
        ((capHeight_eq_zero_iff (a := (t, x)).1 ha).symm.trans (capHeight_eq_zero_iff.1 hb))
    have h4 : x = y ∨ (2 ≤ x ∧ 2 ≤ y) ∨ x ≤ -2 ∧ y ≤ -2 := by
      simp only [max_def, min_def] at h2
      split_ifs at h2 <;> first
        | exact Or.inl (by linarith)
        | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    obtain rfl : x = y := by
      rcases h4 with h4 | ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact h4
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h3
        linarith [expNegInvGlue_injOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) h3]
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h3
        linarith [expNegInvGlue_injOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) h3]
    rfl
  have hsurj : Function.Surjective F := by
    rintro ⟨⟨a, b⟩, hp⟩
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    obtain ⟨h1, h2⟩ := abs_le.1 (hp ▸ le_max_left |a| |b|)
    obtain ⟨x, hx, hxb⟩ : ∃ x, capHeight (a + 1, x) = 0 ∧ max (-1) (min 1 (x / 2)) = b := by
      rcases (hp ▸ le_max_right |a| |b| : |b| ≤ 1).lt_or_eq with hb | hb
      · refine ⟨2 * b, ?_, ?_⟩
        · have ha : |a| = 1 := by
            rcases max_choice |a| |b| with h | h <;> rw [h] at hp
            · exact hp
            · exact absurd hp hb.ne
          rw [capHeight_eq_zero_iff, abs_mul, abs_two,
            expNegInvGlue.zero_of_nonpos (by linarith : 2 * |b| - 2 ≤ 0), mul_zero, mul_eq_zero,
            capFactor_eq_zero_iff]
          rcases eq_or_eq_neg_of_abs_eq ha with rfl | rfl <;> norm_num
        · obtain ⟨h3, h4⟩ := abs_lt.1 hb
          rw [mul_div_cancel_left₀ _ two_ne_zero, min_eq_right h4.le, max_eq_right h3.le]
      · have h3 : (a + 1) * (1 - Real.exp 1 * expNegInvGlue (a + 1 - 1)) ∈
            Icc (2 * Real.exp 1 * expNegInvGlue 0) (2 * Real.exp 1 * expNegInvGlue 1) := by
          have h3 := capFactor_nonneg (by linarith : a + 1 ≤ 2)
          have h4 := mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg (a + 1 - 1))
          rw [expNegInvGlue.zero, mul_zero, expNegInvGlue_one, mul_assoc, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, mul_one]
          constructor <;> nlinarith
        obtain ⟨v, ⟨hv, -⟩, h4⟩ := intermediate_value_Icc zero_le_one
          (f := fun v => 2 * Real.exp 1 * expNegInvGlue v)
          (continuous_const.mul (expNegInvGlue.contDiff (n := 0)).continuous).continuousOn h3
        refine ⟨b * (2 + v), ?_, ?_⟩
        · rw [capHeight_eq_zero_iff, abs_mul, hb, one_mul, abs_of_nonneg (by linarith),
            add_sub_cancel_left]
          exact h4.symm
        · rcases eq_or_eq_neg_of_abs_eq hb with rfl | rfl
          · rw [min_eq_left (by linarith)]
            norm_num
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨⟨_, hx⟩, Subtype.ext (Prod.ext (add_sub_cancel_right a 1) hxb)⟩
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)⟩

/-- The zeros of `capHeight (t, log ‖ζ‖)` are a torus. -/
private theorem isConnected_and_hasEulerChar_torus :
    IsConnected {y : ℂ × ℝ | y.1 ≠ 0 ∧ capHeight (y.2, Real.log ‖y.1‖) = 0} ∧
      HasEulerChar {y : ℂ × ℝ | y.1 ≠ 0 ∧ capHeight (y.2, Real.log ‖y.1‖) = 0} 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_capHeight
  have h1 : IsConnected (sphere (0 : ℝ × ℝ) 1) :=
    isConnected_sphere (by simp [one_add_one_eq_two]) 0 zero_le_one
  have := isConnected_iff_connectedSpace.1 h1
  have := e.symm.surjective.connectedSpace e.symm.continuous
  have := e.symm.compactSpace
  let g (p : {a | capHeight a = 0} × Circle) : ℂ × ℝ := (Real.exp p.1.1.2 * (p.2 : ℂ), p.1.1.1)
  have hg : Continuous g := by fun_prop
  have hn (p) : ‖(g p).1‖ = Real.exp p.1.1.2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hinj : Function.Injective g := fun p q h => by
    have h2 := Real.exp_injective ((hn p).symm.trans ((congrArg (fun y => ‖y.1‖) h).trans (hn q)))
    have h3 : (Real.exp p.1.1.2 * (p.2 : ℂ)) = Real.exp q.1.1.2 * (q.2 : ℂ) := congrArg Prod.fst h
    rw [h2] at h3
    exact Prod.ext (Subtype.ext (Prod.ext (congrArg Prod.snd h) h2)) (Circle.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) h3))
  have hr : range g = {y : ℂ × ℝ | y.1 ≠ 0 ∧ capHeight (y.2, Real.log ‖y.1‖) = 0} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨norm_ne_zero_iff.1 (by rw [hn]; exact Real.exp_ne_zero _), ?_⟩
      rw [hn, Real.log_exp]
      exact p.1.2
    · rintro ⟨h2, h3⟩
      refine ⟨(⟨_, h3⟩, Circle.exp y.1.arg), Prod.ext ?_ rfl⟩
      show (Real.exp (Real.log ‖y.1‖) : ℂ) * Circle.exp y.1.arg = y.1
      rw [Real.exp_log (norm_pos_iff.2 h2), Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  rw [← hr]
  exact ⟨isConnected_range hg, (hasEulerChar_prod_circle (hasEulerChar_square.of_homeomorph
    e.symm)).of_homeomorph (hg.isClosedEmbedding hinj).isEmbedding.toHomeomorph⟩

/-! ### The disc -/

/-- The exponential function of half the first coordinate, injective on the disc of radius two. -/
private def discMap (q : ℂ × ℝ) : ℂ × ℝ := (Complex.exp (q.1 / 2), q.2)

private theorem log_discMap {q : ℂ × ℝ} (hq : ‖q.1‖ < 2) : 2 * Complex.log (discMap q).1 = q.1 := by
  have h1 : ‖q.1 / 2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  obtain ⟨h2, h3⟩ := abs_lt.1 ((Complex.abs_im_le_norm (q.1 / 2)).trans_lt h1)
  have h4 := Real.two_le_pi
  rw [discMap, Complex.log_exp (by linarith) (by linarith)]
  ring

private theorem discMap_log {y : ℂ × ℝ} (hy : y.1 ≠ 0) :
    discMap (2 * Complex.log y.1, y.2) = y := by
  rw [discMap, mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log hy]

private theorem isOpenMap_discMap : IsOpenMap discMap :=
  (Complex.isOpenMap_exp.comp (Homeomorph.mulRight₀ (2 : ℂ)⁻¹ (by simp)).isOpenMap).prodMap
    IsOpenMap.id

/-- A part of the disc times the line is homeomorphic to its image. -/
private theorem nonempty_homeomorph_discMap {S : Set (ℂ × ℝ)} (hS : ∀ q ∈ S, ‖q.1‖ < 2) :
    Nonempty (S ≃ₜ ↥(discMap '' S)) := by
  have h1 : IsOpen {q : ℂ × ℝ | ‖q.1‖ < 2} := isOpen_lt (by fun_prop) continuous_const
  have hinj : Function.Injective fun q : {q : ℂ × ℝ | ‖q.1‖ < 2} => discMap q := fun p q h => by
    have h2 : (discMap p).1 = (discMap q).1 := congrArg Prod.fst h
    have h3 : (discMap p).2 = (discMap q).2 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (by rw [← log_discMap p.2, ← log_discMap q.2, h2]) h3)
  have h2 := IsOpenEmbedding.of_continuous_injective_isOpenMap (by unfold discMap; fun_prop) hinj
    (isOpenMap_discMap.comp h1.isOpenMap_subtype_val)
  have h3 := h2.isEmbedding.comp (IsEmbedding.inclusion hS)
  exact ⟨h3.toHomeomorph.trans (Homeomorph.setCongr (image_eq_range discMap S).symm)⟩

/-- An annulus has Euler characteristic zero. -/
private theorem isConnected_and_hasEulerChar_annulus :
    IsConnected {q : ℂ × ℝ | 3 < ‖q.1‖ ^ 2 ∧ ‖q.1‖ < 2 ∧ q.2 = 0} ∧
      HasEulerChar {q : ℂ × ℝ | 3 < ‖q.1‖ ^ 2 ∧ ‖q.1‖ < 2 ∧ q.2 = 0} 0 := by
  have h0 : 0 < √3 := Real.sqrt_pos.2 three_pos
  have h2 : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have := (convex_Ioo (√3) 2).contractibleSpace (nonempty_Ioo.2 h2)
  let g (p : Circle × Icc (√3) 2) : ℂ × ℝ := ((p.2 : ℝ) * (p.1 : ℂ), 0)
  have hg : Continuous g := by fun_prop
  have hn (p) : ‖(g p).1‖ = p.2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h0.le.trans p.2.2.1)]
  have hinj : Function.Injective g := fun p q h => by
    have h3 : (p.2 : ℝ) = q.2 := (hn p).symm.trans ((congrArg (fun y => ‖y.1‖) h).trans (hn q))
    have h4 : ((p.2 : ℝ) * (p.1 : ℂ)) = (q.2 : ℝ) * (q.1 : ℂ) := congrArg Prod.fst h
    rw [h3] at h4
    exact Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (h0.trans_le q.2.2.1).ne') h4)) (Subtype.ext h3)
  have he := (hg.isClosedEmbedding hinj).isEmbedding.comp ((IsEmbedding.id (X := Circle)).prodMap
    (IsEmbedding.inclusion (Ioo_subset_Icc_self (a := √3) (b := (2 : ℝ)))))
  have hr : range (g ∘ Prod.map id (inclusion (Ioo_subset_Icc_self (a := √3) (b := (2 : ℝ))))) =
      {q : ℂ × ℝ | 3 < ‖q.1‖ ^ 2 ∧ ‖q.1‖ < 2 ∧ q.2 = 0} := by
    ext q
    constructor
    · rintro ⟨⟨z, s, h3, h4⟩, rfl⟩
      refine ⟨?_, ?_, rfl⟩
      · rw [Function.comp_apply, hn]
        exact (Real.sqrt_lt' (h0.trans h3)).1 h3
      · rw [Function.comp_apply, hn]
        exact h4
    · rintro ⟨h3, h4, h5⟩
      refine ⟨(Circle.exp q.1.arg, ⟨‖q.1‖, (Real.sqrt_lt' ?_).2 h3, h4⟩), Prod.ext ?_ h5.symm⟩
      · exact norm_pos_iff.2 fun h6 => by norm_num [h6] at h3
      · show (‖q.1‖ : ℂ) * Circle.exp q.1.arg = q.1
        rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  rw [← hr]
  exact ⟨isConnected_range he.continuous, (hasEulerChar_circle.of_homotopyEquiv
    (prodHomotopyEquiv Circle (Ioo (√3) 2))).of_homeomorph he.toHomeomorph⟩

/-! ### The closed surface -/

/-- Below the top and away from the sides the closed curve is a segment. -/
private theorem capHeight_eq_zero_iff_of_lt {a : ℝ × ℝ} (h1 : a.1 < 2) (h2 : |a.2| ≤ 2) :
    capHeight a = 0 ↔ a.1 = 0 := by
  rw [capHeight_eq_zero_iff, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h2), mul_zero, mul_eq_zero,
    capFactor_eq_zero_iff, or_iff_left h1.ne]

/-- **The genus of a surface closed by an annulus.**  Off the disc `‖2 * log ζ‖ ^ 2 < 3` the surface
`Φ = 0` is the annulus at height zero, and over the disc `‖2 * log ζ‖ < 2` it is connected of Euler
characteristic `-1`. -/
theorem isConnected_and_hasEulerChar_closedUp {Φ : ℂ × ℝ → ℝ}
    (hΦ : ∀ y : ℂ × ℝ, y.1 ≠ 0 → 1 ≤ |Real.log ‖y.1‖| ∨ 1 / 2 ≤ |y.2| → Φ y = y.2)
    (h0 : ∀ y : ℂ × ℝ, y.1 ≠ 0 → 3 ≤ ‖2 * Complex.log y.1‖ ^ 2 → (Φ y = 0 ↔ y.2 = 0))
    (hc : IsConnected {q : ℂ × ℝ | ‖q.1‖ < 2 ∧ Φ (Complex.exp (q.1 / 2), q.2) = 0})
    (hχ : HasEulerChar {q : ℂ × ℝ | ‖q.1‖ < 2 ∧ Φ (Complex.exp (q.1 / 2), q.2) = 0} (-1)) :
    IsConnected {y | y.1 ≠ 0 ∧ closedUp Φ y = 0} ∧
      HasEulerChar {y | y.1 ≠ 0 ∧ closedUp Φ y = 0} (-2) := by
  let T : Set (ℂ × ℝ) := {y | y.1 ≠ 0 ∧ capHeight (y.2, Real.log ‖y.1‖) = 0}
  let Z : Set (ℂ × ℝ) := {y | y.1 ≠ 0 ∧ closedUp Φ y = 0}
  let U : Set (ℂ × ℝ) := discMap '' {q | ‖q.1‖ < 2 ∧ q.2 < 2}
  let K : Set (ℂ × ℝ) := discMap '' {q | ‖q.1‖ ^ 2 ≤ 3 ∧ q.2 ≤ 1}
  have hlt {z : ℂ} (h : ‖z‖ ^ 2 ≤ 3) : ‖z‖ < 2 := by nlinarith [norm_nonneg z]
  have hU : IsOpen U := isOpenMap_discMap _ ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd continuous_const))
  have hK : IsOpen Kᶜ := by
    have h1 : K = ((fun z => Complex.exp (z / 2)) '' {z | ‖z‖ ^ 2 ≤ 3}) ×ˢ Iic 1 :=
      (prodMap_image_prod (fun z => Complex.exp (z / 2)) id {z | ‖z‖ ^ 2 ≤ 3} (Iic 1)).trans
        (by rw [image_id])
    have h2 : IsCompact {z : ℂ | ‖z‖ ^ 2 ≤ 3} := by
      refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const) fun z hz => ?_
      exact mem_closedBall_zero_iff.2 (hlt hz).le
    rw [isOpen_compl_iff, h1]
    exact (h2.image (by fun_prop)).isClosed.prod isClosed_Iic
  have hUK (M : Set (ℂ × ℝ)) : M ⊆ U ∪ Kᶜ := fun y _ => or_iff_not_imp_right.2 fun h => by
    obtain ⟨q, hq, rfl⟩ := not_not.1 h
    exact ⟨q, ⟨hlt hq.1, hq.2.trans_lt one_lt_two⟩, rfl⟩
  -- over the disc
  have hlog (q : ℂ × ℝ) (h : ‖q.1‖ < 2) : |Real.log ‖(discMap q).1‖| ≤ 2 := by
    have h1 := (Complex.abs_re_le_norm q.1).trans_lt h
    rw [discMap, Complex.norm_exp, Real.log_exp, Complex.div_ofNat_re, abs_div, abs_two]
    linarith
  have hne (q : ℂ × ℝ) : (discMap q).1 ≠ 0 := Complex.exp_ne_zero _
  have hcl (q : ℂ × ℝ) (h : ‖q.1‖ < 2) (h' : q.2 < 2) :
      closedUp Φ (discMap q) = 0 ↔ Φ (discMap q) = 0 := by
    rcases le_or_gt (1 / 2) |q.2| with h1 | h1
    · rw [closedUp, hΦ _ (hne q) (Or.inr h1), sub_self, add_zero]
      exact capHeight_eq_zero_iff_of_lt h' (hlog q h)
    · rw [closedUp, capHeight_eq (by linarith [(abs_lt.1 h1).2] : q.2 ≤ 1) (hlog q h),
        add_sub_cancel]
  have hZU : Z ∩ U = discMap '' {q : ℂ × ℝ | ‖q.1‖ < 2 ∧ Φ (discMap q) = 0} := by
    ext y
    constructor
    · rintro ⟨h1, q, ⟨h2, h3⟩, rfl⟩
      exact ⟨q, ⟨h2, (hcl q h2 h3).1 h1.2⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have h3 : q.2 < 2 := by
        by_contra! h3
        rw [hΦ _ (hne q) (Or.inr (le_abs.2 (Or.inl (by linarith : 1 / 2 ≤ q.2))))] at h2
        have h4 : q.2 = 0 := h2
        linarith
      exact ⟨⟨hne q, (hcl q h1 h3).2 h2⟩, q, ⟨h1, h3⟩, rfl⟩
  have hTU : T ∩ U = discMap '' {q : ℂ × ℝ | ‖q.1‖ < 2 ∧ q.2 = 0} := by
    ext y
    constructor
    · rintro ⟨h1, q, ⟨h2, h3⟩, rfl⟩
      exact ⟨q, ⟨h2, (capHeight_eq_zero_iff_of_lt h3 (hlog q h2)).1 h1.2⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have h3 : q.2 < 2 := by linarith
      exact ⟨⟨hne q, (capHeight_eq_zero_iff_of_lt h3 (hlog q h1)).2 h2⟩, q, ⟨h1, h3⟩, rfl⟩
  have hTI : T ∩ (U ∩ Kᶜ) = discMap '' {q : ℂ × ℝ | 3 < ‖q.1‖ ^ 2 ∧ ‖q.1‖ < 2 ∧ q.2 = 0} := by
    rw [← inter_assoc, hTU]
    ext y
    constructor
    · rintro ⟨⟨q, ⟨h1, h2⟩, rfl⟩, h3⟩
      refine ⟨q, ⟨?_, h1, h2⟩, rfl⟩
      by_contra! h4
      exact h3 ⟨q, ⟨h4, by linarith⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨⟨q, ⟨h2, h3⟩, rfl⟩, ?_⟩
      rintro ⟨p, ⟨h4, h5⟩, h6⟩
      rw [← log_discMap h2, ← h6, log_discMap (hlt h4)] at h1
      linarith
  have hZT : Z ∩ Kᶜ = T ∩ Kᶜ := by
    ext y
    refine and_congr_left fun h1 => and_congr_right fun h2 => ?_
    by_cases h3 : 1 ≤ |Real.log ‖y.1‖| ∨ 1 / 2 ≤ |y.2|
    · rw [closedUp, hΦ y h2 h3, sub_self, add_zero]
    · obtain ⟨h4, h5⟩ := not_or.1 h3
      have h6 : y.2 ≤ 1 := by linarith [le_abs_self y.2]
      rw [closedUp, capHeight_eq h6 (by linarith : |Real.log ‖y.1‖| ≤ 2), add_sub_cancel]
      exact h0 y h2 (not_lt.1 fun h7 =>
        h1 ⟨(2 * Complex.log y.1, y.2), ⟨h7.le, h6⟩, discMap_log h2⟩)
  have hZI : Z ∩ (U ∩ Kᶜ) = T ∩ (U ∩ Kᶜ) := by
    rw [inter_comm U, ← inter_assoc, ← inter_assoc, hZT]
  obtain ⟨hT, hT0⟩ := isConnected_and_hasEulerChar_torus
  obtain ⟨hA, hA0⟩ := isConnected_and_hasEulerChar_annulus
  have hd : Continuous discMap := by unfold discMap; fun_prop
  have hI := hTI ▸ hA.image discMap hd.continuousOn
  constructor
  · have h1 : Z = Z ∩ U ∪ Z ∩ Kᶜ := by rw [← inter_union_distrib_left, inter_eq_left.2 (hUK Z)]
    have h2 : IsConnected (Z ∩ Kᶜ) := by
      rw [hZT]
      exact ⟨hI.nonempty.mono fun y hy => ⟨hy.1, hy.2.2⟩,
        isPreconnected_part hU hK (hUK T) hT.isPreconnected hI.isPreconnected⟩
    show IsConnected Z
    rw [h1]
    refine IsConnected.union ?_ (hZU ▸ hc.image discMap hd.continuousOn) h2
    rw [← inter_inter_distrib_left, hZI]
    exact hI.nonempty
  · have hI0 : HasEulerChar ↥(T ∩ (U ∩ Kᶜ)) 0 := by
      rw [hTI]
      exact hA0.of_homeomorph (nonempty_homeomorph_discMap fun q hq => hq.2.1).some
    have h1 : HasEulerChar ↥(T ∩ U) 1 := by
      have h2 : Convex ℝ {q : ℂ × ℝ | ‖q.1‖ < 2 ∧ q.2 = 0} := by
        convert (convex_ball (0 : ℂ) 2).prod (convex_singleton (0 : ℝ)) using 1
        ext q
        simp
      have := h2.contractibleSpace ⟨0, by simp⟩
      rw [hTU]
      exact hasEulerChar_of_contractible.of_homeomorph
        (nonempty_homeomorph_discMap fun q hq => hq.1).some
    obtain ⟨h2, h3⟩ := hasEulerChar_cover hU hK (hUK T) hI0
    obtain ⟨b, hb⟩ := h3 hT0
    obtain rfl : b = -1 := by linarith [(h2 h1 hb).unique hT0]
    have h4 : HasEulerChar ↥(Z ∩ U) (-1) := by
      rw [hZU]
      exact hχ.of_homeomorph (nonempty_homeomorph_discMap fun q hq => hq.1).some
    exact (hasEulerChar_cover hU hK (hUK Z) (hZI ▸ hI0)).1 h4 (hZT ▸ hb)

end FurtherProofs.PropertyP
