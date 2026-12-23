/-
The local models of fillings are kept by shears along the fourth coordinate.
-/
import Canon.Lemmas.Knot.Filling.Basic

/-!
# Local models of fillings

* `Knot.Filling.shear`: the shear that raises the fourth coordinate by a function of the point
  below.
* `Knot.Filling.SheetAt.union`: two sheets on complementary closed parts of the plane that agree
  along the common part make one sheet.
-/

open Topology PolyLink Filter

noncomputable section

namespace Knot.Filling

/-- The shear that adds `φ` of the point below to the fourth coordinate. -/
def shear (φ : R3 → ℝ) (x : ℂ × ℂ) : ℂ × ℂ := (x.1, x.2 + (φ (drop x) : ℂ) * Complex.I)

variable {φ : R3 → ℝ}

@[simp] theorem shear_fst (x : ℂ × ℂ) : (shear φ x).1 = x.1 := rfl

@[simp] theorem shear_re (x : ℂ × ℂ) : (shear φ x).2.re = x.2.re := by simp [shear]

@[simp] theorem shear_im (x : ℂ × ℂ) : (shear φ x).2.im = x.2.im + φ (drop x) := by simp [shear]

@[simp] theorem drop_shear (x : ℂ × ℂ) : drop (shear φ x) = drop x :=
  ext3 (by simp) (by simp) (by simp)

theorem shear_neg_shear (x : ℂ × ℂ) : shear (-φ) (shear φ x) = x := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp

theorem shear_shear_neg (x : ℂ × ℂ) : shear φ (shear (-φ) x) = x := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp

theorem continuous_shear (hφ : Continuous φ) : Continuous (shear φ) := by
  unfold shear
  have := continuous_drop
  fun_prop

theorem shear_injective : Function.Injective (shear φ) := fun x y h => by
  rw [← shear_neg_shear (φ := φ) x, h, shear_neg_shear]

theorem mem_image_shear {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} :
    x ∈ shear φ '' S ↔ shear (-φ) x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [shear_neg_shear]
  · exact fun h => ⟨_, h, shear_shear_neg x⟩

/-- Neighbourhoods of a point of `ℂ × ℂ` in product form. -/
theorem exists_prod_subset {x : ℂ × ℂ} {s : Set (ℂ × ℂ)} (hs : s ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x.1, ∃ N ∈ 𝓝 x.2, U ×ˢ N ⊆ s :=
  mem_nhds_prod_iff.1 hs

/-- The sheets are kept when the set only changes away from the point. -/
theorem SheetAt.congr {S S' : Set (ℂ × ℂ)} {x : ℂ × ℂ} {H : Set ℂ} (h : SheetAt S x H)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ S') : SheetAt S' x H := by
  obtain ⟨σ, U, hU, N, hN, hσ, hx, hS⟩ := h
  obtain ⟨U', hU', N', hN', hsub⟩ := exists_prod_subset heq
  refine ⟨σ, U ∩ U', inter_mem hU hU', N ∩ N', inter_mem hN hN',
    hσ.mono (Set.inter_subset_inter_left _ Set.inter_subset_left), hx, fun w hw p hp => ?_⟩
  have h1 : (w, p) ∈ S ↔ (w, p) ∈ S' := hsub ⟨hw.2, hp.2⟩
  rw [← h1]
  exact hS w hw.1 p hp.1

/-- The branch points are kept when the set only changes away from the point. -/
theorem BranchAt.congr {S S' : Set (ℂ × ℂ)} {x : ℂ × ℂ} (h : BranchAt S x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ S') : BranchAt S' x := by
  obtain ⟨N, hN, huniq, hcirc⟩ := h
  obtain ⟨W, hW, hWS⟩ := eventually_iff_exists_mem.1 heq
  refine ⟨N ∩ W, inter_mem hN hW, fun p hp hpN => huniq p ((hWS _ hpN.2).2 hp) hpN.1,
    fun ε hε => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨ρ, hρ, f, P, hPc, hPper, hP, hD⟩ := hcirc (min ε r) (lt_min hε hr)
  refine ⟨ρ, ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, f, P, hPc, hPper, fun θ => ⟨(hP θ).1,
    (hP θ).2.1.trans_le (min_le_left _ _), fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩, hD⟩
  · exact ((hP θ).2.2 p).1 ⟨(hWS _ hp.2.2).2 hp.1, hp.2.1⟩
  · obtain ⟨hpS, hpN⟩ := ((hP θ).2.2 p).2 hp
    have hdist : dist p x.2 < r := by
      rcases hp with rfl | rfl
      · exact (hP θ).2.1.trans_le (min_le_right _ _)
      · exact (hP _).2.1.trans_le (min_le_right _ _)
    have hpW : (x.1 + ρ * Complex.exp (θ * Complex.I), p) ∈ W := by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ hdist
      rw [dist_self_add_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le]
      exact hρ.2.trans_le (min_le_right _ _)
    exact ⟨(hWS _ hpW).1 hpS, hpN, hpW⟩

/-- A homeomorphism over the plane takes sheets back to sheets. -/
theorem SheetAt.preimage {V : Set (ℂ × ℂ)} {x : ℂ × ℂ} {H : Set ℂ} (Θ : (ℂ × ℂ) ≃ₜ (ℂ × ℂ))
    (hfst : ∀ y, (Θ y).1 = y.1) (h : SheetAt V (Θ x) H) : SheetAt (Θ ⁻¹' V) x H := by
  obtain ⟨σ, U, hU, N, hN, hσ, hx, hS⟩ := h
  obtain ⟨U', hU', N', hN', hsub⟩ := exists_prod_subset
    (Θ.continuous.continuousAt.preimage_mem_nhds (prod_mem_nhds hU hN))
  rw [hfst] at hU
  refine ⟨fun w => (Θ.symm (w, σ w)).2, U ∩ U', inter_mem hU hU', N', hN', ?_, ?_,
    fun w hw p hp => ?_⟩
  · exact ((continuous_snd.comp Θ.symm.continuous).comp_continuousOn
      (continuousOn_id.prodMk hσ)).mono (Set.inter_subset_inter_left _ Set.inter_subset_left)
  · show (Θ.symm (x.1, σ x.1)).2 = x.2
    rw [← hfst x, hx, show ((Θ x).1, (Θ x).2) = Θ x from rfl, Θ.symm_apply_apply]
  · obtain ⟨-, hpN⟩ := hsub (Set.mk_mem_prod hw.2 hp)
    have e : Θ (w, p) = (w, (Θ (w, p)).2) := Prod.ext (hfst _) rfl
    rw [Set.mem_preimage, e, hS w hw.1 _ hpN]
    refine and_congr_right fun _ => ⟨fun he => ?_, fun he => ?_⟩
    · show p = (Θ.symm (w, σ w)).2
      rw [← he, ← e, Θ.symm_apply_apply]
    · have h1 : (w, p) = Θ.symm (w, σ w) :=
        Prod.ext (((hfst (Θ.symm (w, σ w))).symm.trans (by rw [Θ.apply_symm_apply]))).symm he
      rw [h1, Θ.apply_symm_apply]

/-- A homeomorphism over the plane that keeps the order of the heights, and the difference of the
fourth coordinates at equal heights, takes branch points back to branch points. -/
theorem BranchAt.preimage {V : Set (ℂ × ℂ)} {x : ℂ × ℂ} (Θ : (ℂ × ℂ) ≃ₜ (ℂ × ℂ))
    (hfst : ∀ y, (Θ y).1 = y.1)
    (hre : ∀ w p p', (Θ (w, p)).2.re ≤ (Θ (w, p')).2.re ↔ p.re ≤ p'.re)
    (him : ∀ w p p', p.re = p'.re → (Θ (w, p)).2.im - (Θ (w, p')).2.im = p.im - p'.im)
    (h : BranchAt V (Θ x)) : BranchAt (Θ ⁻¹' V) x := by
  obtain ⟨N, hN, huniq, hcirc⟩ := h
  refine ⟨Θ ⁻¹' N, Θ.continuous.continuousAt.preimage_mem_nhds hN, fun p hp hpN => ?_,
    fun ε hε => ?_⟩
  · have e : Θ (x.1, p) = ((Θ x).1, (Θ (x.1, p)).2) := Prod.ext ((hfst _).trans (hfst x).symm) rfl
    rw [Set.mem_preimage, e] at hp hpN
    have h1 : Θ (x.1, p) = Θ x := e.trans (Prod.ext rfl (huniq _ hp hpN))
    exact congrArg Prod.snd (Θ.injective h1)
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.1 (Θ.symm.continuous.continuousAt (x := Θ x)) ε hε
  rw [Θ.symm_apply_apply] at hclose
  obtain ⟨ρ, hρ, f, P, hPc, hPper, hP, hneg, hre0, himp⟩ := hcirc (min ε η) (lt_min hε hη)
  simp only [hfst x] at hP
  set c : ℝ → ℂ := fun θ => x.1 + ρ * Complex.exp (θ * Complex.I)
  have hc : ∀ θ, c (θ + 2 * Real.pi) = c θ := fun θ => by
    simp only [c]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcc : Continuous c := by fun_prop
  set Q : ℝ → ℂ := fun θ => (Θ.symm (c θ, P θ)).2
  have hQ : ∀ θ, Θ (c θ, Q θ) = (c θ, P θ) := fun θ => by
    have h1 : ((c θ, Q θ) : ℂ × ℂ) = Θ.symm (c θ, P θ) :=
      Prod.ext ((hfst (Θ.symm (c θ, P θ))).symm.trans (by rw [Θ.apply_symm_apply])).symm rfl
    rw [h1, Θ.apply_symm_apply]
  have hkey : ∀ θ, (c θ, Q (θ + 2 * Real.pi)) = Θ.symm (c θ, P (θ + 2 * Real.pi)) := fun θ => by
    rw [← hc θ, ← hQ (θ + 2 * Real.pi), Θ.symm_apply_apply]
  refine ⟨ρ, ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, f, Q,
    continuous_snd.comp (Θ.symm.continuous.comp (hcc.prodMk hPc)), fun θ => ?_,
    fun θ => ⟨fun he => ?_, ?_, fun p => ?_⟩, fun θ hθ => ?_, ?_, ?_⟩
  · have h4 : c (θ + 4 * Real.pi) = c θ := by
      rw [show θ + 4 * Real.pi = θ + 2 * Real.pi + 2 * Real.pi by ring, hc, hc]
    simp only [Q, h4, hPper θ]
  · refine (hP θ).1 ?_
    have h1 := hQ (θ + 2 * Real.pi)
    rw [hc θ, ← he, hQ θ] at h1
    exact congrArg Prod.snd h1
  · have hd : dist (c θ, P θ) (Θ x) < η := by
      rw [Prod.dist_eq, hfst x]
      refine max_lt ?_ ((hP θ).2.1.trans_le (min_le_right _ _))
      simp only [c]
      rw [dist_self_add_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le]
      exact hρ.2.trans_le (min_le_right _ _)
    exact lt_of_le_of_lt (le_max_right _ _) ((Prod.dist_eq).symm.trans_lt (hclose hd))
  · change ((c θ, p) ∈ Θ ⁻¹' V ∧ (c θ, p) ∈ Θ ⁻¹' N) ↔ _
    rw [Set.mem_preimage, Set.mem_preimage,
      show Θ (c θ, p) = (c θ, (Θ (c θ, p)).2) from Prod.ext (hfst _) rfl, (hP θ).2.2]
    have key : ∀ u, (Θ (c θ, p)).2 = u ↔ p = (Θ.symm (c θ, u)).2 := fun u => by
      constructor <;> intro he
      · rw [← he, show ((c θ, (Θ (c θ, p)).2) : ℂ × ℂ) = Θ (c θ, p) from
          Prod.ext (hfst (c θ, p)).symm rfl, Θ.symm_apply_apply]
      · have h1 : ((c θ, p) : ℂ × ℂ) = Θ.symm (c θ, u) :=
          Prod.ext ((hfst (Θ.symm (c θ, u))).symm.trans (by rw [Θ.apply_symm_apply])).symm he
        rw [h1, Θ.apply_symm_apply]
    refine or_congr (key _) ((key _).trans ?_)
    rw [← hkey θ]
  · have h1 := hneg θ hθ
    rw [Complex.sub_re, sub_nonpos] at h1 ⊢
    refine (hre (c θ) _ _).1 ?_
    rw [hQ, hkey θ, Θ.apply_symm_apply]
    exact h1
  · rw [Complex.sub_re, sub_eq_zero] at hre0 ⊢
    have e1 : (Θ (c f, Q f)).2.re = (Θ (c f, Q (f + 2 * Real.pi))).2.re := by
      rw [hQ, hkey f, Θ.apply_symm_apply]
      exact hre0
    exact le_antisymm ((hre _ _ _).1 e1.le) ((hre _ _ _).1 e1.ge)
  · have e1 : (Θ (c f, Q f)).2.re = (Θ (c f, Q (f + 2 * Real.pi))).2.re := by
      rw [hQ, hkey f, Θ.apply_symm_apply]
      rwa [Complex.sub_re, sub_eq_zero] at hre0
    have e := him (c f) _ _ (le_antisymm ((hre _ _ _).1 e1.le) ((hre _ _ _).1 e1.ge))
    rw [hQ, hkey f, Θ.apply_symm_apply] at e
    rw [Complex.sub_im] at himp ⊢
    linarith

/-- The shear by a continuous function, with its inverse, as a homeomorphism. -/
def shearHomeomorph (hφ : Continuous φ) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun := shear φ
  invFun := shear (-φ)
  left_inv := shear_neg_shear
  right_inv := shear_shear_neg
  continuous_toFun := continuous_shear hφ
  continuous_invFun := continuous_shear hφ.neg

theorem image_shear_eq_preimage (S : Set (ℂ × ℂ)) :
    shear φ '' S = shear (-φ) ⁻¹' S :=
  Set.ext fun _ => mem_image_shear

/-- A shear takes sheets to sheets. -/
theorem SheetAt.shear {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} {H : Set ℂ} (h : SheetAt S x H)
    (hφ : Continuous φ) : SheetAt (shear φ '' S) (shear φ x) H := by
  rw [image_shear_eq_preimage]
  exact SheetAt.preimage (shearHomeomorph hφ).symm (fun _ => rfl)
    (by rwa [show (shearHomeomorph hφ).symm (Filling.shear φ x) = x from shear_neg_shear x])

/-- A shear takes branch points to branch points. -/
theorem BranchAt.shear {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} (h : BranchAt S x) (hφ : Continuous φ) :
    BranchAt (shear φ '' S) (shear φ x) := by
  rw [image_shear_eq_preimage]
  refine BranchAt.preimage (shearHomeomorph hφ).symm (fun _ => rfl) (fun w p p' => ?_)
    (fun w p p' he => ?_)
    (by rwa [show (shearHomeomorph hφ).symm (Filling.shear φ x) = x from shear_neg_shear x])
  · simp [shearHomeomorph]
  · have hd : drop (w, p) = drop (w, p') := ext3 (by simp) (by simp) (by simpa using he)
    simp [shearHomeomorph, hd]

/-- Two sheets on closed parts of the plane that cover it and agree on the common part make one
sheet. -/
theorem SheetAt.union {S S' : Set (ℂ × ℂ)} {x : ℂ × ℂ} {H H' : Set ℂ} (h : SheetAt S x H)
    (h' : SheetAt S' x H') (hH : IsClosed H) (hH' : IsClosed H')
    (hcov : ∀ᶠ w in 𝓝 x.1, w ∈ H ∪ H')
    (hagree : ∀ᶠ y in 𝓝 x, y.1 ∈ H ∩ H' → (y ∈ S ↔ y ∈ S')) :
    SheetAt (S ∪ S') x Set.univ := by
  classical
  obtain ⟨σ, U, hU, N, hN, hσ, hx, hS⟩ := h
  obtain ⟨σ', U', hU', N', hN', hσ', hx', hS'⟩ := h'
  obtain ⟨U₀, hU₀, N₀, hN₀, hag⟩ := exists_prod_subset hagree
  set M := N ∩ N' ∩ N₀ with hMdef
  have hM : M ∈ 𝓝 x.2 := inter_mem (inter_mem hN hN') hN₀
  -- where the functions stay in `M`
  have hmaps : ∀ (τ : ℂ → ℂ) (V : Set ℂ) (K : Set ℂ), V ∈ 𝓝 x.1 → ContinuousOn τ (V ∩ K) →
      τ x.1 = x.2 → IsClosed K → ∀ᶠ w in 𝓝 x.1, w ∈ K → τ w ∈ M := by
    intro τ V K hV hτ hτx hK
    by_cases hxK : x.1 ∈ K
    · have h1 := (hτ _ ⟨mem_of_mem_nhds hV, hxK⟩).preimage_mem_nhdsWithin (hτx ▸ hM)
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at h1
      obtain ⟨W, hW, hWsub⟩ := h1
      filter_upwards [hW, hV] with w hwW hwV hwK using hWsub ⟨hwW, hwV, hwK⟩
    · filter_upwards [hK.isOpen_compl.mem_nhds hxK] with w hw hwK using absurd hwK hw
  obtain ⟨V, hVall, hVopen, hVx⟩ := eventually_nhds_iff.1
    ((hmaps σ U H hU hσ hx hH).and <| (hmaps σ' U' H' hU' hσ' hx' hH').and <| hcov.and <|
      (Filter.eventually_mem_set.2 hU).and <| (Filter.eventually_mem_set.2 hU').and
        (Filter.eventually_mem_set.2 hU₀))
  refine ⟨fun w => if w ∈ H then σ w else σ' w, V, hVopen.mem_nhds hVx, M, hM, ?_, ?_,
    fun w hw p hp => ?_⟩
  · -- the two functions agree on the common part
    have hcommon : ∀ w ∈ V, w ∈ H → w ∈ H' → σ w = σ' w := fun w hw h1 h2 => by
      obtain ⟨g1, -, -, g3, g4, g5⟩ := hVall w hw
      have m1 := g1 h1
      have h6 := (hS w g3 _ m1.1.1).2 ⟨h1, rfl⟩
      have h7 : (w, σ w) ∈ S ↔ (w, σ w) ∈ S' := hag (Set.mk_mem_prod g5 m1.2) ⟨h1, h2⟩
      exact ((hS' w g4 _ m1.1.2).1 (h7.1 h6)).2
    rw [Set.inter_univ]
    have h1 : ContinuousOn (fun w => if w ∈ H then σ w else σ' w) (V ∩ H) :=
      (hσ.mono fun w hw => ⟨(hVall w hw.1).2.2.2.1, hw.2⟩).congr fun w hw => if_pos hw.2
    have h2 : ContinuousOn (fun w => if w ∈ H then σ w else σ' w) (V ∩ H') :=
      (hσ'.mono fun w hw => ⟨(hVall w hw.1).2.2.2.2.1, hw.2⟩).congr fun w hw => by
        split_ifs with hwH
        · exact hcommon w hw.1 hwH hw.2
        · rfl
    intro w hw
    refine ((?_ : ContinuousWithinAt _ (V ∩ H ∪ V ∩ H') w)).mono fun y hy => ?_
    · refine continuousWithinAt_union.2 ⟨?_, ?_⟩
      · by_cases hwH : w ∈ H
        · exact h1 w ⟨hw, hwH⟩
        · exact continuousWithinAt_of_notMem_closure fun hc =>
            hwH (hH.closure_subset ((closure_mono Set.inter_subset_right) hc))
      · by_cases hwH : w ∈ H'
        · exact h2 w ⟨hw, hwH⟩
        · exact continuousWithinAt_of_notMem_closure fun hc =>
            hwH (hH'.closure_subset ((closure_mono Set.inter_subset_right) hc))
    · exact ((hVall y hy).2.2.1).imp (fun h' => ⟨hy, h'⟩) fun h' => ⟨hy, h'⟩
  · show (if x.1 ∈ H then σ x.1 else σ' x.1) = x.2
    split_ifs
    · exact hx
    · exact hx'
  · obtain ⟨g1, g2, gc, g3, g4, g5⟩ := hVall w hw
    simp only [Set.mem_univ, true_and, Set.mem_union, hS w g3 p hp.1.1, hS' w g4 p hp.1.2]
    constructor
    · rintro (⟨hH1, rfl⟩ | ⟨hH2, rfl⟩)
      · rw [if_pos hH1]
      · by_cases hwH : w ∈ H
        · rw [if_pos hwH]
          have m := g2 hH2
          have h6 : (w, σ' w) ∈ S' := (hS' w g4 _ m.1.2).2 ⟨hH2, rfl⟩
          have h7 : (w, σ' w) ∈ S ↔ (w, σ' w) ∈ S' := hag (Set.mk_mem_prod g5 m.2) ⟨hwH, hH2⟩
          exact ((hS w g3 _ m.1.1).1 (h7.2 h6)).2
        · rw [if_neg hwH]
    · intro hp'
      by_cases hwH : w ∈ H
      · exact Or.inl ⟨hwH, hp'.trans (if_pos hwH)⟩
      · exact Or.inr ⟨gc.resolve_left hwH, hp'.trans (if_neg hwH)⟩

end Knot.Filling
