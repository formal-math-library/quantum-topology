/-
A map to the circle made of a cut-off function and the integers that jump across curves.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Real

/-!
# Cut-off maps

On an open piece of a space let a product of powers of maps to the circle have a logarithm.  Less
the principal logarithms it is an integer off the curves where the maps are `-1`, jumping there by
the exponents.  Times a cut-off function that is zero near the curves, and zero or one outside a
closed set of the piece and a set of punctures, it gives a map to the circle of the space less the
punctures.  Its degree is zero along loops in the piece and along curves where the cut-off is
zero, and along a curve that leaves the piece where the cut-off is one and crosses one of the
curves once it is the exponent times the sign of the crossing.

## Main results

* `FloerAnalysis.GenusDetection.exists_cutOffMap`
-/

open Set Filter Function Topology
open scoped Real

noncomputable section

namespace FloerAnalysis.GenusDetection

/-- Off `-1` the angle is continuous. -/
private theorem continuousAt_arg_coe {z : Circle} (hz : z ≠ -1) :
    ContinuousAt (fun w : Circle => Complex.arg (w : ℂ)) z := by
  refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, ?_⟩)).comp
    continuous_subtype_val.continuousAt
  · exact hz (by rw [← Circle.exp_arg z, h]; ext; simp)
  · exact Circle.coe_ne_zero z

/-- Near `-1` from the side where the imaginary part has the sign of `-ε` the angle tends to
`-ε π`. -/
private theorem tendsto_arg_of_sign {α : Type*} {l : Filter α} {f : α → Circle}
    (hf : Tendsto f l (𝓝 (-1))) {ε : ℤˣ}
    (hs : ∀ᶠ a in l, ((ε : ℤ) : ℝ) * (f a : ℂ).im < 0) :
    Tendsto (fun a => Complex.arg (f a : ℂ)) l (𝓝 (-((ε : ℤ) : ℝ) * π)) := by
  have h1 : Tendsto (fun a => (f a : ℂ)) l (𝓝 (-1)) := by
    have := (continuous_subtype_val.tendsto (-1 : Circle)).comp hf
    rwa [show ((-1 : Circle) : ℂ) = -1 by simp] at this
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp)
      (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨h1, hs.mono fun a ha => by simpa using ha⟩)
    simpa [comp_def] using this
  · have := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1) (by simp)
      (by simp)).comp (tendsto_nhdsWithin_iff.2
        ⟨h1, hs.mono fun a ha => le_of_lt (by simpa using ha)⟩)
    simpa [comp_def] using this

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {κ : Type*} [Fintype κ]

/-- The integer part of the logarithm `ℓ` of the product of the powers `e` of the maps `u`. -/
private def turnCount (ι : S → X) (u : κ → C(X, Circle)) (e : κ → ℤ) (ℓ : S → ℝ) (p : S) : ℝ :=
  (ℓ p - ∑ k, (e k : ℝ) * Complex.arg (u k (ι p) : ℂ)) / (2 * π)

/-- **The cut-off map.** -/
theorem exists_cutOffMap {ι : S → X} (hι : IsOpenEmbedding ι) (u : κ → C(X, Circle)) (e : κ → ℤ)
    (ℓ : C(S, ℝ)) (hℓ : ∀ p, Circle.exp (ℓ p) = ∏ k, u k (ι p) ^ e k) (χ : C(S, ℝ))
    (hχ : ∀ k p, u k (ι p) = -1 → ∀ᶠ q in 𝓝 p, χ q = 0) {T Q : Set X} (hT : IsClosed T)
    (hTχ : ∀ p, χ p ≠ 0 → χ p ≠ 1 → ι p ∈ T) (hTQ : T ⊆ range ι ∪ Q) :
    ∃ Z : C(↥Qᶜ, Circle),
      (∀ γ : C(Circle, ↥Qᶜ), (∀ t, (γ t : X) ∈ range ι) → Circle.degree (Z.comp γ) = 0) ∧
      (∀ γ : C(Circle, ↥Qᶜ), (∀ t p, ι p = γ t → χ p = 0) → Circle.degree (Z.comp γ) = 0) ∧
      ∀ (γ : C(Circle, ↥Qᶜ)) (k : κ) (a : ℝ) (ε : ℤˣ) (T₁ : Set X), IsClosed T₁ →
        T₁ ⊆ range ι → (∀ t p, ι p = γ t → χ p ≠ 1 → ι p ∈ T₁) →
        (γ (Circle.exp a) : X) ∈ range ι → u k (γ (Circle.exp a)) = -1 →
        (∀ t p j, ι p = γ t → u j (ι p) = -1 → j = k ∧ t = Circle.exp a) →
        (∀ᶠ w in 𝓝[≠] a, ((ε : ℤ) : ℝ) * (w - a) * (u k (γ (Circle.exp w)) : ℂ).im < 0) →
        Circle.degree (Z.comp γ) = ε * e k := by
  classical
  set c := turnCount ι u e ℓ with hc_def
  -- the integer is an integer, continuous off the curves
  have hint : ∀ p, Circle.exp (2 * π * c p) = 1 := fun p => by
    simp only [c, turnCount, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_sub, hℓ]
    rw [div_eq_one, eq_comm]
    induction (Finset.univ : Finset κ) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, Circle.exp_add, Circle.exp_intCast_mul,
        Circle.exp_arg, ih]
  have hcc : ∀ p, (∀ k, u k (ι p) ≠ -1) → ContinuousAt c p := fun p hp =>
    (ℓ.continuous.continuousAt.sub (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul
      ((continuousAt_arg_coe (hp k)).comp
        (f := fun q => u k (ι q)) ((u k).continuous.comp hι.continuous).continuousAt).tendsto
      )).div_const _
  set g : S → ℝ := fun p => 2 * π * (c p * χ p) with hg_def
  have hg : Continuous g := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : ∃ k, u k (ι p) = -1
    · obtain ⟨k, hk⟩ := hp
      exact (continuousAt_const (y := (0 : ℝ))).congr
        ((hχ k p hk).mono fun q hq => by simp [g, hq])
    · push Not at hp
      exact continuousAt_const.mul ((hcc p hp).mul χ.continuous.continuousAt)
  have hone : ∀ p, χ p = 0 ∨ χ p = 1 → Circle.exp (g p) = 1 := fun p hp => by
    rcases hp with hp | hp
    · simp [g, hp]
    · simpa [g, hp] using hint p
  set Z₀ : X → Circle := extend ι (fun p => Circle.exp (g p)) 1 with hZ₀
  have hin : ∀ p, Z₀ (ι p) = Circle.exp (g p) := hι.injective.extend_apply _ _
  have hoff : ∀ x ∉ T, Z₀ x = 1 := fun x hx => by
    by_cases hr : ∃ p, ι p = x
    · obtain ⟨p, rfl⟩ := hr
      rw [hin, hone p (by by_contra! h; exact hx (hTχ p h.1 h.2))]
    · exact extend_apply' _ _ _ hr
  have hZc : ∀ x ∈ Qᶜ, ContinuousAt Z₀ x := fun x hx => by
    by_cases hr : x ∈ range ι
    · obtain ⟨p, rfl⟩ := hr
      exact hι.continuousAt_iff.1 ((Circle.exp.continuous.comp hg).continuousAt.congr
        (Eventually.of_forall fun q => (hin q).symm))
    · exact continuousAt_const.congr (eventually_of_mem
        (hT.isOpen_compl.mem_nhds fun h => (hTQ h).elim hr hx) fun y hy => (hoff y hy).symm)
  let Z : C(↥Qᶜ, Circle) := ⟨fun x => Z₀ x, continuous_iff_continuousAt.2 fun x =>
    (hZc x x.2).comp continuous_subtype_val.continuousAt⟩
  refine ⟨Z, fun γ hγ => ?_, fun γ hγ => ?_, ?_⟩
  · choose p hp using hγ
    have hpc : Continuous p := hι.isInducing.continuous_iff.2 (by
      rw [show ι ∘ p = fun t => (γ t : X) from funext hp]
      exact continuous_subtype_val.comp γ.continuous)
    refine Bruschlinsky.isNull_iff_degree_eq_zero.1 ⟨⟨g ∘ p, hg.comp hpc⟩, fun t => ?_⟩
    show Z₀ _ = Circle.exp (g (p t))
    rw [← hp, hin]
  · refine Bruschlinsky.isNull_iff_degree_eq_zero.1 ⟨0, fun t => ?_⟩
    show Z₀ _ = _
    rw [ContinuousMap.zero_apply, Circle.exp_zero]
    by_cases hr : ∃ p, ι p = γ t
    · obtain ⟨p, hp⟩ := hr
      rw [← hp, hin, hone p (Or.inl (hγ t p hp))]
    · exact extend_apply' _ _ _ hr
  intro γ k a ε T₁ hT₁ hT₁ι hT₁χ ha hak huniq hsign
  set δ : ℝ → X := fun w => γ (Circle.exp w) with hδ_def
  have hδ : Continuous δ := continuous_subtype_val.comp (γ.continuous.comp Circle.exp.continuous)
  -- the lift between two passages through the crossing
  set f₀ : X → ℝ := extend ι (fun p => 2 * π * (c p * (χ p - 1))) 0 with hf₀
  have hfin : ∀ p, f₀ (ι p) = 2 * π * (c p * (χ p - 1)) := hι.injective.extend_apply _ _
  have hlift : ∀ w ∈ Ioo a (a + 2 * π), Circle.exp (f₀ (δ w)) = Z₀ (δ w) := fun w _ => by
    by_cases hr : ∃ p, ι p = δ w
    · obtain ⟨p, hp⟩ := hr
      rw [← hp, hfin, hin, mul_sub, mul_one, mul_sub, Circle.exp_sub, hint, div_one]
    · rw [hf₀, hZ₀, extend_apply' _ _ _ hr, extend_apply' _ _ _ hr, Pi.zero_apply, Pi.one_apply,
        Circle.exp_zero]
  have hne : ∀ w ∈ Ioo a (a + 2 * π), Circle.exp w ≠ Circle.exp a := fun w hw h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h0 : (0 : ℝ) < m := by nlinarith [hw.1, Real.two_pi_pos]
    have h1 : (m : ℝ) < 1 := by nlinarith [hw.2, Real.two_pi_pos]
    norm_cast at h0 h1
    omega
  have hfc : ContinuousOn (fun w => f₀ (δ w)) (Ioo a (a + 2 * π)) := fun w hw => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hr : δ w ∈ range ι
    · obtain ⟨p, hp⟩ := hr
      refine ContinuousAt.comp (g := f₀) ?_ hδ.continuousAt
      rw [← hp]
      refine hι.continuousAt_iff.1 ((continuousAt_const.mul ((hcc p fun j hj => ?_).mul
        (χ.continuous.continuousAt.sub continuousAt_const))).congr
          (Eventually.of_forall fun q => (hfin q).symm))
      exact hne w hw (huniq _ p j hp hj).2
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(hδ.continuousAt.preimage_mem_nhds
        (hT₁.isOpen_compl.mem_nhds fun h => hr (hT₁ι h)))] with v hv
      by_cases hr' : ∃ p, ι p = δ v
      · obtain ⟨p, hp⟩ := hr'
        have : χ p = 1 := by_contra fun h => hv (hp ▸ hT₁χ _ p hp h)
        rw [← hp, hfin, this, sub_self, mul_zero, mul_zero]
      · simp only [f₀]
        rw [extend_apply' _ _ _ hr', Pi.zero_apply]
  obtain ⟨G, hG⟩ := Circle.exists_lift (Z.comp γ)
  have : PreconnectedSpace (Ioo a (a + 2 * π)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have : Nonempty (Ioo a (a + 2 * π)) :=
    (nonempty_Ioo.2 (by linarith [Real.two_pi_pos])).to_subtype
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Ioo a (a + 2 * π))
    (F := fun w => G w) (G := fun w => f₀ (δ w)) (G.continuous.comp continuous_subtype_val)
    hfc.domRestrict fun w => by rw [hG, hlift w w.2]; rfl
  -- the two limits at the crossing
  obtain ⟨p₀, hp₀⟩ := ha
  have : Nonempty S := ⟨p₀⟩
  set ι' := hι.toOpenPartialHomeomorph ι with hι'
  have hsymm : Tendsto (fun w => ι'.symm (δ w)) (𝓝 a) (𝓝 p₀) := by
    have h := (ι'.continuousAt_symm (x := δ a) (by simp [ι', δ, ← hp₀])).tendsto.comp
      hδ.continuousAt.tendsto
    rwa [show ι'.symm (δ a) = p₀ by
      rw [show δ a = ι p₀ from hp₀.symm]; exact ι'.left_inv (by simp [ι'])] at h
  have hrange : ∀ᶠ w in 𝓝 a, δ w ∈ range ι :=
    hδ.continuousAt.eventually_mem (hι.isOpen_range.mem_nhds ⟨p₀, hp₀⟩)
  set rest : ℝ := ℓ p₀ - ∑ j ∈ Finset.univ.erase k, (e j : ℝ) * Complex.arg (u j (ι p₀) : ℂ)
  have hlim : ∀ (l : Filter ℝ) (η : ℤˣ), l ≤ 𝓝[≠] a →
      (∀ᶠ w in l, ((η : ℤ) : ℝ) * (u k (δ w) : ℂ).im < 0) →
      Tendsto (fun w => f₀ (δ w)) l (𝓝 ((e k : ℝ) * (-((η : ℤ) : ℝ) * π) - rest)) := by
    intro l η hl hη
    have hl' : l ≤ 𝓝 a := hl.trans nhdsWithin_le_nhds
    have hk : Tendsto (fun w => Complex.arg (u k (δ w) : ℂ)) l (𝓝 (-((η : ℤ) : ℝ) * π)) := by
      refine tendsto_arg_of_sign ?_ hη
      have := ((u k).continuous.comp hδ).continuousAt (x := a) |>.tendsto.mono_left hl'
      rwa [show (u k ∘ δ) a = -1 from hak] at this
    have hrest : Tendsto (fun w => ℓ (ι'.symm (δ w)) -
        ∑ j ∈ Finset.univ.erase k, (e j : ℝ) * Complex.arg (u j (δ w) : ℂ)) l (𝓝 rest) := by
      refine ((ℓ.continuous.tendsto p₀).comp (hsymm.mono_left hl')).sub
        (tendsto_finsetSum _ fun j hj => tendsto_const_nhds.mul ?_)
      have hj' : u j (ι p₀) ≠ -1 := fun h =>
        (Finset.mem_erase.1 hj).1 (huniq (Circle.exp a) p₀ j hp₀ h).1
      have := ((continuousAt_arg_coe hj').comp_of_eq ((u j).continuous.comp hδ).continuousAt
        (show u j (δ a) = u j (ι p₀) by rw [hp₀])).tendsto.mono_left hl'
      simpa [Function.comp_def, hp₀, δ] using this
    refine ((tendsto_const_nhds.mul hk).sub hrest).congr' ?_
    filter_upwards [hrange.filter_mono hl', ((hsymm.eventually (hχ k p₀ (hp₀ ▸ hak))).filter_mono
      hl')] with w ⟨p, hp⟩ hχw
    have hpw : ι'.symm (δ w) = p := by rw [← hp]; exact ι'.left_inv (by simp [ι'])
    rw [hpw] at hχw ⊢
    rw [← hp, hfin, hχw, zero_sub, mul_neg_one, mul_neg]
    simp only [c, turnCount, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    ring
  have hright := hlim (𝓝[>] a) ε (nhdsGT_le_nhdsNE a) (by
    filter_upwards [nhdsGT_le_nhdsNE a hsign, self_mem_nhdsWithin] with w hw (h : a < w)
    rw [mul_right_comm] at hw
    exact neg_of_mul_neg_left hw (sub_pos.2 h).le)
  have hleft := hlim (𝓝[<] a) (-ε) (nhdsLT_le_nhdsNE a) (by
    filter_upwards [nhdsLT_le_nhdsNE a hsign, self_mem_nhdsWithin] with w hw (h : w < a)
    rw [mul_right_comm] at hw
    have := pos_of_mul_neg_left hw (sub_neg.2 h).le
    simpa using this)
  have hpi := Real.two_pi_pos
  have hG0 : G a = (e k : ℝ) * (-((ε : ℤ) : ℝ) * π) - rest + m * (2 * π) :=
    tendsto_nhds_unique (G.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hright.add_const _).congr' (by
        filter_upwards [Ioo_mem_nhdsGT (show a < a + 2 * π by linarith)] with w hw
        exact (hm ⟨w, hw⟩).symm))
  have hG1 : G (a + 2 * π) =
      (e k : ℝ) * (-(((-ε : ℤˣ) : ℤ) : ℝ) * π) - rest + m * (2 * π) := by
    have hshift : Tendsto (fun w : ℝ => w - 2 * π) (𝓝[<] (a + 2 * π)) (𝓝[<] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.sub continuous_const).tendsto' (a + 2 * π) a (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w (hw : w < a + 2 * π)
        show w - 2 * π < a
        linarith
    refine tendsto_nhds_unique (G.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((hleft.comp hshift).add_const _).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show a < a + 2 * π by linarith)] with w hw
    rw [hm ⟨w, hw⟩]
    simp only [comp_apply, δ, Circle.periodic_exp.sub_eq]
  refine Circle.degree_eq_of_lift G.continuous hG (t := a) ?_
  rw [hG0, hG1]
  push_cast [Units.val_neg]
  ring

end FloerAnalysis.GenusDetection

end
