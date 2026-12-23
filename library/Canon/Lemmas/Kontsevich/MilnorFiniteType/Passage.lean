/-
Triviality near a strand passes through the double points of a singular string link.
-/
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Generation
import Canon.Lemmas.Kontsevich.MilnorFiniteType.PassageModel
import Canon.Lemmas.Kontsevich.MilnorFiniteType.PushedSpace
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Values
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Germ.Basic

/-!
# Passing a double point

At a double point each of the two branches has a chart in which it is the axis, the common normal
is the real direction, and every small push moves it by a real shift. In this chart the circles
around the branch before and after the double point are conjugate, in the space around each small
push, by a fixed band on the side that the other branch leaves free. A cocycle on the space
around the singular string link that does not tell such conjugate loops apart is therefore
trivial just after the double point if it is trivial just before.

## Main results

* `TangleB.SingularStringLink.IsPushData.exists_branchChart`: the chart of a branch.
* `TangleB.SingularStringLink.IsPushData.exists_passage`: circles and bands at a double point.
* `VanKampen.isCocycleOn_germ`: cocycles on spaces that eventually contain the compact parts of
  a space give a cocycle with values in germs on this space.
* `TangleB.SingularStringLink.ResolvedValues.isTrivialNear_passage`: passing a double point.
-/

open Set Filter FundamentalGroup
open scoped Topology unitInterval

noncomputable section

namespace VanKampen

/-- Cocycles on spaces that eventually contain every compact part of a set give a cocycle on
this set, with values in germs. -/
theorem isCocycleOn_germ {E W H : Type*} [TopologicalSpace E] [Group H] {l : Filter W}
    {X : Set E} {Y : W → Set E} {F : W → ∀ a b : E, Path a b → H}
    (hF : ∀ w, IsCocycleOn (Y w) (F w))
    (hY : ∀ C, IsCompact C → C ⊆ X → ∀ᶠ w in l, C ⊆ Y w) :
    IsCocycleOn X fun a b q => ((fun w => F w a b q : W → H) : Germ l H) := by
  refine ⟨fun q r hq hr => Germ.coe_eq.2 ?_, fun q r hq hr h => Germ.coe_eq.2 ?_⟩
  · filter_upwards [hY _ (isCompact_range q.continuous) (range_subset_iff.2 hq),
      hY _ (isCompact_range r.continuous) (range_subset_iff.2 hr)] with w h1 h2
    exact (hF w).1 q r (range_subset_iff.1 h1) (range_subset_iff.1 h2)
  · obtain ⟨G⟩ := h
    have hc : Continuous fun x => (G x : E) := continuous_subtype_val.comp G.continuous
    filter_upwards [hY _ (isCompact_range hc) (range_subset_iff.2 fun x => (G x).2)] with w hw
    have hm : ∀ x, (G x : E) ∈ Y w := fun x => hw (mem_range_self x)
    have hq' : ∀ t, q t ∈ Y w := fun t => by simpa using hm (0, t)
    have hr' : ∀ t, r t ∈ Y w := fun t => by simpa using hm (1, t)
    exact (hF w).2 q r hq' hr' ⟨{
      toFun := fun x => ⟨(G x : E), hm x⟩
      continuous_toFun := hc.subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp)
      prop' := fun s t ht => Subtype.ext (by rcases ht with rfl | rfl <;> simp) }⟩

variable {H : Type*} [Group H] {Ω : Set (ℝ × ℂ)} {Φ : ∀ a b : ℝ × ℂ, Path a b → H}

/-- A cocycle trivial on one circle of a punctured tube is trivial on all loops of the tube. -/
theorem IsCocycleOn.eq_one_of_tubeCircle (h : IsCocycleOn Ω Φ) {S : Set ℝ} (hS : Convex ℝ S)
    {r : ℝ} (hΩ : puncturedTube S r ⊆ Ω) {q₀ : ℝ × ℂ} (hq₀ : q₀ ∈ puncturedTube S r)
    (h1 : Φ _ _ (tubeCircle q₀) = 1) {a : ℝ × ℂ} (γ : Path a a)
    (hγ : ∀ t, γ t ∈ puncturedTube S r) : Φ _ _ γ = 1 := by
  have ha : a ∈ puncturedTube S r := by simpa using hγ 0
  have hr : 0 < r := (norm_nonneg _).trans_lt ha.2.2
  obtain ⟨x, hx, hxe⟩ := exists_tubeLog ha
  obtain ⟨y, hy, hye⟩ := exists_tubeLog hq₀
  have hP : ∀ u, (tubeSeg x y).cast hxe.symm hye.symm u ∈ puncturedTube S r := fun u => by
    rw [Path.cast_coe, tubeSeg_apply]
    exact tubeExp_mem hr ((convex_tubeLog hS).lineMap_mem hx hy u.2)
  have hconj := h.tubeCircle_eq_conj hS hΩ _ hP
  simp only [h1, mul_one, mul_inv_cancel] at hconj
  have hpow := h.loop_mem_zpowers_tubeCircle hS hΩ γ hγ
  simpa [hconj, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] using hpow

end VanKampen

namespace TangleB

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ} {K : SingularStringLink p k} {ρ c : ℝ}
  {φ : Fin k → ℝ → ℝ}

/-- The multiple of the common normal at the `j`-th double point by which the push with parameter
`u` moves the point `t` of the branch `b`. -/
def branchShift {k : ℕ} (c : ℝ) (φ : Fin k → ℝ → ℝ) (u : Fin k → ℝ) (j : Fin k) (b : Bool) (t : ℝ) : ℝ :=
  if b then c * (u j / (1 + u j ^ 2)) * φ j t else 0

/-- Near a double point the push of a branch is its shift along the common normal. -/
theorem IsPushData.push_branch_eq (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (j : Fin k) (b : Bool)
    {t : ℝ} (ht : |t - (K.branch j b).2| < ρ) :
    K.push c φ u (K.branch j b).1 t =
      K.strand (K.branch j b).1 t + branchShift c φ u j b t • K.normal j := by
  cases b
  · simp [branchShift, hD.push_eq_of_near_false u j ht]
  · simp [branchShift, hD.push_eq_of_near u j ht]

/-- Translates along the common normal of the two branches meet only over the double point. -/
theorem IsPushData.eq_of_add_normal_eq (hD : K.IsPushData ρ c φ) (j : Fin k) (b : Bool)
    {t s x y : ℝ} (ht : |t - (K.branch j b).2| < ρ) (hs : |s - (K.branch j !b).2| < ρ)
    (h : K.strand (K.branch j b).1 t + x • K.normal j =
      K.strand (K.branch j !b).1 s + y • K.normal j) :
    t = (K.branch j b).2 ∧ s = (K.branch j !b).2 ∧ x = y := by
  have hmeet : ∀ b : Bool, K.strand (K.branch j b).1 (K.branch j b).2 =
      K.strand (K.branch j !b).1 (K.branch j !b).2 := fun b =>
    (K.strand_eq_iff (K.branch j b) (K.branch j !b) (Ioo_subset_Icc_self (K.branch_mem j b))
      (Ioo_subset_Icc_self (K.branch_mem j !b))).2 (Or.inr ⟨j, b, rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ : t = (K.branch j b).2 ∧ s = (K.branch j !b).2 := by
    cases b
    · refine (hD.unique j s t (y - x) hs ht ?_).symm
      rw [sub_smul, ← add_sub_assoc, sub_eq_iff_eq_add]
      exact h.symm
    · refine hD.unique j t s (x - y) ht hs ?_
      rw [sub_smul, ← add_sub_assoc, sub_eq_iff_eq_add]
      exact h
  rw [hmeet b, add_right_inj] at h
  exact ⟨rfl, rfl, smul_left_injective ℝ (K.normal_ne_zero j) h⟩

/-- **The chart of a branch.** Near a double point a branch is the axis of a chart in which a
translation along the common normal is a real translation of the second coordinate. -/
theorem IsPushData.exists_branchChart (hD : K.IsPushData ρ c φ) (j : Fin k) (b : Bool) :
    ∃ (h : ℝ × ℂ ≃ₜ ℝ × ℝ × ℝ) (f : ℝ → ℝ) (T : C(ℝ, ℝ)) (η : ℝ),
      0 < η ∧ η < ρ ∧
      StrictMonoOn f (Icc ((K.branch j b).2 - η) ((K.branch j b).2 + η)) ∧
      (∀ s, T s ∈ Icc ((K.branch j b).2 - η) ((K.branch j b).2 + η)) ∧
      (∀ t ∈ Icc ((K.branch j b).2 - η) ((K.branch j b).2 + η),
        T (f t) = t ∧ h (f t, 0) = K.strand (K.branch j b).1 t) ∧
      (∀ s ∈ Icc (f ((K.branch j b).2 - η)) (f ((K.branch j b).2 + η)), f (T s) = s) ∧
      ∀ (s x : ℝ), h (s, (x : ℂ)) = h (s, 0) + x • K.normal j := by
  set t₀ := (K.branch j b).2 with ht₀
  set γ := K.strand (K.branch j b).1 with hγ
  have hn := dotL_self_ne_zero (K.normal_ne_zero j)
  have hv : dotL (K.vel j b) (K.vel j b) ≠ 0 := dotL_self_ne_zero
    (K.strand_deriv_ne_zero _ _ (Ioo_subset_Icc_self (K.branch_mem j b)))
  have hnv : dotL (K.normal j) (K.vel j b) = 0 := by
    cases b
    · exact dotL_cross_right _ _
    · exact dotL_cross_left _ _
  have hvn : dotL (K.vel j b) (K.normal j) = 0 := by
    rw [dotL_apply] at hnv ⊢
    linarith
  have hw : dotL (cross (K.normal j) (K.vel j b)) (cross (K.normal j) (K.vel j b)) ≠ 0 := by
    have hLag : dotL (cross (K.normal j) (K.vel j b)) (cross (K.normal j) (K.vel j b)) =
        dotL (K.normal j) (K.normal j) * dotL (K.vel j b) (K.vel j b) -
          dotL (K.vel j b) (K.normal j) ^ 2 := by
      simp [dotL_apply, cross]
      ring
    rw [hLag, hvn]
    simpa using mul_ne_zero hn hv
  set e := frameEquiv hv hn hvn hw with he
  have hev : e (1, 0) = K.vel j b := by simp [he, frameEquiv_apply]
  have hen : ∀ x : ℝ, e (0, (x : ℂ)) = x • K.normal j := fun x => by simp [he, frameEquiv_apply]
  have hpos : 0 < (e.symm (deriv γ t₀)).1 := by
    change 0 < (e.symm (K.vel j b)).1
    rw [← hev, ContinuousLinearEquiv.symm_apply_apply]
    exact one_pos
  obtain ⟨δ₀, hδ₀, hm₀⟩ :=
    exists_strictMonoOn_fst e ((K.strand_contDiff _).of_le (by simp)) hpos
  set η := min δ₀ (ρ / 2) with hη
  have hη0 : 0 < η := lt_min hδ₀ (by linarith [hD.ρ_pos])
  have hm : StrictMonoOn (fun t => (e.symm (γ t)).1) (Icc (t₀ - η) (t₀ + η)) :=
    hm₀.mono (Icc_subset_Icc (by linarith [min_le_left δ₀ (ρ / 2)])
      (by linarith [min_le_left δ₀ (ρ / 2)]))
  have hc : ContinuousOn γ (Icc (t₀ - η) (t₀ + η)) :=
    (K.strand_contDiff _).continuous.continuousOn
  obtain ⟨g, hg, -⟩ := exists_curveChart e (by linarith) hc hm
  obtain ⟨T, hT, hTf, hfT⟩ := exists_continuous_inverse (by linarith)
    (show ContinuousOn (fun t => (e.symm (γ t)).1) _ from
      continuous_fst.comp_continuousOn (e.symm.continuous.comp_continuousOn hc)) hm
  refine ⟨shearChart e g, fun t => (e.symm (γ t)).1, T, η, hη0,
    lt_of_le_of_lt (min_le_right _ _) (by linarith [hD.ρ_pos]), hm, hT,
    fun t ht => ⟨hTf t ht, ?_⟩, hfT, fun s x => ?_⟩
  · rw [← hg t ht, Homeomorph.apply_symm_apply]
  · rw [shearChart_apply, shearChart_apply, ← hen, ← map_add]
    simp [add_comm]

/-- Outside neighbourhoods of the two parameters of a double point no point of the strands is
the double point. -/
private theorem strand_notMem_rest (j : Fin k) (b : Bool) {η : ℝ} (hη : 0 < η) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1 \ {t | (i = (K.branch j b).1 ∧ |t - (K.branch j b).2| < η) ∨
      (i = (K.branch j !b).1 ∧ |t - (K.branch j !b).2| < η)}) :
    K.strand i t ≠ K.strand (K.branch j b).1 (K.branch j b).2 := by
  intro h
  rcases (K.strand_eq_iff (i, t) (K.branch j b) ht.1
    (Ioo_subset_Icc_self (K.branch_mem j b))).1 h with e | ⟨j', b', e1, e2⟩
  · exact ht.2 (Or.inl ⟨congrArg Prod.fst e, by
      rw [show t = (K.branch j b).2 from congrArg Prod.snd e, sub_self, abs_zero]; exact hη⟩)
  · obtain ⟨rfl, rfl⟩ := K.branch_injective _ _ _ _ e2
    rw [Bool.not_not] at ht
    exact ht.2 (Or.inr ⟨congrArg Prod.fst e1, by
      rw [show t = (K.branch j b').2 from congrArg Prod.snd e1, sub_self, abs_zero]; exact hη⟩)

/-- **Circles and bands at a double point.** At a branch of a double point there are loops around
the branch before and after it and, for each sign, a path between them such that: triviality
just before the double point kills the first loop, a cocycle killing the second is trivial just
after, and in the space around every small push the two loops are conjugate by the path of the
sign of the push at the double point. -/
theorem IsPushData.exists_passage (hD : K.IsPushData ρ c φ) (j : Fin k) (b : Bool) :
    ∃ (x y : ℝ × ℝ × ℝ) (Cp : Path x x) (Cm : Path y y) (B : Bool → Path x y),
      (∀ t, Cp t ∈ K.space) ∧ (∀ t, Cm t ∈ K.space) ∧ (∀ e t, B e t ∈ K.space) ∧
      (∀ (H : Type) [Group H] (Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H),
        VanKampen.IsCocycleOn K.space Φ →
        (∀ᶠ s in 𝓝[<] (K.branch j b).2, K.IsTrivialNear Φ (K.branch j b).1 s) →
        Φ _ _ Cm = 1) ∧
      (∀ (H : Type) [Group H] (Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H),
        VanKampen.IsCocycleOn K.space Φ → Φ _ _ Cp = 1 →
        ∀ᶠ s in 𝓝[>] (K.branch j b).2, K.IsTrivialNear Φ (K.branch j b).1 s) ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (ε : Fin k → Bool) (H : Type) [Group H]
        (Ψ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H),
        VanKampen.IsCocycleOn (K.pushedSpace c φ (orthant τ ε)) Ψ →
        Ψ _ _ Cp * Ψ _ _ (B (ε j)) = Ψ _ _ (B (ε j)) * Ψ _ _ Cm := by
  obtain ⟨h, f, T, η, hη, hηρ, hm, hT, hTf, hfT, hshift⟩ := hD.exists_branchChart j b
  set t₀ := (K.branch j b).2 with ht₀def
  set i := (K.branch j b).1 with hidef
  set t' := (K.branch j !b).2 with ht'def
  set i' := (K.branch j !b).1 with hi'def
  have ht₀ : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  set s₀ := f t₀ with hs₀
  have hs₀l : f (t₀ - η) < s₀ := hm ⟨le_rfl, by linarith⟩ ht₀ (by linarith)
  have hs₀r : s₀ < f (t₀ + η) := hm ht₀ ⟨by linarith, le_rfl⟩ (by linarith)
  have hbox : K.strand i t₀ ∈ openBox 1 K.height := K.strand_mem_openBox i t₀ (K.branch_mem j b)
  -- the rest of the strands
  set P : Fin n → Set ℝ := fun l => Icc (0 : ℝ) 1 \
    {t | (l = i ∧ |t - t₀| < η) ∨ (l = i' ∧ |t - t'| < η)} with hP
  have hPc : ∀ l, IsCompact (P l) := fun l =>
    isCompact_Icc.diff ((isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)).union
      (isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)))
  set rest : Set (ℝ × ℝ × ℝ) := ⋃ l, K.strand l '' P l with hrest
  have hrc : IsClosed rest := isClosed_iUnion_of_finite fun l =>
    ((hPc l).image (K.strand_contDiff l).continuous).isClosed
  have hx₀ : K.strand i t₀ ∉ rest := fun hx => by
    obtain ⟨l, t, ht, hlt⟩ := mem_iUnion.1 hx
    exact strand_notMem_rest j b hη l ht hlt
  have h00 : h (s₀, 0) = K.strand i t₀ := (hTf t₀ ht₀).2
  have hnhd : h ⁻¹' (openBox 1 K.height ∩ restᶜ) ∈ 𝓝 ((s₀, 0) : ℝ × ℂ) := by
    refine h.continuous.continuousAt.preimage_mem_nhds ?_
    rw [h00]
    exact (K.isOpen_openBox.inter hrc.isOpen_compl).mem_nhds ⟨hbox, hx₀⟩
  obtain ⟨R₀, hR₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhd
  set R := min R₀ (min (s₀ - f (t₀ - η)) (f (t₀ + η) - s₀)) with hR
  have hR0 : 0 < R := lt_min hR₀ (lt_min (by linarith) (by linarith))
  have hRl : R ≤ s₀ - f (t₀ - η) := (min_le_right _ _).trans (min_le_left _ _)
  have hRr : R ≤ f (t₀ + η) - s₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hRR : R ≤ R₀ := min_le_left _ _
  set δ := R / 8 with hδ
  set s₁ := s₀ - R / 2 with hs₁
  set s₂ := s₀ + R / 2 with hs₂
  have hin : ∀ {s : ℝ}, s ∈ Icc (s₁ - δ) (s₂ + δ) →
      s ∈ Icc (f (t₀ - η)) (f (t₀ + η)) := fun hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have haxis : ∀ {s : ℝ}, s ∈ Icc (s₁ - δ) (s₂ + δ) → h (s, 0) = K.strand i (T s) := fun {s} hs => by
    have := (hTf (T s) (hT s)).2
    rwa [hfT s (hin hs)] at this
  have hTd : ∀ s, |T s - t₀| < ρ := fun s =>
    lt_of_le_of_lt (_root_.abs_le.2 ⟨by linarith [(hT s).1], by linarith [(hT s).2]⟩) hηρ
  -- the plane meets the other branch only over the double point
  have hmeet : ∀ u, ∀ {s x w : ℝ}, s ∈ Icc (s₁ - δ) (s₂ + δ) → |w - t'| ≤ η →
      h (s, (x : ℂ)) = K.push c φ u i' w → s = s₀ ∧ x = branchShift c φ u j (!b) t' := by
    intro u s x w hs hw e
    rw [hshift, haxis hs, hD.push_branch_eq u j (!b) (hw.trans_lt hηρ)] at e
    obtain ⟨e1, e2, e3⟩ := hD.eq_of_add_normal_eq j b (hTd s) (hw.trans_lt hηρ) e
    refine ⟨by rw [← hfT s (hin hs), e1], ?_⟩
    rw [e3, e2]
  -- a radius
  set O₀ : Set (ℝ × ℂ) := h ⁻¹' (K.push c φ 0 i' '' Icc (t' - η) (t' + η)) with hO₀
  have hO : ∀ u, IsClosed (h ⁻¹' (K.push c φ u i' '' Icc (t' - η) (t' + η))) := fun u =>
    ((isCompact_Icc.image (contDiff_push_right K c hD.contDiff u i').continuous).isClosed).preimage
      h.continuous
  have hax : ∀ s ∈ Icc (s₁ - δ) (s₂ + δ), s ≠ s₀ → ((s, 0) : ℝ × ℂ) ∉ O₀ := by
    rintro s hs hne ⟨w, hw, e⟩
    refine hne (hmeet 0 hs (w := w) (_root_.abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      (x := 0) ?_).1
    rw [Complex.ofReal_zero]
    exact e.symm
  obtain ⟨r₁, hr₁, hthin₁⟩ := Passage.exists_thin_radius (hO 0) (a := s₁ - δ) (b := s₁ + δ)
    fun s hs => hax s ⟨hs.1, by linarith [hs.2]⟩ (by intro he; linarith [hs.2])
  obtain ⟨r₂, hr₂, hthin₂⟩ := Passage.exists_thin_radius (hO 0) (a := s₂ - δ) (b := s₂ + δ)
    fun s hs => hax s ⟨by linarith [hs.1], hs.2⟩ (by intro he; linarith [hs.1])
  set r := min R (min r₁ r₂) / 3 with hr
  have hr0 : 0 < r := div_pos (lt_min hR0 (lt_min hr₁ hr₂)) three_pos
  have h2r : 2 * r < R ∧ 2 * r < r₁ ∧ 2 * r < r₂ := by
    have := min_le_left R (min r₁ r₂)
    have := (min_le_right R (min r₁ r₂)).trans (min_le_left r₁ r₂)
    have := (min_le_right R (min r₁ r₂)).trans (min_le_right r₁ r₂)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  set Cyl : Set (ℝ × ℂ) := Icc (s₁ - δ) (s₂ + δ) ×ˢ Metric.closedBall (0 : ℂ) (2 * r) with hCyl
  set Ends : Set (ℝ × ℂ) := (Icc (s₁ - δ) (s₁ + δ) ∪ Icc (s₂ - δ) (s₂ + δ)) ×ˢ
    Metric.closedBall (0 : ℂ) (2 * r) with hEnds
  have hcylN : ∀ q ∈ Cyl, h q ∈ openBox 1 K.height ∩ restᶜ := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine hball ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, _root_.abs_le]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      (Metric.mem_closedBall.1 hz).trans (by linarith [h2r.1])⟩
  have hmove : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ u : Fin k → ℝ, (∀ j, |u j| ≤ τ) →
      (∀ l, ∀ t ∈ P l, K.push c φ u l t ∉ h '' Cyl) ∧
      (∀ w ∈ Icc (t' - η) (t' + η), K.push c φ u i' w ∉ h '' Ends) ∧
      ∀ e t, |branchShift c φ u j e t| < r / 4 := by
    have e1 := hD.eventually_push_notMem
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image h.continuous) hPc
      (C := h '' Cyl) fun l t ht ⟨q, hq, hqe⟩ =>
        (hcylN q hq).2 (mem_iUnion.2 ⟨l, t, ht, hqe.symm⟩)
    have e2 := hD.eventually_push_notMem
      (((isCompact_Icc.union isCompact_Icc).prod (isCompact_closedBall _ _)).image h.continuous)
      (C := h '' Ends) (P := fun l => if l = i' then Icc (t' - η) (t' + η) else ∅)
      (fun l => by split_ifs <;> [exact isCompact_Icc; exact isCompact_empty])
      fun l t ht => by
        split_ifs at ht with hl
        · subst hl
          rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, hqe⟩
          have hmem : ((s, z) : ℝ × ℂ) ∈ O₀ := ⟨t, ht, by rw [push_zero_param, hqe]⟩
          have hz' := mem_closedBall_zero_iff.1 hz
          rcases hs with hs | hs
          · exact hthin₁ s hs z (hz'.trans_lt h2r.2.1) hmem
          · exact hthin₂ s hs z (hz'.trans_lt h2r.2.2) hmem
        · exact absurd ht (notMem_empty t)
    have e3 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), c * τ < r / 4 := by
      have hl : Tendsto (fun τ : ℝ => c * τ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul c).tendsto (0 : ℝ)
      exact (hl.eventually (Iio_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
    filter_upwards [e1, e2, e3] with τ h1 h2 h3 u hu
    refine ⟨h1 u hu, fun w hw => h2 u hu i' w (by simpa using hw), fun e t => ?_⟩
    cases e
    · simpa [branchShift] using by linarith
    · have hu1 : |u j / (1 + u j ^ 2)| ≤ τ := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u j ^ 2)]
        exact (div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg (u j)])).trans (hu j)
      simp only [branchShift, if_true, abs_mul, abs_of_pos hD.c_pos]
      refine lt_of_le_of_lt ?_ h3
      calc c * |u j / (1 + u j ^ 2)| * |φ j t| ≤ c * τ * 1 := by
            have := hD.c_pos.le
            have := (abs_nonneg (u j)).trans (hu j)
            have := hD.abs_le j t
            gcongr
        _ = c * τ := mul_one _
  -- the branch in the coordinates
  let μ : (Fin k → ℝ) → C(ℝ, ℝ) := fun u => ⟨fun s => branchShift c φ u j b (T s), by
    have := (hD.contDiff j).continuous
    cases b <;> simp only [branchShift, if_true, Bool.false_eq_true, if_false] <;> fun_prop⟩
  have hend_cyl : ∀ {s : ℝ}, |s - s₁| < δ ∨ |s - s₂| < δ → s ∈ Ioo (s₁ - δ) (s₂ + δ) := by
    intro s hs
    rcases hs with hs | hs <;> rw [abs_lt] at hs <;>
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the space around a small push, in the coordinates
  have hΩ : ∀ u : Fin k → ℝ, (∀ l, ∀ t ∈ P l, K.push c φ u l t ∉ h '' Cyl) →
      ∀ s ∈ Ioo (s₁ - δ) (s₂ + δ), ∀ z : ℂ, ‖z‖ < 2 * r → z ≠ μ u s →
        ((s, z) : ℝ × ℂ) ∉ h ⁻¹' (K.push c φ u i' '' Icc (t' - η) (t' + η)) →
          h (s, z) ∈ K.pushedSpace c φ u := by
    intro u hu s hs z hz hne hnO
    have hq : ((s, z) : ℝ × ℂ) ∈ Cyl :=
      ⟨Ioo_subset_Icc_self hs, mem_closedBall_zero_iff.2 hz.le⟩
    refine ⟨openBox_subset_closedBox _ _ (hcylN _ hq).1, fun hmem => ?_⟩
    obtain ⟨l, t, ht, e⟩ := mem_iUnion.1 hmem
    by_cases htP : t ∈ P l
    · exact hu l t htP (e ▸ mem_image_of_mem h hq)
    simp only [hP, Set.mem_sdiff, ht, true_and, not_not, mem_ofPred_eq] at htP
    rcases htP with ⟨rfl, htη⟩ | ⟨rfl, htη⟩
    · have htJ : t ∈ Icc (t₀ - η) (t₀ + η) :=
        ⟨by linarith [(abs_lt.1 htη).1], by linarith [(abs_lt.1 htη).2]⟩
      rw [hD.push_branch_eq u j b (htη.trans hηρ), ← (hTf t htJ).2, ← hshift] at e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (h.injective e)
      exact hne (by simp [μ, (hTf t htJ).1])
    · exact hnO ⟨t, ⟨by linarith [(abs_lt.1 htη).1], by linarith [(abs_lt.1 htη).2]⟩, e⟩
  have hplane : ∀ u, ∀ s ∈ Ioo (s₁ - δ) (s₂ + δ), ∀ x : ℝ, |x| < 2 * r →
      ((s, (x : ℂ)) : ℝ × ℂ) ∈ h ⁻¹' (K.push c φ u i' '' Icc (t' - η) (t' + η)) →
        s = s₀ ∧ x = branchShift c φ u j (!b) t' := by
    rintro u s hs x - ⟨w, hw, e⟩
    exact hmeet u (Ioo_subset_Icc_self hs) (_root_.abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      e.symm
  have hend : ∀ u, (∀ w ∈ Icc (t' - η) (t' + η), K.push c φ u i' w ∉ h '' Ends) →
      ∀ s, |s - s₁| < δ ∨ |s - s₂| < δ → ∀ z : ℂ, ‖z‖ < 2 * r →
        ((s, z) : ℝ × ℂ) ∉ h ⁻¹' (K.push c φ u i' '' Icc (t' - η) (t' + η)) := by
    rintro u hu s hs z hz ⟨w, hw, e⟩
    refine hu w hw ⟨(s, z), ⟨?_, mem_closedBall_zero_iff.2 hz.le⟩, e.symm⟩
    rcases hs with hs | hs <;> rw [abs_lt] at hs
    · exact Or.inl ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact Or.inr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨τ₁, hτ₁, hτ₁0⟩ := (hmove.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨hu01, hu02, -⟩ := hτ₁ 0 fun _ => by simpa using (mem_Ioi.1 hτ₁0).le
  have hμ0 : ∀ s, μ 0 s = 0 := fun s => by simp [μ, branchShift]
  have hν0 : branchShift c φ 0 j (!b) t' = 0 := by simp [branchShift]
  have hsp : ∀ s ∈ Ioo (s₁ - δ) (s₂ + δ), ∀ z : ℂ, ‖z‖ < 2 * r → z ≠ 0 →
      (|s - s₁| < δ ∨ |s - s₂| < δ ∨ z.im = 0) → h (s, z) ∈ K.space := by
    intro s hs z hz hz0 hor
    rw [← pushedSpace_zero (c := c) (φ := φ)]
    refine hΩ 0 hu01 s hs z hz (by rwa [hμ0, Complex.ofReal_zero]) ?_
    rcases hor with hor | hor | hor
    · exact hend 0 hu02 s (Or.inl hor) z hz
    · exact hend 0 hu02 s (Or.inr hor) z hz
    · intro hmem
      have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hor])
      rw [ez] at hmem hz hz0
      obtain ⟨-, e⟩ := hplane 0 s hs z.re (by simpa using hz) hmem
      rw [e, hν0, Complex.ofReal_zero] at hz0
      exact hz0 rfl
  have htube : ∀ s', s' = s₁ ∨ s' = s₂ →
      puncturedTube (Ioo (s' - δ) (s' + δ)) (2 * r) ⊆ h ⁻¹' K.space := by
    rintro s' hs' ⟨s, z⟩ ⟨hs, hz0, hz⟩
    have habs : |s - s'| < δ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases hs' with rfl | rfl
    · exact hsp s (hend_cyl (Or.inl habs)) z hz hz0 (Or.inl habs)
    · exact hsp s (hend_cyl (Or.inr habs)) z hz hz0 (Or.inr (Or.inl habs))
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hpt : ∀ s', ((s', (r : ℂ)) : ℝ × ℂ) ∈ puncturedTube (Ioo (s' - δ) (s' + δ)) (2 * r) :=
    fun s' => ⟨⟨by linarith, by linarith⟩, by simpa using hr0.ne', by rw [hnr]; linarith⟩
  -- the branch has no other double points nearby
  have hfree : ∀ w, |w - t₀| < η → w ≠ t₀ → ∀ j' b', (i, w) ≠ K.branch j' b' := by
    intro w hw hwne j' b' e
    obtain ⟨rfl, rfl⟩ := hD.disjoint j' b' j b w (congrArg Prod.fst e).symm
      (by rw [← e]; simp [hD.ρ_pos]) (hw.trans hηρ)
    exact hwne (congrArg Prod.snd e)
  have hwin : ∀ w, |w - t₀| < η → w ∈ Ioo (0 : ℝ) 1 := fun w hw =>
    hD.mem j b w (hw.trans hηρ)
  have hside : ∀ s', s' = s₁ ∨ s' = s₂ → T s' ∈ Ioo (t₀ - η) (t₀ + η) ∧
      (s' < s₀ → T s' < t₀) ∧ (s₀ < s' → t₀ < T s') := by
    intro s' hs'
    have hI : s' ∈ Icc (s₁ - δ) (s₂ + δ) := by
      rcases hs' with rfl | rfl <;> constructor <;> linarith
    have hf := hfT s' (hin hI)
    refine ⟨⟨lt_of_le_of_ne (hT s').1 fun e => ?_, lt_of_le_of_ne (hT s').2 fun e => ?_⟩,
      fun hlt => ?_, fun hlt => ?_⟩
    · rw [← e] at hf
      rcases hs' with rfl | rfl <;> linarith
    · rw [e] at hf
      rcases hs' with rfl | rfl <;> linarith
    · by_contra hle
      rw [← hf] at hlt
      exact absurd ((hm.le_iff_le ht₀ (hT s')).2 (not_lt.1 hle)) (not_le.2 hlt)
    · by_contra hle
      rw [← hf] at hlt
      exact absurd ((hm.le_iff_le (hT s') ht₀).2 (not_lt.1 hle)) (not_le.2 hlt)
  let side : Bool → Bool := fun e => if e then b else !b
  refine ⟨_, _, (tubeCircle (s₂, (r : ℂ))).map h.continuous,
    (tubeCircle (s₁, (r : ℂ))).map h.continuous,
    fun e => (Passage.band (side e) s₂ s₁ r).map h.continuous,
    fun t => htube s₂ (Or.inr rfl) (tubeCircle_mem (hpt s₂) t),
    fun t => htube s₁ (Or.inl rfl) (tubeCircle_mem (hpt s₁) t), fun e t => ?_, ?_, ?_, ?_⟩
  · -- the bands
    have hb : ∀ q ∈ range (Passage.band (side e) s₂ s₁ r),
        (q.1 = s₁ ∨ q.1 = s₂ ∨ q.2.im = 0) ∧ q.1 ∈ Ioo (s₁ - δ) (s₂ + δ) ∧ ‖q.2‖ = r := by
      have harc : ∀ s', s' = s₁ ∨ s' = s₂ → ∀ q ∈ range (Passage.arc (side e) s' r),
          (q.1 = s₁ ∨ q.1 = s₂ ∨ q.2.im = 0) ∧ q.1 ∈ Ioo (s₁ - δ) (s₂ + δ) ∧ ‖q.2‖ = r := by
        rintro s' hs' q ⟨u, rfl⟩
        rw [Passage.arc_apply]
        refine ⟨?_, ?_, ?_⟩
        · rcases hs' with rfl | rfl <;> simp
        · rcases hs' with rfl | rfl <;> constructor <;> dsimp only <;> linarith
        · cases side e <;> simp [Complex.norm_exp, abs_of_pos hr0]
      rintro q hq
      simp only [Passage.band, Path.trans_range, Path.symm_range, mem_union] at hq
      rcases hq with hq | hq | hq
      · exact harc s₂ (Or.inr rfl) q hq
      · rw [Path.range_segment] at hq
        obtain ⟨a, b', ha, hb', hab, rfl⟩ := hq
        obtain rfl : a = 1 - b' := by linarith
        refine ⟨Or.inr (Or.inr ?_), ⟨?_, ?_⟩, ?_⟩
        · cases side e <;> simp
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          nlinarith
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          nlinarith
        · simp only [Prod.snd_add, Prod.smul_snd, ← add_smul, sub_add_cancel, one_smul]
          cases side e <;> simp [abs_of_pos hr0]
      · exact harc s₁ (Or.inl rfl) q hq
    have hb' : ∀ q ∈ range (Passage.band (side e) s₂ s₁ r), h q ∈ K.space := by
      intro q hq'
      obtain ⟨hor, hs, hq⟩ := hb q hq'
      refine hsp q.1 hs q.2 (by linarith) (fun he => ?_) ?_
      · rw [he, norm_zero] at hq
        linarith
      · rcases hor with e | e | e
        · exact Or.inl (by rw [e, sub_self, abs_zero]; exact div_pos hR0 (by norm_num))
        · exact Or.inr (Or.inl (by rw [e, sub_self, abs_zero]; exact div_pos hR0 (by norm_num)))
        · exact Or.inr (Or.inr e)
    exact hb' _ (mem_range_self t)
  · -- before the double point
    intro H _ Φ hΦ hleft
    obtain ⟨⟨hT1, hT2⟩, hlt, -⟩ := hside s₁ (Or.inl rfl)
    have hTlt : T s₁ < t₀ := hlt (by linarith)
    obtain ⟨w, hw, hw'⟩ := (hleft.and (Ioo_mem_nhdsLT (show t₀ - η < t₀ by linarith))).exists
    have hint : ∀ x ∈ Icc (min w (T s₁)) (max w (T s₁)), |x - t₀| < η ∧ x < t₀ := by
      intro x hx
      have h1 : t₀ - η < x := (lt_min hw'.1 hT1).trans_le hx.1
      have h2 : x < t₀ := hx.2.trans_lt (max_lt hw'.2 hTlt)
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h2⟩
    obtain ⟨W, hWo, hWmem, hWl⟩ := isTrivialNear_of_mem_interval hΦ
      (hwin _ (hint _ ⟨le_rfl, min_le_max⟩).1).1 (hwin _ (hint _ ⟨min_le_max, le_rfl⟩).1).2
      (fun x hx => hfree x (hint x hx).1 (hint x hx).2.ne)
      ⟨min_le_left _ _, le_max_left _ _⟩
      (t := T s₁) ⟨min_le_right _ _, le_max_right _ _⟩ hw
    have hI : s₁ ∈ Icc (s₁ - δ) (s₂ + δ) := ⟨by linarith, by linarith⟩
    have hWn : h ⁻¹' W ∈ 𝓝 ((s₁, 0) : ℝ × ℂ) :=
      h.continuous.continuousAt.preimage_mem_nhds (by rw [haxis hI]; exact hWo.mem_nhds hWmem)
    obtain ⟨η₀, hη₀, hsmall⟩ := Metric.mem_nhds_iff.1 hWn
    set σr := min η₀ r / 2 with hσr
    have hσ0 : 0 < σr := half_pos (lt_min hη₀ hr0)
    have hσ1 : σr < η₀ := by linarith [min_le_left η₀ r]
    have hσ2 : σr < 2 * r := by linarith [min_le_right η₀ r]
    have hnσ : ‖(σr : ℂ)‖ = σr := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]
    have hq₀ : ((s₁, (σr : ℂ)) : ℝ × ℂ) ∈ puncturedTube (Ioo (s₁ - δ) (s₁ + δ)) (2 * r) :=
      ⟨⟨by linarith, by linarith⟩, by simpa using hσ0.ne', by rw [hnσ]; exact hσ2⟩
    have hΨ : VanKampen.IsCocycleOn (h ⁻¹' K.space) fun _ _ q => Φ _ _ (q.map h.continuous) :=
      hΦ.comap h.continuous
    refine hΨ.eq_one_of_tubeCircle (convex_Ioo _ _) (htube s₁ (Or.inl rfl)) hq₀ ?_ _
      (tubeCircle_mem (hpt s₁))
    refine hWl _ _ fun u => ⟨⟨(hcylN _ ?_).1, hsmall ?_⟩,
      (htube s₁ (Or.inl rfl) (tubeCircle_mem hq₀ u)).2⟩
    · have hm' := tubeCircle_mem hq₀ u
      exact ⟨⟨by linarith [hm'.1.1], by linarith [hm'.1.2]⟩, mem_closedBall_zero_iff.2 hm'.2.2.le⟩
    · rw [tubeCircle_apply, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hη₀, ?_⟩
      rw [dist_zero_right, norm_mul, Complex.norm_exp]
      simpa [hnσ, abs_of_pos hσ0] using hσ1
  · -- after the double point
    intro H _ Φ hΦ hCp
    obtain ⟨⟨hT1, hT2⟩, -, hgt⟩ := hside s₂ (Or.inr rfl)
    have hTgt : t₀ < T s₂ := hgt (by linarith)
    have hI : ∀ {s}, s ∈ Ioo (s₂ - δ) (s₂ + δ) → s ∈ Icc (s₁ - δ) (s₂ + δ) := fun hs =>
      ⟨by linarith [hs.1], hs.2.le⟩
    have hΨ : VanKampen.IsCocycleOn (h ⁻¹' K.space) fun _ _ q => Φ _ _ (q.map h.continuous) :=
      hΦ.comap h.continuous
    have hnear : K.IsTrivialNear Φ i (T s₂) := by
      refine ⟨h '' (Ioo (s₂ - δ) (s₂ + δ) ×ˢ Metric.ball (0 : ℂ) r),
        h.isOpenMap _ (isOpen_Ioo.prod Metric.isOpen_ball),
        ⟨(s₂, 0), ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr0⟩,
          haxis (hI ⟨by linarith, by linarith⟩)⟩, fun a γ hγ => ?_⟩
      have hγ' : ∀ u, γ.map h.symm.continuous u ∈
          puncturedTube (Ioo (s₂ - δ) (s₂ + δ)) (2 * r) := by
        intro u
        obtain ⟨⟨-, q, hq, hqe⟩, hng⟩ := hγ u
        rw [Path.map_coe, Function.comp_apply, ← hqe, h.symm_apply_apply]
        refine ⟨hq.1, fun hz => hng ?_, ?_⟩
        · rw [← hqe, show q = (q.1, 0) from Prod.ext rfl hz, haxis (hI hq.1)]
          refine K.strand_mem_graph i (Ioo_subset_Icc_self (hD.mem j b _ (hTd q.1)))
        · linarith [mem_ball_zero_iff.1 hq.2]
      exact (VanKampen.congr_of_forall_eq Φ _ _ fun u => (h.apply_symm_apply (γ u)).symm).trans
        (hΨ.eq_one_of_tubeCircle (convex_Ioo _ _) (htube s₂ (Or.inr rfl)) (hpt s₂) hCp _ hγ')
    filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + η by linarith)] with w hw
    have hint : ∀ x ∈ Icc (min w (T s₂)) (max w (T s₂)), |x - t₀| < η ∧ t₀ < x := by
      intro x hx
      have h1 : t₀ < x := (lt_min hw.1 hTgt).trans_le hx.1
      have h2 : x < t₀ + η := hx.2.trans_lt (max_lt hw.2 hT2)
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h1⟩
    exact isTrivialNear_of_mem_interval hΦ
      (hwin _ (hint _ ⟨le_rfl, min_le_max⟩).1).1 (hwin _ (hint _ ⟨min_le_max, le_rfl⟩).1).2
      (fun x hx => hfree x (hint x hx).1 (hint x hx).2.ne')
      (s := T s₂) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hnear
  · -- in the space around a small push
    filter_upwards [hmove, self_mem_nhdsWithin] with τ hτ (hτ0 : 0 < τ) ε H _ Ψ hΨ
    set u := orthant τ ε with hu
    obtain ⟨hu1, hu2, hu3⟩ := hτ u fun l => by rw [hu, abs_orthant, abs_of_pos hτ0]
    refine (hΨ.comap h.continuous).circle_mul_band (μ := μ u) (hO u) (div_pos hR0 (by norm_num))
      (by linarith) (by linarith) hr0 (fun s => hu3 b (T s))
      (fun s hs z hz hne hnO => hΩ u hu1 s hs z hz hne hnO) (hplane u) (hend u hu2)
      (side (ε j)) ?_
    have hT0 : T s₀ = t₀ := (hTf t₀ ht₀).1
    have hd : 0 < 1 + τ ^ 2 := by positivity
    have hlam : ∀ y : ℝ, 0 < y → 0 < c * (y / (1 + τ ^ 2)) := fun y hy =>
      mul_pos hD.c_pos (div_pos hy hd)
    have h1 : (ε j = true → c * (u j / (1 + u j ^ 2)) = c * (τ / (1 + τ ^ 2))) ∧
        (ε j = false → c * (u j / (1 + u j ^ 2)) = -(c * (τ / (1 + τ ^ 2)))) := by
      constructor <;> intro he <;> simp [hu, orthant, he, neg_div]
    have hpos := hlam τ hτ0
    have hone : φ j (K.branch j true).2 = 1 := hD.one j
    cases hb : b <;> subst hb <;> rcases Bool.eq_false_or_eq_true (ε j) with he | he <;>
      simp only [side, he, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false,
        μ, branchShift, ContinuousMap.coe_mk, hT0, t'] <;>
      first
        | (rw [h1.1 he, hone]; linarith)
        | (rw [h1.2 he, hone]; linarith)

/-- **Passing a double point.** For values with a parameter `(τ, w)`, on spaces that for every
small `τ` eventually in `w` contain the compact parts of the spaces around the pushes of size
`τ`, a cocycle with values in a commutative group that does not tell conjugate loops apart is
trivial just after a double point if it is trivial just before. -/
theorem ResolvedValues.isTrivialNear_passage {A : Type} [CommGroup A]
    (hD : K.IsPushData ρ c φ) {W : Type} {l : Filter W} (S : K.ResolvedValues (ℝ × W))
    (hfilter : S.filter = (𝓝[>] (0 : ℝ)).curry l)
    (hspace : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ε C, IsCompact C →
      C ⊆ K.pushedSpace c φ (orthant τ ε) → ∀ᶠ w in l, C ⊆ S.space (τ, w) ε)
    {o : ℝ × ℝ × ℝ} (ho : o ∈ K.space) {Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → A}
    (hΦ : VanKampen.IsCocycleOn K.space Φ)
    (hconj : ∀ j (ea eb hp hm : Path o o), (∀ t, ea t ∈ K.space) → (∀ t, eb t ∈ K.space) →
      (∀ t, hp t ∈ K.space) → (∀ t, hm t ∈ K.space) → S.Conjugate j ea eb hp hm →
      Φ _ _ ea = Φ _ _ eb)
    (j : Fin k) (b : Bool)
    (hleft : ∀ᶠ s in 𝓝[<] (K.branch j b).2, K.IsTrivialNear Φ (K.branch j b).1 s) :
    ∀ᶠ s in 𝓝[>] (K.branch j b).2, K.IsTrivialNear Φ (K.branch j b).1 s := by
  obtain ⟨x, y, Cp, Cm, B, hCp, hCm, hB, hL, hR, hid⟩ := hD.exists_passage j b
  have hx : x ∈ K.space := by simpa using hCp 0
  have hy : y ∈ K.space := by simpa using hCm 0
  set P := (K.joinedIn_space ho hx).somePath with hP
  set Q := (K.joinedIn_space ho hy).somePath with hQ
  have hPm : ∀ t, P t ∈ K.space := (K.joinedIn_space ho hx).somePath_mem
  have hQm : ∀ t, Q t ∈ K.space := (K.joinedIn_space ho hy).somePath_mem
  set ea := P.trans (Cp.trans P.symm) with hea
  set eb := Q.trans (Cm.trans Q.symm) with heb
  set hh := fun e => P.trans ((B e).trans Q.symm) with hhh
  have hea' := Path.trans_mem hPm (Path.trans_mem hCp (Path.symm_mem hPm))
  have heb' := Path.trans_mem hQm (Path.trans_mem hCm (Path.symm_mem hQm))
  have hhm : ∀ e t, hh e t ∈ K.space := fun e =>
    Path.trans_mem hPm (Path.trans_mem (hB e) (Path.symm_mem hQm))
  have hval : ∀ {G : Type} [Group G] {X : Set (ℝ × ℝ × ℝ)}
      {F : ∀ a b : ℝ × ℝ × ℝ, Path a b → G}, VanKampen.IsCocycleOn X F →
      ∀ {a b a' b' : ℝ × ℝ × ℝ} (p : Path a a') (q : Path a' b') (r : Path b b'),
        (∀ t, p t ∈ X) → (∀ t, q t ∈ X) → (∀ t, r t ∈ X) →
        F _ _ (p.trans (q.trans r.symm)) = F _ _ p * F _ _ q * (F _ _ r)⁻¹ := by
    intro G _ X F hF a b a' b' p q r hp hq hr
    rw [hF.1 p _ hp (Path.trans_mem hq (Path.symm_mem hr)), hF.1 q _ hq (Path.symm_mem hr),
      hF.symm r hr, mul_assoc]
  have hCp1 : Φ _ _ Cp = 1 := by
    have h1 : Φ _ _ ea = Φ _ _ eb := by
      refine hconj j ea eb (hh true) (hh false) hea' heb' (hhm true) (hhm false) ?_
      rw [ResolvedValues.Conjugate, hfilter, eventually_curry_iff]
      have hev := hD.eventually_subset_pushedSpace
        (C := range P ∪ range Q ∪ range Cp ∪ range Cm ∪ range (B true) ∪ range (B false))
        ((((((isCompact_range P.continuous).union (isCompact_range Q.continuous)).union
          (isCompact_range Cp.continuous)).union (isCompact_range Cm.continuous)).union
          (isCompact_range (B true).continuous)).union (isCompact_range (B false).continuous))
        (by simp only [union_subset_iff, range_subset_iff]; exact
          ⟨⟨⟨⟨⟨hPm, hQm⟩, hCp⟩, hCm⟩, hB true⟩, hB false⟩)
      filter_upwards [hev, hspace, hid] with τ hτ hτS hτid
      refine eventually_all.2 fun ε => ?_
      have hG := VanKampen.isCocycleOn_germ (fun w => S.isCocycleOn (τ, w) ε) (hτS ε)
      have hsub := hτ ε
      simp only [union_subset_iff, range_subset_iff] at hsub
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hsub
      have h7 : ∀ e t, B e t ∈ K.pushedSpace c φ (orthant τ ε) := fun e => by
        cases e <;> assumption
      have key := hτid ε _ _ hG
      have e : (Germ.ofFun (fun w => S.value (τ, w) ε _ _ ea) : Germ l _) *
            Germ.ofFun (fun w => S.value (τ, w) ε _ _ (hh (ε j))) =
          Germ.ofFun (fun w => S.value (τ, w) ε _ _ (hh (ε j))) *
            Germ.ofFun (fun w => S.value (τ, w) ε _ _ eb) := by
        rw [hval hG P Cp P h1 h3 h1, hval hG P (B (ε j)) Q h1 (h7 _) h2,
          hval hG Q Cm Q h2 h4 h2]
        simp only [mul_assoc, inv_mul_cancel_left]
        rw [← mul_assoc _ _ (Germ.ofFun fun w => S.value (τ, w) ε _ _ Q)⁻¹, key]
        simp only [mul_assoc]
      filter_upwards [Germ.coe_eq.1 e] with w hw
      simp only [hhh] at hw ⊢
      cases hε : ε j <;> simpa [hε] using hw
    rw [hval hΦ P Cp P hPm hCp hPm, hval hΦ Q Cm Q hQm hCm hQm, hL A Φ hΦ hleft] at h1
    simpa using h1
  exact hR A Φ hΦ hCp1

end SingularStringLink

end TangleB

end
