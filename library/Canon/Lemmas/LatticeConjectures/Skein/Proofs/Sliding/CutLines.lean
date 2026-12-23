/-
Loose data with a line through a box, and data cut at a collared box.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Cutting
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Lane
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# Lines through a box

A strand of loose data that runs straight through the collars of a box can be replaced between
them by the image of any smooth family of lines `t ↦ (1 / 2, w t, t)` through the box. Cutting
the data with the straight line at the box gives data outside it whose figure is that of the data
without the part of the strand in the box.

## Main definitions

* `LatticeConjectures.Skein.cutBox`: the cube without thin slabs at the bottom and top.
* `LatticeConjectures.Skein.IsLineProfile`: the admitted lines.
* `LatticeConjectures.Skein.cutFigure`: the figure of data without a part of a strand.

## Main results

* `LatticeConjectures.Skein.exists_boxLineFamily`: families of lines give families of loose data.
* `LatticeConjectures.Skein.exists_cutOuter`: data without a part of a strand as data outside a
  box.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB RibbonGraphB.Exists
open RibbonDiagramB (boundary)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The map of the cube onto its part between the heights `e` and `1 - e`. -/
def cutBox (e : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  boxMap 0 1 e (1 - 2 * e)

/-- A smooth function with values in the open unit interval on the closed one, equal to `1 / 2`
near its ends. -/
structure IsLineProfile (w : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ w
  mem_Ioo : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Ioo (0 : ℝ) 1
  near_zero : ∀ᶠ t in 𝓝 0, w t = 1 / 2
  near_one : ∀ᶠ t in 𝓝 1, w t = 1 / 2

/-- Near a parameter outside `Ioo lo hi` two functions that agree near `lo` and near `hi` agree
at the parameters in `Icc lo hi`. -/
theorem eventually_eq_of_mem_Icc {X : Type*} {lo hi : ℝ} {f g : ℝ × ℝ → X}
    (hnear : ∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ x in 𝓝 x₀, ∀ t, g (t, x) = f (t, x)) {x₀ : ℝ}
    (hx₀ : x₀ ∉ Ioo lo hi) :
    ∀ᶠ x in 𝓝 x₀, x ∈ Icc lo hi → ∀ t, g (t, x) = f (t, x) := by
  by_cases h : x₀ ∈ ({lo, hi} : Set ℝ)
  · exact (hnear x₀ h).mono fun x hx _ => hx
  · have hni : x₀ ∈ (Icc lo hi)ᶜ := fun h' => h (by
      rcases eq_or_lt_of_le h'.1 with e | e
      · exact Or.inl e.symm
      · exact Or.inr ((eq_or_lt_of_le h'.2).resolve_right fun e' => hx₀ ⟨e, e'⟩))
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hni] with x hx hx'
    exact absurd hx' hx

/-- A property that holds on a closed interval below one near a fractional part holds at the
nearby fractional parts in the interval. -/
theorem eventually_fract {P : ℝ → Prop} {lo hi s₀ : ℝ} (hhi : hi < 1)
    (h : ∀ᶠ u in 𝓝 (Int.fract s₀), u ∈ Icc lo hi → P u) :
    ∀ᶠ s in 𝓝 s₀, Int.fract s ∈ Icc lo hi → P (Int.fract s) := by
  set k : ℤ := ⌊s₀⌋
  have h0 : ∀ᶠ s in 𝓝 s₀, s - (k : ℝ) ∈ Icc lo hi → P (s - k) :=
    ((continuous_id.sub continuous_const).tendsto s₀).eventually h
  have h1 : ∀ᶠ s in 𝓝 s₀, s - (k : ℝ) + 1 ∉ Icc lo hi ∨ (k : ℝ) ≤ s := by
    rcases eq_or_lt_of_le (Int.floor_le s₀) with e | e
    · filter_upwards [lt_mem_nhds (show s₀ - (1 - hi) < s₀ by linarith)] with s hs
      exact Or.inl fun h => by linarith [h.2, (show (k : ℝ) = s₀ from e)]
    · filter_upwards [lt_mem_nhds e] with s hs
      exact Or.inr hs.le
  filter_upwards [h0, h1, lt_mem_nhds (show (k : ℝ) - 1 < s₀ by linarith [Int.floor_le s₀]),
    gt_mem_nhds (show s₀ < (k : ℝ) + 1 from Int.lt_floor_add_one s₀)] with s h0 h1 h2 h3
  rcases le_or_gt (k : ℝ) s with h | h
  · rw [show Int.fract s = s - k by
      rw [← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨h, h3⟩]]
    exact h0
  · rw [show Int.fract s = s - k + 1 by
      rw [← Int.self_sub_floor, (Int.floor_eq_iff (z := k - 1)).2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩]
      push_cast
      ring]
    exact fun hm => absurd hm (h1.resolve_right h.not_ge)

/-- A function can be replaced between two parameters by one that agrees with it near both, in
each period if it is periodic. -/
theorem exists_splice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (per : Bool) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : hi < 1) {f g : ℝ × ℝ → X} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hper : per = true → ∀ t, Periodic (fun s => f (t, s)) 1)
    (hnear : ∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ x in 𝓝 x₀, ∀ t, g (t, x) = f (t, x)) :
    ∃ F : ℝ × ℝ → X, ContDiff ℝ ∞ F ∧ (per = true → ∀ t, Periodic (fun s => F (t, s)) 1) ∧
      (∀ t, ∀ s ∈ Icc lo hi, (fun u => F (t, u)) =ᶠ[𝓝 s] fun u => g (t, u)) ∧
      ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Ioo lo hi →
        (fun u => F (t, u)) =ᶠ[𝓝 s] fun u => f (t, u) := by
  classical
  set wr : ℝ → ℝ := fun s => if per then Int.fract s else s with hwr
  set F : ℝ × ℝ → X := fun p => if wr p.2 ∈ Icc lo hi then g (p.1, wr p.2) else f p with hF
  have hfwr : ∀ t s, f (t, wr s) = f (t, s) := fun t s => by
    cases hp : per
    · simp [hwr, hp]
    · simp only [hwr, hp, if_true]
      have h := (hper hp t).int_mul ⌊s⌋ (Int.fract s)
      simp only [mul_one, Int.fract_add_floor] at h
      exact h.symm
  have hgood := fun x₀ hx₀ => eventually_eq_of_mem_Icc (f := f) (g := g) hnear (x₀ := x₀) hx₀
  have hout : ∀ s₀, wr s₀ ∉ Ioo lo hi → ∀ᶠ s in 𝓝 s₀, ∀ t, F (t, s) = f (t, s) := by
    intro s₀ hs₀
    suffices h : ∀ᶠ s in 𝓝 s₀, wr s ∈ Icc lo hi → ∀ t, g (t, wr s) = f (t, wr s) by
      refine h.mono fun s hs t => ?_
      by_cases hm : wr s ∈ Icc lo hi
      · simp only [hF, if_pos hm]
        rw [hs hm t, hfwr]
      · simp only [hF, if_neg hm]
    cases hp : per
    · simp only [hwr, hp, Bool.false_eq_true, if_false] at hs₀ ⊢
      exact hgood s₀ hs₀
    simp only [hwr, hp, if_true] at hs₀ ⊢
    exact eventually_fract (P := fun u => ∀ t, g (t, u) = f (t, u)) hhi (hgood _ hs₀)
  have hid : ∀ s ∈ Ioo (0 : ℝ) 1, wr s = s := fun s hs => by
    cases hp : per <;> simp [hwr, hp, Int.fract_eq_self.2 ⟨hs.1.le, hs.2⟩]
  have hin : ∀ s₀ ∈ Icc lo hi, ∀ᶠ s in 𝓝 s₀, ∀ t, F (t, s) = g (t, s) := by
    intro s₀ hs₀
    have h0 : ∀ᶠ s in 𝓝 s₀, s ∈ Icc lo hi ∨ ∀ t, g (t, s) = f (t, s) := by
      by_cases h : s₀ ∈ ({lo, hi} : Set ℝ)
      · exact (hnear s₀ h).mono fun s hs => Or.inr hs
      · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
        filter_upwards [Icc_mem_nhds (lt_of_le_of_ne' hs₀.1 h.1)
          (lt_of_le_of_ne hs₀.2 h.2)] with s hs
        exact Or.inl hs
    filter_upwards [h0, Ioo_mem_nhds (hlo.trans_le hs₀.1) (hs₀.2.trans_lt hhi)] with s h hs t
    simp only [hF, hid s hs]
    by_cases hm : s ∈ Icc lo hi
    · rw [if_pos hm]
    · rw [if_neg hm, (h.resolve_left hm) t]
  have hFper : per = true → ∀ t, Periodic (fun s => F (t, s)) 1 := fun hp t s => by
    have e : f (t, s + 1) = f (t, s) := hper hp t s
    simp only [hF, hwr, hp, if_true, Int.fract_add_one, e]
  refine ⟨F, contDiff_iff_contDiffAt.2 fun p => ?_, hFper, fun t s hs => (hin s hs).mono
    fun u hu => hu t, fun t s hs hni => ?_⟩
  · obtain ⟨t₀, s₀⟩ := p
    by_cases hm : wr s₀ ∈ Ioo lo hi
    · have hat : ∀ t, ContDiffAt ℝ ∞ F (t, wr s₀) := fun t =>
        hg.contDiffAt.congr_of_eventuallyEq
          (((continuous_snd.tendsto (t, wr s₀)).eventually
            (hin _ (Ioo_subset_Icc_self hm))).mono fun q hq => hq q.1)
      cases hp : per
      · simpa [hwr, hp] using hat t₀
      · simp only [hwr, hp, if_true] at hat
        have e : F = F ∘ fun q : ℝ × ℝ => (q.1, q.2 - ⌊s₀⌋) := funext fun q => by
          have := (hFper hp q.1).sub_int_mul_eq (x := q.2) ⌊s₀⌋
          simp only [mul_one] at this
          exact this.symm
        rw [e]
        exact (hat t₀).comp (t₀, s₀)
          (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
    · exact hf.contDiffAt.congr_of_eventuallyEq
        (((continuous_snd.tendsto (t₀, s₀)).eventually (hout s₀ hm)).mono fun q hq => hq q.1)
  · refine (hout s fun h => ?_).mono fun u hu => hu t
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · have : wr 0 = 0 := by cases hp : per <;> simp [hwr, hp]
      rw [this] at h
      linarith [h.1]
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · cases hp : per
      · simp only [hwr, hp, Bool.false_eq_true, if_false] at h
        exact hni h
      · simp only [hwr, hp, if_true, Int.fract_one] at h
        linarith [h.1]
    · exact hni (hid s ⟨h0, h1⟩ ▸ h)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of loose data without the open interval `Ioo lo hi` of parameters of the strand
`r`. -/
def cutFigure (S : Shape C) (r : Fin S.graph.ribbons) (lo hi : ℝ) : Figure C :=
  ({z | ∃ r', ∃ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) ∧
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (S.strand r' t, (a * outward (S.graph.dir r')) • deriv (S.strand r') t,
        b • S.framing r' t + c • deriv (S.strand r') t, S.colouring.ribbon r')},
    range fun c => (unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)))

/-- The figure of data is that without a part of a strand together with that of the part. -/
theorem shapeFigure_eq_cutFigure_sup (S : Shape C) (r : Fin S.graph.ribbons) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) :
    shapeFigure S = cutFigure S r lo hi ⊔ curveFigureOn (Icc lo hi) (S.strand r) (S.framing r)
      (outward (S.graph.dir r)) (S.colouring.ribbon r) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (union_empty _).symm
  · rintro ⟨r', t, ht, h⟩
    by_cases hm : r' = r ∧ t ∈ Ioo lo hi
    · obtain ⟨rfl, hm⟩ := hm
      exact Or.inr ⟨t, Ioo_subset_Icc_self hm, h⟩
    · exact Or.inl ⟨r', t, ht, not_and_or.1 hm, h⟩
  · rintro (⟨r', t, ht, -, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨r', t, ht, h⟩
    · exact ⟨r, t, ⟨hlo.trans ht.1, ht.2.trans hhi⟩, h⟩

/-- Data with the same points, velocities and framings outside a part of a strand have the same
figure without that part. -/
theorem cutFigure_congr (S : Shape C) (r : Fin S.graph.ribbons) {lo hi : ℝ}
    {γ ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (h : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      γ r' t = S.strand r' t ∧ deriv (γ r') t = deriv (S.strand r') t ∧
        ν r' t = S.framing r' t) :
    cutFigure (Shape.mk S.graph S.colouring γ ν S.plaque) r lo hi = cutFigure S r lo hi := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨r', t, ht, hne, a, ha, b, hb, e, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h r' t ht hne
    exact ⟨r', t, ht, hne, a, ha, b, hb, e, by rw [← h1, ← h2, ← h3]⟩
  · rintro ⟨r', t, ht, hne, a, ha, b, hb, e, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h r' t ht hne
    exact ⟨r', t, ht, hne, a, ha, b, hb, e, by rw [← h1, ← h2, ← h3]⟩

/-- Data whose strand runs between two parameters like the image of a line have the figure
without that part together with that of the image. -/
theorem shapeFigure_eq_cutFigure_line (S : Shape C) (r : Fin S.graph.ribbons) {lo hi L c : ℝ}
    (hlo : 0 ≤ lo) (hlh : lo < hi) (hhi : hi ≤ 1) (hL : hi - lo = L) (hc : 0 < c)
    (hγ : Differentiable ℝ (S.strand r)) {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτ : Differentiable ℝ τ)
    {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (h : ∀ x ∈ Icc lo hi, S.strand r x = τ (1 / 2, w ((x - lo) / L), (x - lo) / L) ∧
      S.framing r x = fderiv ℝ τ (1 / 2, w ((x - lo) / L), (x - lo) / L) (c, 0, 0)) :
    shapeFigure S = cutFigure S r lo hi ⊔
      (lane w (S.colouring.ribbon r, S.graph.dir r) (Icc 0 1)).map τ := by
  rw [shapeFigure_eq_cutFigure_sup S r hlo hhi]
  refine congrArg (cutFigure S r lo hi ⊔ ·) ?_
  set γ : ℝ → ℝ × ℝ × ℝ := fun z => (1 / 2, w z, z) with hγdef
  have hγd : Differentiable ℝ γ :=
    (differentiable_const _).prodMk (hw.prodMk differentiable_id)
  have hq : Differentiable ℝ fun x : ℝ => (x - lo) / L :=
    (differentiable_id.sub_const lo).div_const L
  have hz : ∀ z, (lo + (hi - lo) * z - lo) / L = z := fun z => by
    rw [hL, add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith : L ≠ 0)]
  rw [curveFigureOn_congr hlh (γ' := fun x => τ (γ ((x - lo) / L)))
      (ν' := fun x => fderiv ℝ τ (γ ((x - lo) / L)) (c, 0, 0)) hγ
      (hτ.comp (hγd.comp hq)) (fun x hx => (h x hx).1) (fun x hx => (h x hx).2),
    ← curveFigure_comp_affine hlh, lane]
  change _ = (curveFigureOn (Icc 0 1) γ _ _ _).map τ
  rw [curveFigureOn_map hτ hγd]
  simp only [hz]
  refine curveFigure_congr_framing fun s _ => ⟨c, hc, 0, ?_⟩
  rw [zero_smul, add_zero, ← map_smul]
  simp

/-- A line `z ↦ (1 / 2, w z, z)` is immersed and its image in a box is transverse to the image
of the first axis. -/
theorem linearIndependent_line {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτ : IsBoxes fun _ : Unit => τ)
    {lo L c : ℝ} (hL : L ≠ 0) (hc : c ≠ 0) {w : ℝ → ℝ} (hw : Differentiable ℝ w) (s : ℝ) :
    LinearIndependent ℝ ![deriv (fun u => τ (1 / 2, w ((u - lo) / L), (u - lo) / L)) s,
      fderiv ℝ τ (1 / 2, w ((s - lo) / L), (s - lo) / L) (c, 0, 0)] := by
  have hu : HasDerivAt (fun u : ℝ => (u - lo) / L) L⁻¹ s := by
    simpa using ((hasDerivAt_id s).sub_const lo).div_const L
  have hq : HasDerivAt (fun u => ((1 / 2 : ℝ), w ((u - lo) / L), (u - lo) / L))
      (0, deriv w ((s - lo) / L) * L⁻¹, L⁻¹) s :=
    (hasDerivAt_const s _).prodMk (((hw _).hasDerivAt.comp s hu).prodMk hu)
  rw [deriv_comp_space (hτ.differentiable () _) hq.differentiableAt, hq.deriv]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [← map_smul, ← map_smul, ← map_add] at hab
  have h0 := hτ.injective_fderiv () _ (hab.trans (map_zero _).symm)
  have ha : a = 0 := by simpa [hL] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  exact ⟨ha, by simpa [ha, hc] using congrArg Prod.fst h0⟩

/-- A point of a line between `0` and `1` with values in the unit interval is in the cube. -/
theorem line_mem {lo hi L : ℝ} (hlh : lo < hi) (hL : hi - lo = L) {w : ℝ → ℝ}
    (hw : ∀ z ∈ Icc (0 : ℝ) 1, w z ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc lo hi) :
    ((1 / 2 : ℝ), w ((s - lo) / L), (s - lo) / L) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have hL0 : 0 < L := by linarith
  have h1 : (s - lo) / L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hs.1]) hL0.le, (div_le_one hL0).2 (by linarith [hs.2])⟩
  have h2 := hw _ h1
  simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
  exact ⟨⟨by norm_num, h2.1.le, h1.1⟩, by norm_num, h2.2.le, h1.2⟩

/-- Loose data with the part between `lo` and `hi` of the strand `r` replaced by the image of a
line in a box, which the rest of the data meets at the two ends alone, are loose. -/
theorem isLoose_of_line {S : Shape C} (hS : S.IsLoose) {r : Fin S.graph.ribbons}
    {lo hi L c : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1) (hL : hi - lo = L) (hc : 0 < c)
    {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτ : IsBoxes fun _ : Unit => τ)
    (hline : ∀ x ∈ ({lo, hi} : Set ℝ), S.strand r x = τ (1 / 2, 1 / 2, (x - lo) / L))
    (hbox : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      S.strand r' t ∈ τ '' Icc 0 1 → r' = r ∧ (t = lo ∨ t = hi))
    (hplaque : ∀ κ, ∀ q ∈ unitSquare, S.plaque κ q ∉ τ '' Icc 0 1)
    {w : ℝ → ℝ} (hw : Differentiable ℝ w) (hwmem : ∀ z ∈ Icc (0 : ℝ) 1, w z ∈ Ioo (0 : ℝ) 1)
    {γ ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r', ContDiff ℝ ∞ (γ r')) (hν : ∀ r', ContDiff ℝ ∞ (ν r'))
    (hper : ∀ r', S.graph.annular r' = true → Periodic (γ r') 1 ∧ Periodic (ν r') 1)
    (hout : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ s ∉ Ioo lo hi) →
      γ r' s = S.strand r' s ∧ deriv (γ r') s = deriv (S.strand r') s ∧
        ν r' s = S.framing r' s)
    (hin : ∀ s ∈ Icc lo hi,
      γ r =ᶠ[𝓝 s] (fun u => τ (1 / 2, w ((u - lo) / L), (u - lo) / L)) ∧
        ν r s = fderiv ℝ τ (1 / 2, w ((s - lo) / L), (s - lo) / L) (c, 0, 0)) :
    (Shape.mk S.graph S.colouring γ ν S.plaque).IsLoose := by
  have hL0 : 0 < L := by linarith
  have hcase : ∀ r' s, (r' ≠ r ∨ s ∉ Ioo lo hi) ∨ (r' = r ∧ s ∈ Ioo lo hi) := fun r' s =>
    (em (r' = r ∧ s ∈ Ioo lo hi)).symm.imp_left not_and_or.1
  have hat : ∀ s ∈ Ioo lo hi, γ r s = τ (1 / 2, w ((s - lo) / L), (s - lo) / L) := fun s hs =>
    (hin s (Ioo_subset_Icc_self hs)).1.self_of_nhds
  have hm : ∀ s ∈ Ioo lo hi,
      ((1 / 2 : ℝ), w ((s - lo) / L), (s - lo) / L) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun s hs =>
    line_mem hlh hL hwmem (Ioo_subset_Icc_self hs)
  -- a point of the line is no point of the rest
  have hmeet : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ s ∉ Ioo lo hi) → ∀ s' ∈ Ioo lo hi,
      S.strand r' s ≠ γ r s' := by
    intro r' s hs hne s' hs' h
    rw [hat s' hs'] at h
    obtain ⟨rfl, hend⟩ := hbox r' s hs hne (h ▸ mem_image_of_mem τ (hm s' hs'))
    have he : s ∈ Icc lo hi := by rcases hend with rfl | rfl <;> simp [hlh.le]
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hτ.injOn ()
      (line_mem (w := fun _ => 1 / 2) hlh hL (fun _ _ => by norm_num) he) (hm s' hs')
      ((hline s hend).symm.trans h))
    simp only [div_left_inj' hL0.ne'] at h1
    rcases hend with e | e <;> linarith [hs'.1, hs'.2]
  exact
    { closed := hS.closed
      strand_contDiff := hγ
      framing_contDiff := hν
      plaque_contDiff := hS.plaque_contDiff
      framing_independent := fun r' s hs => by
        change LinearIndependent ℝ ![deriv (γ r') s, ν r' s]
        rcases hcase r' s with hne | ⟨rfl, hs'⟩
        · obtain ⟨-, h2, h3⟩ := hout r' s hs hne
          rw [h2, h3]
          exact hS.framing_independent r' s hs
        · rw [(hin s (Ioo_subset_Icc_self hs')).1.deriv_eq, (hin s (Ioo_subset_Icc_self hs')).2]
          exact linearIndependent_line hτ hL0.ne' hc.ne' hw s
      plaque_immersion := hS.plaque_immersion
      annular_periodic := hper
      strand_injective := fun r₁ r₂ s₁ hs₁ s₂ hs₂ h => by
        change γ r₁ s₁ = γ r₂ s₂ at h
        rcases hcase r₁ s₁ with h1 | ⟨e₁, h1⟩ <;> rcases hcase r₂ s₂ with h2 | ⟨e, h2⟩
        · rw [(hout r₁ s₁ hs₁ h1).1, (hout r₂ s₂ hs₂ h2).1] at h
          exact hS.strand_injective r₁ r₂ s₁ hs₁ s₂ hs₂ h
        · rw [(hout r₁ s₁ hs₁ h1).1, e] at h
          exact absurd h (hmeet r₁ s₁ hs₁ h1 s₂ h2)
        · rw [(hout r₂ s₂ hs₂ h2).1, e₁] at h
          exact absurd h.symm (hmeet r₂ s₂ hs₂ h2 s₁ h1)
        · refine ⟨e₁.trans e.symm, Or.inl ?_⟩
          rw [e₁, e, hat s₁ h1, hat s₂ h2] at h
          simpa [div_left_inj' hL0.ne'] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
            (hτ.injOn () (hm s₁ h1) (hm s₂ h2) h)
      plaque_injective := hS.plaque_injective
      strand_plaque := fun r' κ s hs u hu h => by
        change γ r' s = S.plaque κ u at h
        rcases hcase r' s with h1 | ⟨e, h1⟩
        · rw [(hout r' s hs h1).1] at h
          exact hS.strand_plaque r' κ s hs u hu h
        · rw [e, hat s h1] at h
          exact absurd (h ▸ mem_image_of_mem τ (hm s h1)) (hplaque κ u hu)
      legs_attached := fun κ top => by
        obtain ⟨xs, h1, h2, h3⟩ := hS.legs_attached κ top
        refine ⟨xs, h1, h2, h3.imp fun b x hb => ?_⟩
        have hl : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
        have hne : level b.2 ∉ Ioo lo hi := by
          cases b.2 <;> intro h <;> simp only [level, Bool.false_eq_true, if_false, if_true,
            mem_Ioo] at h <;> linarith [h.1, h.2]
        obtain ⟨e1, e2, e3⟩ := hout b.1 _ hl (Or.inr hne)
        change IsLegAt (γ b.1) (ν b.1) (S.plaque κ) b.2 top x
        obtain ⟨p1, p2, p3⟩ := hb
        exact ⟨e1.trans p1, by rw [e2]; exact p2, by
          show 0 < det3 _ _ (ν b.1 (level b.2))
          rw [e3]
          exact p3⟩ }

/-- A family of lines straight near the ends of the unit interval is straight near the ends of a
rescaled interval. -/
theorem eventually_half {T : Type*} {W : T × ℝ → ℝ} {lo hi L : ℝ} (hL0 : L ≠ 0) (hL : hi - lo = L)
    (hW0 : ∀ᶠ z in 𝓝 0, ∀ t, W (t, z) = 1 / 2) (hW1 : ∀ᶠ z in 𝓝 1, ∀ t, W (t, z) = 1 / 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ ({lo, hi} : Set ℝ)) :
    ∀ᶠ x in 𝓝 x₀, ∀ t, W (t, (x - lo) / L) = 1 / 2 := by
  rcases hx₀ with e | e <;> rw [e]
  · exact Tendsto.eventually (by
      simpa using ((continuous_id.sub (continuous_const (y := lo))).div_const L).tendsto lo) hW0
  · exact Tendsto.eventually (by
      simpa [hL, hL0] using
        ((continuous_id.sub (continuous_const (y := lo))).div_const L).tendsto hi) hW1

/-- **Lines in a box.** Let the strand `r` of loose data run near `lo` and `hi = lo + L`
vertically in the box `τ`, and let the rest of the data meet the box there alone. A smooth
family of lines through the box gives a family of loose data. -/
theorem exists_boxLineFamily {S : Shape C} (hS : S.IsLoose) {r : Fin S.graph.ribbons}
    {lo hi L c : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1) (hL : hi - lo = L) (hc : 0 < c)
    {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτ : IsBoxes fun _ : Unit => τ)
    (hline : ∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ x in 𝓝 x₀,
      S.strand r x = τ (1 / 2, 1 / 2, (x - lo) / L) ∧
        S.framing r x = fderiv ℝ τ (1 / 2, 1 / 2, (x - lo) / L) (c, 0, 0))
    (hbox : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      S.strand r' t ∈ τ '' Icc 0 1 → r' = r ∧ (t = lo ∨ t = hi))
    (hplaque : ∀ κ, ∀ q ∈ unitSquare, S.plaque κ q ∉ τ '' Icc 0 1)
    {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hWmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, W (t, z) ∈ Ioo (0 : ℝ) 1)
    (hW0 : ∀ᶠ z in 𝓝 0, ∀ t, W (t, z) = 1 / 2) (hW1 : ∀ᶠ z in 𝓝 1, ∀ t, W (t, z) = 1 / 2) :
    ∃ F : LooseFamily C, ∀ t ∈ Icc (0 : ℝ) 1, shapeFigure (F.shapeAt t) = cutFigure S r lo hi ⊔
      (lane (fun z => W (t, z)) (S.colouring.ribbon r, S.graph.dir r) (Icc 0 1)).map τ := by
  classical
  have hL0 : 0 < L := by linarith
  have hτc : ContDiff ℝ ∞ τ := hτ.contDiff ()
  have hτd : Differentiable ℝ τ := hτ.differentiable ()
  set q : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1 / 2, W (p.1, (p.2 - lo) / L), (p.2 - lo) / L) with hq
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 - lo) / L :=
    (contDiff_snd.sub contDiff_const).div_const L
  have hqc : ContDiff ℝ ∞ q := contDiff_const.prodMk ((hW.comp (contDiff_fst.prodMk hh)).prodMk hh)
  -- near both ends of the part every line is the vertical one
  have hnear : ∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ x in 𝓝 x₀, ∀ t,
      τ (q (t, x)) = S.strand r x ∧ fderiv ℝ τ (q (t, x)) (c, 0, 0) = S.framing r x :=
    fun x₀ hx₀ => by
      filter_upwards [eventually_half hL0.ne' hL hW0 hW1 hx₀, hline x₀ hx₀] with x h1 h2 t
      simp only [hq, h1 t]
      exact ⟨h2.1.symm, h2.2.symm⟩
  obtain ⟨G, hGc, hGper, hGin, hGout⟩ := exists_splice (S.graph.annular r) hlo hhi
    (f := fun p : ℝ × ℝ => S.strand r p.2) (g := fun p => τ (q p))
    ((hS.strand_contDiff r).comp contDiff_snd) (hτc.comp hqc)
    (fun h _ => (hS.annular_periodic r h).1)
    fun x₀ hx₀ => (hnear x₀ hx₀).mono fun x hx t => (hx t).1
  obtain ⟨H, hHc, hHper, hHin, hHout⟩ := exists_splice (S.graph.annular r) hlo hhi
    (f := fun p : ℝ × ℝ => S.framing r p.2) (g := fun p => fderiv ℝ τ (q p) (c, 0, 0))
    ((hS.framing_contDiff r).comp contDiff_snd)
    (((hτc.fderiv_right (m := ∞) (by simp)).comp hqc).clm_apply contDiff_const)
    (fun h _ => (hS.annular_periodic r h).2)
    fun x₀ hx₀ => (hnear x₀ hx₀).mono fun x hx t => (hx t).2
  let γ : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r' =>
    if r' = r then G else fun p => S.strand r' p.2
  let ν : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r' =>
    if r' = r then H else fun p => S.framing r' p.2
  have hout : ∀ t r', ∀ s ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ s ∉ Ioo lo hi) →
      γ r' (t, s) = S.strand r' s ∧
        deriv (fun u => γ r' (t, u)) s = deriv (S.strand r') s ∧
        ν r' (t, s) = S.framing r' s := by
    intro t r' s hs hne
    by_cases hr : r' = r
    · subst hr
      have hne := hne.resolve_left (fun h => h rfl)
      simp only [γ, ν, if_true]
      exact ⟨(hGout t s hs hne).self_of_nhds, (hGout t s hs hne).deriv_eq,
        (hHout t s hs hne).self_of_nhds⟩
    · simp [γ, ν, hr]
  have hinside : ∀ t, ∀ s ∈ Icc lo hi, γ r (t, s) = τ (q (t, s)) ∧
      ν r (t, s) = fderiv ℝ τ (q (t, s)) (c, 0, 0) := fun t s hs => by
    simp only [γ, ν, if_true]
    exact ⟨(hGin t s hs).self_of_nhds, (hHin t s hs).self_of_nhds⟩
  let F : LooseFamily C :=
    { graph := S.graph
      colouring := S.colouring
      strand := γ
      framing := ν
      plaque := fun κ p => S.plaque κ p.2
      strand_contDiff := fun r' => by
        simp only [γ]
        split_ifs
        exacts [hGc, (hS.strand_contDiff r').comp contDiff_snd]
      framing_contDiff := fun r' => by
        simp only [ν]
        split_ifs
        exacts [hHc, (hS.framing_contDiff r').comp contDiff_snd]
      plaque_contDiff := fun κ => (hS.plaque_contDiff κ).comp contDiff_snd
      isLoose := fun t ht => isLoose_of_line hS hlo hlh hhi hL hc hτ
        (fun x hx => (hline x hx).self_of_nhds.1) hbox hplaque (w := fun z => W (t, z))
        ((hW.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) (hWmem t ht)
        (fun r' => by
          simp only [γ]
          split_ifs
          exacts [hGc.comp (contDiff_const.prodMk contDiff_id), hS.strand_contDiff r'])
        (fun r' => by
          simp only [ν]
          split_ifs
          exacts [hHc.comp (contDiff_const.prodMk contDiff_id), hS.framing_contDiff r'])
        (fun r' hr' => by
          simp only [γ, ν]
          split_ifs with hr
          exacts [⟨hGper (hr ▸ hr') t, hHper (hr ▸ hr') t⟩, hS.annular_periodic r' hr'])
        (fun r' s hs hne => hout t r' s hs hne)
        fun s hs => ⟨by simpa only [γ, if_true, hq] using hGin t s hs, (hinside t s hs).2⟩ }
  refine ⟨F, fun t ht => ?_⟩
  have hcut : cutFigure (F.shapeAt t) r lo hi = cutFigure S r lo hi :=
    cutFigure_congr S r (fun r' s hs hne => hout t r' s hs hne)
  rw [← hcut]
  exact shapeFigure_eq_cutFigure_line (F.shapeAt t) r hlo.le hlh hhi.le hL hc
    (((F.strand_contDiff r).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    hτd ((hW.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    fun x hx => hinside t x hx

/-- The cut box lies in the cube. -/
theorem cutBox_mem {e : ℝ} (he : e ∈ Ioo (0 : ℝ) (1 / 2)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : cutBox e p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨⟨x0, y0, z0⟩, x1, y1, z1⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at x0 y0 z0 x1 y1 z1
  simp only [cutBox, boxMap, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
    Prod.snd_one]
  exact ⟨⟨x0, by linarith, by nlinarith [he.1, he.2]⟩, x1, by linarith,
    by nlinarith [he.1, he.2]⟩

/-- Data whose figure is that of other data without a part of a strand have points of these. -/
theorem shapePoints_subset_of_cutFigure {S S₀ : Shape C} {r : Fin S.graph.ribbons} {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hfig₀ : shapeFigure S₀ = cutFigure S r lo hi) :
    shapePoints S₀ ⊆ shapePoints S := by
  intro p hp
  rw [shapePoints_eq_figure, hfig₀] at hp
  rw [shapePoints_eq_figure, shapeFigure_eq_cutFigure_sup S r hlo hhi]
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · exact Or.inl ⟨z, Or.inl hz, rfl⟩
  · refine Or.inr ?_
    simp only [mem_iUnion, exists_prop] at hp ⊢
    obtain ⟨w₀, hw₀, hpw⟩ := hp
    exact ⟨w₀, Or.inl hw₀, hpw⟩

/-- The points of data with the figure of other data and of a line in a box. -/
theorem shapePoints_eq_union_line {S' S₀ : Shape C} {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {w : ℝ → ℝ}
    {x : C × Bool} (hS' : shapeFigure S' = shapeFigure S₀ ⊔ (lane w x (Icc 0 1)).map τ) :
    shapePoints S' = shapePoints S₀ ∪ (fun z => τ (1 / 2, w z, z)) '' Icc 0 1 := by
  have e1 : Prod.fst '' ((lane w x (Icc 0 1)).map τ).1 =
      (fun z => τ (1 / 2, w z, z)) '' Icc 0 1 := by
    ext p
    constructor
    · rintro ⟨_, ⟨_, ⟨s, hs, a', -, b', -, e', rfl⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl⟩
  rw [shapePoints_eq_figure S', hS', shapePoints_eq_figure S₀, ← e1]
  simp [lane, curveFigureOn, Figure.map, image_union, union_assoc,
    union_comm, union_left_comm]

/-- Data that meet a collared box only in straight parts of a strand in the collars meet the box
itself only at the ends of these parts. -/
theorem ends_of_collar {S : Shape C} {r : Fin S.graph.ribbons} {lo hi L c ε : ℝ} (hlh : lo < hi)
    (hL : hi - lo = L) (hε : 0 ≤ ε) {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hinj : InjOn τ (collaredCube ε))
    (hline : ∀ x₀ ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L), ∀ᶠ x in 𝓝 x₀,
      S.strand r x = τ (1 / 2, 1 / 2, (x - lo) / L) ∧
        S.framing r x = fderiv ℝ τ (1 / 2, 1 / 2, (x - lo) / L) (c, 0, 0))
    (hbox : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      S.strand r' t ∈ τ '' collaredCube ε →
        r' = r ∧ t ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L))
    (r' : Fin S.graph.ribbons) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hne : r' ≠ r ∨ t ∉ Ioo lo hi)
    (hm : S.strand r' t ∈ τ '' Icc 0 1) : r' = r ∧ (t = lo ∨ t = hi) := by
  have hL0 : 0 < L := by linarith
  have hcube := Icc_subset_collaredCube hε
  obtain ⟨rfl, hw⟩ := hbox r' t ht hne (image_mono hcube hm)
  obtain ⟨p, hp, he⟩ := hm
  rw [(hline t hw).self_of_nhds.1] at he
  have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), (t - lo) / L) ∈ collaredCube ε := by
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_Icc, le_div_iff₀ hL0, div_le_iff₀ hL0]
    rcases hw with hw | hw <;> constructor <;> nlinarith [hw.1, hw.2]
  have hz : p.2.2 = (t - lo) / L :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hinj (hcube hp) hq he)
  obtain ⟨-, -, h1, h2⟩ := mem_Icc_space_iff.1 hp
  rw [hz, le_div_iff₀ hL0] at h1
  rw [hz, div_le_iff₀ hL0] at h2
  refine ⟨rfl, ?_⟩
  rcases hw with hw | hw
  · exact Or.inl (le_antisymm hw.2 (by linarith))
  · exact Or.inr (le_antisymm (by linarith) hw.1)

/-- A point of the image of the column over one point in a collared box. -/
theorem mem_image_column_iff {C : Type u} {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ε : ℝ}
    {x : C × Bool} {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    w ∈ (fun z => (τ z.1, fderiv ℝ τ z.1 z.2.1, fderiv ℝ τ z.1 z.2.2.1, z.2.2.2)) ''
        {z ∈ (boundary (FreeMonoidalCategory.of x)).column | z.1 ∈ collaredCube ε} ↔
      ∃ h ∈ Icc (-ε) (1 + ε), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ n : ℝ,
        w = (τ (1 / 2, 1 / 2, h), (a * outward x.2) • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1),
          b • fderiv ℝ τ (1 / 2, 1 / 2, h) (1, 0, 0) +
            n • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1), x.1) := by
  have e1 : ∀ (f : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) (k : ℝ), f (0, 0, k) = k • f (0, 0, 1) :=
    fun f k => by rw [← map_smul]; simp
  have e2 : ∀ (f : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) (y n : ℝ),
      f (y, 0, n) = y • f (1, 0, 0) + n • f (0, 0, 1) := fun f y n => by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  constructor
  · rintro ⟨⟨⟨p1, p2, h⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, X⟩,
      ⟨⟨_, rfl, a, ha, b, hb, h1, h2, h3, h4, h5, h6, h7, h8⟩, hm⟩, rfl⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    subst h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h, hm.2.2, a, ha, b, hb, n3, ?_⟩
    simp only [mul_one, mul_zero]
    rw [e1 _ (a * outward x.2), e2 _ b n3]
  · rintro ⟨h, hh, a, ha, b, hb, n, rfl⟩
    refine ⟨((1 / 2, 1 / 2, h), (0, 0, a * outward x.2), (b, 0, n), x.1),
      ⟨⟨_, rfl, a, ha, b, hb, rfl, rfl, rfl, rfl, rfl, (mul_one b).symm, (mul_zero b).symm, rfl⟩,
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hh⟩⟩, ?_⟩
    change ((_ : ℝ × ℝ × ℝ), fderiv ℝ τ _ _, fderiv ℝ τ _ _, x.1) = _
    rw [e1 _ (a * outward x.2), e2 _ b n]

/-- A parameter in the straight parts of a strand in the collars lies in the interval, and its
height lies in the collared interval, outside the part between. -/
theorem collar_window {lo hi L ε : ℝ} (hlh : lo < hi) (hL : hi - lo = L) (hε : 0 < ε)
    (hlo' : 0 ≤ lo - ε * L) (hhi' : hi + ε * L ≤ 1) :
    ∀ t ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L),
      t ∈ Icc (0 : ℝ) 1 ∧ (t - lo) / L ∈ Icc (-ε) (1 + ε) ∧ t ∉ Ioo lo hi := by
  have hL0 : 0 < L := by linarith
  have hεL : 0 < ε * L := mul_pos hε hL0
  intro t ht
  rw [mem_Icc (a := -ε), le_div_iff₀ hL0, div_le_iff₀ hL0]
  rcases ht with ht | ht
  · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => by linarith [ht.2, h.1]⟩
  · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => by linarith [ht.1, h.2]⟩

/-- The velocity of a strand where it runs straight in a box. -/
theorem deriv_of_straight {γ : ℝ → ℝ × ℝ × ℝ} {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hτd : Differentiable ℝ τ) {lo L t : ℝ}
    (h : ∀ᶠ y in 𝓝 t, γ y = τ (1 / 2, 1 / 2, (y - lo) / L)) :
    deriv γ t = L⁻¹ • fderiv ℝ τ (1 / 2, 1 / 2, (t - lo) / L) (0, 0, 1) := by
  have hz : HasDerivAt (fun y : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), (y - lo) / L))
      (0, 0, L⁻¹) t :=
    (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk
      (by simpa using ((hasDerivAt_id t).sub_const lo).div_const L))
  rw [EventuallyEq.deriv_eq h, deriv_comp_space (hτd _) hz.differentiableAt, hz.deriv, ← map_smul]
  simp

/-- The elements in a collared box of the figure of data without a part of a strand, when the
strand runs straight through the collars and the rest does not meet them: those of the column
outside the cube. -/
theorem cutFigure_collar {S : Shape C} {r : Fin S.graph.ribbons} {lo hi L c ε : ℝ} (hlh : lo < hi)
    (hL : hi - lo = L) (hc : 0 < c) (hε : 0 < ε) (hlo' : 0 ≤ lo - ε * L)
    (hhi' : hi + ε * L ≤ 1) {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτd : Differentiable ℝ τ)
    (hline : ∀ x₀ ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L), ∀ᶠ x in 𝓝 x₀,
      S.strand r x = τ (1 / 2, 1 / 2, (x - lo) / L) ∧
        S.framing r x = fderiv ℝ τ (1 / 2, 1 / 2, (x - lo) / L) (c, 0, 0))
    (hbox : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      S.strand r' t ∈ τ '' collaredCube ε →
        r' = r ∧ t ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L)) :
    (∀ z ∈ (cutFigure S r lo hi).1, z.1 ∈ τ '' collaredCube ε →
      ∃ h ∈ Icc (-ε) (1 + ε), h ∉ Ioo (0 : ℝ) 1 ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ n : ℝ,
        z = (τ (1 / 2, 1 / 2, h),
          (a * outward (S.graph.dir r)) • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1),
          b • fderiv ℝ τ (1 / 2, 1 / 2, h) (1, 0, 0) +
            n • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1), S.colouring.ribbon r)) ∧
      ∀ h ∈ Icc (-ε) (1 + ε), h ∉ Ioo (0 : ℝ) 1 → ∀ a > (0 : ℝ), ∀ b > (0 : ℝ), ∀ n : ℝ,
        ((τ (1 / 2, 1 / 2, h),
          (a * outward (S.graph.dir r)) • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1),
          b • fderiv ℝ τ (1 / 2, 1 / 2, h) (1, 0, 0) +
            n • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1), S.colouring.ribbon r) : _) ∈
          (cutFigure S r lo hi).1 := by
  have hL0 : 0 < L := by linarith
  have hwin := collar_window hlh hL hε hlo' hhi'
  have hd := fun t ht => deriv_of_straight hτd ((hline t ht).mono fun _ hy => hy.1)
  constructor
  · rintro _ ⟨r', t, ht, hne, a, ha, b, hb, n, rfl⟩ hm
    obtain ⟨rfl, hw⟩ := hbox r' t ht hne hm
    obtain ⟨e1, e2⟩ := (hline t hw).self_of_nhds
    refine ⟨_, (hwin t hw).2.1, fun h => (hwin t hw).2.2 ?_, a * L⁻¹,
      mul_pos ha (inv_pos.2 hL0), b * c, mul_pos hb hc, n * L⁻¹, ?_⟩
    · rw [mem_Ioo, lt_div_iff₀ hL0, div_lt_iff₀ hL0] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [hd t hw, e1, e2, smul_smul, smul_smul, mul_right_comm,
        show ((c : ℝ), (0 : ℝ), (0 : ℝ)) = c • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_smul,
        smul_smul]
  · intro h hh hh' a ha b hb n
    have hz : (lo + L * h - lo) / L = h := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hL0.ne']
    have hw : lo + L * h ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L) := by
      by_cases hm : h ≤ 0
      · exact Or.inl ⟨by nlinarith [hh.1], by nlinarith⟩
      · have : 1 ≤ h := not_lt.1 fun h1 => hh' ⟨not_le.1 hm, h1⟩
        exact Or.inr ⟨by nlinarith, by nlinarith [hh.2]⟩
    obtain ⟨ht, -, hni⟩ := hwin _ hw
    obtain ⟨e1, e2⟩ := (hline _ hw).self_of_nhds
    refine ⟨r, lo + L * h, ht, Or.inr hni, a * L, mul_pos ha hL0, b / c, div_pos hb hc,
      n * L, ?_⟩
    rw [hd _ hw, e1, e2, hz, smul_smul, smul_smul,
      show ((c : ℝ), (0 : ℝ), (0 : ℝ)) = c • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_smul,
      smul_smul, div_mul_cancel₀ _ hc.ne', mul_right_comm (a * L),
      mul_inv_cancel_right₀ hL0.ne', mul_inv_cancel_right₀ hL0.ne']

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The elements of a straight line in a box. -/
theorem lane_map_straight {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτd : Differentiable ℝ τ) (x : C × Bool) :
    ((lane (fun _ => (1 / 2 : ℝ)) x (Icc 0 1)).map τ).1 =
      {w | ∃ h ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ n : ℝ,
        w = (τ (1 / 2, 1 / 2, h), (a * outward x.2) • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1),
          b • fderiv ℝ τ (1 / 2, 1 / 2, h) (1, 0, 0) +
            n • fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1), x.1)} := by
  have hl : Differentiable ℝ (laneCurve fun _ => (1 / 2 : ℝ)) :=
    differentiable_laneCurve (differentiable_const _)
  have hγ : ∀ h : ℝ, deriv (τ ∘ laneCurve fun _ => (1 / 2 : ℝ)) h =
      fderiv ℝ τ (1 / 2, 1 / 2, h) (0, 0, 1) := fun h => by
    have h1 : HasDerivAt (laneCurve fun _ => (1 / 2 : ℝ)) (0, 0, 1) h :=
      (hasDerivAt_const h _).prodMk ((hasDerivAt_const h _).prodMk (hasDerivAt_id h))
    rw [fderiv_comp_deriv h (hτd _) (hl h), h1.deriv]
    rfl
  rw [lane, curveFigureOn_map hτd hl]
  simp only [curveFigureOn, hγ, laneCurve, comp_apply]

/-- **Loose data without a part of a strand are data outside a box.** Let the strand `r` of loose
data run straight through the collars of the box `τ` below `lo` and above `hi = lo + L`, and let
the data without the part between meet the collared box there alone. -/
theorem exists_cutOuter {S : Shape C} (hS : S.IsLoose) {r : Fin S.graph.ribbons}
    {lo hi L c ε : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1) (hL : hi - lo = L)
    (hc : 0 < c) (hε : 0 < ε) (hlo' : 0 ≤ lo - ε * L) (hhi' : hi + ε * L ≤ 1)
    {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτ : IsBoxes fun _ : Unit => τ)
    (hinj : InjOn τ (collaredCube ε))
    (hline : ∀ x₀ ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L), ∀ᶠ x in 𝓝 x₀,
      S.strand r x = τ (1 / 2, 1 / 2, (x - lo) / L) ∧
        S.framing r x = fderiv ℝ τ (1 / 2, 1 / 2, (x - lo) / L) (c, 0, 0))
    (hbox : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      S.strand r' t ∈ τ '' collaredCube ε →
        r' = r ∧ t ∈ Icc (lo - ε * L) lo ∪ Icc hi (hi + ε * L))
    (hplaque : ∀ κ, ∀ q ∈ unitSquare, S.plaque κ q ∉ τ '' collaredCube ε) :
    ∃ S₀ : Shape C,
      IsOuter (fun _ : Unit => τ)
        (fun _ => boundary (FreeMonoidalCategory.of (S.colouring.ribbon r, S.graph.dir r)))
        (fun _ => boundary (FreeMonoidalCategory.of (S.colouring.ribbon r, S.graph.dir r))) S₀ ∧
      shapeFigure S₀ = cutFigure S r lo hi := by
  set x : C × Bool := (S.colouring.ribbon r, S.graph.dir r) with hx
  have hL0 : 0 < L := by linarith
  have hεL : 0 < ε * L := mul_pos hε hL0
  have hcube := Icc_subset_collaredCube hε.le
  have hq : ∀ h ∈ Icc (-ε) (1 + ε), ((1 / 2 : ℝ), (1 / 2 : ℝ), h) ∈ collaredCube ε := fun h hh =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hh⟩
  have hends := ends_of_collar hlh hL hε.le hinj hline hbox
  have hline' : ∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ y in 𝓝 x₀,
      S.strand r y = τ (1 / 2, 1 / 2, (y - lo) / L) ∧
        S.framing r y = fderiv ℝ τ (1 / 2, 1 / 2, (y - lo) / L) (c, 0, 0) := fun x₀ hx₀ =>
    hline x₀ (by
      rcases hx₀ with e | e <;> rw [e]
      exacts [Or.inl ⟨by linarith, le_rfl⟩, Or.inr ⟨le_rfl, by linarith⟩])
  obtain ⟨F, hF⟩ := exists_boxLineFamily hS hlo hlh hhi hL hc hτ hline' hends
    (fun κ q hq' h => hplaque κ q hq' (image_mono hcube h))
    (W := fun _ => 1 / 2) contDiff_const (fun _ _ _ _ => by norm_num)
    (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hfig := hF 0 h0
  -- the points of the figure in the collars
  have hτd : Differentiable ℝ τ := hτ.differentiable ()
  obtain ⟨hcut, hback⟩ := cutFigure_collar hlh hL hc hε hlo' hhi' hτd hline hbox
  have hlane := lane_map_straight hτd x
  have hstraight : IsStraightThrough τ (boundary (FreeMonoidalCategory.of x)) ε
      (shapeFigure (F.shapeAt 0)) := by
    rw [hfig]
    refine ⟨?_, ?_⟩
    · rintro w (⟨κ, rfl⟩ | hw) q
      · exact hplaque κ _ q.2
      · simp [lane, curveFigureOn, Figure.map] at hw
    ext w
    rw [mem_image_column_iff]
    constructor
    · rintro ⟨hw | hw, hm⟩
      · obtain ⟨h, hh, -, rest⟩ := hcut w hw hm
        exact ⟨h, hh, rest⟩
      · obtain ⟨h, hh, rest⟩ := hlane.subset hw
        exact ⟨h, ⟨by linarith [hh.1], by linarith [hh.2]⟩, rest⟩
    · rintro ⟨h, hh, a, ha, b, hb, n, rfl⟩
      refine ⟨?_, mem_image_of_mem τ (hq h hh)⟩
      by_cases hm : h ∈ Icc (0 : ℝ) 1
      · exact Or.inr (hlane.symm.subset ⟨h, hm, a, ha, b, hb, n, rfl⟩)
      · exact Or.inl (hback h hh (fun h' => hm (Ioo_subset_Icc_self h')) a ha b hb n)
  obtain ⟨P, hP, hPfig⟩ := exists_cut (A := fun _ => boundary (FreeMonoidalCategory.of x))
    hτ hε (fun _ => hinj) (fun _ _ hne => absurd (Subsingleton.elim _ _) hne) (F.isLoose 0 h0)
    fun _ => hstraight
  refine ⟨P, hP, hPfig.trans ?_⟩
  change (({z ∈ (shapeFigure (F.shapeAt 0)).1 | _}, (shapeFigure (F.shapeAt 0)).2) : Figure C) = _
  rw [hfig]
  refine Prod.ext (Set.ext fun w => ⟨?_, fun hw => ⟨Or.inl hw, fun _ hm => ?_⟩⟩)
    (by simp [lane, curveFigureOn, Figure.map])
  · rintro ⟨hw | hw, hno⟩
    · exact hw
    obtain ⟨h, hh, a, ha, b, hb, n, rfl⟩ := hlane.subset hw
    refine hback h ⟨by linarith [hh.1], by linarith [hh.2]⟩ (fun h' => ?_) a ha b hb n
    exact hno () ⟨_, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, h'⟩, rfl⟩
  · obtain ⟨p, hp, hpw⟩ := hm
    have hpc : p ∈ collaredCube ε :=
      ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
    obtain ⟨h, hh, hni, a, -, b, -, n, rfl⟩ := hcut w hw ⟨p, hpc, hpw⟩
    have : p.2.2 = h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hinj hpc (hq h hh) hpw)
    exact hni (this ▸ hp.2.2)

end LatticeConjectures.Skein
