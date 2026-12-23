/-
The crosscut along a fork.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.TipChart
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkCut

/-!
# The crosscut along a fork

Two strips of a fork run from the disc of its vertex to the rim.  One long side of each strip and
the part of the circle of the disc between them make up an arc from rim to rim, which contains the
end of the third strip and does not cut the fork.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFork.exists_crosscut`: the arc.
* `FurtherTheorems.GraphLikeBasis.exists_disc_union_strip_mem_nhds`: a disc and a strip which ends in
  it are a neighbourhood of a point of the end.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Jordan Skein FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Circle

variable {F : Type*} [TopologicalSpace F] [T2Space F] {γ : ℝ → F}

/-- An embedded arc on an embedded line is an interval of it. -/
theorem exists_interval_of_arc {e : ℝ → F} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Ioo a b)) (he : ContinuousOn e (Icc (-1) 1)) (hei : InjOn e (Icc (-1) 1))
    (hsub : e '' Icc (-1) 1 ⊆ γ '' Icc a b) (ha : γ a ∉ e '' Icc (-1) 1)
    (hb : γ b ∉ e '' Icc (-1) 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ c d, a < c ∧ c < d ∧ d < b ∧
      γ '' Icc c d = e '' Icc (-1) 1 ∧ γ c = e (-σ) ∧ γ d = e σ := by
  set P := Icc a b ∩ γ ⁻¹' (e '' Icc (-1) 1)
  have hPo : P ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_ne ht.1.1 fun h => ha (h ▸ ht.2), lt_of_le_of_ne ht.1.2 fun h => hb (h ▸ ht.2)⟩
  have hPc : IsCompact P := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn he).isClosed) inter_subset_left
  have hP : γ '' P = e '' Icc (-1) 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ht.2) fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := hsub hx
    exact ⟨t, ⟨ht, hx⟩, rfl⟩
  set θ : ℝ → ℝ := fun s => Function.invFunOn γ P (e s)
  have hθ : ∀ s ∈ Icc (-1 : ℝ) 1, θ s ∈ P ∧ γ (θ s) = e s := fun s hs => by
    have h : e s ∈ γ '' P := hP ▸ mem_image_of_mem e hs
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hθc : ContinuousOn θ (Icc (-1) 1) :=
    (continuousOn_invFunOn hPc (hγ.mono inter_subset_left) (hinj.mono hPo)).comp he
      fun s hs => hP ▸ mem_image_of_mem e hs
  have hθi : InjOn θ (Icc (-1) 1) := fun s hs t ht h =>
    hei hs ht (by rw [← (hθ s hs).2, ← (hθ t ht).2, h])
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have himg : ∀ c d, θ '' Icc (-1) 1 = Icc c d → γ '' Icc c d = e '' Icc (-1) 1 := by
    rintro c d h
    rw [← h, image_image]
    exact image_congr fun s hs => (hθ s hs).2
  rcases hθc.strictMonoOn_of_injOn_Icc' (by norm_num) hθi with h | h
  · refine ⟨1, Or.inl rfl, θ (-1), θ 1, (hPo (hθ _ hl).1).1, h hl hr (by norm_num),
      (hPo (hθ _ hr).1).2, himg _ _ (Subset.antisymm ?_
        (intermediate_value_Icc (by norm_num) hθc)), (hθ _ hl).2, (hθ _ hr).2⟩
    exact image_subset_iff.2 fun s hs => ⟨h.monotoneOn hl hs hs.1, h.monotoneOn hs hr hs.2⟩
  · refine ⟨-1, Or.inr rfl, θ 1, θ (-1), (hPo (hθ _ hr).1).1, h hl hr (by norm_num),
      (hPo (hθ _ hl).1).2, himg _ _ (Subset.antisymm ?_
        (intermediate_value_Icc' (by norm_num) hθc)), by rw [neg_neg]; exact (hθ _ hr).2,
      (hθ _ hl).2⟩
    exact image_subset_iff.2 fun s hs => ⟨h.antitoneOn hs hr hs.2, h.antitoneOn hl hs hs.1⟩

/-- On a circle, run once by the periodic curve `γ`, two disjoint intervals are followed by an arc
from the end of the second to the beginning of the first, which contains every connected set off
the intervals through a point of it. -/
theorem exists_arc_of_intervals {p : ℝ} (hγ : Continuous γ) (hper : Function.Periodic γ p)
    (hinj : ∀ s t, γ s = γ t → |s - t| < p → s = t) {c₁ d₁ c₂ d₂ : ℝ} (h0 : 0 < c₁) (h1 : c₁ < d₁)
    (h2 : d₁ < c₂) (h3 : c₂ < d₂) (h4 : d₂ < p) {E : Set F} (hE : IsPreconnected E)
    (hE0 : γ 0 ∈ E) (hEγ : E ⊆ range γ) (hE1 : Disjoint E (γ '' Icc c₁ d₁))
    (hE2 : Disjoint E (γ '' Icc c₂ d₂)) :
    ∃ B, IsArc B (γ c₁) (γ d₂) ∧ B ⊆ range γ ∧ B ∩ γ '' Icc c₁ d₁ = {γ c₁} ∧
      B ∩ γ '' Icc c₂ d₂ = {γ d₂} ∧ E ⊆ B := by
  have hd : γ (d₂ - p) = γ d₂ := hper.sub_eq d₂
  have key : ∀ t ∈ Icc (d₂ - p) c₁, ∀ s ∈ Icc c₁ d₂, γ t = γ s →
      (t = c₁ ∧ s = c₁) ∨ (t = d₂ - p ∧ s = d₂) := by
    rintro t ⟨t1, t2⟩ s ⟨s1, s2⟩ h
    by_cases hlt : |t - s| < p
    · have := hinj t s h hlt
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith), not_lt] at hlt
      exact Or.inr ⟨by linarith, by linarith⟩
  have hmem0 : (0 : ℝ) ∈ Icc (d₂ - p) c₁ := ⟨by linarith, h0.le⟩
  refine ⟨γ '' Icc (d₂ - p) c₁, ?_, image_subset_range _ _, ?_, ?_, ?_⟩
  · refine hd ▸ (IsArc.of_Icc (by linarith) hγ.continuousOn fun s hs t ht h => ?_).symm
    exact hinj s t h (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
  · refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨mem_image_of_mem γ ⟨by linarith, le_rfl⟩, mem_image_of_mem γ ⟨le_rfl, h1.le⟩⟩)
    rintro _ ⟨⟨t, ht, rfl⟩, s, hs, h⟩
    rcases key t ht s ⟨hs.1, by linarith [hs.2]⟩ h.symm with ⟨rfl, -⟩ | ⟨-, h'⟩
    · rfl
    · linarith [hs.2]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨hd ▸ mem_image_of_mem γ ⟨le_rfl, by linarith⟩, mem_image_of_mem γ ⟨h3.le, le_rfl⟩⟩)
    rintro _ ⟨⟨t, ht, rfl⟩, s, hs, h⟩
    rcases key t ht s ⟨by linarith [hs.1], hs.2⟩ h.symm with ⟨-, h'⟩ | ⟨rfl, -⟩
    · linarith [hs.1]
    · exact hd
  · have hcov : ∀ x ∈ E, x ∈ γ '' Icc (d₂ - p) c₁ ∨ x ∈ γ '' Icc c₁ d₂ := by
      intro x hx
      obtain ⟨t, rfl⟩ := hEγ hx
      obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico (by linarith : 0 < p) t (d₂ - p)
      rw [hst]
      rcases le_total s c₁ with h | h
      · exact Or.inl (mem_image_of_mem γ ⟨hs.1, h⟩)
      · exact Or.inr (mem_image_of_mem γ ⟨h, by linarith [hs.2]⟩)
    have hclosed : ∀ a b : ℝ, IsOpen (γ '' Icc a b)ᶜ := fun a b =>
      (isCompact_Icc.image hγ).isClosed.isOpen_compl
    have hun : E ⊆ (γ '' Icc c₁ d₂)ᶜ ∪ (γ '' Icc (d₂ - p) c₁)ᶜ := by
      rintro x hx
      by_contra hn
      rw [mem_union, not_or, mem_compl_iff, mem_compl_iff, not_not, not_not] at hn
      obtain ⟨⟨s, hs, rfl⟩, t, ht, h⟩ := hn
      rcases key t ht s hs h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact disjoint_left.1 hE1 hx (mem_image_of_mem γ ⟨le_rfl, h1.le⟩)
      · exact disjoint_left.1 hE2 hx (mem_image_of_mem γ ⟨h3.le, le_rfl⟩)
    rcases isPreconnected_iff_subset_of_disjoint.1 hE _ _ (hclosed c₁ d₂) (hclosed (d₂ - p) c₁)
      hun (eq_empty_of_forall_notMem fun x hx => (hcov x hx.1).elim hx.2.2 hx.2.1) with h | h
    · exact fun x hx => (hcov x hx).resolve_right (h hx)
    · exact absurd (mem_image_of_mem γ hmem0) (h hE0)

/-- Two disjoint arcs and a connected set lie apart on a circle.  Then the set lies on an arc of the
circle which joins an end of the first arc to one of the second and meets them in these points
only. -/
theorem exists_arc_on_circle {φ : ℂ → F} (hφ : ContinuousOn φ (sphere 0 1))
    (hinj : InjOn φ (sphere 0 1)) {e : Bool → ℝ → F} (he : ∀ i, ContinuousOn (e i) (Icc (-1) 1))
    (hei : ∀ i, InjOn (e i) (Icc (-1) 1)) (hes : ∀ i, e i '' Icc (-1) 1 ⊆ φ '' sphere 0 1)
    (hd : Disjoint (e false '' Icc (-1) 1) (e true '' Icc (-1) 1)) {E : Set F} (hE : IsConnected E)
    (hEs : E ⊆ φ '' sphere 0 1) (hEd : ∀ i, Disjoint E (e i '' Icc (-1) 1)) :
    ∃ (B : Set F) (s : Bool → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      IsArc B (e false (s false)) (e true (s true)) ∧ B ⊆ φ '' sphere 0 1 ∧
      (∀ i, B ∩ e i '' Icc (-1) 1 = {e i (s i)}) ∧ E ⊆ B := by
  obtain ⟨m, hm⟩ := hE.nonempty
  obtain ⟨z₀, hz₀, rfl⟩ := hEs hm
  have hz : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.1 hz₀
  have hz0 : z₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  have hsph : ∀ t : ℝ, z₀ * Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul]
  let γ : ℝ → F := fun t => φ (z₀ * Complex.exp (t * Complex.I))
  have hγ : Continuous γ := hφ.comp_continuous (by fun_prop) hsph
  have hγ0 : γ 0 = φ z₀ := by simp [γ]
  have hper : Function.Periodic γ (2 * Real.pi) := fun t => by
    simp only [γ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hγi : ∀ s t, γ s = γ t → |s - t| < 2 * Real.pi → s = t := by
    intro s t h hst
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ hz0 (hinj (hsph s) (hsph t) h))
    have h1 : s = t + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have h2 : |(n : ℝ)| < 1 := by
      rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hst
      exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
    have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    simpa [h3] using h1
  have hrange : range γ = φ '' sphere 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun t => mem_image_of_mem φ (hsph t)) ?_
    rintro _ ⟨z, hz', rfl⟩
    refine ⟨Complex.arg (z / z₀), congrArg φ ?_⟩
    have h1 : ‖z / z₀‖ = 1 := by rw [norm_div, hz, mem_sphere_zero_iff_norm.1 hz', div_one]
    have h2 := Complex.norm_mul_exp_arg_mul_I (z / z₀)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    rw [h2, mul_div_cancel₀ _ hz0]
  have hIcc : range γ = γ '' Icc 0 (2 * Real.pi) := by
    rw [← hper.image_Icc Real.two_pi_pos 0, zero_add]
  have hnot : ∀ i, γ 0 ∉ e i '' Icc (-1) 1 := fun i h => disjoint_left.1 (hEd i) hm (hγ0 ▸ h)
  have h2π : γ (2 * Real.pi) = γ 0 := by simpa using hper 0
  choose σ hσ c d hc hcd hd' hi h1 h2 using fun i => exists_interval_of_arc
    (a := 0) (b := 2 * Real.pi) hγ.continuousOn (fun s hs t ht h => hγi s t h
      (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)) (he i) (hei i)
    (hIcc ▸ hrange ▸ hes i) (hnot i) (h2π ▸ hnot i)
  have hσ' : ∀ i, -σ i = 1 ∨ -σ i = -1 := fun i => by
    rcases hσ i with h | h <;> simp [h]
  have hE' : ∀ i, Disjoint E (γ '' Icc (c i) (d i)) := fun i => hi i ▸ hEd i
  have hlt : d false < c true ∨ d true < c false := by
    by_contra! hn
    refine disjoint_left.1 hd (?_ : γ (max (c false) (c true)) ∈ _) ?_
    · exact hi false ▸ mem_image_of_mem γ ⟨le_max_left _ _, max_le (hcd false).le hn.1⟩
    · exact hi true ▸ mem_image_of_mem γ ⟨le_max_right _ _, max_le hn.2 (hcd true).le⟩
  rcases hlt with hlt | hlt
  · obtain ⟨B, hB, hBs, hB1, hB2, hEB⟩ := exists_arc_of_intervals hγ hper hγi (hc false)
      (hcd false) hlt (hcd true) (hd' true) hE.isPreconnected (hγ0 ▸ hm) (hrange ▸ hEs) (hE' false)
      (hE' true)
    refine ⟨B, fun i => if i then σ true else -σ false, ?_, ?_, hrange ▸ hBs, ?_, hEB⟩
    · exact Bool.forall_bool.2 ⟨hσ' false, hσ true⟩
    · exact (h1 false ▸ h2 true ▸ hB :)
    · refine Bool.forall_bool.2 ⟨?_, ?_⟩
      · exact (hi false ▸ h1 false ▸ hB1 :)
      · exact (hi true ▸ h2 true ▸ hB2 :)
  · obtain ⟨B, hB, hBs, hB1, hB2, hEB⟩ := exists_arc_of_intervals hγ hper hγi (hc true)
      (hcd true) hlt (hcd false) (hd' false) hE.isPreconnected (hγ0 ▸ hm) (hrange ▸ hEs) (hE' true)
      (hE' false)
    refine ⟨B, fun i => if i then -σ true else σ false, ?_, ?_, hrange ▸ hBs, ?_, hEB⟩
    · exact Bool.forall_bool.2 ⟨hσ false, hσ' true⟩
    · exact (h1 true ▸ h2 false ▸ hB :).symm
    · refine Bool.forall_bool.2 ⟨?_, ?_⟩
      · exact (hi false ▸ h2 false ▸ hB2 :)
      · exact (hi true ▸ h1 true ▸ hB1 :)

end Circle

/-- Two rectangles end on the circle of a closed disc.  One long side of each and a part of the
circle make up an arc which contains a given connected part of the circle off the rectangles.  What
the arc and the outer ends leave of the disc and the rectangles is connected and dense. -/
theorem exists_crosscut_of_rects {F : Type*} [TopologicalSpace F] [T2Space F] {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    {R : Bool → ℝ × ℝ → F} (hR : ∀ i, ContinuousOn (R i) bandRect) (hRi : ∀ i, InjOn (R i) bandRect)
    (hRd : ∀ i j, i ≠ j → Disjoint (R i '' bandRect) (R j '' bandRect))
    (hRφ : ∀ i, ∀ q ∈ bandRect, R i q ∈ φ '' closedBall 0 1 → q.1 = 0)
    (hRs : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, R i (0, s) ∈ φ '' sphere 0 1) {E : Set F}
    (hE : IsConnected E) (hEs : E ⊆ φ '' sphere 0 1) (hEd : ∀ i, Disjoint E (R i '' bandRect)) :
    ∃ (A T : Set F) (p : Bool → F), IsArc A (p false) (p true) ∧
      A ⊆ φ '' closedBall 0 1 ∪ ⋃ i, R i '' bandRect ∧
      (∀ i, A ∩ (fun s => R i (1, s)) '' Icc (-1) 1 = {p i}) ∧ E ⊆ A ∧ IsPreconnected T ∧
      T ⊆ φ '' closedBall 0 1 ∪ ⋃ i, R i '' bandRect ∧
      Disjoint T (A ∪ ⋃ i, (fun s => R i (1, s)) '' Icc (-1) 1) ∧ φ '' closedBall 0 1 \ A ⊆ T ∧
      φ '' closedBall 0 1 ∪ ⋃ i, R i '' bandRect ⊆ closure T := by
  set D := φ '' closedBall 0 1
  have h0 : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → ((0 : ℝ), s) ∈ bandRect := fun h =>
    ⟨⟨le_rfl, zero_le_one⟩, h⟩
  have h1 : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → ((1 : ℝ), s) ∈ bandRect := fun h =>
    ⟨⟨zero_le_one, le_rfl⟩, h⟩
  have hsub : ∀ i, (fun s => R i (0, s)) '' Icc (-1) 1 ⊆ R i '' bandRect := fun i =>
    image_subset_iff.2 fun s hs => mem_image_of_mem (R i) (h0 hs)
  obtain ⟨B, s, hs, hB, hBs, hBe, hEB⟩ := exists_arc_on_circle (hφ.mono sphere_subset_closedBall)
    (hinj.mono sphere_subset_closedBall) (e := fun i s => R i (0, s))
    (fun i => (hR i).comp (by fun_prop) fun s hs => h0 hs)
    (fun i s hs t ht h => (Prod.ext_iff.1 (hRi i (h0 hs) (h0 ht) h)).2)
    (fun i => image_subset_iff.2 fun s hs => hRs i s hs)
    ((hRd false true (by simp)).mono (hsub _) (hsub _)) hE hEs
    fun i => (hEd i).mono_right (hsub i)
  have hBD : B ⊆ D := hBs.trans (image_mono sphere_subset_closedBall)
  have hs1 : ∀ i, s i ∈ Icc (-1 : ℝ) 1 := fun i => by rcases hs i with h | h <;> simp [h]
  have hx : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, (x, s i) ∈ bandRect := fun i x hx => ⟨hx, hs1 i⟩
  set O : Bool → Set F := fun i => (fun s => R i (1, s)) '' Icc (-1) 1
  set P : Bool → Set F := fun i => (fun x => R i (x, s i)) '' Icc 0 1
  have hPR : ∀ i, P i ⊆ R i '' bandRect := fun i =>
    image_subset_iff.2 fun x h => mem_image_of_mem (R i) (hx i x h)
  have hOR : ∀ i, O i ⊆ R i '' bandRect := fun i =>
    image_subset_iff.2 fun s h => mem_image_of_mem (R i) (h1 h)
  have hP : ∀ i, IsArc (P i) (R i (0, s i)) (R i (1, s i)) := fun i =>
    IsArc.of_Icc zero_lt_one ((hR i).comp (by fun_prop) fun x h => hx i x h)
      fun x h y h' e => (Prod.ext_iff.1 (hRi i (hx i x h) (hx i y h') e)).1
  have hBi : ∀ i, R i (0, s i) ∈ B := fun i =>
    (hBe i ▸ mem_singleton _ : R i (0, s i) ∈ B ∩ _).1
  have hPD : ∀ i, ∀ x ∈ P i, x ∈ D → x = R i (0, s i) := by
    rintro i _ ⟨x, h, rfl⟩ h'
    have : x = 0 := hRφ i _ (hx i x h) h'
    rw [this]
  have hPB : ∀ i, P i ∩ B = {R i (0, s i)} := fun i => Subset.antisymm
    (fun x h => hPD i x h.1 (hBD h.2)) (singleton_subset_iff.2 ⟨(hP i).left_mem, hBi i⟩)
  have hA : IsArc (P false ∪ B ∪ P true) (R false (1, s false)) (R true (1, s true)) := by
    refine ((hP false).symm.union hB (hPB false)).union (hP true) ?_
    rw [union_inter_distrib_right, inter_comm B, hPB,
      ((hRd false true (by simp)).mono (hPR _) (hPR _)).inter_eq, empty_union]
  have hAi : ∀ x, x ∈ P false ∪ B ∪ P true ↔ x ∈ B ∨ ∃ i, x ∈ P i := fun x => by
    simp only [mem_union, Bool.exists_bool]
    tauto
  have hOD : ∀ i, ∀ x ∈ O i, x ∉ D := by
    rintro i _ ⟨t, ht, rfl⟩ h
    exact one_ne_zero (hRφ i _ (h1 ht) h)
  have hball : D ⊆ closure (φ '' ball 0 1) := by
    have h := hφ
    rw [← closure_ball (0 : ℂ) one_ne_zero] at h
    have h' := h.image_closure
    rwa [closure_ball (0 : ℂ) one_ne_zero] at h'
  have hBb : φ '' ball 0 1 ⊆ D \ B := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem φ (ball_subset_closedBall hz), fun h => ?_⟩
    obtain ⟨w, hw, hwz⟩ := hBs h
    rw [hinj (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    exact (mem_ball.1 hz).ne (mem_sphere.1 hw)
  set U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1
  have hU : closure U = bandRect := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    rfl
  have hRU : ∀ i, R i '' bandRect ⊆ closure (R i '' U) := fun i => by
    have h := hR i
    rw [← hU] at h ⊢
    exact h.image_closure
  have hUsub : U ⊆ bandRect := hU ▸ subset_closure
  set Q : Bool → Set F := fun i => R i '' bandRect \ (P i ∪ O i)
  have hQ : ∀ i, ∀ q ∈ bandRect, q.1 ≠ 1 → q.2 ≠ s i → R i q ∈ Q i := by
    refine fun i q hq hq1 hq2 => ⟨mem_image_of_mem (R i) hq, ?_⟩
    rintro (⟨x, h, hxq⟩ | ⟨t, ht, htq⟩)
    · exact hq2 (Prod.ext_iff.1 (hRi i (hx i x h) hq hxq)).2.symm
    · exact hq1 (Prod.ext_iff.1 (hRi i (h1 ht) hq htq)).1.symm
  have hUQ : ∀ i, R i '' U ⊆ Q i := fun i => by
    rintro _ ⟨q, hq, rfl⟩
    refine hQ i q (hUsub hq) hq.1.2.ne fun h => ?_
    have := hq.2
    rcases hs i with h' | h' <;> rw [h, h'] at this <;> simp at this
  have hQc : ∀ i, IsPreconnected (Q i) := fun i =>
    (((convex_Ioo 0 1).prod (convex_Ioo (-1) 1)).isPreconnected.image _
      ((hR i).mono hUsub)).subset_closure (hUQ i) (sdiff_subset.trans (hRU i))
  have hDc : IsPreconnected (D \ B) := ((convex_ball 0 1).isPreconnected.image _
    (hφ.mono ball_subset_closedBall)).subset_closure hBb (sdiff_subset.trans hball)
  have hs0 : ∀ i, (0 : ℝ) ≠ s i := fun i => by rcases hs i with h | h <;> simp [h]
  have hmid : ∀ i, R i (0, 0) ∈ D \ B ∧ R i (0, 0) ∈ Q i := fun i => by
    have hm : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    refine ⟨⟨image_mono sphere_subset_closedBall (hRs i 0 hm), fun h => ?_⟩,
      hQ i _ (h0 hm) zero_ne_one (hs0 i)⟩
    have h' : R i (0, 0) ∈ B ∩ (fun s => R i (0, s)) '' Icc (-1) 1 := ⟨h, 0, hm, rfl⟩
    rw [hBe i] at h'
    exact hs0 i (Prod.ext_iff.1 (hRi i (h0 hm) (h0 (hs1 i)) h')).2
  refine ⟨P false ∪ B ∪ P true, D \ B ∪ Q false ∪ Q true, fun i => R i (1, s i), hA, ?_, ?_,
    fun x h => (hAi x).2 (Or.inl (hEB h)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x h
    rcases (hAi x).1 h with h | ⟨i, h⟩
    · exact Or.inl (hBD h)
    · exact Or.inr (mem_iUnion.2 ⟨i, hPR i h⟩)
  · refine fun i => Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨(hAi _).2 (Or.inr ⟨i, (hP i).right_mem⟩), mem_image_of_mem _ (hs1 i)⟩)
    rintro x ⟨h, h'⟩
    rcases (hAi x).1 h with h | ⟨j, h⟩
    · exact absurd (hBD h) (hOD i x h')
    · obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (hRd j i hne) (hPR j h) (hOR i h')
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨t, ht, hty⟩ := h'
      obtain rfl : 1 = y := (Prod.ext_iff.1 (hRi j (h1 ht) (hx j y hy) hty)).1
      rfl
  · exact (hDc.union _ (hmid false).1 (hmid false).2 (hQc false)).union _
      (Or.inl (hmid true).1) (hmid true).2 (hQc true)
  · rintro x ((h | h) | h)
    · exact Or.inl h.1
    · exact Or.inr (mem_iUnion.2 ⟨_, h.1⟩)
    · exact Or.inr (mem_iUnion.2 ⟨_, h.1⟩)
  · have key : ∀ i, ∀ x ∈ Q i, x ∉ B ∧ ∀ j, x ∉ P j ∧ x ∉ O j := by
      rintro i x ⟨⟨q, hq, rfl⟩, hn⟩
      refine ⟨fun h => hn (Or.inl ?_), fun j => ?_⟩
      · have hq0 : q.1 = 0 := hRφ i q hq (hBD h)
        have h' : R i q ∈ B ∩ (fun s => R i (0, s)) '' Icc (-1) 1 := ⟨h, q.2, hq.2, by
          rw [← hq0]⟩
        rw [hBe i] at h'
        exact h' ▸ (hP i).left_mem
      · by_cases hij : i = j
        · exact hij ▸ ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
        · exact ⟨fun h => disjoint_left.1 (hRd i j hij) (mem_image_of_mem _ hq) (hPR j h),
            fun h => disjoint_left.1 (hRd i j hij) (mem_image_of_mem _ hq) (hOR j h)⟩
    have hall : ∀ x ∈ D \ B ∪ Q false ∪ Q true, x ∉ B ∧ ∀ j, x ∉ P j ∧ x ∉ O j := by
      rintro x ((h | h) | h)
      · exact ⟨h.2, fun j => ⟨fun h' => h.2 (hPD j x h' h.1 ▸ hBi j), fun h' => hOD j x h' h.1⟩⟩
      · exact key _ x h
      · exact key _ x h
    refine disjoint_left.2 fun x hx h => ?_
    obtain ⟨hxB, hxj⟩ := hall x hx
    rcases h with h | h
    · exact ((hAi x).1 h).elim hxB fun ⟨j, h⟩ => (hxj j).1 h
    · obtain ⟨j, h⟩ := mem_iUnion.1 h
      exact (hxj j).2 h
  · exact fun x h => Or.inl (Or.inl ⟨h.1, fun h' => h.2 ((hAi x).2 (Or.inl h'))⟩)
  · refine union_subset (hball.trans (closure_mono fun x h => Or.inl (Or.inl (hBb h))))
      (iUnion_subset fun i => (hRU i).trans (closure_mono fun x h => ?_))
    cases i
    · exact Or.inl (Or.inr (hUQ _ h))
    · exact Or.inr (hUQ _ h)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool}

/-- **The crosscut along a fork.**  One long side of each of the two strips of a fork which lead to
univalent vertices and a part of the circle of the disc make up an arc between the univalent ends,
which contains the end of the third strip.  What the arc and the univalent ends leave of the disc
and the two strips is connected and dense. -/
theorem IsFork.exists_crosscut (hf : IsFork G h₁ h₂ h₃) :
    let Y := G.disc (G.ends h₃.1 h₃.2) ∪ (edgeStrip G h₁.1 ∪ edgeStrip G h₂.1)
    ∃ (A T : Set F) (p q : F), IsArc A p q ∧ A ⊆ Y ∧ A ∩ stripEnd G (h₁.1, !h₁.2) = {p} ∧
      A ∩ stripEnd G (h₂.1, !h₂.2) = {q} ∧ stripEnd G h₃ ⊆ A ∧ IsPreconnected T ∧ T ⊆ Y ∧
      Disjoint T (A ∪ stripEnd G (h₁.1, !h₁.2) ∪ stripEnd G (h₂.1, !h₂.2)) ∧
      G.disc (G.ends h₃.1 h₃.2) \ A ⊆ T ∧ Y ⊆ closure T := by
  set v := G.ends h₃.1 h₃.2 with hv
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param v
  let h : Bool → Fin nE × Bool := fun i => if i then h₂ else h₁
  have hh : ∀ i, G.ends (h i).1 (h i).2 = v ∧ G.ends (h i).1 (!(h i).2) ≠ v ∧ (h i).1 ≠ h₃.1 :=
    Bool.forall_bool.2 ⟨⟨hf.ends_left, fun e => hf.fst_ne.2.2 (hf.ends_left.trans e.symm),
      hf.fst_ne.2.1⟩, hf.ends_right, fun e => hf.symm.fst_ne.2.2 (hf.ends_right.trans e.symm),
      hf.symm.fst_ne.2.1⟩
  have hne : ∀ i j, i ≠ j → (h i).1 ≠ (h j).1 := by
    intro i j hij
    cases i <;> cases j <;> simp_all [h, hf.fst_ne.1, hf.fst_ne.1.symm]
  let R : Bool → ℝ × ℝ → F := fun i => endStrip G (h i).1 (h i).2
  have hRimg : ∀ i, R i '' bandRect = edgeStrip G (h i).1 := fun i =>
    image_endStrip G _ _ fun _ => endCoord_mem _
  have hR0 : ∀ i s, R i (0, s) = G.strip (h i).1 (if (h i).2 then 1 else 0, s) := fun i s =>
    congrArg (G.strip _) (endCoord_zero _ s)
  have hR1 : ∀ i, (fun s => R i (1, s)) '' Icc (-1) 1 = stripEnd G ((h i).1, !(h i).2) :=
    fun i => image_congr fun s _ => by
      simp only [R, endStrip, endCoord]
      cases (h i).2 <;> simp
  have hcirc : ∀ (k : Fin nE × Bool), G.ends k.1 k.2 = v → ∀ s ∈ Icc (-1 : ℝ) 1,
      G.strip k.1 (if k.2 then 1 else 0, s) ∈ φ '' sphere 0 1 := by
    intro k hk s hs
    obtain ⟨z, hz, hzs⟩ : _ ∈ φ '' closedBall 0 1 := him ▸ hk ▸ G.strip_end_mem_disc k.1 k.2 hs
    refine ⟨z, mem_sphere.2 (le_antisymm (mem_closedBall.1 hz) (not_lt.1 fun hlt => ?_)), hzs⟩
    exact disjoint_left.1 (hd k.1) ⟨z, mem_ball.2 hlt, hzs⟩
      (mem_image_of_mem _ ⟨by split_ifs <;> simp, hs⟩)
  have hE : IsConnected (stripEnd G h₃) := by
    refine ⟨⟨_, mem_image_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)⟩,
      isPreconnected_Icc.image _ ((G.contMDiffOn_strip _).continuousOn.comp (by fun_prop)
        fun s hs => ⟨by split_ifs <;> simp, hs⟩)⟩
  obtain ⟨A, T, p, hA, hAY, hAO, hEA, hT, hTY, hTd, hDT, hYT⟩ := exists_crosscut_of_rects hφ hinj
    (R := R) (fun i => (contMDiffOn_endStrip G _ _).continuousOn)
    (fun i q hq q' hq' e => by
      rw [← endCoord_endCoord (h i).2 q, (endStrip_injective G hq hq' e).2, endCoord_endCoord])
    (fun i j hij => by
      rw [hRimg, hRimg]
      exact disjoint_left.2 fun x ⟨q, hq, hx⟩ ⟨q', hq', hx'⟩ =>
        hne i j hij (G.strip_injective _ _ q hq q' hq' (hx.trans hx'.symm)).1)
    (fun i q hq hqD => by
      obtain ⟨b, hb, hqb⟩ := G.exists_end_of_strip_mem_disc (endCoord_mem (h i).2 hq) (him ▸ hqD)
      have hb' : b = (h i).2 := by
        by_contra hn
        exact (hh i).2.1 (by rw [← hb, Bool.eq_not_of_ne hn])
      rw [hb'] at hqb
      simp only [endCoord] at hqb
      split_ifs at hqb <;> linarith)
    (fun i s hs => hR0 i s ▸ hcirc _ (hh i).1 s hs) hE
    (image_subset_iff.2 fun s hs => hcirc h₃ rfl s hs)
    fun i => by
      rw [hRimg]
      refine disjoint_left.2 fun x ⟨s, hs, hx⟩ ⟨q, hq, hx'⟩ => (hh i).2.2 ?_
      exact (G.strip_injective _ _ q hq _ ⟨by split_ifs <;> simp, hs⟩ (hx'.trans hx.symm)).1
  have hU : ⋃ i, R i '' bandRect = edgeStrip G h₁.1 ∪ edgeStrip G h₂.1 := by
    rw [union_comm]
    exact iSup_bool_eq.trans (congrArg₂ _ (hRimg true) (hRimg false))
  have hO : ⋃ i, (fun s => R i (1, s)) '' Icc (-1) 1 =
      stripEnd G (h₁.1, !h₁.2) ∪ stripEnd G (h₂.1, !h₂.2) := by
    rw [union_comm]
    exact iSup_bool_eq.trans (congrArg₂ _ (hR1 true) (hR1 false))
  rw [him, hU] at hAY hTY hYT
  rw [hO, ← union_assoc] at hTd
  exact ⟨A, T, p false, p true, hA, hAY, hR1 false ▸ hAO false, hR1 true ▸ hAO true, hEA, hT, hTY,
    hTd, him ▸ hDT, hYT⟩

/-- The disc of a vertex and a strip which ends in it are together a neighbourhood of some point of
the end of the strip. -/
theorem exists_disc_union_strip_mem_nhds [IsManifold (𝓡 2) ∞ F] (h : Fin nE × Bool) :
    ∃ x ∈ stripEnd G h, G.disc (G.ends h.1 h.2) ∪ edgeStrip G h.1 ∈ 𝓝 x := by
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param (G.ends h.1 h.2)
  obtain ⟨E, -, -, h0, hE0, hE⟩ :=
    G.exists_endChart h.1 h.2 hφ hinj him hd (s₀ := 0) (by norm_num)
  refine ⟨E.symm 0, ⟨0, by norm_num, hE0.symm⟩,
    mem_of_superset (E.open_source.mem_nhds (E.map_target h0)) fun x hx => ?_⟩
  by_contra hn
  have hc : IsClosed (G.disc (G.ends h.1 h.2) ∪ edgeStrip G h.1) :=
    (him ▸ ((isCompact_closedBall 0 1).image_of_continuousOn hφ).isClosed).union
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (G.contMDiffOn_strip h.1).continuousOn).isClosed
  have hz : E x ∈ E.target := E.map_source hx
  have hev : ∀ᶠ z in 𝓝 (E x), z ∈ E.target ∧
      E.symm z ∉ G.disc (G.ends h.1 h.2) ∪ edgeStrip G h.1 :=
    (E.open_target.eventually_mem hz).and ((E.continuousAt_symm hz).eventually
      (hc.isOpen_compl.eventually_mem (by rwa [E.left_inv hx])))
  have hev' := (((continuous_const.add Complex.continuous_ofReal).tendsto' 0 (E x)
    (by simp)).mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => E x + t) (𝓝[>] 0) _).eventually
      hev
  obtain ⟨hzt, hzn⟩ := hev.self_of_nhds
  rw [mem_union, not_or] at hzn
  have hre : (E x).re = 0 := by
    refine le_antisymm (not_lt.1 fun h' => hzn.1 ?_) (not_lt.1 fun h' => hzn.2 ?_)
    · exact him ▸ image_mono ball_subset_closedBall ((hE _ hzt).2.2 h')
    · exact image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) ((hE _ hzt).1.2 h')
  obtain ⟨t, ⟨ht, htn⟩, ht0⟩ := (hev'.and self_mem_nhdsWithin).exists
  exact htn (Or.inl (him ▸ image_mono ball_subset_closedBall ((hE _ ht).2.2 (by
    simpa [hre] using ht0))))

end FurtherTheorems.GraphLikeBasis
