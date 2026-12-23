/-
The oriented handlebody with rounded corners of a link with dots in standard position.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.BodyCharts
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The handlebody of a diagram in standard position

The rounded body of a thickening is a compact oriented manifold with boundary that the framed link
with dots presents, its boundary being the image of the faces.

## Main results

* `Handlebody.Thickening.IsRounding.preservesAt`: rounding keeps the orientation.
* `Handlebody.exists_isDottedPresentation_boundary`: the handlebody exists, with boundary.
-/

noncomputable section

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

open Kirby

namespace HandleCalculus.Handlebody

/-- A box about the torus without the torus is connected. -/
theorem isPreconnected_torusBox_diff :
    IsPreconnected (torusBox \ {q | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1}) := by
  let I₀ : Set ℝ := Ioo (1 / 2) (3 / 2)
  let P : (ℝ × ℝ) × ℝ × ℝ → ℂ × ℂ := fun z =>
    ((z.1.1 : ℂ) * Complex.exp (z.2.1 * Complex.I), (z.1.2 : ℂ) * Complex.exp (z.2.2 * Complex.I))
  have hc : ∀ {s t : Set ℝ}, IsPreconnected s → IsPreconnected t → IsPreconnected (s ×ˢ t) :=
    fun hs ht => hs.prod ht
  have h12 := (hc (isPreconnected_Ioo (a := (1 / 2 : ℝ)) (b := 1)) (isPreconnected_Ioo (a :=
    (1 / 2 : ℝ)) (b := 3 / 2))).union (3 / 4, 5 / 4) (by norm_num) (by norm_num)
      (hc (isPreconnected_Ioo (a := (1 / 2 : ℝ)) (b := 3 / 2)) (isPreconnected_Ioo (a := (1 : ℝ))
        (b := 3 / 2)))
  have h123 := h12.union (5 / 4, 5 / 4) (Or.inr (by norm_num)) (by norm_num)
      (hc (isPreconnected_Ioo (a := (1 : ℝ)) (b := 3 / 2)) (isPreconnected_Ioo (a := (1 / 2 : ℝ))
        (b := 3 / 2)))
  have h4 := h123.union (5 / 4, 3 / 4) (Or.inr (by norm_num)) (by norm_num)
      (hc (isPreconnected_Ioo (a := (1 / 2 : ℝ)) (b := 3 / 2)) (isPreconnected_Ioo (a :=
        (1 / 2 : ℝ)) (b := 1)))
  have e : P '' (((Ioo (1 / 2 : ℝ) 1 ×ˢ I₀ ∪ I₀ ×ˢ Ioo 1 (3 / 2)) ∪ Ioo 1 (3 / 2) ×ˢ I₀) ∪
      I₀ ×ˢ Ioo (1 / 2) 1) ×ˢ univ = torusBox \ {q | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1} := by
    ext q
    simp only [mem_image, mem_prod, mem_union, mem_univ, and_true, Set.mem_sdiff,
      mem_torusBox_iff, mem_ofPred_eq, mem_Ioo, I₀]
    constructor
    · rintro ⟨⟨⟨x, y⟩, s, t⟩, hz, rfl⟩
      have h0 : 0 < x ∧ 0 < y := by
        rcases hz with ((⟨⟨a, _⟩, c, _⟩ | ⟨⟨a, _⟩, c, _⟩) | ⟨⟨a, _⟩, c, _⟩) | ⟨⟨a, _⟩, c, _⟩ <;>
          constructor <;> linarith
      simp only [P, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg h0.1.le, Real.norm_of_nonneg h0.2.le] at *
      rcases hz with ((⟨⟨a, b⟩, c, d⟩ | ⟨⟨a, b⟩, c, d⟩) | ⟨⟨a, b⟩, c, d⟩) | ⟨⟨a, b⟩, c, d⟩ <;>
        exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
          fun h => by linarith [h.1, h.2]⟩
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, hne⟩
      refine ⟨((‖q.1‖, ‖q.2‖), Complex.arg q.1, Complex.arg q.2), ?_,
        Prod.ext (Complex.norm_mul_exp_arg_mul_I _) (Complex.norm_mul_exp_arg_mul_I _)⟩
      rcases lt_trichotomy ‖q.1‖ 1 with h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨a, h⟩, c, d⟩))
      · rcases lt_trichotomy ‖q.2‖ 1 with h' | h' | h'
        · exact Or.inr ⟨⟨a, b⟩, c, h'⟩
        · exact absurd ⟨h, h'⟩ hne
        · exact Or.inl (Or.inl (Or.inr ⟨⟨a, b⟩, h', d⟩))
      · exact Or.inl (Or.inr ⟨⟨h, b⟩, c, d⟩)
  rw [← e]
  exact (h4.prod isPreconnected_univ).image P (by fun_prop)

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {f : Fin m ↪ Fin n} {S : Set ℂ} {ε δ : ℝ} {Θ : Thickening T f}
  {ρ : Θ.space.carrier ≃ₜ Θ.space.carrier}

namespace Thickening

variable (h : IsHollowData T f S ε) (hr : IsHollowRadius T f S ε δ)
  (hρ : Θ.IsRounding S ε δ ρ)

include h hr hρ

/-- Rounding keeps the orientation off the corners. -/
theorem IsRounding.preservesAt {x : Θ.space.carrier} (hx : x ∉ Θ.cornerSet S ε δ) :
    Θ.space.orientation.PreservesAt Θ.space.orientation ρ x := by
  have : Finite S := h.isDotConfiguration.1.to_subtype
  obtain ⟨he, hinj, -⟩ := Θ.cornerCoords_spec h hr
  set K := ⋃ i, Θ.cornerCoords S ε δ i '' torusCore with hKdef
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_torusCore.image_of_continuousOn fun q hq =>
      (he i q (torusCore_subset_torusBox
        hq)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hid : ∀ y ∉ K, Θ.space.orientation.PreservesAt Θ.space.orientation ρ y := fun y hy =>
    (Θ.space.orientation.preservesAt_id y).congr_of_eventuallyEq
      (eventually_of_mem (hK.isOpen_compl.mem_nhds hy) fun z hz => (hρ.eq_self z hz).symm)
  by_cases hxK : x ∈ K
  swap
  · exact hid x hxK
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hxK
  have hqb := torusCore_subset_torusBox hq
  let U := Θ.cornerCoords S ε δ i '' (torusBox \ {q | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1})
  have hU : ∀ y ∈ U, y ∉ Θ.cornerSet S ε δ := by
    rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩ hy
    obtain ⟨i', z', ⟨h1, h2⟩, e⟩ := mem_iUnion.1 hy
    have hz' : z' ∈ torusBox := mem_torusBox_iff.2
      ⟨⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩, by rw [h2]; norm_num, by rw [h2]; norm_num⟩
    obtain ⟨-, rfl⟩ := hinj i' i z' hz' z hz e
    exact hzt ⟨h1, h2⟩
  have hpc : IsPreconnected U := isPreconnected_torusBox_diff.image _ fun z hz =>
    (he i z hz.1).contMDiffAt.continuousAt.continuousWithinAt
  let q₀ : ℂ × ℂ := (((3 / 4 : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ))
  have hn : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hq₀ : q₀ ∈ torusBox := mem_torusBox_iff.2
    ⟨⟨by rw [hn]; norm_num, by rw [hn]; norm_num⟩, by rw [hn]; norm_num, by rw [hn]; norm_num⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hpc
    (fun y hy => (hρ.isLocalDiffeomorphAt y (hU y hy)).contMDiffAt.of_le (by simp))
    (fun y hy => ((hρ.isLocalDiffeomorphAt y (hU y hy)).mfderivToContinuousLinearEquiv
      (by simp)).bijective)
    ⟨q₀, ⟨hq₀, fun hb => by norm_num [q₀, hn] at hb⟩, rfl⟩ (hid _ ?_)
    ⟨q, ⟨hqb, fun hb => hx (mem_iUnion.2 ⟨i, q, hb, rfl⟩)⟩, rfl⟩
  intro hy
  obtain ⟨i', z, hz, e⟩ := mem_iUnion.1 hy
  obtain ⟨-, rfl⟩ := hinj i' i z (torusCore_subset_torusBox hz) _ hq₀ e
  have := (mem_torusCore_iff.1 hz).1.1
  rw [hn] at this
  norm_num at this

omit hρ in
/-- A point of a bidisc off its corner torus is not a corner. -/
theorem handle_notMem_cornerSet {j : Fin m} {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (hne : ‖q.1‖ < 1 ∨ ‖q.2‖ < 1) :
    Θ.handle j q ∉ Θ.cornerSet S ε δ := by
  intro hy
  obtain ⟨i | a, z, ⟨hz1, hz2⟩, e⟩ := mem_iUnion.1 hy <;>
    have hs : cornerStretch δ z = z := by simp [cornerStretch, radialStretch, hz1, hz2]
  · simp only [cornerCoords, Sum.elim_inl, hs] at e
    obtain ⟨-, rfl⟩ := Θ.handle_eq i j z (mem_handleBox_of_mem_bidisc
      ⟨mem_closedBall_zero_iff.2 hz1.le, mem_closedBall_zero_iff.2 hz2.le⟩) q
        (mem_handleBox_of_mem_bidisc hq) e
    rcases hne with h' | h' <;> linarith
  · simp only [cornerCoords, Sum.elim_inr, hs] at e
    obtain ⟨-, hε, hin, -⟩ := h.isDotConfiguration
    obtain ⟨h1, h2⟩ := Θ.eq_of_ball_eq_handle (norm_overDisc_le_one
      (q := (z.1, (a : ℂ) + ε * z.2)) hz1.le (by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hz2, mul_one]
        linarith [hin a a.2])) hq e
    have := hr.collar j q (by rw [h1, sub_self, abs_zero]; exact hr.pos)
      ((mem_closedBall_zero_iff.1 hq.2).trans (by norm_num)) a a.2
    rw [h2, show overDisc (z.1, (a : ℂ) + ε * z.2) = dotCoords a ε z from rfl,
      secondCoord_dotCoords, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le, hz2] at this
    linarith [hr.pos]

omit hr hρ in
/-- A point of the hollow ball off the boundary tori of the solid tori is not a corner. -/
theorem ball_notMem_cornerSet {d : Set (Fin n)} {c : Fin n → ℂ} (hcd : c '' d = S)
    (hd : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε})
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ hollowBall S ε)
    (hno : ∀ i, p ∉ Subtype.val '' (T i '' (univ ×ˢ sphere (0 : ℂ) 1))) :
    Θ.ball p ∉ Θ.cornerSet S ε δ := by
  intro hy
  obtain ⟨-, hε, hin, -⟩ := h.isDotConfiguration
  obtain ⟨j | a, z, ⟨hz1, hz2⟩, e⟩ := mem_iUnion.1 hy <;>
    have hs : cornerStretch δ z = z := by simp [cornerStretch, radialStretch, hz1, hz2]
  · simp only [cornerCoords, Sum.elim_inl, hs] at e
    obtain ⟨h1, h2⟩ := Θ.eq_of_ball_eq_handle hp.1
      ⟨mem_closedBall_zero_iff.2 hz1.le, mem_closedBall_zero_iff.2 hz2.le⟩ e.symm
    refine hno (f j) ⟨_, ⟨(Complex.arg z.1, z.2),
      ⟨trivial, mem_sphere_zero_iff_norm.2 hz2⟩, rfl⟩, ?_⟩
    rw [← h2, collarMap, h1, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
  · simp only [cornerCoords, Sum.elim_inr, hs] at e
    obtain ⟨i, hi, hia⟩ := hcd.symm.subset a.2
    have hw : ‖(a : ℂ) + ε * z.2‖ < 1 := by
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hz2, mul_one]
      exact hin a a.2
    have hn : ‖dotCoords a ε z‖ = 1 :=
      (norm_overDisc_eq_one_iff (q := (z.1, (a : ℂ) + ε * z.2)) hw).2 hz1
    have hpe := Θ.injOn_ball (mem_ball_of_norm_le_one hn.le) (mem_ball_of_norm_le_one hp.1) e
    have hdist : ‖secondCoord p - c i‖ = ε := by
      rw [← hpe, hia, secondCoord_dotCoords, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε.le, hz2, mul_one]
    let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨p, mem_sphere_zero_iff_norm.2 (hpe ▸ hn)⟩
    obtain ⟨⟨t, b⟩, ⟨-, hb⟩, hx⟩ := (hd i hi).symm.subset (show x ∈ _ from hdist.le)
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with hb' | hb'
    · have hlt := (T.image_ball_eq_of_dot hε (hia ▸ hin a a.2) (hd i hi)).subset
        ⟨(t, b), ⟨trivial, mem_ball_zero_iff.2 hb'⟩, hx⟩
      exact (ne_of_lt (show ‖secondCoord p - c i‖ < ε from hlt)) hdist
    · exact hno i ⟨x, ⟨(t, b), ⟨trivial, mem_sphere_zero_iff_norm.2 hb'⟩, hx⟩, rfl⟩

omit h hr hρ in
/-- An interior point of the hollow ball goes into the interior of the body. -/
theorem ball_mem_interior {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ interior (hollowBall S ε)) :
    Θ.ball p ∈ interior (Θ.body S ε) :=
  mem_interior_iff_mem_nhds.2 (eventually_of_isLocalDiffeomorphAt
    (Θ.isLocalDiffeomorphAt_ball p (mem_ball_of_norm_le_one (interior_subset hp).1))
    (eventually_of_mem (mem_interior_iff_mem_nhds.1 hp) fun _ hy =>
      Or.inl (mem_image_of_mem Θ.ball hy)))

omit h hr hρ in
/-- An interior point of a bidisc goes into the interior of the body. -/
theorem handle_mem_interior {j : Fin m} {q : ℂ × ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :
    Θ.handle j q ∈ interior (Θ.body S ε) :=
  mem_interior_iff_mem_nhds.2 (eventually_of_isLocalDiffeomorphAt
    (Θ.isLocalDiffeomorphAt_handle j q
      (mem_handleBox_of_mem_bidisc ⟨ball_subset_closedBall hq.1, ball_subset_closedBall hq.2⟩))
    (eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hq) fun y hy =>
      Or.inr (mem_iUnion.2
        ⟨j, y, ⟨ball_subset_closedBall hy.1, ball_subset_closedBall hy.2⟩, rfl⟩)))

/-- The corners go to points off the interior of the rounded body. -/
theorem notMem_cornerSet_of_mem_interior {y : Θ.space.carrier}
    (hy : ρ y ∈ interior (ρ '' Θ.body S ε)) : y ∉ Θ.cornerSet S ε δ := fun hc => by
  obtain ⟨c, hc1, hc0⟩ := exists_chart_of_corner h hr hρ hc
  exact SubdomainChart.notMem_interior c hc1 hc0 hy

end Thickening

/-- **The handlebody exists**: a framed link whose components with a dot are in standard position
presents an oriented compact 4-manifold with nonempty boundary. -/
theorem exists_isDottedPresentation_boundary
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {d : Set (Fin n)}
    (T : Knot.Tube L.toLink) (c : Fin n → ℂ) (ε : ℝ) (f : Fin m ↪ Fin n)
    (hS : IsDotConfiguration (c '' d) ε) (hf : range f = dᶜ)
    (hd : ∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε})
    (hlk : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    ∃ W : Manifold.OrientedManifold.{0} (𝓡∂ 4),
      IsDottedPresentation L d W.carrier W.orientation ∧
        ((𝓡∂ 4).boundary W.carrier).Nonempty := by
  classical
  have h : IsHollowData T f (c '' d) ε := by
    refine ⟨hS, fun j p a ha => lt_of_not_ge fun hle => ?_⟩
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨q, -, hq⟩ := (hd i hi).2.symm.subset (show T (f j) p ∈ _ from hle)
    obtain ⟨e, -, -⟩ := T.injective (s := q.1) (w := q.2) (t := p.1) (w' := p.2) hq
    exact (hf.subset (mem_range_self j)) (e ▸ hi)
  obtain ⟨δ, hr⟩ := h.exists_isHollowRadius
  obtain ⟨Θ⟩ := nonempty_thickening T f
  obtain ⟨ρ, hρ⟩ := Thickening.exists_isRounding (Θ := Θ) h hr
  set S := c '' d
  set W : Set Θ.space.carrier := ρ '' Θ.body S ε with hW
  have hchart : ∀ x : W, ∃ k : Manifold.SubdomainChart 4 W,
      (x : Θ.space.carrier) ∈ k.toFlat.source := by
    rintro ⟨_, y, hy, rfl⟩
    exact (Thickening.exists_rounded_chart h hr hρ hy).1
  let _ := Manifold.SubdomainChart.chartedSpace hchart
  have := Manifold.SubdomainChart.isManifold hchart
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hval := Manifold.SubdomainChart.contMDiff_val hchart
  let oW : Manifold.Orientation (𝓡∂ 4) W := Θ.space.orientation.comap Subtype.val
    (hval.of_le (by simp)) (Manifold.SubdomainChart.bijective_mfderiv_val hchart)
  have hoW : oW.Preserves Θ.space.orientation Subtype.val :=
    Manifold.Orientation.preserves_comap _ _ _ _
  have hin : ∀ p ∈ hollowBall S ε, ρ (Θ.ball p) ∈ W := fun p hp =>
    mem_image_of_mem ρ (Or.inl (mem_image_of_mem Θ.ball hp))
  have hinh : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, ρ (Θ.handle j q) ∈ W :=
    fun j q hq => mem_image_of_mem ρ (Or.inr (mem_iUnion.2 ⟨j, q, hq, rfl⟩))
  let w₀ : W := ⟨_, hin _ hS.single_mem_hollowBall⟩
  let g : EuclideanSpace ℝ (Fin 4) → W := fun p =>
    if hp : ρ (Θ.ball p) ∈ W then ⟨_, hp⟩ else w₀
  let η : Fin m → ℂ × ℂ → W := fun j q =>
    if hq : ρ (Θ.handle j q) ∈ W then ⟨_, hq⟩ else w₀
  have hg : ∀ p, ρ (Θ.ball p) ∈ W → (g p : Θ.space.carrier) = ρ (Θ.ball p) := fun p hp => by
    simp only [g, dif_pos hp]
  have hη : ∀ j q, ρ (Θ.handle j q) ∈ W → (η j q : Θ.space.carrier) = ρ (Θ.handle j q) :=
    fun j q hq => by simp only [η, dif_pos hq]
  have hint : ∀ x : W, (𝓡∂ 4).IsInteriorPoint x → (x : Θ.space.carrier) ∈ interior W :=
    fun x hx => by
    by_contra hn
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      ((HandleCalculus.SubdomainChart.isBoundaryPoint_iff_notMem_interior hchart x).2 hn)
  have hgi : ∀ p ∈ hollowBall S ε, p ∈ interior (hollowBall S ε) ∨ (𝓡∂ 4).IsInteriorPoint (g p) →
      ρ (Θ.ball p) ∈ interior W := fun p hp hp' => by
    rcases hp' with hp' | hp'
    · rw [hW, ← ρ.image_interior]
      exact mem_image_of_mem ρ (Thickening.ball_mem_interior hp')
    · exact hg p (hin p hp) ▸ hint _ hp'
  have hηi : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∨ (𝓡∂ 4).IsInteriorPoint (η j q) →
        ρ (Θ.handle j q) ∈ interior W := fun j q hq hq' => by
    rcases hq' with hq' | hq'
    · rw [hW, ← ρ.image_interior]
      exact mem_image_of_mem ρ (Thickening.handle_mem_interior hq')
    · exact hη j q (hinh j q hq) ▸ hint _ hq'
  have hGball : ∀ p, p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4) →
      Θ.ball p ∉ Θ.cornerSet S ε δ →
        IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (ρ ∘ Θ.ball) p := fun p hp hc =>
    (Θ.isLocalDiffeomorphAt_ball p hp).comp (𝓡 4) _ (hρ.isLocalDiffeomorphAt _ hc)
  have hGhandle : ∀ j q, q ∈ handleBox → Θ.handle j q ∉ Θ.cornerSet S ε δ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (ρ ∘ Θ.handle j) q := fun j q hq hc =>
    (Θ.isLocalDiffeomorphAt_handle j q hq).comp (𝓡 4) _ (hρ.isLocalDiffeomorphAt _ hc)
  have hlift : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : V → W}
      {G : V → Θ.space.carrier} {v : V}, (fun y => (u y : Θ.space.carrier)) =ᶠ[𝓝 v] G →
      IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 4) ∞ G v →
        ContMDiffAt 𝓘(ℝ, V) (𝓡∂ 4) ∞ u v ∧ Bijective (mfderiv 𝓘(ℝ, V) (𝓡∂ 4) u v) := by
    intro V _ _ u G v he hG
    obtain ⟨h1, A, hA, hAb⟩ := HandleCalculus.SubdomainChart.isLocalDiffeomorphWithinAt_lift hchart
      (s := univ) (by rwa [nhdsWithin_univ]) he.self_of_nhds hG.contMDiffAt
      (hG.mfderivToContinuousLinearEquiv (by simp)).bijective
    exact ⟨contMDiffWithinAt_univ.1 h1, (hasMFDerivWithinAt_univ.1 hA).mfderiv ▸ hAb⟩
  have hgev : ∀ p, p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4) →
      ρ (Θ.ball p) ∈ interior W → (fun y => (g y : Θ.space.carrier)) =ᶠ[𝓝 p] ρ ∘ Θ.ball :=
    fun p hp hi => (((ρ.continuous.continuousAt.comp
      (Θ.isLocalDiffeomorphAt_ball p hp).contMDiffAt.continuousAt)).preimage_mem_nhds
        (isOpen_interior.mem_nhds hi)) |> fun hn =>
          eventually_of_mem hn fun y hy => hg y (interior_subset hy)
  have hηev : ∀ j q, q ∈ handleBox → ρ (Θ.handle j q) ∈ interior W →
      (fun y => (η j y : Θ.space.carrier)) =ᶠ[𝓝 q] ρ ∘ Θ.handle j :=
    fun j q hq hi => (((ρ.continuous.continuousAt.comp
      (Θ.isLocalDiffeomorphAt_handle j q hq).contMDiffAt.continuousAt)).preimage_mem_nhds
        (isOpen_interior.mem_nhds hi)) |> fun hn =>
          eventually_of_mem hn fun y hy => hη j y (interior_subset hy)
  have hgint : ∀ p ∈ hollowBall S ε, ρ (Θ.ball p) ∈ interior W →
      ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ g p ∧
        (Manifold.Orientation.euclidean 4).PreservesAt oW g p := fun p hp hi => by
    have hpb := mem_ball_of_norm_le_one hp.1
    have hc := Thickening.notMem_cornerSet_of_mem_interior h hr hρ hi
    obtain ⟨h1, -⟩ := hlift (hgev p hpb hi) (hGball p hpb hc)
    refine ⟨h1, Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (hoW _)
      ?_ ((hval _).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
    exact ((Thickening.IsRounding.preservesAt h hr hρ hc).comp (Θ.preservesAt_ball p hpb)
      ((hρ.isLocalDiffeomorphAt _ hc).contMDiffAt.mdifferentiableAt (by simp))
      ((Θ.isLocalDiffeomorphAt_ball p hpb).contMDiffAt.mdifferentiableAt
        (by simp))).congr_of_eventuallyEq (hgev p hpb hi).symm
  obtain ⟨hemb, hrange, hcomp⟩ := Θ.exists_closedEmbedding h
  let φ : Trace.hollow (fun j => attachingMap T (f j)) S ε → W := fun x =>
    ⟨ρ (Θ.traceMap x), mem_image_of_mem ρ (hrange.subset (mem_range_self x))⟩
  have hbd : (𝓡∂ 4).boundary W = φ '' {x | (x : Trace fun j => attachingMap T (f j)) ∈
      Trace.hollowBoundary (fun j => attachingMap T (f j)) S ε} := by
    ext ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := hz
    show (𝓡∂ 4).IsBoundaryPoint _ ↔ _
    rw [HandleCalculus.SubdomainChart.isBoundaryPoint_iff_notMem_interior hchart]
    show ρ y ∉ interior W ↔ _
    rw [(Thickening.exists_rounded_chart h hr hρ hy).2, not_not]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1⟩, hx, rfl⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, ρ.injective (congrArg Subtype.val e)⟩
  refine ⟨{ carrier := W, orientation := oW }, ⟨inferInstanceAs (IsManifold (𝓡∂ 4) ∞ W), T, c, ε,
    m, f, hS, hf, hd, hlk, φ, g, η, ?_, ?_, fun p hp hp' => (hgint p hp (hgi p hp hp')).1,
    fun p hp hp' => (hgint p hp (hgi p hp hp')).2, ?_, fun j q hq hq' => ?_,
    fun j q hq hq' => ?_, Or.inl ⟨?_, hbd, ?_, ?_⟩⟩, ?_⟩
  · have : CompactSpace (Trace.hollow (fun j => attachingMap T (f j)) S ε) :=
      isCompact_iff_compactSpace.1 (Trace.isCompact_hollow _ _ _ h.attachingMap_mem)
    exact ((ρ.continuous.comp hemb.continuous).subtype_mk _).isClosedEmbedding fun x y e =>
      hemb.injective (ρ.injective (congrArg Subtype.val e))
  · intro p x hx
    have hpH : (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε := x.2 p hx.symm
    refine Subtype.ext ((hg p (hin p hpH)).trans (congrArg ρ ?_))
    rw [hx]
    rfl
  · intro j q x hx
    refine Subtype.ext ((hη j _ (hinh j ((q.1 : ℂ), (q.2 : ℂ)) ⟨q.1.2, q.2.2⟩)).trans
      (congrArg ρ ?_))
    rw [hx]
    rfl
  · have hqb := mem_handleBox_of_mem_bidisc hq
    have hi := hηi j q hq hq'
    exact (hlift (hηev j q hqb hi) (hGhandle j q hqb
      (Thickening.notMem_cornerSet_of_mem_interior h hr hρ hi))).1
  · have hqb := mem_handleBox_of_mem_bidisc hq
    have hi := hηi j q hq hq'
    exact (hlift (hηev j q hqb hi) (hGhandle j q hqb
      (Thickening.notMem_cornerSet_of_mem_interior h hr hρ hi))).2
  · refine eq_univ_iff_forall.2 ?_
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hrange.symm.subset hy
    exact ⟨x, rfl⟩
  · intro p hp hno
    have hpb := mem_ball_of_norm_le_one hp.1
    have hG := hGball p hpb (Thickening.ball_notMem_cornerSet h rfl (fun i hi => (hd i hi).2)
      hp hno)
    exact HandleCalculus.SubdomainChart.isLocalDiffeomorphWithinAt_lift hchart
      (eventually_of_mem self_mem_nhdsWithin fun y hy => hg y (hin y hy)) (hg p (hin p hp))
      hG.contMDiffAt (hG.mfderivToContinuousLinearEquiv (by simp)).bijective
  · intro j q hq hne
    have hG := hGhandle j q (mem_handleBox_of_mem_bidisc hq)
      (Thickening.handle_notMem_cornerSet h hr hq hne)
    exact HandleCalculus.SubdomainChart.isLocalDiffeomorphWithinAt_lift hchart
      (eventually_of_mem self_mem_nhdsWithin fun y hy => hη j y (hinh j y hy))
      (hη j q (hinh j q hq)) hG.contMDiffAt (hG.mfderivToContinuousLinearEquiv (by simp)).bijective
  · -- the point `(0, 1)` of the hollow ball, or of a handle over it, lies on a face
    let p := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
    have hp : p ∈ hollowBall S ε := hS.single_mem_hollowBall
    have key : ∃ y, y ∈ Θ.traceMap '' Trace.hollowBoundary (fun j => attachingMap T (f j)) S ε := by
      by_cases hj : ∃ j, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
          Θ.handle j q = Θ.ball p
      · obtain ⟨j, -⟩ := hj
        exact ⟨_, (Θ.mem_image_hollowBoundary_iff h).2 (Or.inl ⟨j, (0, 1),
          ⟨mem_closedBall_self zero_le_one, mem_closedBall_zero_iff.2 norm_one.le⟩, norm_one,
          rfl⟩)⟩
      · push Not at hj
        exact ⟨_, (Θ.mem_image_hollowBoundary_iff h).2 (Or.inr ⟨p, ⟨hp, Or.inl (by simp [p])⟩,
          rfl, fun j q hq _ => hj j q hq⟩)⟩
    obtain ⟨-, x, hx, rfl⟩ := key
    show ((𝓡∂ 4).boundary W).Nonempty
    rw [hbd]
    exact ⟨φ ⟨x, hx.1⟩, _, hx, rfl⟩

end HandleCalculus.Handlebody

end
