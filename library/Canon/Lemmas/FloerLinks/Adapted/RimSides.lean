/-
Segments that run along a link on one side of a rim.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The two sides of a rim

Some segments of a diagram run along the part of a link over a part of the plane: outside a round
disc or in it.  When the projection of the link crosses the rim transversally, one point over each
point of it, these segments reach the rim at ends only, and one starts or one stops at each rim
point, as the link enters or leaves.

## Main definitions

* `FloerLinks.Adapted.RunsAlong`: the segments that run along a link over a set.
* `FloerLinks.Adapted.CrossesRim`: the link crosses the rim transversally and simply.

## Main results

* `FloerLinks.Adapted.RunsAlong.end_of_rim`: only ends reach the rim.
* `FloerLinks.Adapted.RunsAlong.exists_head_of_rim`, `exists_tail_of_rim`: and each point of it.
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat (discFun)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

variable {n : ℕ}

/-- The projection of the link crosses the rim of the round disc transversally, one point of the
link over each point of it. -/
structure CrossesRim (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : ℝ × ℝ) (r : ℝ) : Prop where
  radius_pos : 0 < r
  transverse : ∀ i θ, (L i θ 0 - c.1) ^ 2 + (L i θ 1 - c.2) ^ 2 = r ^ 2 →
    deriv (fun t => (L i t 0 - c.1) ^ 2 + (L i t 1 - c.2) ^ 2) θ ≠ 0
  injective : ∀ i j s t, planeProj (L i s) = planeProj (L j t) →
    planeProj (L i s) ∈ frontier (roundDisc c r) → L i s = L j t

/-- The segments of `D` selected by `S` run forwards along the link under `h`, consecutive ones
along consecutive pieces, the over segment of a crossing of two the higher, and every point of the
link over `R` is met. -/
def RunsAlong (D : DrawnDiagram) (S : Fin D.numEdges → Prop)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ℝ × ℝ → ℝ × ℝ) (R : Set (ℝ × ℝ)) (comp : Fin D.numEdges → Fin n)
    (u : Fin D.numEdges → ℝ → ℝ) : Prop :=
  (∀ e, S e → ContinuousOn (u e) (Icc 0 1) ∧ StrictMonoOn (u e) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, planeProj (L (comp e) (u e s)) = h (lineMap (D.tail e) (D.head e) s)) ∧
  (∀ e e', S e → S e' → D.tail e' = D.head e → L (comp e') (u e' 0) = L (comp e) (u e 1)) ∧
  (∀ i θ, planeProj (L i θ) ∈ R → ∃ e, S e ∧ ∃ s ∈ Icc (0 : ℝ) 1, L i θ = L (comp e) (u e s)) ∧
  ∀ x, S (D.overEdge x) → S (D.underEdge x) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    lineMap (D.tail (D.overEdge x)) (D.head (D.overEdge x)) s =
      lineMap (D.tail (D.underEdge x)) (D.head (D.underEdge x)) s' →
    L (comp (D.underEdge x)) (u (D.underEdge x) s') 2 <
      L (comp (D.overEdge x)) (u (D.overEdge x) s) 2

variable {D : DrawnDiagram} {S : Fin D.numEdges → Prop}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : ℝ × ℝ → ℝ × ℝ} {R : Set (ℝ × ℝ)} {comp : Fin D.numEdges → Fin n}
  {u : Fin D.numEdges → ℝ → ℝ} {c : ℝ × ℝ} {r : ℝ}

/-- A drawn link runs along all its segments. -/
theorem exists_runsAlong_of_draws {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L H)
    (hS : ∀ i θ, planeProj (L i θ) ∈ R → ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      planeProj (L i θ) = H (lineMap (D.tail e) (D.head e) s) → ¬ S e →
      ∃ e', S e' ∧ (D.tail e' = D.head e ∧ s = 1 ∨ D.head e' = D.tail e ∧ s = 0)) :
    ∃ comp u, RunsAlong D S L H R comp u := by
  obtain ⟨-, -, comp, u, hu, hnext, hcov, hover⟩ := hD
  refine ⟨comp, u, fun e _ => hu e, fun e e' _ _ he => hnext e e' he, fun i θ hmem => ?_,
    fun x _ _ => hover x⟩
  obtain ⟨e, s, hs, he⟩ := hcov i θ
  by_cases heS : S e
  · exact ⟨e, heS, s, hs, he⟩
  obtain ⟨e', he', ⟨ht, rfl⟩ | ⟨ht, rfl⟩⟩ := hS i θ hmem e s hs
    ((congrArg planeProj he).trans ((hu e).2.2 s hs)) heS
  · exact ⟨e', he', 0, ⟨le_rfl, zero_le_one⟩, he.trans (hnext e e' ht).symm⟩
  · exact ⟨e', he', 1, ⟨zero_le_one, le_rfl⟩, he.trans (hnext e' e ht.symm)⟩

/-- The squared distance from the centre less the squared radius, along a component. -/
abbrev rimFun (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : ℝ × ℝ) (r : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  discFun c r (planeProj (L i t))

/-- The function along a component is differentiable. -/
theorem differentiable_rimFun (i : Fin n) : Differentiable ℝ (rimFun L c r i) := by
  have h0 : ContDiff ℝ ∞ fun t => L i t 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (L.contDiff i)
  have h1 : ContDiff ℝ ∞ fun t => L i t 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (L.contDiff i)
  have : ContDiff ℝ ∞ (rimFun L c r i) :=
    (((h0.sub contDiff_const).pow 2).add ((h1.sub contDiff_const).pow 2)).sub contDiff_const
  exact this.differentiable (by simp)

/-- At one point of the link the function has one derivative. -/
theorem deriv_rimFun_congr {i j : Fin n} {s t : ℝ} (he : L i s = L j t) :
    deriv (rimFun L c r i) s = deriv (rimFun L c r j) t := by
  obtain ⟨rfl, k, hk⟩ := L.injective he
  rw [show s = t + k * (2 * Real.pi) by linarith, ← deriv_comp_add_const]
  congr 1
  funext x
  simp only [rimFun, (L.periodic i).int_mul k x]

/-- At a rim point the function has a derivative other than zero. -/
theorem CrossesRim.deriv_ne (hL : CrossesRim L c r) {i : Fin n} {θ : ℝ}
    (h0 : rimFun L c r i θ = 0) : deriv (rimFun L c r i) θ ≠ 0 := by
  rw [show rimFun L c r i = fun t => (L i t 0 - c.1) ^ 2 + (L i t 1 - c.2) ^ 2 - r ^ 2 from rfl,
    deriv_sub_const]
  exact hL.transverse i θ (sub_eq_zero.1 h0)

variable (hrun : RunsAlong D S L h R comp u) (hL : CrossesRim L c r) {σ : ℝ}
  (hside : ∀ e, S e → ∀ s ∈ Icc (0 : ℝ) 1,
    0 ≤ σ * discFun c r (h (lineMap (D.tail e) (D.head e) s)))
include hrun hL hside

/-- On a selected segment only the ends are over the rim, the link arriving from its side at the
head and departing to it at the tail. -/
theorem RunsAlong.end_of_rim (hσ : σ ≠ 0) {e : Fin D.numEdges} (he : S e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h0 : discFun c r (h (lineMap (D.tail e) (D.head e) s)) = 0) :
    (s = 1 ∧ σ * deriv (rimFun L c r (comp e)) (u e 1) < 0) ∨
      (s = 0 ∧ 0 < σ * deriv (rimFun L c r (comp e)) (u e 0)) := by
  obtain ⟨huc, hum, hup⟩ := hrun.1 e he
  set g : ℝ → ℝ := fun x => σ * rimFun L c r (comp e) x
  have hg : ∀ x ∈ Icc (u e 0) (u e 1), 0 ≤ g x := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc zero_le_one huc hx
    show 0 ≤ σ * discFun c r (planeProj (L (comp e) (u e v)))
    rw [hup v hv]
    exact hside e he v hv
  have hz : rimFun L c r (comp e) (u e s) = 0 := by
    show discFun c r (planeProj (L (comp e) (u e s))) = 0
    rw [hup s hs, h0]
  have hne : σ * deriv (rimFun L c r (comp e)) (u e s) ≠ 0 := mul_ne_zero hσ (hL.deriv_ne hz)
  have hd : HasDerivAt g (σ * deriv (rimFun L c r (comp e)) (u e s)) (u e s) :=
    ((differentiable_rimFun (comp e)) _).hasDerivAt.const_mul σ
  have hg0 : g (u e s) = 0 := by simp [g, hz]
  have hlt : u e 0 < u e 1 :=
    hum (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  rcases hs.1.eq_or_lt with rfl | hs0
  · refine Or.inr ⟨rfl, hne.lt_or_gt.resolve_left fun hneg => ?_⟩
    have hev := (hd.tendsto_slope.mono_left
      (nhdsWithin_mono (s := Ioi (u e 0)) _ fun x hx => ne_of_gt hx))
      |>.eventually_lt_const hneg
    obtain ⟨x, hx, hxI⟩ := (hev.and (Ioo_mem_nhdsGT hlt)).exists
    rw [slope_def_field, hg0, sub_zero, div_lt_iff₀ (sub_pos.2 hxI.1), zero_mul] at hx
    exact hx.not_ge (hg x ⟨hxI.1.le, hxI.2.le⟩)
  rcases hs.2.eq_or_lt with rfl | hs1
  · refine Or.inl ⟨rfl, hne.lt_or_gt.resolve_right fun hpos => ?_⟩
    have hev := (hd.tendsto_slope.mono_left
      (nhdsWithin_mono (s := Iio (u e 1)) _ fun x hx => ne_of_lt hx))
      |>.eventually_const_lt hpos
    obtain ⟨x, hx, hxI⟩ := (hev.and (Ioo_mem_nhdsLT hlt)).exists
    rw [slope_def_field, hg0, sub_zero, lt_div_iff_of_neg (sub_neg.2 hxI.2), zero_mul] at hx
    exact hx.not_ge (hg x ⟨hxI.1.le, hxI.2.le⟩)
  · have hmin : IsLocalMin g (u e s) := by
      filter_upwards [Icc_mem_nhds (hum (left_mem_Icc.2 zero_le_one) hs hs0)
        (hum hs (right_mem_Icc.2 zero_le_one) hs1)] with x hx
      rw [hg0]
      exact hg x hx
    exact absurd (hmin.hasDerivAt_eq_zero hd) hne

/-- A selected segment has only its ends over the rim. -/
theorem RunsAlong.mem_ends_of_rim (hσ : σ ≠ 0) {e : Fin D.numEdges} (he : S e) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (h0 : discFun c r (h x) = 0) :
    x ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)) := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rcases hrun.end_of_rim hL hside hσ he hs h0 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-- Where the link leaves the side a selected segment stops. -/
theorem RunsAlong.exists_head_of_rim (hσ : σ ≠ 0) {i : Fin n} {θ : ℝ}
    (hR : planeProj (L i θ) ∈ R) (h0 : rimFun L c r i θ = 0)
    (hdir : σ * deriv (rimFun L c r i) θ < 0) :
    ∃ e, S e ∧ L i θ = L (comp e) (u e 1) ∧ h (D.head e) = planeProj (L i θ) := by
  obtain ⟨e, he, s, hs, hes⟩ := hrun.2.2.1 i θ hR
  have hp := congrArg planeProj hes
  rw [(hrun.1 e he).2.2 s hs] at hp
  rcases hrun.end_of_rim hL hside hσ he hs (by rw [← hp]; exact h0) with ⟨rfl, -⟩ | ⟨rfl, hd⟩
  · exact ⟨e, he, hes, by simpa using hp.symm⟩
  · rw [← deriv_rimFun_congr hes] at hd
    exact absurd hdir hd.not_gt

/-- Where the link comes to the side a selected segment starts. -/
theorem RunsAlong.exists_tail_of_rim (hσ : σ ≠ 0) {i : Fin n} {θ : ℝ}
    (hR : planeProj (L i θ) ∈ R) (h0 : rimFun L c r i θ = 0)
    (hdir : 0 < σ * deriv (rimFun L c r i) θ) :
    ∃ e, S e ∧ L i θ = L (comp e) (u e 0) ∧ h (D.tail e) = planeProj (L i θ) := by
  obtain ⟨e, he, s, hs, hes⟩ := hrun.2.2.1 i θ hR
  have hp := congrArg planeProj hes
  rw [(hrun.1 e he).2.2 s hs] at hp
  rcases hrun.end_of_rim hL hside hσ he hs (by rw [← hp]; exact h0) with ⟨rfl, hd⟩ | ⟨rfl, -⟩
  · rw [← deriv_rimFun_congr hes] at hd
    exact absurd hdir hd.not_gt
  · exact ⟨e, he, hes, by simpa using hp.symm⟩

end FloerLinks.Adapted

end
