/-
Transverse polygonal links and transverse smooth links.
-/
import Canon.Lemmas.Knot.Polygon.Realises
import Canon.Lemmas.Knot.Polygon.SmoothParts
import Canon.Lemmas.PLMarkov.Transverse.Defs

/-!
# Transverse polygonal links

`PolyLink.Transverse`, used in the proof of the transverse Markov theorem, says of a polygonal link
that every edge is positively transverse to the standard contact structure of `ℝ³`.  The official
notion `Knot.Link.IsTransverse` is about smooth links.  The condition on an edge is the official one
at each of its points, and a polygonal link is transverse exactly when the smooth links near it that
move in its directions, those obtained by rounding its corners, are all transverse.

## Main results

* `Published2.Links.TransversePolygon.transverse_iff_contactForm`
* `Published2.Links.TransversePolygon.transverse_iff_isTransverse`
-/

open Set Knot
open scoped Manifold

namespace Published2.Links.TransversePolygon

open PolyLink

variable {n : ℕ} {P : PolyLink n}

/-- The contact form is constant along a straight edge. -/
private theorem standardContactForm_sub {p q x : R3} (hx : x ∈ segment ℝ p q) :
    standardContactForm x (q - p) = contactIncrement p q := by
  obtain ⟨s, -, rfl⟩ := (segment_eq_image' ℝ p q).subset hx
  rw [standardContactForm_eq_inner, inner_contactDir, contactIncrement, cross2]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A polygonal link is transverse in the sense of the proofs exactly when the official contact form
is positive on the direction of every edge at each of its points. -/
theorem transverse_iff_contactForm :
    P.Transverse ↔ ∀ e ∈ P.edges, ∀ x ∈ segment ℝ e.1 e.2, 0 < standardContactForm x (e.2 - e.1) :=
  ⟨fun h e he _ hx => (standardContactForm_sub hx).symm ▸ h e he,
    fun h e he => standardContactForm_sub (left_mem_segment ℝ e.1 e.2) ▸
      h e he _ (left_mem_segment ℝ _ _)⟩

variable {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- An embedded polygonal link, run through by closed paths `q`, is transverse in the sense of the
proofs exactly when all smooth links that are close enough to `q` and move in its directions are
transverse in the official sense. -/
theorem transverse_iff_isTransverse (hP : P.Embedded) (h : Realises P B γ q) :
    P.Transverse ↔ ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧
      ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, IsNear q ρ ε L → L.IsTransverse := by
  constructor
  · intro hT
    obtain ⟨μ, C, hq⟩ := exists_isTransPath h.breaks h.pl h.periodic fun i a b hg =>
      hT _ ⟨i, h.mem_edge i a b hg⟩
    have hμ := hq.rate_pos
    have hC := hq.speed_pos
    refine ⟨μ / (4 * C ^ 2), by positivity, μ / (4 * C), by positivity, fun L hL i t => ?_⟩
    rw [standardContactForm_eq_inner]
    exact hL.2 i t _ (μ / 2) (by positivity) (hq.monoRate i (hL.1 i t))
  · rintro ⟨ρ, hρ, ε, hε, H⟩ e ⟨i, he⟩
    have hγ := h.pos i
    obtain ⟨a, b, hg, ha, hb⟩ := h.edge_mem i e he
    have hab : γ ≤ b - a := hg.gap_le (h.breaks i)
    have hinj := h.injective hP
    -- a rounding of the paths is straight near the middle of the edge
    obtain ⟨η, hη, hL⟩ := Link.exists_isNear_eqOn h.continuous h.periodic (half_pos hγ) hinj
      (fun j => (h.pl j).locDir hγ h.lt_pi fun s t hst => (hinj j j s t hst).2)
      (A := fun _ => ∅) (fun _ => isOpen_empty) (fun _ _ => Iff.rfl)
      (fun _ => contDiffOn_empty) one_pos (by simp) hρ hε
    have hr : 0 < min η (γ / 4) := lt_min hη (by positivity)
    obtain ⟨L, hLq, -, hLm⟩ := hL ⟨min η (γ / 4) / 2, min η (γ / 4), half_pos hr, half_lt_self hr⟩
      (min_le_left _ _)
    have key : ∀ t, |t - (a + b) / 2| < γ / 4 →
        L i t = q i a + ((t - a) / (b - a)) • (q i b - q i a) := fun t ht => by
      rw [abs_lt] at ht
      rw [← h.apply_of_gap hg (by linarith) (by linarith), hLm i t (by simp)]
      refine mollify_eq_of_affine _ (u := (b - a)⁻¹ • (q i b - q i a)) fun s hs => ?_
      have hs' := abs_le.1 (hs.trans (min_le_right _ _))
      rw [h.apply_of_gap hg (s := s) (by linarith) (by linarith),
        h.apply_of_gap hg (s := t) (by linarith) (by linarith)]
      module
    have hba : 0 < b - a := hγ.trans_le hab
    have hd : HasDerivAt (L i) ((b - a)⁻¹ • (q i b - q i a)) ((a + b) / 2) := by
      refine HasDerivAt.congr_of_eventuallyEq ?_
        (Filter.eventually_of_mem (Metric.ball_mem_nhds _ (by positivity : 0 < γ / 4)) key)
      simpa using ((((hasDerivAt_id _).sub_const a).div_const (b - a)).smul_const
        (q i b - q i a)).const_add (q i a)
    have hmem : q i a + (((a + b) / 2 - a) / (b - a)) • (q i b - q i a) ∈
        segment ℝ (q i a) (q i b) := by
      rw [segment_eq_image']
      exact ⟨_, ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).2 (by linarith)⟩, rfl⟩
    have hpos := H L hLq i ((a + b) / 2)
    rw [hd.deriv, map_smul, smul_eq_mul, key _ (by simpa using hγ),
      standardContactForm_sub hmem] at hpos
    rw [← ha, ← hb]
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hba)).1 hpos

end Published2.Links.TransversePolygon
