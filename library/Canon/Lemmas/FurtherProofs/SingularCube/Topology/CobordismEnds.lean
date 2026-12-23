/-
Link cobordisms from oriented surfaces that are products near the ends.
-/
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Link cobordisms from oriented surfaces

A surface in space times the line that is a product of links near the two ends, with an orientation
that is there the direction of the links followed by the upward direction, is a link cobordism.

## Main result

* `FurtherProofs.SingularCube.exists_linkCobordism_of_coframe`: the cobordism.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n m : ℕ} {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Where the surface is a cylinder over a link, two pairs of forms that are positive on the pair
(velocity, upward vector) are positive on the same parametrisations. -/
theorem wedge_pos_of_cylinder {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : Knot.IsPositiveChart C c V φ) {q : ℝ × ℝ} (hq : q ∈ V) {k : Fin n} {s t : ℝ}
    (hks : φ q = (L k s, t)) (hC : ∀ᶠ r in 𝓝 t, ∀ x, (x, r) ∈ C ↔ x ∈ L.carrier)
    (h : 0 < Knot.wedge (c (φ q)) (deriv (L k) s, 0) (0, 1))
    {ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (hab : 0 < Knot.wedge ab (deriv (L k) s, 0) (0, 1)) :
    0 < Knot.wedge ab (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  obtain ⟨a, ha⟩ := hφ.exists_wedge_eq_mul (Φ := fun q : ℝ × ℝ => (L k q.1, q.2)) (q := (s, t))
    ((L.contDiff_cylinderMap k).differentiable (by simp) _)
    ((continuous_snd.tendsto (s, t)).eventually (hC.mono fun r hr => hr) |>.mono fun x hx =>
      (hx _).2 (mem_iUnion.2 ⟨k, mem_range_self _⟩)) hq hks.symm
  simp only [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd] at ha
  rw [ha] at h hab
  have h1 : 0 < a := (mul_pos_iff_of_pos_right (hφ.wedge_pos hq)).1 h
  exact (mul_pos_iff_of_pos_left h1).1 hab

/-- **Link cobordisms from oriented surfaces.** -/
theorem exists_linkCobordism_of_coframe (hc : ∀ p ∈ C, ∃ V φ, Knot.IsPositiveChart C c V φ ∧
      p ∈ φ '' V) (hcpt : IsCompact (C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hL : ∀ t < ε, ∀ x, (x, t) ∈ C ↔ x ∈ L.carrier)
    (hM : ∀ t > 1 - ε, ∀ x, (x, t) ∈ C ↔ x ∈ M.carrier)
    (hcL : ∀ t < ε, ∀ k s, 0 < Knot.wedge (c (L k s, t)) (deriv (L k) s, 0) (0, 1))
    (hcM : ∀ t > 1 - ε, ∀ k s, 0 < Knot.wedge (c (M k s, t)) (deriv (M k) s, 0) (0, 1)) :
    ∃ S : Knot.LinkCobordism L M, S.carrier = C ∧
      ∀ V φ, Knot.IsPositiveChart C S.coframe V φ → Knot.IsPositiveChart C c V φ := by
  classical
  obtain ⟨a, ha⟩ := L.exists_velocity_field
  obtain ⟨b, hb⟩ := M.exists_velocity_field
  set c' : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) := fun p => if p.2 < ε then Knot.collarCoframe (a p.1)
      else if 1 - ε < p.2 then Knot.collarCoframe (b p.1) else c p with hc'
  have h1 : ∀ t < ε, ∀ k s, c' (L k s, t) = Knot.collarCoframe (deriv (L k) s) :=
    fun t ht k s => by rw [hc', ← ha k s]; exact if_pos ht
  have h2 : ∀ t > 1 - ε, ∀ k s, c' (M k s, t) = Knot.collarCoframe (deriv (M k) s) :=
    fun t ht k s => by
      rw [hc', ← hb k s]
      exact (if_neg (show ¬ t < ε by linarith)).trans (if_pos ht)
  have key : ∀ {d d' : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)} {V φ}, (d = c ∧ d' = c' ∨ d = c' ∧ d' = c) →
      Knot.IsPositiveChart C d V φ → Knot.IsPositiveChart C d' V φ := by
    intro d d' V φ hd h
    refine ⟨h.isOpen, h.contDiffOn, h.injOn, fun _ hV' ho => h.exists_isOpen_image hV' ho,
      fun q hq => ?_⟩
    have side : ∀ {N : ℕ}
        (Q : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N),
        (∀ᶠ r in 𝓝 (φ q).2, ∀ x, (x, r) ∈ C ↔ x ∈ Q.carrier) →
        (∀ k s, 0 < Knot.wedge (c (Q k s, (φ q).2)) (deriv (Q k) s, 0) (0, 1)) →
        (∀ k s, c' (Q k s, (φ q).2) = Knot.collarCoframe (deriv (Q k) s)) →
          0 < Knot.wedge (d' (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
      intro N Q ev e1 e2
      obtain ⟨k, s, hks⟩ := mem_iUnion.1 ((ev.self_of_nhds (φ q).1).1 (h.mapsTo hq))
      have hq' : φ q = (Q k s, (φ q).2) := Prod.ext hks.symm rfl
      have e3 := e1 k s
      have e4 := Knot.wedge_collarCoframe_pos (Q.deriv_ne_zero k s)
      rw [← e2 k s] at e4
      rw [← hq'] at e3 e4
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [wedge_pos_of_cylinder h hq hq' ev e3 e4, wedge_pos_of_cylinder h hq hq' ev e4 e3]
    rcases lt_or_ge (φ q).2 ε with h3 | h3
    · exact side L ((eventually_lt_nhds h3).mono fun r => hL r) (hcL _ h3) (h1 _ h3)
    · rcases lt_or_ge (1 - ε) (φ q).2 with h4 | h4
      · exact side M ((eventually_gt_nhds h4).mono fun r => hM r) (hcM _ h4) (h2 _ h4)
      · have e : c' (φ q) = c (φ q) := (if_neg h3.not_gt).trans (if_neg h4.not_gt)
        have h5 := h.wedge_pos hq
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [e ▸ h5, e ▸ h5]
  refine ⟨⟨C, c', fun p hp => ?_, hcpt, ⟨ε, hε, fun t ht => ⟨hL t ht, h1 t ht⟩⟩,
    ⟨ε, hε, fun t ht => ⟨hM t ht, h2 t ht⟩⟩⟩, rfl, fun V φ => key (Or.inr ⟨rfl, rfl⟩)⟩
  obtain ⟨V, φ, h, hV⟩ := hc p hp
  exact ⟨V, φ, key (Or.inl ⟨rfl, rfl⟩) h, hV⟩

end FurtherProofs.SingularCube
