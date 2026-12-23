import Canon.Lemmas.FurtherTheory.FiveTwoCollapse.Formulas
import Canon.Lemmas.FurtherTheory.FiveTwoCollapse.Table
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Triangulations

/-!
# The collapse of the knot edge of `5₂`

Collapsing the edge of the knot in the space glued by the H-triangulation of `5₂` gives the space
glued by the ideal triangulation of its complement, with the edge going to the vertex.  So a
homeomorphism of the first space with a manifold embeds the second, without its vertex, as the
complement of the knot.

## Main results

* `FurtherTheory.FiveTwoCollapse.exists_collapse`
* `FurtherTheory.FiveTwoCollapse.exists_isOpenEmbedding`
-/

noncomputable section

open Topology QuantisationTheory.FiveTwo

namespace FurtherTheory.FiveTwoCollapse

variable {A B : Type*}

/-- A retraction of the space of four numbers onto the tetrahedron. -/
def toSimplex (v : Fin 4 → ℝ) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => (max (v i) 0 + max (1 - ∑ j, max (v j) 0) 0 / 4) / max (∑ j, max (v j) 0) 1, by
    have hpos : 0 < max (∑ j, max (v j) 0) 1 := lt_max_of_lt_right one_pos
    refine ⟨fun i => by positivity, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne', Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases le_total (∑ j, max (v j) 0) 1 with h | h
    · rw [max_eq_left (by linarith), max_eq_right h]
      push_cast
      ring
    · rw [max_eq_right (by linarith), max_eq_left h]
      ring⟩

theorem toSimplex_coe {v : Fin 4 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 4)) : toSimplex v = ⟨v, hv⟩ := by
  ext i
  have h : ∀ j, max (v j) 0 = v j := fun j => max_eq_left (hv.1 j)
  show (max (v i) 0 + max (1 - ∑ j, max (v j) 0) 0 / 4) / max (∑ j, max (v j) 0) 1 = v i
  simp [h, hv.2]

theorem continuous_toSimplex : Continuous toSimplex := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.div ?_ ?_ fun v => (lt_max_of_lt_right one_pos).ne'
  · fun_prop
  · fun_prop

/-- A function on the tetrahedra as a function of the barycentric coordinates. -/
def onReals {n : ℕ} (π : Fin n × stdSimplex ℝ (Fin 4) → A) (k : Fin n) (a b c d : ℝ) : A :=
  π (k, toSimplex ![a, b, c, d])

theorem insertNth_zero (a b c : ℝ) : (0 : Fin 4).insertNth (0 : ℝ) ![a, b, c] = ![0, a, b, c] := by
  ext i; fin_cases i <;> rfl

theorem insertNth_one (a b c : ℝ) : (1 : Fin 4).insertNth (0 : ℝ) ![a, b, c] = ![a, 0, b, c] := by
  ext i; fin_cases i <;> rfl

theorem insertNth_two (a b c : ℝ) : (2 : Fin 4).insertNth (0 : ℝ) ![a, b, c] = ![a, b, 0, c] := by
  ext i; fin_cases i <;> rfl

theorem insertNth_three (a b c : ℝ) :
    (3 : Fin 4).insertNth (0 : ℝ) ![a, b, c] = ![a, b, c, 0] := by
  ext i; fin_cases i <;> rfl

theorem HGlued.eq_of_side {q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) (k i : Fin 4)
    {a b c : ℝ} (hx : Bary 0 a b c) :
    (fun v : Fin 4 → ℝ => q k (v 0) (v 1) (v 2) (v 3)) (i.insertNth 0 ![a, b, c]) =
      (fun v : Fin 4 → ℝ => q (hPartner k i).1 (v 0) (v 1) (v 2) (v 3))
        ((hPartner k i).2.insertNth 0 ![a, b, c]) := by
  fin_cases k <;> fin_cases i
  · exact h.f00 hx
  · exact (h.f00 hx).symm
  · exact h.f02 hx
  · exact h.f03 hx
  · exact h.f10 hx
  · exact h.f11 hx
  · exact h.f12 hx
  · exact (h.f03 hx).symm
  · exact (h.f02 hx).symm
  · exact h.f21 hx
  · exact h.f22 hx
  · exact (h.f12 hx).symm
  · exact (h.f21 hx).symm
  · exact (h.f22 hx).symm
  · exact (h.f11 hx).symm
  · exact (h.f10 hx).symm

theorem IdealGlued.eq_of_side {r : Fin 3 → ℝ → ℝ → ℝ → ℝ → A} (h : IdealGlued r) (k : Fin 3)
    (i : Fin 4) {a b c : ℝ} (hx : Bary 0 a b c) :
    (fun v : Fin 4 → ℝ => r k (v 0) (v 1) (v 2) (v 3)) (i.insertNth 0 ![a, b, c]) =
      (fun v : Fin 4 → ℝ => r (idealPartner k i).1 (v 0) (v 1) (v 2) (v 3))
        ((idealPartner k i).2.insertNth 0 ![a, b, c]) := by
  fin_cases k <;> fin_cases i
  · exact h.f00 hx
  · exact h.f01 hx
  · exact h.f02 hx
  · exact h.f03 hx
  · exact (h.f03 hx).symm
  · exact h.f11 hx
  · exact h.f12 hx
  · exact (h.f02 hx).symm
  · exact (h.f11 hx).symm
  · exact (h.f12 hx).symm
  · exact (h.f01 hx).symm
  · exact (h.f00 hx).symm

theorem coe_toSimplex {a b c d : ℝ} (hx : Bary a b c d) :
    (toSimplex ![a, b, c, d] : Fin 4 → ℝ) = ![a, b, c, d] := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := hx
  rw [toSimplex_coe ⟨fun i => by fin_cases i <;> assumption, by rw [Fin.sum_univ_four]; exact hs⟩]
  rfl

theorem map_down {C : Type*} (f : B → C) (r : Fin 3 → ℝ → ℝ → ℝ → ℝ → B) (k : Fin 4)
    (a b c d : ℝ) :
    f (down r k a b c d) = down (fun k a b c d => f (r k a b c d)) k a b c d := by
  fin_cases k <;> simp only [down] <;> split_ifs <;> rfl

theorem map_up {C : Type*} (f : A → C) (q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A) (k : Fin 3)
    (a b c d : ℝ) :
    f (up q k a b c d) = up (fun k a b c d => f (q k a b c d)) k a b c d := by
  fin_cases k <;> simp only [up] <;> split_ifs <;> rfl

theorem bary (x : stdSimplex ℝ (Fin 4)) : Bary (x 0) (x 1) (x 2) (x 3) :=
  ⟨x.2.1 0, x.2.1 1, x.2.1 2, x.2.1 3, by rw [← x.2.2, Fin.sum_univ_four]; rfl⟩

theorem toSimplex_self (x : stdSimplex ℝ (Fin 4)) : toSimplex ![x 0, x 1, x 2, x 3] = x := by
  have : ![x 0, x 1, x 2, x 3] = (x : Fin 4 → ℝ) := by ext i; fin_cases i <;> rfl
  rw [this]
  exact toSimplex_coe x.2


variable [TopologicalSpace A]

theorem eq_of_side {n : ℕ} {p : Fin n → Fin 4 → Fin n × Fin 4}
    {π : Fin n × stdSimplex ℝ (Fin 4) → A} (h : TableGluing p π) (k : Fin n) (i : Fin 4)
    {a b c : ℝ} (hx : Bary 0 a b c) :
    π (k, toSimplex (i.insertNth 0 ![a, b, c])) =
      π ((p k i).1, toSimplex ((p k i).2.insertNth 0 ![a, b, c])) := by
  have hmem : ∀ j : Fin 4, (j.insertNth 0 ![a, b, c] : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) := by
    intro j
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    refine ⟨fun l => ?_, ?_⟩
    · obtain rfl | ⟨m, rfl⟩ := j.eq_self_or_eq_succAbove l
      · simp
      · rw [Fin.insertNth_apply_succAbove]
        fin_cases m <;> assumption
    · rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove, Fin.sum_univ_three]
      simp
      linarith
  exact h.eq_of_step ⟨i, ![a, b, c], by rw [toSimplex_coe (hmem i)]; rfl, rfl,
    by rw [toSimplex_coe (hmem _)]; rfl⟩

theorem idealGlued_onReals {ρ : Fin 3 × stdSimplex ℝ (Fin 4) → A}
    (h : TableGluing idealPartner ρ) : IdealGlued (onReals ρ) where
  f00 hx := by simpa [onReals, idealPartner, insertNth_zero, insertNth_three] using eq_of_side h 0 0 hx
  f01 hx := by simpa [onReals, idealPartner, insertNth_one, insertNth_two] using eq_of_side h 0 1 hx
  f02 hx := by simpa [onReals, idealPartner, insertNth_two, insertNth_three] using eq_of_side h 0 2 hx
  f03 hx := by simpa [onReals, idealPartner, insertNth_zero, insertNth_three] using eq_of_side h 0 3 hx
  f11 hx := by simpa [onReals, idealPartner, insertNth_zero, insertNth_one] using eq_of_side h 1 1 hx
  f12 hx := by simpa [onReals, idealPartner, insertNth_one, insertNth_two] using eq_of_side h 1 2 hx

theorem hGlued_onReals {π : Fin 4 × stdSimplex ℝ (Fin 4) → A}
    (h : TableGluing hPartner π) : HGlued (onReals π) where
  f00 hx := by
    simpa [onReals, hPartner, insertNth_zero, insertNth_one] using eq_of_side h 0 0 hx
  f02 hx := by
    simpa [onReals, hPartner, insertNth_zero, insertNth_two] using eq_of_side h 0 2 hx
  f03 hx := by simpa [onReals, hPartner, insertNth_three] using eq_of_side h 0 3 hx
  f10 hx := by
    simpa [onReals, hPartner, insertNth_zero, insertNth_three] using eq_of_side h 1 0 hx
  f11 hx := by
    simpa [onReals, hPartner, insertNth_one, insertNth_two] using eq_of_side h 1 1 hx
  f12 hx := by
    simpa [onReals, hPartner, insertNth_two, insertNth_three] using eq_of_side h 1 2 hx
  f21 hx := by
    simpa [onReals, hPartner, insertNth_zero, insertNth_one] using eq_of_side h 2 1 hx
  f22 hx := by
    simpa [onReals, hPartner, insertNth_one, insertNth_two] using eq_of_side h 2 2 hx

theorem exists_lift {n : ℕ} {p : Fin n → Fin 4 → Fin n × Fin 4}
    {π : Fin n × stdSimplex ℝ (Fin 4) → A} (h : TableGluing p π)
    {q : Fin n → ℝ → ℝ → ℝ → ℝ → B} (hq : ∀ k i {a b c : ℝ}, Bary 0 a b c →
      (fun v : Fin 4 → ℝ => q k (v 0) (v 1) (v 2) (v 3)) (i.insertNth 0 ![a, b, c]) =
      (fun v : Fin 4 → ℝ => q (p k i).1 (v 0) (v 1) (v 2) (v 3))
        ((p k i).2.insertNth 0 ![a, b, c])) :
    ∃ g : A → B, ∀ x, g (π x) = q x.1 (x.2 0) (x.2 1) (x.2 2) (x.2 3) := by
  refine h.exists_lift _ fun x y hxy => ?_
  obtain ⟨i, u, hx, hy, hu⟩ := hxy
  have hu' : u = ![u 0, u 1, u 2] := by ext j; fin_cases j <;> rfl
  have hb : Bary 0 (u 0) (u 1) (u 2) := by
    have hv : ∀ j, x.2 (i.succAbove j) = u j := fun j => by
      show (x.2 : Fin 4 → ℝ) _ = _
      rw [hx, Fin.insertNth_apply_succAbove]
    have hs : ∑ j, x.2 j = 1 := x.2.2.2
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_three, hx, Fin.insertNth_apply_same] at hs
    simp only [Fin.insertNth_apply_succAbove] at hs
    exact ⟨le_rfl, hv 0 ▸ x.2.2.1 _, hv 1 ▸ x.2.2.1 _, hv 2 ▸ x.2.2.1 _, by linarith⟩
  have := hq x.1 i hb
  rw [← hu', ← hx, ← hu, ← hy] at this
  exact this

variable [TopologicalSpace B]

theorem continuous_onReals {n : ℕ} {ρ : Fin n × stdSimplex ℝ (Fin 4) → B} (h : Continuous ρ)
    (k : Fin n) {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => onReals ρ k (a x) (b x) (c x) (d x) := by
  refine h.comp (continuous_const.prodMk (continuous_toSimplex.comp (continuous_pi fun i => ?_)))
  fin_cases i <;> assumption

theorem continuous_down {ρ : Fin 3 × stdSimplex ℝ (Fin 4) → B} (hρ : TableGluing idealPartner ρ)
    (k : Fin 4) {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hx : ∀ x, Bary (a x) (b x) (c x) (d x)) :
    Continuous fun x => down (onReals ρ) k (a x) (b x) (c x) (d x) := by
  have hr := idealGlued_onReals hρ
  have hρ' := hρ.isQuotientMap.continuous
  fin_cases k
  · refine Continuous.if_le (continuous_onReals hρ' _ ?_ ?_ ?_ ?_)
      (continuous_onReals hρ' _ ?_ ?_ ?_ ?_) ?_ ?_ fun x h => ?_
    any_goals fun_prop
    have := down_zero_of_ge hr (hx x) h.ge
    rwa [down, if_pos h.le] at this
  · refine Continuous.if_le (continuous_onReals hρ' _ ?_ ?_ ?_ ?_)
      (continuous_onReals hρ' _ ?_ ?_ ?_ ?_) ?_ ?_ fun x h => ?_
    any_goals fun_prop
    have := down_one_of_ge hr (hx x) h.ge
    rwa [down, if_pos h.le] at this
  · exact continuous_onReals hρ' _ ha hb hc hd
  · refine continuous_onReals hρ' _ ?_ ?_ ?_ ?_ <;> fun_prop

/-- The vertex of the ideal triangulation. -/
def apex (ρ : Fin 3 × stdSimplex ℝ (Fin 4) → B) : B := onReals ρ 0 0 0 1 0

/-- The edge of the knot in the H-triangulation. -/
def knotEdge (π : Fin 4 × stdSimplex ℝ (Fin 4) → A) : Set A :=
  {s | ∃ x : stdSimplex ℝ (Fin 4), x 0 = 0 ∧ x 1 = 0 ∧ π (0, x) = s}

/-- **The collapse** of the edge of the knot `5₂`: a map of the space glued by the H-triangulation
onto the one glued by the ideal triangulation that takes the edge to the vertex, is injective
elsewhere, and is the identity of one tetrahedron. -/
theorem exists_collapse {π : Fin 4 × stdSimplex ℝ (Fin 4) → A}
    {ρ : Fin 3 × stdSimplex ℝ (Fin 4) → B} (hπ : TableGluing hPartner π)
    (hρ : TableGluing idealPartner ρ) :
    ∃ c : A → B, Continuous c ∧ Function.Surjective c ∧ (∀ x, c (π (2, x)) = ρ (1, x)) ∧
      (∀ s, c s = apex ρ ↔ s ∈ knotEdge π) ∧ Set.InjOn c (knotEdge π)ᶜ := by
  have hr := idealGlued_onReals hρ
  have hq := hGlued_onReals hπ
  have hQ := down_glued hr
  have hR := up_glued hq
  obtain ⟨c, hc⟩ := exists_lift hπ (q := down (onReals ρ)) hQ.eq_of_side
  obtain ⟨e, he⟩ := exists_lift hρ (q := up (onReals π)) hR.eq_of_side
  have hc' : ∀ {k a b c' d}, Bary a b c' d →
      c (onReals π k a b c' d) = down (onReals ρ) k a b c' d := fun {k a b c' d} hx => by
    have := hc (k, toSimplex ![a, b, c', d])
    rw [coe_toSimplex hx] at this
    exact this
  have he' : ∀ {k a b c' d}, Bary a b c' d →
      e (onReals ρ k a b c' d) = up (onReals π) k a b c' d := fun {k a b c' d} hx => by
    have := he (k, toSimplex ![a, b, c', d])
    rw [coe_toSimplex hx] at this
    exact this
  have hce : ∀ s, c (e s) = s := fun s => by
    obtain ⟨x, rfl⟩ := hρ.isQuotientMap.surjective s
    rw [he, map_up c, up_down hr hc' (bary x.2), onReals, toSimplex_self]
  have hec : ∀ s, s ∉ knotEdge π → e (c s) = s := fun s hs => by
    obtain ⟨⟨k, x⟩, rfl⟩ := hπ.isQuotientMap.surjective s
    rw [hc, map_down e, down_up hq he' (bary x), onReals, toSimplex_self]
    rintro rfl
    have h0 := (bary x).h0
    have h1 := (bary x).h1
    refine lt_of_le_of_ne (by linarith) fun h => hs ⟨x, by linarith, by linarith, rfl⟩
  have hv : Bary 0 0 1 0 := ⟨le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩
  refine ⟨c, ?_, fun s => ⟨e s, hce s⟩, fun x => ?_, fun s => ⟨fun hs => ?_, ?_⟩,
    fun s hs s' hs' h => ?_⟩
  · rw [hπ.isQuotientMap.continuous_iff, show c ∘ π = _ from funext hc,
      continuous_prod_of_discrete_left]
    have hx : ∀ i, Continuous fun x : stdSimplex ℝ (Fin 4) => x i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact fun k => continuous_down hρ k (hx 0) (hx 1) (hx 2) (hx 3) bary
  · rw [hc]
    show onReals ρ 1 _ _ _ _ = _
    rw [onReals, toSimplex_self]
  · by_contra hs'
    have h1 := hec s hs'
    rw [hs, apex, he' hv, up, if_pos (by norm_num)] at h1
    refine hs' ⟨toSimplex ![0, 0, 1, 0], ?_, ?_, ?_⟩
    · rw [coe_toSimplex hv]; rfl
    · rw [coe_toSimplex hv]; rfl
    · rw [← h1]
      refine (hq.f03 ⟨le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num⟩).trans ?_
      congr 1 <;> norm_num
  · rintro ⟨x, h0, h1, rfl⟩
    have hs := (bary x).sum
    rw [hc, h0, h1, down, if_pos (by norm_num), apex]
    rw [h0, h1] at hs
    congr 1
    · norm_num
    · linarith
    · norm_num
  · rw [← hec s hs, h, hec s' hs']

/-- All vertices of the ideal triangulation are identified. -/
theorem eq_apex {ρ : Fin 3 × stdSimplex ℝ (Fin 4) → B} (hρ : TableGluing idealPartner ρ)
    (k : Fin 3) (i : Fin 4) : ρ (k, ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩) = apex ρ := by
  have h := idealGlued_onReals hρ
  have v1 : Bary 0 1 0 0 := ⟨le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num⟩
  have v2 : Bary 0 0 1 0 := ⟨le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩
  have v3 : Bary 0 0 0 1 := ⟨le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num⟩
  have key : ρ (k, ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩) = onReals ρ k
      ((Pi.single i 1 : Fin 4 → ℝ) 0) ((Pi.single i 1 : Fin 4 → ℝ) 1)
      ((Pi.single i 1 : Fin 4 → ℝ) 2) ((Pi.single i 1 : Fin 4 → ℝ) 3) := by
    rw [onReals]
    exact congrArg (fun z => ρ (k, z)) (toSimplex_self ⟨Pi.single i 1, _⟩).symm
  have e00 := h.f00 v1
  have e01 := h.f00 v2
  have e02 := h.f00 v3
  have e10 := h.f01 v1
  have e12 := h.f01 v3
  have e20 := h.f02 v1
  have e21 := h.f02 v2
  have e22 := h.f02 v3
  have e30 := h.f03 v1
  have e31 := h.f03 v2
  have e32 := h.f03 v3
  have e40 := h.f11 v1
  have e41 := h.f11 v2
  rw [key]
  unfold apex
  fin_cases k <;> fin_cases i <;> simp <;> simp_all

/-- A homeomorphism of the space glued by the H-triangulation with `M` embeds the space glued by
the ideal triangulation, without its vertex, as the complement of the knot. -/
theorem exists_isOpenEmbedding {M : Type*} [TopologicalSpace M]
    {π : Fin 4 × stdSimplex ℝ (Fin 4) → A} {ρ : Fin 3 × stdSimplex ℝ (Fin 4) → B}
    (hπ : TableGluing hPartner π) (hρ : TableGluing idealPartner ρ) (f : A ≃ₜ M) :
    ∃ Φ : {s : B // s ≠ apex ρ} → M, IsOpenEmbedding Φ ∧
      Set.range Φ = (f '' knotEdge π)ᶜ ∧
      ∀ x (hx : ρ (1, x) ≠ apex ρ), Φ ⟨ρ (1, x), hx⟩ = f (π (2, x)) := by
  obtain ⟨c, hc, hsurj, hid, hv, hinj⟩ := exists_collapse hπ hρ
  have := hπ.compactSpace
  have := hρ.t2Space (by decide) (by decide)
  let U : Set B := {s | s ≠ apex ρ}
  have hU : IsOpen U := isOpen_ne
  let c' : c ⁻¹' U → U := U.restrictPreimage c
  have hbij : Function.Bijective c' := by
    refine ⟨fun s s' h => Subtype.ext (hinj ?_ ?_ (congrArg Subtype.val h)), fun s => ?_⟩
    · exact fun hs => s.2 ((hv _).2 hs)
    · exact fun hs => s'.2 ((hv _).2 hs)
    · obtain ⟨t, ht⟩ := hsurj s
      exact ⟨⟨t, by rw [Set.mem_preimage, ht]; exact s.2⟩, Subtype.ext ht⟩
  have hclosed : IsClosedMap c' := hc.isClosedMap.restrictPreimage U
  let E : c ⁻¹' U ≃ₜ U := (Equiv.ofBijective c' hbij).toHomeomorphOfContinuousClosed
    (hc.restrictPreimage) hclosed
  refine ⟨fun s => f (E.symm s), ?_, ?_, fun x hx => ?_⟩
  · exact f.isOpenEmbedding.comp ((hU.preimage hc).isOpenEmbedding_subtypeVal.comp
      E.symm.isOpenEmbedding)
  · ext m
    constructor
    · rintro ⟨s, rfl⟩ ⟨t, ht, h⟩
      rw [f.injective.eq_iff] at h
      exact (E.symm s).2 ((hv _).2 (h ▸ ht))
    · intro hm
      have : c (f.symm m) ∈ U := fun h => hm ⟨_, (hv _).1 h, f.apply_symm_apply m⟩
      refine ⟨E ⟨f.symm m, this⟩, ?_⟩
      simp
  · have : E ⟨π (2, x), by rw [Set.mem_preimage, hid]; exact hx⟩ = ⟨ρ (1, x), hx⟩ :=
      Subtype.ext (hid x)
    show f (E.symm ⟨ρ (1, x), hx⟩) = _
    rw [← this, E.symm_apply_apply]

end FurtherTheory.FiveTwoCollapse

end
