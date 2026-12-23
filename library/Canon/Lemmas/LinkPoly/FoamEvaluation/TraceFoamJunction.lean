/-
The link of a point between two layers of upright walls.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepStars

/-!
# Points between two layers of walls

Where two layers of upright walls over the same segments at a point meet, the two tips lie above
and below the point and the middle points over the directions of the segments.  The right-hand
rule makes the turns about the two tips inverse to each other, so the laws of a foam hold.

* `GlFoam.vertical_junction_laws`: the two laws at such a point.
-/

namespace GlFoam

open Triangulation

/-- The determinant of the middle points of two walls about their upright edge. -/
theorem det3_upright (d c c' h h' : ℝ) (u u' : ℝ × ℝ) :
    det3 ((0, 0), d) (c • u, h) (c' • u', h') = d * (c * c') * det2 u u' := by
  simp only [det3, det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The two laws at a point with two layers of walls over the segments of a web there. -/
theorem vertical_junction_laws {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    {next : Fin T × Fin 3 → Fin T × Fin 3} (hnext : IsRightHanded vertex next) (Δ : PlaneWeb)
    {p : ℝ × ℝ} (hp : Nonempty (Δ.SegmentsAt p)) {z : ℝ} (zt zm : Bool → ℝ)
    (mid : Bool → Δ.SegmentsAt p → ℝ × ℝ)
    (hmid : ∀ s e, ∃ c : ℝ, 0 < c ∧ mid s e - p = c • (Δ.farEnd e - p))
    (hopp : (z < zt true ∧ zt false < z) ∨ (zt true < z ∧ z < zt false))
    {top side : Bool → Δ.SegmentsAt p → Fin T}
    (hstar : IsGluedStar vertex (p, z)
      (Sum.elim (fun s => (p, zt s))
        (Sum.elim (fun e => (Δ.farEnd e, z)) fun x => (mid x.1 x.2, zm x.1))) top side) :
    IsInteriorLink (linkGraph vertex (p, z)) ∧ IsCompatibleAt vertex next (p, z) := by
  classical
  have hE := Δ.card_segmentsAt hp
  set ν : GluedPoint (Δ.SegmentsAt p) → (ℝ × ℝ) × ℝ := Sum.elim (fun s => (p, zt s))
    (Sum.elim (fun e => (Δ.farEnd e, z)) fun x => (mid x.1 x.2, zm x.1))
  have hboth : ∀ s t, (p, z) ∈ Set.range (vertex t) ∧ ν (.inl s) ∈ Set.range (vertex t) ↔
      ∃ e, t = side s e := by
    intro s t
    constructor
    · rintro ⟨hv, hw⟩
      obtain ⟨s', e, rfl | rfl⟩ := hstar.exhaust t hv
      · simpa using (hstar.mem_top s' e (.inl s)).1 hw
      · have := (hstar.mem_side s' e (.inl s)).1 hw
        simp only [reduceCtorEq, Sum.inl.injEq, false_or] at this
        exact ⟨e, by rw [this]⟩
    · rintro ⟨e, rfl⟩
      exact ⟨(hstar.center_mem s e).2, (hstar.mem_side s e _).2 (Or.inr rfl)⟩
  refine ⟨hstar.isInteriorLink hE, ?_⟩
  rcases hE with h2 | h3
  · -- two segments: the turn passes to the other
    let ε : Fin 2 ≃ Δ.SegmentsAt p := (Fintype.equivFinOfCardEq h2).symm
    let σ : Equiv.Perm (Δ.SegmentsAt p) := (ε.symm.trans (Equiv.swap 0 1)).trans ε
    refine hstar.isCompatibleAt (Or.inl h2) σ fun s e d y hd => ?_
    have hσ : cond s (σ.symm e) (σ e) = σ e := by
      cases s
      · rfl
      · simp [σ]
    rw [hσ]
    refine turnsTo_pair hstar.vertex_injective (fun t => ?_) (fun he => ?_) hd
    · rw [hboth]
      obtain ⟨i, rfl⟩ := ε.surjective e
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨j, rfl⟩ := ε.surjective a
        fin_cases i <;> fin_cases j <;> simp [σ]
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    · have := (hstar.side_inj he).2
      obtain ⟨i, rfl⟩ := ε.surjective e
      fin_cases i <;> simp [σ] at this
  · -- three segments: upwards one way round, downwards the other
    obtain ⟨ε, ho⟩ := Δ.exists_numbering h3 (d := 1) one_ne_zero 0
    set u : Fin 3 → ℝ × ℝ := fun i => Δ.farEnd (ε i) - p
    simp only [Δ.segmentMiddle_sub] at ho
    let up : Bool := decide (z < zt false)
    let σ : Equiv.Perm (Δ.SegmentsAt p) :=
      (ε.symm.trans (cond up (Equiv.addRight 1) (Equiv.addRight 1).symm)).trans ε
    refine hstar.isCompatibleAt (Or.inr h3) σ fun s e d y hd => ?_
    obtain ⟨i, rfl⟩ := ε.surjective e
    obtain ⟨j, hj, hσ⟩ : ∃ j : Fin 3, ((z < zt s ∧ j = i + 1) ∨ (zt s < z ∧ j = i - 1)) ∧
        cond s (σ.symm (ε i)) (σ (ε i)) = ε j := by
      rcases hopp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hu : up = false := decide_eq_false (not_lt.2 h₂.le)
        cases s
        · exact ⟨i - 1, Or.inr ⟨h₂, rfl⟩, by simp [σ, hu, sub_eq_add_neg]⟩
        · exact ⟨i + 1, Or.inl ⟨h₁, rfl⟩, by simp [σ, hu]⟩
      · have hu : up = true := decide_eq_true h₂
        cases s
        · exact ⟨i + 1, Or.inl ⟨h₂, rfl⟩, by simp [σ, hu]⟩
        · exact ⟨i - 1, Or.inr ⟨h₁, rfl⟩, by simp [σ, hu, sub_eq_add_neg]⟩
    rw [hσ]
    set k : Fin 3 := -(i + j) with hk
    have hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      rcases hj with ⟨-, hji⟩ | ⟨-, hji⟩ <;> rw [hk, hji]
      · exact (by decide : ∀ i : Fin 3,
          i ≠ i + 1 ∧ i ≠ -(i + (i + 1)) ∧ i + 1 ≠ -(i + (i + 1))) i
      · exact (by decide : ∀ i : Fin 3,
          i ≠ i - 1 ∧ i ≠ -(i + (i - 1)) ∧ i - 1 ≠ -(i + (i - 1))) i
    have hex : ∀ a : Fin 3, ∃ x, IsDartAt vertex (side s (ε a)) (p, z) (ν (.inl s)) x := fun a =>
      exists_dart (hstar.center_mem s _).2 ((hstar.mem_side s _ _).2 (Or.inr rfl))
        (hstar.ne_center _).symm
    have hapex : ∀ a x, IsDartAt vertex (side s (ε a)) (p, z) (ν (.inl s)) x →
        vertex x.1.1 (x.1.2 + 2) - (p, z) = (mid s (ε a) - p, zm s - z) := by
      intro a x hx
      have hm : vertex x.1.1 (x.1.2 + 2) ∈ Set.range (vertex (side s (ε a))) :=
        ⟨x.1.2 + 2, by rw [hx.1]⟩
      rw [hstar.range_side] at hm
      have hinj := hstar.vertex_injective x.1.1
      have hne : vertex x.1.1 (x.1.2 + 2) ≠ (p, z) ∧
          vertex x.1.1 (x.1.2 + 2) ≠ ν (.inl s) := by
        rcases Sym2.eq_iff.1 hx.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> intro e <;>
          first
            | exact absurd (hinj (e.trans a.symm)) (by omega)
            | exact absurd (hinj (e.trans b.symm)) (by omega)
      rcases hm with hm | hm | hm
      · exact absurd hm hne.1
      · rw [hm]; rfl
      · exact absurd hm hne.2
    obtain ⟨d₁, hd₁⟩ := hex j
    obtain ⟨d₂, hd₂⟩ := hex k
    have hne : ∀ {a b x x'}, a ≠ b → IsDartAt vertex (side s (ε a)) (p, z) (ν (.inl s)) x →
        IsDartAt vertex (side s (ε b)) (p, z) (ν (.inl s)) x' → x'.1 ≠ x.1 := by
      intro a b x x' hab hx hx' e
      exact hab (ε.injective (hstar.side_inj (hx.1.symm.trans ((congrArg Prod.fst e).symm.trans
        hx'.1))).2)
    have hb : IsBinding vertex d.1 := by
      rw [IsBinding, card_sidesAlong_eq hstar.vertex_injective hd.2.2]
      refine Eq.trans ?_ (Nat.card_eq_fintype_card.trans h3)
      refine (Nat.card_eq_of_bijective (fun x : Δ.SegmentsAt p =>
        (⟨side s x, (hboth s _).2 ⟨x, rfl⟩⟩ :
          {t // (p, z) ∈ Set.range (vertex t) ∧ ν (.inl s) ∈ Set.range (vertex t)}))
          ⟨fun a b hab => (hstar.side_inj (congrArg Subtype.val hab)).2, ?_⟩).symm
      rintro ⟨t, ht⟩
      obtain ⟨x, rfl⟩ := (hboth s t).1 ht
      exact ⟨x, rfl⟩
    choose c hc0 hc using fun a => hmid s (ε a)
    have horder : RightHandOrder (ν (.inl s) - (p, z)) (vertex d.1.1 (d.1.2 + 2) - (p, z))
        (vertex d₁.1.1 (d₁.1.2 + 2) - (p, z)) (vertex d₂.1.1 (d₂.1.2 + 2) - (p, z)) := by
      rw [hapex i d hd, hapex j d₁ hd₁, hapex k d₂ hd₂, hc, hc, hc]
      show RightHandOrder ((p, zt s) - (p, z)) _ _ _
      simp only [Prod.mk_sub_mk, sub_self]
      change RightHandOrder ((0, 0), zt s - z) _ _ _
      have key : ∀ a b : Fin 3,
          (0 < det3 (((0, 0) : ℝ × ℝ), zt s - z) (c a • u a, zm s - z) (c b • u b, zm s - z) ↔
            0 < (zt s - z) * det2 (u a) (u b)) := fun a b => by
        rw [det3_upright, mul_right_comm]
        exact mul_pos_iff_of_pos_right (mul_pos (hc0 a) (hc0 b))
      simp only [RightHandOrder, det3_upright] at ho
      simp only [one_mul, mul_pos_iff_of_pos_left (show (0 : ℝ) < 1 / 2 * (1 / 2) by norm_num)] at ho
      simp only [RightHandOrder]
      rw [key, key, key]
      have hanti : ∀ a b, det2 (u a) (u b) = -det2 (u b) (u a) := fun a b => by
        simp only [det2]; ring
      rcases hj with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      · simp only [mul_pos_iff_of_pos_left (sub_pos.2 hs)]
        fin_cases i <;> simp [k, u] at ho ⊢ <;> tauto
      · simp only [mul_pos_iff, not_lt.2 (sub_neg.2 hs).le, false_and,
          false_or, sub_neg.2 hs, true_and]
        have hneg : ∀ a b, (det2 (u a) (u b) < 0 ↔ 0 < det2 (u b) (u a)) := fun a b => by
          rw [hanti]; exact neg_lt_zero
        simp only [hneg]
        fin_cases i <;> simp [k, u] at ho ⊢ <;> tauto
    rw [hnext.turnsTo_iff hd.2.1 hd₁.2.1 hd.2.2 hd₁.2.2 hd₂.2.2 (hne hijk.1 hd hd₁)
      (hne hijk.2.1 hd hd₂) (hne hijk.2.2 hd₁ hd₂) hb horder]
    constructor
    · rintro rfl
      exact hd₁
    · intro hy
      exact dart_unique hstar.vertex_injective (hy.1.trans hd₁.1.symm)
        (hy.2.1.trans hd₁.2.1.symm) (hy.2.2.trans hd₁.2.2.symm)

end GlFoam
