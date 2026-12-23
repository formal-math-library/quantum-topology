/-
Framed tangles in place in which a strand passes under a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.PassPieces
import Canon.Lemmas.FurtherNotions.KirbySteps.PassSlab
import Canon.Lemmas.FurtherNotions.KirbySteps.Stack
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Placing

/-!
# A strand passes under a foot, for given classes

A framed tangle in place, two slabs in which a strand passes the legs on a foot in front and behind,
and any class of framed tangles above them give two isotopic relative 2-handlebodies.

## Main results

* `FurtherNotions.KirbySteps.exists_isIsotopic_of_slabs`
-/

open Set Filter TangleB CategoryTheory
open FurtherNotions.RelativeHandlebody
open scoped Topology

noncomputable section

namespace FurtherNotions.KirbySteps

variable {N : ℕ} {H : ℝ}

/-- The ribbons of vertical lines over the legs, or far from them, do not move when a strand passes
under the foot. -/
theorem eventually_isClear_line :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x z : ℝ, 7 / 16 ≤ |x - (N + 1 / 2)| ∨ |x - (N + 1 / 2)| ≤ 3 / 16 →
      IsClear N ((x, 0, z) + r • (0, -1, 0)) := by
  refine Metric.eventually_nhds_iff.2 ⟨1 / 8, by norm_num, fun r hr x z h => ?_⟩
  have e : (x, (0 : ℝ), z) + r • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (x, -r, z) := by simp
  rw [e]
  refine h.imp id fun h => ?_
  have hr : |r| < 1 / 8 := by simpa using hr
  rw [axisDistBox, neg_sq, ← sq_abs, ← sq_abs r]
  nlinarith [abs_nonneg r, abs_nonneg (x - (N + 1 / 2))]

/-- Near the bottom of a framed tangle nothing moves when a strand passes under a foot, if this is
true of the ends. -/
theorem exists_isClear_floor {a c : ℕ} {S : FramedTangleB a c} (hv : S.toTangleB.HasVerticalEnds)
    (hb : S.HasBlackboardEnds)
    (h : ∀ x, (x, 0, 0) ∈ S.carrier →
      7 / 16 ≤ |x - (N + 1 / 2)| ∨ |x - (N + 1 / 2)| ≤ 3 / 16) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 16 ∧ η ≤ S.height ∧ ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ S.framing,
      IsClear N (q.1 + r • q.2) ∨ η ≤ (q.1 + r • q.2).2.2 := by
  obtain ⟨L, ζ, hζ, hζh, -, -, hL, -, -, hfr⟩ := exists_floor S hv hb
  obtain ⟨M, hM⟩ := S.isCompact_framing.exists_bound_of_continuousOn
    (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2.2.2) (by fun_prop)
  refine ⟨min (1 / 16) (ζ / 2), lt_min (by norm_num) (half_pos hζ), min_le_left _ _,
    (min_le_right _ _).trans (by linarith), ?_⟩
  have hM0 : 0 < |M| + 1 := by positivity
  filter_upwards [eventually_isClear_line (N := N), Metric.ball_mem_nhds (0 : ℝ)
    (show 0 < ζ / 2 / (|M| + 1) by positivity)] with r hr hr' q hq
  obtain hz | hz := le_or_gt q.1.2.2 ζ
  · obtain ⟨b, hbL, z, hz, rfl⟩ := (hfr q hz).1 hq
    refine Or.inl ?_
    simpa using hr b.1 z (h b.1 ((hL _).2 ⟨b.2, hbL⟩))
  · refine Or.inr ((min_le_right _ _).trans ?_)
    have h1 : |r| * (|M| + 1) < ζ / 2 := (lt_div_iff₀ hM0).1 (by simpa using hr')
    have h2 : |q.2.2.2| ≤ |M| + 1 := by
      have := hM q hq
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self M]
    have h3 : |r * q.2.2.2| ≤ ζ / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg r)).trans h1.le
    change ζ / 2 ≤ q.1.2.2 + r * q.2.2.2
    linarith [(abs_le.1 h3).1]

/-- The lower ends of a product. -/
theorem mem_carrier_bot_iff {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T : FramedTangleB a c} (h : T₁.IsProduct T₂ T) (x : ℝ) :
    (x, 0, 0) ∈ T.carrier ↔ (x, 0, 0) ∈ T₂.carrier := by
  have h2 := T₂.height_pos
  simp only [mem_carrier_iff_exists_framing, h.2]
  refine exists_congr fun ν => or_iff_left ?_
  rintro ⟨q, hq, e⟩
  have h3 := (T₁.toTangleB.snd_snd_mem_Icc_of_mem_carrier
    (FramedTangleB.fst_mem_carrier_of_mem_framing _ hq)).1
  have h4 : q.1.2.2 + T₂.height = 0 := congrArg (fun q => q.1.2.2) e
  linarith

/-- The upper ends of a product. -/
theorem mem_carrier_top_iff {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T : FramedTangleB a c} (h : T₁.IsProduct T₂ T) (x : ℝ) :
    (x, 0, T.height) ∈ T.carrier ↔ (x, 0, T₁.height) ∈ T₁.carrier := by
  have h1 := T₁.height_pos
  have hh : T.height = T₁.height + T₂.height := h.1.2.2.1
  simp only [mem_carrier_iff_exists_framing, h.2]
  refine exists_congr fun ν => (or_iff_right fun hq => ?_).trans ⟨?_, fun hq => ⟨_, hq, ?_⟩⟩
  · have h3 : T.height ≤ T₂.height := (T₂.toTangleB.snd_snd_mem_Icc_of_mem_carrier
      (FramedTangleB.fst_mem_carrier_of_mem_framing _ hq)).2
    linarith
  · rintro ⟨q, hq, e⟩
    have e1 : q.1 = (x, 0, T₁.height) := by
      rw [eq_sub_of_add_eq (Prod.mk.inj e).1, hh]
      simp
    rw [← e1, ← (Prod.mk.inj e).2]
    exact hq
  · simp [hh]

variable {s t m : ℕ} {k : ℕ → ℕ} {a₀ c₀ a₁ c₁ a₁' c₁' : ℕ} {S₀ : FramedTangleB a₀ c₀}
  {X : FramedTangleB a₁ c₁} {X' : FramedTangleB a₁' c₁'}

/-- **A strand passes under a foot**, below a framed tangle of a given class. -/
theorem exists_isIsotopic_of_slabs {u v' v w : List Bool} {f₀ : FT.of u ⟶ FT.of v'}
    {f f' : FT.of v' ⟶ FT.of v} (g : FT.of v ⟶ FT.of w) (hw : w.length = 2 * t)
    (h₀ : FT.IsMember f₀ S₀) (hX : FT.IsMember f X) (hX' : FT.IsMember f' X')
    (hv₀ : S₀.toTangleB.HasVerticalEnds) (hb₀ : S₀.HasBlackboardEnds)
    (hv : X.toTangleB.HasVerticalEnds) (hb : X.HasBlackboardEnds)
    (hv' : X'.toTangleB.HasVerticalEnds) (hb' : X'.HasBlackboardEnds) (hXw : X.width = S₀.width)
    (hXw' : X'.width = S₀.width) (ht : 2 * (t : ℝ) ≤ S₀.width)
    (hXh : X.height ≤ 1 / 8) (hXX : X'.height = X.height)
    (hbot : ∀ x, (x, 0, 0) ∈ S₀.carrier ↔ !₂[x, 0, 1] ∈ lowerLegs s m k 1)
    (hX0 : ∀ x, (x, 0, 0) ∈ X.carrier ↔ (x, 0, S₀.height) ∈ S₀.carrier)
    (hX0' : ∀ x, (x, 0, 0) ∈ X'.carrier ↔ (x, 0, S₀.height) ∈ S₀.carrier)
    (hX1 : ∀ x, (x, 0, X'.height) ∈ X'.carrier ↔ (x, 0, X.height) ∈ X.carrier)
    (hclear : ∀ x, (x, 0, X.height) ∈ X.carrier →
      7 / 16 ≤ |x - (N + 1 / 2)| ∨ |x - (N + 1 / 2)| ≤ 3 / 16)
    (hN : 2 * s ≤ N) {C : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {x : ℝ → ℝ}
    (hXf : X.framing = C ∪ passFrames (N + 1 / 2) x 0 X.height (-1))
    (hXf' : X'.framing = C ∪ passFrames (N + 1 / 2) x 0 X.height 1)
    (hC : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ S₀.framing ∪ C, IsClear N (q.1 + r • q.2)) :
    ∃ (a c a' c' : ℕ) (S : FramedTangleB a c) (S' : FramedTangleB a' c') (W W' : Handlebody s t),
      FT.IsMember (f₀ ≫ f ≫ g) S ∧ FT.IsMember (f₀ ≫ f' ≫ g) S' ∧ W.IsBuiltFrom m k S ∧
        W'.IsBuiltFrom m k S' ∧ W.IsIsotopic W' := by
  -- the framed tangle above the slabs
  obtain ⟨Q, hQc, hQw, hQ⟩ := exists_finset_lowerLegs t 0 k
  obtain ⟨L, hL, hLl, hLm⟩ := exists_list_places X.toTangleB true
  obtain ⟨a, c, R, hR⟩ := FramedHom.exists_isClassOf g
  obtain ⟨S₂, hRS, hw₂, hh₂, hv₂, hb₂, h₂0, h₂1⟩ := exists_freeEndIsotopic_places R one_pos hL
    (pairwise_cons_sort_append X.width_pos fun z hz => ⟨(hQw z hz).1, (hQw z hz).2.trans_le (by
      simpa [hXw] using ht)⟩)
    (by rw [hLl, hR.1.1]; exact congrArg List.length hX.1.2) (by
      rw [Finset.length_sort, hQc, hR.1.2, hw]; simp)
  have hR := hR.of_freeEndIsotopic hRS
  -- the three pieces on top of each other
  have key : ∀ {a₁ c₁ : ℕ} {X₁ : FramedTangleB a₁ c₁} {f₁ : FT.of v' ⟶ FT.of v},
      FT.IsMember f₁ X₁ → X₁.toTangleB.HasVerticalEnds → X₁.HasBlackboardEnds →
      X₁.width = S₀.width → (∀ x, (x, 0, 0) ∈ X₁.carrier ↔ (x, 0, S₀.height) ∈ S₀.carrier) →
      (∀ x, (x, 0, X₁.height) ∈ X₁.carrier ↔ (x, 0, X.height) ∈ X.carrier) →
      ∃ (a₃ c₃ a₄ c₄ : ℕ) (P : FramedTangleB a₃ c₃) (S : FramedTangleB a₄ c₄), X₁.IsProduct S₀ P ∧
        S₂.IsProduct P S ∧ FT.IsMember (f₀ ≫ f₁ ≫ g) S ∧ IsPlaced s t m k S := by
    intro a₁ c₁ X₁ f₁ hX₁ hv₁ hb₁ hw₁ h10 h11
    obtain ⟨a₃, c₃, P, hvP, hbP, hP⟩ := exists_isProduct_of_places hw₁
      (hX₁.1.1.trans h₀.1.2.symm) h10 hv₁ hb₁ hv₀ hb₀
    have hfP := StatementNotions.isMember_comp h₀ hX₁ hP
    obtain ⟨a₄, c₄, S, hvS, hbS, hS⟩ := exists_isProduct_of_places
      (hw₂.trans (hXw.trans hP.1.2.1.symm)) (hR.1.1.trans hfP.1.2.symm) (fun x => by
        rw [h₂0, mem_carrier_top_iff hP, h11]
        exact (hLm x).symm) hv₂ hb₂ hvP hbP
    refine ⟨a₃, c₃, a₄, c₄, P, S, hP, hS, ?_, hvS, hbS, fun x => ?_, fun x => ?_⟩
    · rw [← Category.assoc]
      exact StatementNotions.isMember_comp hfP hR hS
    · rw [mem_carrier_bot_iff hS, mem_carrier_bot_iff hP, hbot]
    · rw [mem_carrier_top_iff hS, hh₂, h₂1, Finset.mem_sort, hQ]
      simp [lowerLegs, upperLegs, add_assoc, one_add_one_eq_two, show (2 : ℝ) - 1 = 1 by norm_num]
  obtain ⟨_, _, a, c, P, S, hP, hS, hSf, hSp⟩ := key hX hv hb hXw hX0 fun _ => Iff.rfl
  obtain ⟨_, _, a', c', P', S', hP', hS', hSf', hSp'⟩ := key hX' hv' hb' hXw' hX0' hX1
  obtain ⟨η, hη, hη1, hηh, h₂⟩ := exists_isClear_floor (N := N) hv₂ hb₂ fun x hx =>
    hclear x ((hLm x).2 ((h₂0 x).1 hx))
  obtain ⟨W, W', hW, hW', hWW⟩ := exists_isIsotopic_of_pieces hP hP' hS hS' hSp hSp' hN hXh hXX hXf
    hXf' hC hη hη1 hηh h₂
  exact ⟨a, c, a', c', S, S', W, W', hSf, hSf', hW, hW', hWW⟩

end FurtherNotions.KirbySteps

end
