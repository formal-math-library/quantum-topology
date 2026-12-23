/-
Three arcs over a disc that meet pairwise once, whatever their heights.
-/
import Canon.Lemmas.FloerLinks.MoveStep.ArcPair
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# The shadow of a triangle

The two diagrams of a third move meet the disc in three arcs, each pair of which meets once, and
along each arc the two meetings come in opposite orders.  These facts do not speak of heights, so
they serve every link with one of the shadows, and the arcs may be numbered so that, were the
first the highest and the last the lowest, all three crossings would be positive.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.IsShadowTriangle`: two diagrams with such arcs.
* `FurtherProofs.LasagnaBraid.isShadowTriangle_of_slides`: third moves have them.
* `FurtherProofs.LasagnaBraid.IsShadowTriangle.exists_pair`: the double points over the disc.
* `FurtherProofs.LasagnaBraid.exists_positive_order`: the numbering.
-/

noncomputable section

open Set Metric
open Diagram (SameParam PlaneDiagram planeDet)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem inArc_of_mem)
open FloerLinks.MoveStep

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ}

/-- Two diagrams agree outside three arcs in the disc, which meet pairwise at the parameters `pt`,
along each arc in opposite orders in the two diagrams; nothing is said of the orders of heights
inside. -/
structure IsShadowTriangle (D : Fin 2 → PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (I : Fin 3 → Fin n) (lo hi : Fin 3 → ℝ) (pt : Fin 2 → Fin 3 → Fin 3 → ℝ) : Prop where
  /-- The disc holds the arcs. -/
  meets : ∀ e, (D e).MeetsDisc c r (OnArcs I lo hi) (InArcs I lo hi)
  /-- The diagrams agree outside the open arcs. -/
  agree : ∀ l u, ¬ InArcs I lo hi l u →
    D 1 l u = D 0 l u ∧ ((D 1).IsOver l u ↔ (D 0).IsOver l u)
  /-- No arc meets itself. -/
  self : ∀ e v, (D e).arcSelfMeet (I v) (lo v) (hi v) = ∅
  /-- Two arcs meet once. -/
  meet : ∀ e v w, v ≠ w →
    (D e).arcMeet (I v) (lo v) (hi v) (I w) (lo w) (hi w) = {(pt e v w, pt e w v)}
  /-- They meet at different points of the circles. -/
  ne : ∀ e v w, v ≠ w → ¬ SameParam (I v) (I w) (pt e v w) (pt e w v)
  /-- They meet inside. -/
  inside : ∀ e v w, v ≠ w → D e (I v) (pt e v w) ∈ ball c r
  /-- The orders along each arc are opposite. -/
  order : ∀ v w w', v ≠ w → v ≠ w' → w ≠ w' →
    pt 0 v w < pt 0 v w' ∧ pt 1 v w' < pt 1 v w ∨ pt 0 v w' < pt 0 v w ∧ pt 1 v w < pt 1 v w'

/-- The meetings of two arcs, seen from the other one. -/
theorem arcMeet_swap {D : PlaneDiagram n} {i j : Fin n} {a b a' b' s t : ℝ}
    (h : D.arcMeet i a b j a' b' = {(s, t)}) : D.arcMeet j a' b' i a b = {(t, s)} := by
  ext ⟨u, v⟩
  have hm : (v, u) ∈ D.arcMeet i a b j a' b' ↔ (v, u) = (s, t) := by simp [h]
  simp only [Diagram.PlaneDiagram.arcMeet, mem_ofPred_eq, Prod.mk.injEq] at hm
  simp only [Diagram.PlaneDiagram.arcMeet, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · exact fun ⟨h₁, h₂, h₃⟩ => (hm.1 ⟨h₂, h₁, h₃.symm⟩).symm
  · intro e
    obtain ⟨h₁, h₂, h₃⟩ := hm.2 e.symm
    exact ⟨h₂, h₁, h₃.symm⟩

/-- The meeting parameters of three arcs, by the pairs of a triangle. -/
def trianglePoints (p q o : ℝ × ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, p.1, q.1], ![p.2, 0, o.1], ![q.2, o.2, 0]]

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- **Third moves have the shadow of a triangle.** -/
theorem isShadowTriangle_of_slides {D H : PlaneDiagram n} {i j l : Fin n} {a b a' b' a'' b'' : ℝ}
    {p q o p' q' o' : ℝ × ℝ}
    (h : D.SlidesTriangle H c r i j l a b a' b' a'' b'' p q o p' q' o') :
    IsShadowTriangle ![D, H] c r ![i, j, l] ![a, a', a''] ![b, b', b'']
      ![trianglePoints p q o, trianglePoints p' q' o'] := by
  obtain ⟨hag, hT, hT', ho₁, ho₂, ho₃⟩ := id h
  have h' : H.SlidesTriangle D c r i j l a b a' b' a'' b'' p' q' o' p q o :=
    ⟨fun l u h1 h2 h3 => ⟨(hag l u h1 h2 h3).1.symm, (hag l u h1 h2 h3).2.symm⟩, hT', hT,
      by tauto, by tauto, by tauto⟩
  have hA : OnArcs ![i, j, l] ![a, a', a''] ![b, b', b''] =
      fun k u => OnArc i a b k u ∨ OnArc j a' b' k u ∨ OnArc l a'' b'' k u :=
    funext fun k => funext fun u => propext (by simp [OnArcs, Fin.exists_fin_succ])
  have hB : InArcs ![i, j, l] ![a, a', a''] ![b, b', b''] =
      fun k u => InArc i a b k u ∨ InArc j a' b' k u ∨ InArc l a'' b'' k u :=
    funext fun k => funext fun u => propext (by simp [InArcs, Fin.exists_fin_succ])
  have key : ∀ {E E' : PlaneDiagram n} {x y z x' y' z' : ℝ × ℝ},
      E.SlidesTriangle E' c r i j l a b a' b' a'' b'' x y z x' y' z' →
      (∀ v, E.arcSelfMeet (![i, j, l] v) (![a, a', a''] v) (![b, b', b''] v) = ∅) ∧
      ∀ v w, v ≠ w →
        E.arcMeet (![i, j, l] v) (![a, a', a''] v) (![b, b', b''] v) (![i, j, l] w)
          (![a, a', a''] w) (![b, b', b''] w) =
            {(trianglePoints x y z v w, trianglePoints x y z w v)} ∧
        ¬ SameParam (![i, j, l] v) (![i, j, l] w) (trianglePoints x y z v w)
          (trianglePoints x y z w v) ∧
        E (![i, j, l] v) (trianglePoints x y z v w) ∈ ball c r := by
    intro E E' x y z x' y' z' hE
    obtain ⟨-, s1, s2, s3, m1, m2, m3, -⟩ := id hE.2.1
    refine ⟨fun v => by fin_cases v <;> [exact s1; exact s2; exact s3], fun v w hvw => ?_⟩
    fin_cases v <;> fin_cases w <;> first
      | exact absurd rfl hvw
      | exact ⟨m1, hE.not_sameParam_top_middle, hE.apply_top_middle_mem_ball⟩
      | exact ⟨m2, hE.not_sameParam_top_bottom, hE.apply_top_bottom_mem_ball⟩
      | exact ⟨m3, hE.not_sameParam_middle_bottom, hE.apply_middle_bottom_mem_ball⟩
      | exact ⟨arcMeet_swap m1, fun e => hE.not_sameParam_top_middle e.symm,
          hE.2.1.mem_top_middle.2.2 ▸ hE.apply_top_middle_mem_ball⟩
      | exact ⟨arcMeet_swap m2, fun e => hE.not_sameParam_top_bottom e.symm,
          hE.2.1.mem_top_bottom.2.2 ▸ hE.apply_top_bottom_mem_ball⟩
      | exact ⟨arcMeet_swap m3, fun e => hE.not_sameParam_middle_bottom e.symm,
          hE.2.1.mem_middle_bottom.2.2 ▸ hE.apply_middle_bottom_mem_ball⟩
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun k u hu => ?_,
    Fin.forall_fin_two.2 ⟨(key h).1, (key h').1⟩,
    Fin.forall_fin_two.2 ⟨fun v w e => ((key h).2 v w e).1, fun v w e => ((key h').2 v w e).1⟩,
    Fin.forall_fin_two.2 ⟨fun v w e => ((key h).2 v w e).2.1, fun v w e => ((key h').2 v w e).2.1⟩,
    Fin.forall_fin_two.2 ⟨fun v w e => ((key h).2 v w e).2.2, fun v w e => ((key h').2 v w e).2.2⟩,
    fun v w w' h₁ h₂ h₃ => ?_⟩
  · rw [hA, hB]; exact hT.1
  · rw [hA, hB]; exact hT'.1
  · rw [hB] at hu
    simp only [not_or] at hu
    exact hag k u hu.1 hu.2.1 hu.2.2
  · fin_cases v <;> fin_cases w <;> fin_cases w' <;>
      simp [trianglePoints] at h₁ h₂ h₃ ⊢ <;> tauto

namespace IsShadowTriangle

variable {D : Fin 2 → PlaneDiagram n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {pt : Fin 2 → Fin 3 → Fin 3 → ℝ} (h : IsShadowTriangle D c r I lo hi pt)
include h

/-- The arcs may be numbered otherwise. -/
theorem reindex (σ : Equiv.Perm (Fin 3)) :
    IsShadowTriangle D c r (I ∘ σ) (lo ∘ σ) (hi ∘ σ) fun e v w => pt e (σ v) (σ w) where
  meets e := by
    have h₁ : OnArcs (I ∘ σ) (lo ∘ σ) (hi ∘ σ) = OnArcs I lo hi :=
      funext fun _ => funext fun _ => propext
        ⟨fun ⟨q, hq⟩ => ⟨σ q, hq⟩, fun ⟨q, hq⟩ => ⟨σ.symm q, by simpa using hq⟩⟩
    have h₂ : InArcs (I ∘ σ) (lo ∘ σ) (hi ∘ σ) = InArcs I lo hi :=
      funext fun _ => funext fun _ => propext
        ⟨fun ⟨q, hq⟩ => ⟨σ q, hq⟩, fun ⟨q, hq⟩ => ⟨σ.symm q, by simpa using hq⟩⟩
    rw [h₁, h₂]
    exact h.meets e
  agree l u hu := h.agree l u fun ⟨q, hq⟩ => hu ⟨σ.symm q, by simpa using hq⟩
  self e v := h.self e (σ v)
  meet e v w hvw := h.meet e _ _ (σ.injective.ne hvw)
  ne e v w hvw := h.ne e _ _ (σ.injective.ne hvw)
  inside e v w hvw := h.inside e _ _ (σ.injective.ne hvw)
  order v w w' h₁ h₂ h₃ :=
    h.order _ _ _ (σ.injective.ne h₁) (σ.injective.ne h₂) (σ.injective.ne h₃)

/-- The disc has positive radius. -/
theorem pos : 0 < r := pos_of_mem_ball (h.inside 0 0 1 zero_ne_one)

/-- The arcs are shorter than the circle. -/
theorem short (v : Fin 3) : hi v < lo v + 2 * Real.pi :=
  PlaneDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty (h.self 0 v)

/-- The meeting parameters lie on the arcs and go to one point. -/
theorem mem_meet {v w : Fin 3} (e : Fin 2) (hvw : v ≠ w) : pt e v w ∈ Icc (lo v) (hi v) ∧
    pt e w v ∈ Icc (lo w) (hi w) ∧ D e (I v) (pt e v w) = D e (I w) (pt e w v) :=
  (h.meet e v w hvw).ge rfl

/-- The arcs are apart. -/
theorem disjoint {q q' : Fin 3} {l : Fin n} {u : ℝ} (h₁ : OnArc (I q) (lo q) (hi q) l u)
    (h₂ : OnArc (I q') (lo q') (hi q') l u) : q = q' := by
  by_contra hne
  obtain ⟨u₁, hu₁, e₁⟩ := h₁.exists_sameParam
  obtain ⟨u₂, hu₂, e₂⟩ := h₂.exists_sameParam
  have hm : (u₁, u₂) ∈ (D 0).arcMeet (I q) (lo q) (hi q) (I q') (lo q') (hi q') :=
    ⟨hu₁, hu₂, (D 0).apply_eq_of_sameParam (e₁.symm.trans e₂)⟩
  rw [h.meet 0 q q' hne, mem_singleton_iff] at hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
  exact h.ne 0 q q' hne (e₁.symm.trans e₂)

/-- The meetings are inside the arcs. -/
theorem mem_Ioo {v w : Fin 3} (e : Fin 2) (hvw : v ≠ w) : pt e v w ∈ Ioo (lo v) (hi v) := by
  have hm := (h.mem_meet e hvw).1
  obtain ⟨q, hq⟩ := ((h.meets e).2 _ _).1 (h.inside e v w hvw)
  obtain rfl := h.disjoint hq.onArc (onArc_of_mem hm)
  refine ⟨hm.1.lt_of_ne fun he => ?_, hm.2.lt_of_ne fun he => ?_⟩
  · rw [← he] at hq
    exact PlaneDiagram.not_inArc_left (h.short _) hq
  · rw [he] at hq
    exact PlaneDiagram.not_inArc_right (h.short _) hq

/-- The arcs have length. -/
theorem lt (v : Fin 3) : lo v < hi v := by
  obtain ⟨w, hw⟩ : ∃ w, v ≠ w := ⟨v + 1, by revert v; decide⟩
  exact (h.mem_Ioo 0 hw).1.trans (h.mem_Ioo 0 hw).2

/-- **The double points over the disc are the meetings of the arcs.** -/
theorem exists_pair {e : Fin 2} {i j : Fin n} {s t : ℝ} (hin : D e i s ∈ closedBall c r)
    (heq : D e i s = D e j t) (hne : ¬ SameParam i j s t) :
    ∃ v w, v ≠ w ∧ SameParam i (I v) s (pt e v w) ∧ SameParam j (I w) t (pt e w v) := by
  obtain ⟨v, hv⟩ := ((h.meets e).1 _ _).1 hin
  obtain ⟨w, hw⟩ := ((h.meets e).1 _ _).1 (heq ▸ hin)
  have hvw : v ≠ w := by
    rintro rfl
    obtain ⟨x, hx, -⟩ := (D e).exists_mem_arcSelfMeet_of_onArc hv hw hne rfl heq.symm
    rw [h.self e v] at hx
    exact hx
  obtain ⟨s', hs', es⟩ := hv.exists_sameParam
  obtain ⟨t', ht', et⟩ := hw.exists_sameParam
  have hm : (s', t') ∈ (D e).arcMeet (I v) (lo v) (hi v) (I w) (lo w) (hi w) :=
    ⟨hs', ht', ((D e).apply_eq_of_sameParam es).symm.trans
      (heq.trans ((D e).apply_eq_of_sameParam et))⟩
  rw [h.meet e v w hvw, mem_singleton_iff] at hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
  exact ⟨v, w, hvw, es, et⟩

/-- One point is the meeting of one pair of arcs only. -/
theorem eq_of_apply_eq {e : Fin 2} {v w v' w' : Fin 3} (hvw : v ≠ w) (hvw' : v' ≠ w')
    (heq : D e (I v) (pt e v w) = D e (I v') (pt e v' w')) :
    v = v' ∧ w = w' ∨ v = w' ∧ w = v' := by
  have key : ∀ {a b b' : Fin 3}, a ≠ b → a ≠ b' →
      D e (I a) (pt e a b) = D e (I a) (pt e a b') → b = b' := by
    intro a b b' hb hb' he
    by_contra hne
    refine PlaneDiagram.SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty (h.self e a)
      (h.mem_meet e hb).1 (h.mem_meet e hb').1 ?_ he
    have ho := h.order a b b' hb hb' hne
    fin_cases e <;> rcases ho with ho | ho <;>
      first | exact ho.1.ne | exact ho.1.ne' | exact ho.2.ne | exact ho.2.ne'
  have hmeet : v = v' ∨ v = w' ∨ w = v' ∨ w = w' := by
    revert hvw hvw'; clear heq; revert v w v' w'; decide
  rcases hmeet with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, key hvw hvw' heq⟩
  · exact .inr ⟨rfl, key hvw hvw'.symm (heq.trans (h.mem_meet e hvw').2.2)⟩
  · exact .inr ⟨(key hvw.symm hvw' ((h.mem_meet e hvw).2.2.symm.trans heq)), rfl⟩
  · exact .inl ⟨(key hvw.symm hvw'.symm ((h.mem_meet e hvw).2.2.symm.trans
      (heq.trans (h.mem_meet e hvw').2.2))), rfl⟩

/-- The turn at a meeting is not zero and changes its sign with the order of the arcs. -/
theorem planeDet_ne_zero {v w : Fin 3} (e : Fin 2) (hvw : v ≠ w) :
    planeDet (deriv (D e (I v)) (pt e v w)) (deriv (D e (I w)) (pt e w v)) ≠ 0 :=
  Diagram.planeDet_ne_zero_of_linearIndependent
    ((D e).transversal (h.mem_meet e hvw).2.2 (h.ne e v w hvw))

end IsShadowTriangle

/-- **A positive numbering**: if one of three turned pairwise is to one side of the two others,
the three can be ordered so that all turns are positive, and it comes first or last. -/
theorem exists_positive_order {d : Fin 3 → Fin 3 → ℝ} (hanti : ∀ v w, d w v = -d v w)
    (hne : ∀ v w, v ≠ w → d v w ≠ 0) {z : Fin 3} (hz : 0 < d z (z + 1) * d z (z + 2)) :
    ∃ σ : Equiv.Perm (Fin 3), σ.symm z ≠ 1 ∧ ∀ v w, v < w → 0 < d (σ v) (σ w) := by
  obtain ⟨τ, hτ₁, hτ⟩ : ∃ τ : Equiv.Perm (Fin 3), τ.symm 0 ≠ 1 ∧
      ∀ v w, v < w → 0 < d (z + τ v) (z + τ w) := by
    have h₀ := hanti z (z + 1)
    have h₁ := hanti z (z + 2)
    have h₂ := hanti (z + 1) (z + 2)
    rcases (hne (z + 1) (z + 2) ((add_right_injective z).ne (by decide))).lt_or_gt with hm | hm <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hz with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨Equiv.swap 1 2, by decide, fun v w hvw => ?_⟩
      fin_cases v <;> fin_cases w <;> simp [Equiv.swap_apply_def] at hvw ⊢ <;> linarith
    · refine ⟨Equiv.swap 0 2, by decide, fun v w hvw => ?_⟩
      fin_cases v <;> fin_cases w <;> simp [Equiv.swap_apply_def] at hvw ⊢ <;> linarith
    · refine ⟨1, by decide, fun v w hvw => ?_⟩
      fin_cases v <;> fin_cases w <;> simp at hvw ⊢ <;> linarith
    · refine ⟨Equiv.addRight 1, by decide, fun v w hvw => ?_⟩
      fin_cases v <;> fin_cases w <;> simp at hvw ⊢ <;> linarith
  exact ⟨τ.trans (Equiv.addLeft z), by simpa using hτ₁, fun v w hvw => hτ v w hvw⟩

end FurtherProofs.LasagnaBraid

end
