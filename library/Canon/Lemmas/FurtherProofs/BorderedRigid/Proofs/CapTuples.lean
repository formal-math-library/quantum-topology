/-
Generators of a bordered diagram completed in the capped surface.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerHeight
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Represents
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.CapCrossings

/-!
# Completed generators

In the capped surface a generator of a bordered diagram, the point of the collar at the end of an
arc that it does not occupy and one crossing for every other circle of the cap make one point on
every circle, if these other circles cross the α-circles of the cap and the remaining free arcs.

## Main results

* `FurtherProofs.BorderedRigid.collar_mem_gluedArc_iff`: the arcs on the collar.
* `FurtherProofs.BorderedRigid.isMatched_completion`: completed generators.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- The point of the collar at the end of an arc. -/
def collarEnd (q : Fin (4 * k)) : GluedSurface C H :=
  collar C H (Circle.exp (H.angle q))

/-- The arcs on the collar. -/
theorem collar_mem_gluedArc_iff (q : Fin (4 * k)) (m : Fin (2 * k)) :
    collarEnd C H q ∈ gluedArc C H m ↔ Z.matching q = m := by
  obtain ⟨-, -, hb⟩ := halfCircle_spec H (Circle.exp (H.angle q))
  have hn := norm_half (Circle.exp (H.angle q))
  have key : halfCircle H (Circle.exp (H.angle q)) ∈ range (H.arc m) ↔ Z.matching q = m := by
    refine (H.arc_rays _ _ (mem_ball_zero_iff.2 (by rw [hn]; norm_num))).trans ?_
    rw [hn, Circle.coe_exp]
    constructor
    · rintro (h | ⟨q', rfl, h⟩)
      · simp at h
      · refine congrArg Z.matching (Strips.Adjunction.injective_exp_angle H ?_)
        push_cast at h
        linear_combination 2 * h
    · rintro rfl
      exact .inr ⟨q, rfl, by push_cast; ring⟩
  exact ⟨fun h => key.1 (mem_arc_of_right C H hb h),
    fun h => (mem_gluedArc_iff C H m _).2 (.inr (.inl ⟨_, ⟨key.2 h, hb⟩, rfl⟩))⟩

/-- The collar meets the α-circles of neither piece. -/
theorem collarEnd_mem_lower_iff (q : Fin (4 * k)) (i) :
    collarEnd C H q ∈ range (lowerCircle C H i) ↔ i = .inr (Z.matching q) := by
  obtain ⟨hsrc, -, hb⟩ := halfCircle_spec H (Circle.exp (H.angle q))
  rcases i with (i | i) | m
  · refine iff_of_false (fun ⟨s, hs⟩ => ?_) (by simp)
    exact left_outside_mem_capSide C H
      (notMem_disc C (alpha_notMem C i s) (ball_subset_ball (by norm_num))) (.inr ⟨_, hs.symm⟩)
  · refine iff_of_false (fun ⟨s, hs⟩ => alpha_notMem H i s ?_) (by simp)
    rwa [(right C H).injOn (mem_piece' C H
      (notMem_disc H (alpha_notMem H i s) (ball_subset_ball (by norm_num)))) (mem_piece' C H hb) hs]
  · rw [show range (lowerCircle C H (.inr m)) = gluedArc C H m from range_gluedArcCircle C H m,
      collar_mem_gluedArc_iff]
    simp [eq_comm]

variable {C H} in
/-- **Completed generators.**  A generator, the end of an arc that it does not occupy and a crossing
on every other circle of the cap are one point on every circle. -/
theorem isMatched_completion {F : Finset (Fin (2 * k))}
    {γ : Fin C.genus → Circle → GluedSurface C H} {l₀ : Fin C.genus}
    {ι : {l // l ≠ l₀} ≃ Fin C.alphaCount ⊕ F} (hγ : IsCapSystem C H γ)
    (h₀ : γ l₀ = collar C H) (hι : ∀ (l : {l // l ≠ l₀}) i,
      (∃ t, γ l t ∈ range (lowerCircle C H i)) ↔ i = capIndex C H (ι l))
    {p : {l // l ≠ l₀} → GluedSurface C H} (hp : ∀ l : {l // l ≠ l₀}, p l ∈ range (γ l))
    (hpL : ∀ l, p l ∈ circleSet (lowerCircle C H)) (x : H.Generator) {q : Fin (4 * k)}
    (hq : Z.matching q ∉ H.occupied x)
    (hF : ∀ m, m ∈ F ↔ m ∉ H.occupied x ∧ m ≠ Z.matching q) :
    IsMatched (fun i => range (lowerCircle C H i))
      (fun j => range (Sum.elim γ (betaFamily C H) j : Circle → GluedSurface C H))
      (insert (collarEnd C H q) (right C H '' x.1 ∪ range p)) := by
  classical
  have hsrc : ∀ a ∈ x.1, a ∉ H.endChart.source := fun a ha =>
    crossings_notMem H (generator_subset H x ha)
  have hdisc : ∀ {a}, a ∉ H.endChart.source → a ∉ H.endChart.symm '' ball 0 (1 / 2) := fun ha =>
    notMem_disc H ha (ball_subset_ball (by norm_num))
  have hpiece : ∀ {a}, a ∉ H.endChart.source → a ∈ (right C H).source := fun ha =>
    mem_piece' C H (hdisc ha)
  have hout : ∀ {a}, a ∉ H.endChart.source → right C H a ∈ outer C H := fun ha =>
    ⟨_, notMem_disc H ha (closedBall_subset_ball (by norm_num)), rfl⟩
  -- the lower circles
  have p_lower : ∀ l i, p l ∈ range (lowerCircle C H i) ↔ i = capIndex C H (ι l) := by
    intro l
    obtain ⟨t, ht⟩ := hp l
    have h1 : ∀ i, p l ∈ range (lowerCircle C H i) → i = capIndex C H (ι l) := fun i hi =>
      (hι l i).1 ⟨t, ht ▸ hi⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hpL l)
    exact fun i' => ⟨h1 i', fun h => by rwa [h, ← h1 i hi]⟩
  have x_arc : ∀ a ∈ x.1, ∀ m, right C H a ∈ range (lowerCircle C H (.inr m)) ↔
      a ∈ range (H.arc m) := fun a ha m => by
    rw [show range (lowerCircle C H (.inr m)) = gluedArc C H m from range_gluedArcCircle C H m]
    exact ⟨mem_arc_of_right C H (hdisc (hsrc a ha)),
      fun h => (mem_gluedArc_iff C H m _).2 (.inr (.inl ⟨a, ⟨h, hdisc (hsrc a ha)⟩, rfl⟩))⟩
  have x_circle : ∀ a ∈ x.1, ∀ i, right C H a ∈ range (lowerCircle C H (.inl (.inr i))) ↔
      a ∈ range (H.alpha i) := fun a ha i =>
    ⟨fun ⟨s, hs⟩ => ⟨s, (right C H).injOn (hpiece (alpha_notMem H i s)) (hpiece (hsrc a ha)) hs⟩,
      fun ⟨s, hs⟩ => ⟨s, congrArg (right C H) hs⟩⟩
  have x_cap : ∀ a ∈ x.1, ∀ i, right C H a ∉ range (lowerCircle C H (.inl (.inl i))) :=
    fun a ha i ⟨s, hs⟩ => left_ne_right C H (alpha_notMem C i s) (hpiece (hsrc a ha)) hs
  have hocc : ∀ a ∈ x.1, ∀ m, a ∈ range (H.arc m) → m ∈ H.occupied x := fun a ha m h => by
    simpa [AnalyticBorderedDiagram.occupied] using ⟨a, ha, h⟩
  -- the upper circles
  have p_upper : ∀ (l : {l // l ≠ l₀}) l', p l ∈ range (γ l') ↔ l' = l := fun l l' =>
    ⟨fun h => by_contra fun hne => disjoint_left.1 (hγ.disjoint hne) h (hp l), fun h => h ▸ hp l⟩
  have q_upper : ∀ l, collarEnd C H q ∈ range (γ l) ↔ l = l₀ := fun l =>
    ⟨fun h => by_contra fun hne => disjoint_left.1 (hγ.disjoint hne) h (h₀ ▸ mem_range_self _),
      fun h => by rw [h, h₀]; exact mem_range_self _⟩
  have x_upper : ∀ a ∈ x.1, ∀ j, right C H a ∈ range (betaFamily C H j) ↔
      a ∈ range (H.beta j) := fun a ha j =>
    ⟨fun ⟨s, hs⟩ => ⟨s, (right C H).injOn (hpiece (beta_notMem H j s)) (hpiece (hsrc a ha)) hs⟩,
      fun ⟨s, hs⟩ => ⟨s, congrArg (right C H) hs⟩⟩
  have hβ : ∀ l t j, γ l t ∉ range (betaFamily C H j) := fun l t j ⟨s, hs⟩ =>
    hγ.notMem_outer l t (hs ▸ hout (beta_notMem H j s))
  have x_not : ∀ a ∈ x.1, ∀ l, right C H a ∉ range (γ l) := fun a ha l ⟨t, ht⟩ =>
    hγ.notMem_outer l t (ht ▸ hout (hsrc a ha))
  have p_eq : ∀ (e : Fin C.alphaCount ⊕ F) l, p l ∈ range (lowerCircle C H (capIndex C H e)) →
      p l = p (ι.symm e) := fun e l h => by
    rw [capIndex_injective C H ((p_lower l _).1 h), Equiv.symm_apply_apply]
  have p_arc : ∀ l m, p l ∈ range (lowerCircle C H (.inr m)) → m ∈ F := fun l m h => by
    have h := (p_lower l _).1 h
    rcases hl : ι l with i | m' <;> rw [hl] at h
    · simp [capIndex] at h
    · exact Sum.inr_injective h ▸ m'.2
  refine ⟨?_, ?_, ?_⟩
  · rintro y (rfl | ⟨a, ha, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨mem_iUnion.2 ⟨_, (collarEnd_mem_lower_iff C H q _).2 rfl⟩,
        mem_iUnion.2 ⟨.inl l₀, (q_upper l₀).2 rfl⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 ha).2
      exact ⟨(right_mem_lower_iff C H (hdisc (hsrc a ha))).2 (x.2.1 ha).1.1,
        mem_iUnion.2 ⟨.inr j, (x_upper a ha j).2 hj⟩⟩
    · exact ⟨hpL l, mem_iUnion.2 ⟨.inl l, hp l⟩⟩
  · rintro ((i | i) | m)
    · refine ⟨p (ι.symm (.inl i)), ⟨.inr (.inr ⟨_, rfl⟩), (p_lower _ _).2 ?_⟩, ?_⟩
      · rw [Equiv.apply_symm_apply]
        rfl
      rintro y ⟨rfl | ⟨a, ha, rfl⟩ | ⟨l, rfl⟩, hy⟩
      exacts [(nomatch (collarEnd_mem_lower_iff C H q _).1 hy), absurd hy (x_cap a ha i),
        p_eq (.inl i) l hy]
    · obtain ⟨a, ⟨ha, hai⟩, hu⟩ := x.2.2.2.1 i
      refine ⟨right C H a, ⟨.inr (.inl ⟨a, ha, rfl⟩), (x_circle a ha i).2 hai⟩, ?_⟩
      rintro y ⟨rfl | ⟨a', ha', rfl⟩ | ⟨l, rfl⟩, hy⟩
      · exact nomatch (collarEnd_mem_lower_iff C H q _).1 hy
      · rw [hu a' ⟨ha', (x_circle a' ha' i).1 hy⟩]
      · have h := (p_lower l _).1 hy
        rcases hl : ι l with i' | m' <;> rw [hl] at h <;> simp [capIndex] at h
    by_cases hm : m ∈ H.occupied x
    · obtain ⟨a, ha, ham⟩ : (x.1 ∩ range (H.arc m)).Nonempty := by
        simpa [AnalyticBorderedDiagram.occupied] using hm
      refine ⟨right C H a, ⟨.inr (.inl ⟨a, ha, rfl⟩), (x_arc a ha m).2 ham⟩, ?_⟩
      rintro y ⟨rfl | ⟨a', ha', rfl⟩ | ⟨l, rfl⟩, hy⟩
      · exact absurd (Sum.inr_injective ((collarEnd_mem_lower_iff C H q _).1 hy) ▸ hm) hq
      · rw [x.2.2.2.2 m ⟨ha', (x_arc a' ha' m).1 hy⟩ ⟨ha, ham⟩]
      · exact absurd hm ((hF m).1 (p_arc l m hy)).1
    by_cases hmq : m = Z.matching q
    · refine ⟨collarEnd C H q, ⟨.inl rfl, (collarEnd_mem_lower_iff C H q _).2 (by rw [hmq])⟩, ?_⟩
      rintro y ⟨rfl | ⟨a', ha', rfl⟩ | ⟨l, rfl⟩, hy⟩
      exacts [rfl, absurd (hocc a' ha' m ((x_arc a' ha' m).1 hy)) hm,
        absurd hmq ((hF m).1 (p_arc l m hy)).2]
    · refine ⟨p (ι.symm (.inr ⟨m, (hF m).2 ⟨hm, hmq⟩⟩)), ⟨.inr (.inr ⟨_, rfl⟩),
        (p_lower _ _).2 ?_⟩, ?_⟩
      · rw [Equiv.apply_symm_apply]
        rfl
      rintro y ⟨rfl | ⟨a', ha', rfl⟩ | ⟨l, rfl⟩, hy⟩
      exacts [absurd (Sum.inr_injective ((collarEnd_mem_lower_iff C H q _).1 hy)) hmq,
        absurd (hocc a' ha' m ((x_arc a' ha' m).1 hy)) hm, p_eq (.inr ⟨m, _⟩) l hy]
  · rintro (l | j)
    · by_cases hl : l = l₀
      · refine ⟨collarEnd C H q, ⟨.inl rfl, (q_upper l).2 hl⟩, ?_⟩
        rintro y ⟨rfl | ⟨a', ha', rfl⟩ | ⟨l', rfl⟩, hy⟩
        exacts [rfl, absurd hy (x_not a' ha' l), absurd (((p_upper l' l).1 hy).symm.trans hl) l'.2]
      · refine ⟨p ⟨l, hl⟩, ⟨.inr (.inr ⟨_, rfl⟩), hp ⟨l, hl⟩⟩, ?_⟩
        rintro y ⟨rfl | ⟨a', ha', rfl⟩ | ⟨l', rfl⟩, hy⟩
        exacts [absurd ((q_upper l).1 hy) hl, absurd hy (x_not a' ha' l),
          congrArg p (Subtype.ext ((p_upper l' l).1 hy).symm)]
    · obtain ⟨a, ⟨ha, haj⟩, hu⟩ := x.2.2.1 j
      refine ⟨right C H a, ⟨.inr (.inl ⟨a, ha, rfl⟩), (x_upper a ha j).2 haj⟩, ?_⟩
      rintro y ⟨rfl | ⟨a', ha', rfl⟩ | ⟨l, rfl⟩, hy⟩
      · obtain ⟨t, ht⟩ := (q_upper l₀).2 rfl
        exact absurd hy (ht ▸ hβ l₀ t j)
      · rw [hu a' ⟨ha', (x_upper a' ha' j).1 hy⟩]
      · obtain ⟨t, ht⟩ := hp l
        exact absurd hy (ht ▸ hβ l t j)

end FurtherProofs.BorderedRigid

end
