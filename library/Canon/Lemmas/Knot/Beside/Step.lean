/-
A shown step with a still frame beside it is a shown step.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.Knot.Beside.Tracks

/-!
# A shown step with a still frame beside it

If a cobordism shows a step and a frame is far away from it in the plane, the cobordism with the
cylinder over that frame beside it shows the step with the code of that frame beside it.

## Main results

* `Knot.IsIsotopyStep.beside`: for isotopies of the plane, beside every frame over whose diagram
  they never pass.
* `Knot.MovieStep.IsRealizedBy.exists_beside`: for elementary cobordisms of steps.
* `Knot.MovieStep.IsShownBy.exists_beside`: for shown steps.
-/

open scoped Manifold ContDiff Topology
open Set Diagram

noncomputable section

namespace Diagram.PlaneDiagram

variable {m n : ℕ} {D D₁ : PlaneDiagram m} {Z : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ}

theorem apart_of_forall_mem {A : Set (EuclideanSpace ℝ (Fin 2))} (hD : ∀ i t, D i t ∈ A)
    (hZ : ∀ j t, Z j t ∉ A) :
    D.Apart Z := fun i j s t e => hZ j t (e ▸ hD i s)

theorem onArc_castAdd_iff {i j : Fin m} {a b u : ℝ} :
    OnArc (Fin.castAdd n i) a b (Fin.castAdd n j) u ↔ OnArc i a b j u := by
  simp [OnArc]

theorem inArc_castAdd_iff {i j : Fin m} {a b u : ℝ} :
    InArc (Fin.castAdd n i) a b (Fin.castAdd n j) u ↔ InArc i a b j u := by
  simp [InArc]

theorem not_onArc_natAdd {i : Fin m} {j : Fin n} {a b u : ℝ} :
    ¬ OnArc (Fin.castAdd n i) a b (Fin.natAdd m j) u := fun h =>
  Knot.castAdd_ne_natAdd i j h.1.symm

theorem not_inArc_natAdd {i : Fin m} {j : Fin n} {a b u : ℝ} :
    ¬ InArc (Fin.castAdd n i) a b (Fin.natAdd m j) u := fun h =>
  Knot.castAdd_ne_natAdd i j h.1.symm

variable {h : D.Apart Z} {h₁ : D₁.Apart Z}

theorem arcSelfMeet_beside (i : Fin m) (a b : ℝ) :
    (D.beside Z h).arcSelfMeet (Fin.castAdd n i) a b = D.arcSelfMeet i a b := by
  simp [arcSelfMeet]

theorem arcMeet_beside (i j : Fin m) (a b a' b' : ℝ) :
    (D.beside Z h).arcMeet (Fin.castAdd n i) a b (Fin.castAdd n j) a' b' =
      D.arcMeet i a b j a' b' := by
  simp [arcMeet]

/-- A disc which meets no point of the second diagram meets the union in the arcs in which it
meets the first one. -/
theorem MeetsDisc.beside {C O : Fin m → ℝ → Prop} {C' O' : Fin (m + n) → ℝ → Prop}
    (hD : D.MeetsDisc c r C O) (hZ : ∀ j t, Z j t ∉ Metric.closedBall c r)
    (hC : ∀ j u, C' (Fin.castAdd n j) u ↔ C j u) (hC' : ∀ j u, ¬ C' (Fin.natAdd m j) u)
    (hO : ∀ j u, O' (Fin.castAdd n j) u ↔ O j u) (hO' : ∀ j u, ¬ O' (Fin.natAdd m j) u) :
    (D.beside Z h).MeetsDisc c r C' O' := by
  refine ⟨fun k u => ?_, fun k u => ?_⟩ <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simpa [hC] using hD.1 j u
  · simpa [hC'] using hZ j u
  · simpa [hO] using hD.2 j u
  · simpa [hO'] using mt (fun h => Metric.ball_subset_closedBall h) (hZ j u)

/-- Diagrams changed in a disc stay so beside a diagram off the disc. -/
theorem ChangedInDisc.beside {C O : Fin m → ℝ → Prop} {C' O' : Fin (m + n) → ℝ → Prop}
    (hD : D.ChangedInDisc D₁ c r C O) (hZ : ∀ j t, Z j t ∉ Metric.closedBall c r)
    (hC : ∀ j u, C' (Fin.castAdd n j) u ↔ C j u) (hC' : ∀ j u, ¬ C' (Fin.natAdd m j) u)
    (hO : ∀ j u, O' (Fin.castAdd n j) u ↔ O j u) (hO' : ∀ j u, ¬ O' (Fin.natAdd m j) u) :
    (D.beside Z h).ChangedInDisc (D₁.beside Z h₁) c r C' O' := by
  refine ⟨fun k u => Fin.addCases (fun j => ?_) (fun j => ?_) k,
    hD.2.1.beside hZ hC hC' hO hO', hD.2.2.beside hZ hC hC' hO hO'⟩
  · simpa [hO] using hD.1 j u
  · simp

theorem AddsKink.beside {i : Fin m} {a b s t : ℝ} (hD : D.AddsKink D₁ c r i a b s t)
    (hZ : ∀ j t, Z j t ∉ Metric.closedBall c r) :
    (D.beside Z h).AddsKink (D₁.beside Z h₁) c r (Fin.castAdd n i) a b s t :=
  ⟨hD.1.beside hZ (fun _ _ => onArc_castAdd_iff) (fun _ _ => not_onArc_natAdd)
    (fun _ _ => inArc_castAdd_iff) (fun _ _ => not_inArc_natAdd),
    by simpa [arcSelfMeet_beside] using hD.2⟩

theorem AddsBigon.beside {i j : Fin m} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (hD : D.AddsBigon D₁ c r i j a b a' b' p q) (hZ : ∀ j t, Z j t ∉ Metric.closedBall c r) :
    (D.beside Z h).AddsBigon (D₁.beside Z h₁) c r (Fin.castAdd n i) (Fin.castAdd n j)
      a b a' b' p q :=
  ⟨hD.1.beside hZ (fun _ _ => or_congr onArc_castAdd_iff onArc_castAdd_iff)
    (fun _ _ => not_or.2 ⟨not_onArc_natAdd, not_onArc_natAdd⟩)
    (fun _ _ => or_congr inArc_castAdd_iff inArc_castAdd_iff)
    (fun _ _ => not_or.2 ⟨not_inArc_natAdd, not_inArc_natAdd⟩),
    by simpa [arcSelfMeet_beside, arcMeet_beside] using hD.2⟩

theorem IsTriangle.beside {i j k : Fin m} {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (hD : D.IsTriangle c r i j k a b a' b' a'' b'' x y z)
    (hZ : ∀ j t, Z j t ∉ Metric.closedBall c r) :
    (D.beside Z h).IsTriangle c r (Fin.castAdd n i) (Fin.castAdd n j) (Fin.castAdd n k)
      a b a' b' a'' b'' x y z :=
  ⟨hD.1.beside hZ
    (fun _ _ => or_congr onArc_castAdd_iff (or_congr onArc_castAdd_iff onArc_castAdd_iff))
    (fun _ _ => not_or.2 ⟨not_onArc_natAdd, not_or.2 ⟨not_onArc_natAdd, not_onArc_natAdd⟩⟩)
    (fun _ _ => or_congr inArc_castAdd_iff (or_congr inArc_castAdd_iff inArc_castAdd_iff))
    (fun _ _ => not_or.2 ⟨not_inArc_natAdd, not_or.2 ⟨not_inArc_natAdd, not_inArc_natAdd⟩⟩),
    by simpa [arcSelfMeet_beside, arcMeet_beside] using hD.2⟩

theorem SlidesTriangle.beside {i j k : Fin m} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (hD : D.SlidesTriangle D₁ c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hZ : ∀ j t, Z j t ∉ Metric.closedBall c r) :
    (D.beside Z h).SlidesTriangle (D₁.beside Z h₁) c r (Fin.castAdd n i) (Fin.castAdd n j)
      (Fin.castAdd n k) a b a' b' a'' b'' x y z x' y' z' := by
  obtain ⟨h0, hT, hT', h456⟩ := hD
  refine ⟨fun l u => Fin.addCases (fun l => ?_) (fun l => ?_) l, hT.beside hZ, hT'.beside hZ, h456⟩
  · simpa [inArc_castAdd_iff] using h0 l u
  · simp

/-- If the union of two links that lie over disjoint sets is in general position, so is the
first. -/
theorem exists_isProjectionOf_left {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) m} {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) n}
    {hd : ∀ i j s t, L i s ≠ L' j t} {D' : PlaneDiagram (m + n)}
    (hD : D'.IsProjectionOf (L.append L' hd))
    (hA : ∀ i j s t, vertProj (L i s) ≠ vertProj (L' j t)) :
    ∃ D₀ : PlaneDiagram m, D₀.IsProjectionOf L := by
  have hn : ∀ {i i' : Fin m} {s t : ℝ}, ¬ SameParam i i' s t →
      ¬ SameParam (Fin.castAdd n i) (Fin.castAdd n i') s t := mt sameParam_castAdd_iff.1
  refine ⟨
    { toFun := fun i => D' (Fin.castAdd n i)
      contDiff' := fun i => D'.contDiff _
      periodic' := fun i => D'.periodic _
      deriv_ne_zero' := fun i => D'.deriv_ne_zero _
      transversal' := fun i j s t e hne => D'.transversal e (hn hne)
      no_triple' := fun i j k s t u e e' => by
        simpa only [sameParam_castAdd_iff] using D'.no_triple e e'
      IsOver := fun i => D'.IsOver (Fin.castAdd n i)
      isOver_periodic' := fun i => D'.isOver_periodic _
      isOver_crossing' := fun i s ho => ?_
      isOver_xor' := fun i j s t e hne => D'.isOver_xor e (hn hne) }, fun i t => ?_,
    fun i j s t e hne => ?_⟩
  · obtain ⟨k, t, e, hne⟩ := D'.isOver_crossing ho
    revert e hne
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> intro e hne
    · exact ⟨j, t, e, mt sameParam_castAdd_iff.2 hne⟩
    · exact absurd (by simpa [hD.1] using e) (hA i j s t)
  · simp [hD.1]
  · simpa using hD.2 _ _ s t e (hn hne)

end Diagram.PlaneDiagram

namespace Knot

variable {X Y P W W' : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y} {s : MovieStep X Y}

/-- The levels of a cobordism lie over a compact set of the plane. -/
theorem LinkCobordism.exists_isCompact_vertProj {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
      (S : LinkCobordism L₀ L₁) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A ∧ ∀ p ∈ S.carrier, vertProj p.1 ∈ A := by
  obtain ⟨B, hB, hS⟩ := S.exists_isCompact_levels
  exact ⟨vertProj '' B, hB.image contDiff_vertProj.continuous,
    fun p hp => ⟨p.1, hS p hp, rfl⟩⟩

theorem Frame.link_notMem_vertCylinder {Z : Frame P} {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hZ : ∀ j t, Z.diagram j t ∉ A) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Z.link.carrier) :
    x ∉ vertCylinder A := by
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  exact fun h => hZ j t (by rw [Z.isProjectionOf.1]; exact h)

/-- A trace with a still frame beside it, over which it never passes, is a trace. -/
theorem IsTrace.exists_beside {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
      {e : Fin F.n ≃ Fin G.n} (hT : IsTrace F G E Φ e)
    (u : CodeUnion X P W) (u' : CodeUnion Y P W') {Z : Frame P}
    (hF : F.diagram.Apart Z.diagram) (hG : G.diagram.Apart Z.diagram)
    (hE : E.AvoidsLink Z.link)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ j θ', vertProj (Φ t i θ) ≠ Z.diagram j θ') :
    ∃ Φ' : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (F.n + Z.n),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ, Φ' t (Fin.castAdd Z.n i) θ = Φ t i θ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j θ, Φ' t (Fin.natAdd F.n j) θ = Z.link j θ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ hd, Φ' t = (Φ t).append Z.link hd) ∧
      IsTrace (F.beside u Z hF) (G.beside u' Z hG) (E.beside Z.link hE) Φ' (besideEquiv e) := by
  obtain ⟨hsm, h0, h1, hlev⟩ := hT
  -- the times at which the family does not pass over the diagram form an open set
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := vertProj '' Z.link.carrier
  have hQ : IsClosed Q := (Z.link.isCompact_carrier.image contDiff_vertProj.continuous).isClosed
  have hQZ : ∀ j θ', Z.diagram j θ' ∈ Q := fun j θ' =>
    ⟨Z.link j θ', mem_iUnion.2 ⟨j, θ', rfl⟩, (Z.isProjectionOf.1 j θ').symm⟩
  let U : Set ℝ := ⋂ i, {t | ∀ θ ∈ Icc 0 (2 * Real.pi), vertProj (Φ t i θ) ∉ Q}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_iff_mem_nhds.2 fun t ht =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ =>
      (contDiff_vertProj.continuous.comp (hsm i).continuous).continuousAt.preimage_mem_nhds
        (show Qᶜ ∈ 𝓝 (vertProj (Φ (t, θ).1 i (t, θ).2)) from
          hQ.isOpen_compl.mem_nhds (ht θ hθ))
  have hUI : Icc (0 : ℝ) 1 ⊆ U := fun t ht => mem_iInter.2 fun i θ _ hQt => by
    obtain ⟨x, hx, he⟩ := hQt
    obtain ⟨j, θ', rfl⟩ := mem_iUnion.1 hx
    exact hsep t ht i θ j θ' (he.symm.trans (Z.isProjectionOf.1 j θ').symm)
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_thickening_subset_open hU hUI
  -- a time change which is the identity on `[0, 1]` and stays where they form it
  let η : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ / 2, by norm_num, by linarith⟩
  let τ : ℝ → ℝ := fun t => η t * t
  have hτ : ContDiff ℝ ∞ τ := η.contDiff.mul contDiff_id
  have hτI : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht => by
    simp [τ, η.one_of_mem_closedBall (x := t) (by
      simp only [Metric.mem_closedBall, Real.dist_eq, η]
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  have hτU : ∀ t, τ t ∈ U := fun t => by
    by_cases h : |t - 1 / 2| < 1 / 2 + δ / 2
    · have h' := abs_lt.1 h
      have n0 := η.nonneg (x := t)
      have n1 := η.le_one (x := t)
      refine hδU (Metric.mem_thickening_iff.2 ?_)
      rcases le_total t 0 with ht | ht
      · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg n0, abs_of_nonpos ht]
        nlinarith
      rcases le_total t 1 with ht' | ht'
      · exact ⟨t, ⟨ht, ht'⟩, by rw [hτI t ⟨ht, ht'⟩, dist_self]; exact hδ⟩
      · rcases le_total (τ t) 1 with hle | hle
        · exact ⟨τ t, ⟨mul_nonneg n0 ht, hle⟩, by rw [dist_self]; exact hδ⟩
        · refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
          have : τ t ≤ t := mul_le_of_le_one_left ht n1
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith
    · have : τ t = 0 := by
        simp [τ, η.zero_of_le_dist (x := t) (by simpa [η, Real.dist_eq] using not_lt.1 h)]
      rw [this]
      exact hUI (left_mem_Icc.2 zero_le_one)
  have hd : ∀ t, ∀ i j θ θ', Φ (τ t) i θ ≠ Z.link j θ' := fun t i j θ θ' e' => by
    obtain ⟨θ₀, hθ₀, he⟩ := ((Φ (τ t)).periodic i).exists_mem_Ico₀ (by positivity) θ
    refine mem_iInter.1 (hτU t) i θ₀ ⟨hθ₀.1, hθ₀.2.le⟩ ?_
    rw [← he, e', ← Z.isProjectionOf.1]
    exact hQZ j θ'
  let Φ' : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (F.n + Z.n) := fun t
    => (Φ (τ t)).append Z.link (hd t)
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ, Φ' t (Fin.castAdd Z.n i) θ = Φ t i θ :=
    fun t ht i θ => by simp [Φ', hτI t ht]
  refine ⟨Φ', hl, fun t _ j θ => Link.append_natAdd _ _ _ j θ,
    fun t ht => ⟨fun i j θ θ' => hτI t ht ▸ hd t i j θ θ', by simp only [Φ', hτI t ht]⟩,
    fun k => ?_, ?_, fun k θ => ?_, fun t ht x => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Φ', Link.append_castAdd]
      exact (hsm i).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
    · simp only [Φ', Link.append_natAdd]
      exact (Z.link.contDiff j).comp contDiff_snd
  · show Φ' 0 = F.link.append Z.link (Frame.disjoint_of_apart hF)
    simp only [Φ', hτI 0 (left_mem_Icc.2 zero_le_one), h0]
  · show Φ' 1 k θ = G.link.append Z.link (Frame.disjoint_of_apart hG) (besideEquiv e k) θ
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Φ', hτI 1 (right_mem_Icc.2 zero_le_one), h1]
    · simp [Φ']
  · show ((x, t) ∈ E.carrier ∪ _) ↔ x ∈ (Φ' t).carrier
    simp only [Φ', hτI t ht, Link.carrier_append, mem_union, ← hlev t ht x]
    rfl

variable {E : LinkCobordism F.link G.link}

/-- The diagram of the frame beside a trace that never passes over it. -/
theorem IsTrace.vertProj_ne {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    F.n} {e : Fin F.n ≃ Fin G.n}
    (hT : IsTrace F G E Φ e) {Z : Frame P}
    (hsep : ∀ p ∈ E.carrier, ∀ j θ, vertProj p.1 ≠ Z.diagram j θ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ j θ', vertProj (Φ t i θ) ≠ Z.diagram j θ' := fun t ht i θ =>
  hsep (_, t) ((hT.2.2.2 t ht _).2 (mem_iUnion.2 ⟨i, θ, rfl⟩))

/-- An isotopy of the plane with a still frame beside it, over whose diagram it never passes. -/
theorem IsIsotopyStep.beside (hs : IsIsotopyStep F G E s) (u : CodeUnion X P W)
    (u' : CodeUnion Y P W') {Z : Frame P} (hF : F.diagram.Apart Z.diagram)
    (hG : G.diagram.Apart Z.diagram) (hE : E.AvoidsLink Z.link)
    (hsep : ∀ p ∈ E.carrier, ∀ j θ, vertProj p.1 ≠ Z.diagram j θ) :
    IsIsotopyStep (F.beside u Z hF) (G.beside u' Z hG) (E.beside Z.link hE)
      (s.beside u u') := by
  obtain ⟨Φ, e, hT, hgen, htr⟩ := hs
  have hsep' := hT.vertProj_ne hsep
  obtain ⟨Φ', hl, hr, happ, hT'⟩ := hT.exists_beside u u' hF hG hE hsep'
  refine ⟨Φ', besideEquiv e, hT', fun t ht => ?_, htr.beside hF hG hl hr⟩
  obtain ⟨D, hD⟩ := hgen t ht
  obtain ⟨hd, he⟩ := happ t ht
  refine ⟨D.beside Z.diagram (fun i j θ θ' e' => hsep' t ht i θ j θ' (hD.1 i θ ▸ e')), ?_⟩
  rw [he]
  exact PlaneDiagram.isProjectionOf_beside hD Z.isProjectionOf hd

/-- A Reidemeister move with a still frame beside it. -/
theorem IsReidemeisterStep.exists_beside (hs : IsReidemeisterStep F G E s) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A ∧
      ∀ {P W W'} (u : CodeUnion X P W) (u' : CodeUnion Y P W') (Z : Frame P)
        (hF : F.diagram.Apart Z.diagram) (hG : G.diagram.Apart Z.diagram)
        (hE : E.AvoidsLink Z.link), (∀ p ∈ E.carrier, ∀ j θ, vertProj p.1 ≠ Z.diagram j θ) →
        (∀ j t, Z.diagram j t ∉ A) →
        IsReidemeisterStep (F.beside u Z hF) (G.beside u' Z hG) (E.beside Z.link hE)
          (s.beside u u') := by
  obtain ⟨Φ, e, D, c, r, t₀, hT, hD, ht0, ht1, hgen, hcyl, hmove, htr⟩ := hs
  refine ⟨Metric.closedBall c r, isCompact_closedBall _ _,
    fun u u' Z hF hG hE hsep hZc => ?_⟩
  have hsep' := hT.vertProj_ne hsep
  obtain ⟨Φ', hl, hr, happ, hT'⟩ := hT.exists_beside u u' hF hG hE hsep'
  have hDZ : D.Apart Z.diagram := fun i j θ θ' e' =>
    hsep' 1 (right_mem_Icc.2 zero_le_one) i θ j θ' (hD.1 i θ ▸ e')
  refine ⟨Φ', besideEquiv e, D.beside Z.diagram hDZ, c, r, t₀, hT', ?_, ht0, ht1,
    fun t ht => ?_, fun t ht k θ => ?_, ?_, htr.beside hF hG hl hr⟩
  · obtain ⟨hd, he⟩ := happ 1 (right_mem_Icc.2 zero_le_one)
    rw [he]
    exact PlaneDiagram.isProjectionOf_beside hD Z.isProjectionOf hd
  · obtain ⟨hd, he⟩ := happ t ht
    rw [he, ← hgen t ht]
    constructor
    · rintro ⟨D', hD'⟩
      exact PlaneDiagram.exists_isProjectionOf_left hD' fun i j a b e' =>
        hsep' t ht i a j b (e'.trans (Z.isProjectionOf.1 j b).symm)
    · rintro ⟨D', hD'⟩
      exact ⟨D'.beside Z.diagram (fun i j θ θ' e' => hsep' t ht i θ j θ' (hD'.1 i θ ▸ e')),
        PlaneDiagram.isProjectionOf_beside hD' Z.isProjectionOf hd⟩
  · show ((F.link.append Z.link (Frame.disjoint_of_apart hF)) k θ ∉ _ →
        Φ' t k θ = (F.link.append Z.link (Frame.disjoint_of_apart hF)) k θ) ∧
      ((F.link.append Z.link (Frame.disjoint_of_apart hF)) k θ ∈ _ → Φ' t k θ ∈ _)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Link.append_castAdd, hl t ht]
      exact hcyl t ht i θ
    · simp only [Link.append_natAdd, hr t ht]
      exact ⟨fun _ => trivial, fun h => h⟩
  · show (∃ i a b p q, (F.diagram.beside Z.diagram hF).AddsKink _ _ _ _ _ _ _ _ ∨ _) ∨ _ ∨ _
    rcases hmove with ⟨i, a, b, p, q, h⟩ | ⟨i, j, a, b, a', b', p, q, h⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
    · exact .inl ⟨_, a, b, p, q, h.imp (fun h => h.beside (h := hF) (h₁ := hDZ) hZc)
        fun h => h.beside (h := hDZ) (h₁ := hF) hZc⟩
    · exact .inr (.inl ⟨_, _, a, b, a', b', p, q,
        h.imp (fun h => h.beside (h := hF) (h₁ := hDZ) hZc)
        fun h => h.beside (h := hDZ) (h₁ := hF) hZc⟩)
    · exact .inr (.inr
        ⟨_, _, _, a, b, a', b', a'', b'', x, y, z, x', y', z', h.beside (h := hF) (h₁ := hDZ) hZc⟩)

/-- The levels of a union with a cylinder. -/
theorem mem_beside_carrier_iff {Z : Frame P} (hE : E.AvoidsLink Z.link)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ (E.beside Z.link hE).carrier ↔ (x, t) ∈ E.carrier ∨ x ∈ Z.link.carrier := Iff.rfl

theorem Frame.mem_beside_link_carrier_iff {u : CodeUnion X P W} {Z : Frame P}
    (hF : F.diagram.Apart Z.diagram) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (F.beside u Z hF).link.carrier ↔ x ∈ F.link.carrier ∨ x ∈ Z.link.carrier := by
  show x ∈ (F.link.append Z.link (Frame.disjoint_of_apart hF)).carrier ↔ _
  rw [Link.carrier_append]
  rfl

/-- The levels of a union outside and inside a cylinder over a set that the frame beside does not
meet. -/
theorem beside_levels {u : CodeUnion X P W} {Z : Frame P} (hF : F.diagram.Apart Z.diagram)
    (hE : E.AvoidsLink Z.link) {S : Set (EuclideanSpace ℝ (Fin 2))} (hZ : ∀ j t, Z.diagram j t ∉ S)
    {t : ℝ} {R : (EuclideanSpace ℝ (Fin 3)) → Prop}
    (hout : ∀ x, x ∉ vertCylinder S → ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier))
    (hin : ∀ x, x ∈ vertCylinder S → ((x, t) ∈ E.carrier ↔ R x)) :
    (∀ x, x ∉ vertCylinder S →
      ((x, t) ∈ (E.beside Z.link hE).carrier ↔ x ∈ (F.beside u Z hF).link.carrier)) ∧
    ∀ x, x ∈ vertCylinder S → ((x, t) ∈ (E.beside Z.link hE).carrier ↔ R x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_beside_carrier_iff, Frame.mem_beside_link_carrier_iff, hout x hx]
  · rw [mem_beside_carrier_iff, hin x hx]
    exact or_iff_left fun h => Frame.link_notMem_vertCylinder hZ h hx

/-- The elementary cobordism of a step with a still frame beside it, far away, is that of the step
beside the code of the frame. -/
theorem MovieStep.IsRealizedBy.exists_beside (hs : s.IsRealizedBy F G E) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A ∧
      ∀ {P W W'} (u : CodeUnion X P W) (u' : CodeUnion Y P W') (Z : Frame P)
        (hF : F.diagram.Apart Z.diagram) (hG : G.diagram.Apart Z.diagram)
        (hE : E.AvoidsLink Z.link), (∀ p ∈ E.carrier, ∀ j θ, vertProj p.1 ≠ Z.diagram j θ) →
        (∀ j t, Z.diagram j t ∉ A) →
        (s.beside u u').IsRealizedBy (F.beside u Z hF) (G.beside u' Z hG)
          (E.beside Z.link hE) := by
  cases hk : s.kind <;> simp only [MovieStep.IsRealizedBy, hk] at hs
  · refine ⟨∅, isCompact_empty, fun u u' Z hF hG hE hsep _ => ?_⟩
    have hk' : (s.beside u u').kind = _ := hk
    simp only [MovieStep.IsRealizedBy, hk']
    exact IsIsotopyStep.beside hs u u' hF hG hE hsep
  · obtain ⟨A, hA, h⟩ := hs.exists_beside
    refine ⟨A, hA, fun u u' Z hF hG hE hsep hZ => ?_⟩
    have hk' : (s.beside u u').kind = _ := hk
    simp only [MovieStep.IsRealizedBy, hk']
    exact h u u' Z hF hG hE hsep hZ
  · obtain ⟨c, r, h, τ, ρ, hr, h0, h1, hout, hin, hρ, htr⟩ := hs
    refine ⟨Metric.closedBall c r, isCompact_closedBall _ _, fun u u' Z hF hG hE _ hZ => ?_⟩
    have hk' : (s.beside u u').kind = _ := hk
    simp only [MovieStep.IsRealizedBy, hk']
    exact ⟨c, r, h, τ, ρ, hr, h0, h1,
      fun t ht => (beside_levels hF hE hZ (hout t ht) (hin t ht)).1,
      fun t ht => (beside_levels (u := u) hF hE hZ (hout t ht) (hin t ht)).2, hρ,
      htr.beside hF hG⟩
  · obtain ⟨c, r, h, τ, ρ, hr, h0, h1, hout, hin, hρ, htr⟩ := hs
    refine ⟨Metric.closedBall c r, isCompact_closedBall _ _, fun u u' Z hF hG hE _ hZ => ?_⟩
    have hk' : (s.beside u u').kind = _ := hk
    simp only [MovieStep.IsRealizedBy, hk']
    exact ⟨c, r, h, τ, ρ, hr, h0, h1,
      fun t ht => (beside_levels hF hE hZ (hout t ht) (hin t ht)).1,
      fun t ht => (beside_levels (u := u) hF hE hZ (hout t ht) (hin t ht)).2, hρ,
      htr.beside hF hG⟩
  · obtain ⟨e, h, τ, γ, h0, h1, hout, hin, hγ, hcase, htr⟩ := hs
    have hsq : IsCompact (e '' unitSquare) := by
      refine IsCompact.image ?_ e.continuous_of_finiteDimensional
      exact Metric.isCompact_of_isClosed_isBounded
        (by
          simp only [unitSquare, Set.ofPred_and]
          exact (isClosed_le (by fun_prop) continuous_const).inter
            (isClosed_le (by fun_prop) continuous_const))
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset fun z
          hz => by
          simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
            Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
          nlinarith [sq_abs (z 0), sq_abs (z 1), abs_nonneg (z 0), abs_nonneg (z 1), hz.1, hz.2])
    refine ⟨e '' unitSquare, hsq, fun u u' Z hF hG hE _ hZ => ?_⟩
    have hk' : (s.beside u u').kind = _ := hk
    simp only [MovieStep.IsRealizedBy, hk']
    exact ⟨e, h, τ, γ, h0, h1,
      fun t ht => (beside_levels hF hE hZ (hout t ht) (hin t ht)).1,
      fun t ht => (beside_levels (u := u) hF hE hZ (hout t ht) (hin t ht)).2, hγ, hcase,
      htr.beside hF hG⟩

/-- **A shown step with a still frame beside it.**  If a cobordism shows a step, there is a compact
set of the plane such that, beside every frame whose diagram avoids this set, the cobordism shows
the step beside the code of that frame. -/
theorem MovieStep.IsShownBy.exists_beside (hs : s.IsShownBy F G E) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A ∧
      ∀ {P W W'} (u : CodeUnion X P W) (u' : CodeUnion Y P W') (Z : Frame P),
        (∀ j t, Z.diagram j t ∉ A) →
        ∃ (hF : F.diagram.Apart Z.diagram) (hG : G.diagram.Apart Z.diagram)
          (hE : E.AvoidsLink Z.link),
          (s.beside u u').IsShownBy (F.beside u Z hF) (G.beside u' Z hG)
            (E.beside Z.link hE) := by
  obtain ⟨F', G', I, E', I', hI, hE', hI', hiso⟩ := hs
  obtain ⟨A₂, hA₂, h₂⟩ := hE'.exists_beside
  obtain ⟨B, hB, hBE⟩ := hiso.exists_beside
  obtain ⟨AE, hAE, hE⟩ := E.exists_isCompact_vertProj
  obtain ⟨AI, hAI, hIp⟩ := I.exists_isCompact_vertProj
  obtain ⟨AE', hAE', hE'p⟩ := E'.exists_isCompact_vertProj
  obtain ⟨AI', hAI', hI'p⟩ := I'.exists_isCompact_vertProj
  refine ⟨A₂ ∪ vertProj '' B ∪ AE ∪ AI ∪ AE' ∪ AI',
    ((((hA₂.union (hB.image contDiff_vertProj.continuous)).union hAE).union hAI).union
      hAE').union hAI', fun u u' Z hZ => ?_⟩
  simp only [mem_union, not_or] at hZ
  have avoid : ∀ {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    n₀} {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
      (S : LinkCobordism L₀ L₁) {A : Set (EuclideanSpace ℝ (Fin 2))},
      (∀ p ∈ S.carrier, vertProj p.1 ∈ A) →
      (∀ j t, Z.diagram j t ∉ A) → S.AvoidsLink Z.link := fun S A hS hA p hp hc =>
    Frame.link_notMem_vertCylinder hA hc (hS p hp)
  have avE := avoid E hE fun j t => (hZ j t).1.1.1.2
  have avI := avoid I hIp fun j t => (hZ j t).1.1.2
  have avE' := avoid E' hE'p fun j t => (hZ j t).1.2
  have avI' := avoid I' hI'p fun j t => (hZ j t).2
  have apart : ∀ {V : Σ P : PD, P.Orientation} (H : Frame V),
      (∀ i j s t, H.link i s ≠ Z.link j t) →
      (∀ i t, vertProj (H.link i t) ∈ AI ∪ AI') → H.diagram.Apart Z.diagram := fun H _ hH =>
    PlaneDiagram.apart_of_forall_mem (fun i t => H.isProjectionOf.1 i t ▸ hH i t) fun j t =>
      not_or.2 ⟨(hZ j t).1.1.2, (hZ j t).2⟩
  have hF := apart F avI.disjoint_left fun i t =>
    let ⟨_, hc⟩ := I.exists_mem_carrier_of_apply.1 i t; .inl (hIp _ hc)
  have hF' := apart F' avI.disjoint_right fun i t =>
    let ⟨_, hc⟩ := I.exists_mem_carrier_of_apply.2 i t; .inl (hIp _ hc)
  have hG' := apart G' avI'.disjoint_left fun i t =>
    let ⟨_, hc⟩ := I'.exists_mem_carrier_of_apply.1 i t; .inr (hI'p _ hc)
  have hG := apart G avI'.disjoint_right fun i t =>
    let ⟨_, hc⟩ := I'.exists_mem_carrier_of_apply.2 i t; .inr (hI'p _ hc)
  refine ⟨hF, hG, avE, F'.beside u Z hF', G'.beside u' Z hG', I.beside Z.link avI,
    E'.beside Z.link avE', I'.beside Z.link avI', ?_, ?_, ?_, ?_⟩
  · have := IsIsotopyStep.beside hI u u hF hF' avI fun p hp j t e' =>
      (hZ j t).1.1.2 (e' ▸ hIp p hp)
    rwa [MovieStep.beside_id] at this
  · exact h₂ u u' Z hF' hG' avE' (fun p hp j t e' => (hZ j t).1.2 (e' ▸ hE'p p hp))
      fun j t => (hZ j t).1.1.1.1.1
  · have := IsIsotopyStep.beside hI' u' u' hG' hG avI' fun p hp j t e' =>
      (hZ j t).2 (e' ▸ hI'p p hp)
    rwa [MovieStep.beside_id] at this
  · have hdis : Disjoint Z.link.carrier B := disjoint_left.2 fun x hx hxB =>
      Frame.link_notMem_vertCylinder (fun j t => (hZ j t).1.1.1.1.2) hx ⟨x, hxB, rfl⟩
    have hII := avI.stack avE'
    refine (hBE Z.link avE (hII.stack avI') hdis).followedBy
      ((LinkCobordism.beside_stack_isotopicB hII avI').followedBy ?_)
    exact LinkCobordism.IsotopicB.stack_left (LinkCobordism.beside_stack_isotopicB avI avE') _

end Knot

end
