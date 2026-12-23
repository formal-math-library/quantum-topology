/-
Good perturbations over some charts of a bifold atlas, and over two atlases of one bifold.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.FlowLines
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Index
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.SmallCharts
import Canon.Lemmas.Supplements.InstantonWeb.Restriction

/-!
# Good perturbations and the charts of an atlas

It does not depend on the charts whether a perturbation is good.  Over charts with convex domains it
is good if it satisfies the conditions at the marked connections over these charts.

## Main results

* `Supplements.isGoodOver_of_agrees`: the conditions pass from convex charts to all others.
* `Supplements.isGoodUpTo_iff_isGoodOver`: good perturbations over convex charts.
* `InstantonWeb.isGoodUpTo_iff`: two atlases of one bifold.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis InstantonWeb

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S}

namespace Supplements

section Part

variable {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ} {hi : κ.Injective} {Q : BifoldBundle A}
  {α : FrameOneForm A} {L : SpinLift Q (U \ (S ∪ w))} {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
  (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
  (g : BifoldMetric A) (ho : A.IsOriented) (k : ℤ)

include hL ho in
/-- The conditions at a connection hold over some charts exactly if they hold over all charts. -/
theorem isGoodAt_part_iff (hα : Q.IsConnection α) :
    IsGoodAt (g.part hκ) (π.onAtlas (A.part hκ)) k L' (α ∘ κ) ↔ IsGoodAt g π k L α := by
  refine imp_congr (mem_criticalSet_part_iff hα hL π g ho)
    (and_congr (isNondegenerate_part_iff hα hL π g ho) ⟨fun h β hβ b hb d hd hd' => ?_,
      fun h β' hβ' b' hb' d hd hd' => ?_⟩)
  · exact (isRegular_part_iff hb.1 hL π g ho).1
      (h _ ((mem_criticalSet_part_iff hβ.1 hL π g ho).2 hβ) _
        ((isFlowLine_part_iff hL π g ho hb.1 hα hβ.1).2 hb) d hd
        ((hasIndex_part_iff hb.1 hL π g ho).2 hd'))
  · obtain ⟨β, hβ, rfl⟩ := exists_isConnection_part hβ'.1
    obtain ⟨b, hb, rfl⟩ := exists_isFlowLine_part hL π g ho hα hβ hb'
    exact (isRegular_part_iff hb.1 hL π g ho).2 (h β ((mem_criticalSet_part_iff hβ hL π g ho).1 hβ')
      b hb d hd ((hasIndex_part_iff hb.1 hL π g ho).1 hd'))

variable {π g k}

include hi ho in
/-- The conditions hold over all charts if they hold over some charts which cover. -/
theorem isGoodOver_of_part (h : IsGoodOver (g.part hκ) (π.onAtlas (A.part hκ)) k) :
    IsGoodOver g π k := fun c =>
  (isGoodAt_part_iff (c.spin.part_isCompatible hκ hi) π g ho k c.isConnection).1
    (h (c.part hκ hi))

include hi ho in
/-- The conditions hold over some charts if they hold over all charts and the other charts have
convex domains. -/
theorem isGoodOver_part (hA : ∀ i ∉ range κ, Convex ℝ (A.domain i)) (h : IsGoodOver g π k) :
    IsGoodOver (g.part hκ) (π.onAtlas (A.part hκ)) k := by
  rintro ⟨P, α, hα, L, hL⟩
  obtain ⟨Q, rfl⟩ := exists_part_eq hκ hi hA P
  obtain ⟨α, hα', rfl⟩ := exists_isConnection_part hα
  exact (isGoodAt_part_iff (hi := hi) (BifoldConnection.isCompatible_refl _) π g ho k hα').2
    (h ⟨Q, α, hα', L.ofPart hi, (SpinLift.isMarking_ofPart_iff hi).2 hL⟩)

end Part

variable {B : BifoldAtlas 3 I M S} {h : A.IsJoined B} {h' : B.IsJoined A} {g : BifoldMetric A}
  {g' : BifoldMetric B} {π : Perturbation A U w} {k : ℤ}

/-- **The conditions over charts with convex domains hold over all charts** of the oriented
bifold. -/
theorem isGoodOver_of_agrees (hg : g.Agrees h h' g') (ho : (A.joint B h h').IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (hπ : IsGoodOver g π k) :
    IsGoodOver g' (π.onAtlas B) k := by
  have hC : ∀ i ∉ range (Sum.inr : B.Index → (A.joint B h h').Index),
      Convex ℝ ((A.joint B h h').domain i) := by
    rintro (i | j) hj
    · exact hA i
    · exact absurd (mem_range_self j) hj
  have h1 : IsGoodOver g ((π.onAtlas (A.joint B h h')).onAtlas A) k → _ :=
    isGoodOver_of_part (A := A.joint B h h') (κ := Sum.inl) (g := hg.joint) (hκ := A.exists_chart)
      (hi := Sum.inl_injective) ho
  rw [π.onAtlas_onAtlas, π.onAtlas_self] at h1
  have h2 := isGoodOver_part (A := A.joint B h h') (κ := Sum.inr) (hκ := B.exists_chart)
    (hi := Sum.inr_injective) ho hC (h1 hπ)
  rw [π.onAtlas_onAtlas] at h2
  exact h2

/-- **A perturbation is good over charts with convex domains** exactly if all critical marked
connections over these charts are non-degenerate and their trajectories regular. -/
theorem isGoodUpTo_iff_isGoodOver (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) :
    IsGoodUpTo g π k ↔ IsGoodOver g π k := by
  refine ⟨isGoodOver, fun h B f r hf hr => ?_⟩
  have hA' : A.IsRestriction A id := fun _ => ⟨subset_rfl, fun _ _ => rfl⟩
  have ho' : (A.joint A A.exists_lift A.exists_lift).IsOriented :=
    BifoldAtlas.isOriented_joint ho ho ho
  exact isGoodOver_of_agrees (agrees_of_isRestriction hA' hf (h := A.exists_lift)
    (h' := A.exists_lift) g.gram_lift (fun _ _ _ => rfl) hr) (isOriented_of_isRestriction
      (joint_isRestriction hA' hf) ho') hA h

/-- A good perturbation is good over each other atlas of the oriented bifold. -/
theorem isGoodUpTo_of_agrees (hg : g.Agrees h h' g') (ho : (A.joint B h h').IsOriented)
    (hπ : IsGoodUpTo g π k) : IsGoodUpTo g' (π.onAtlas B) k := fun B' f' r hf' hr => by
  obtain ⟨A', f, hf, hA'⟩ := A.exists_isRestriction_convex
  have h1 := isGoodOver_of_agrees (agrees_of_isRestriction hf hf' hg (r := restrictedMetric hf g)
    (fun _ _ _ => rfl) hr) (isOriented_of_isRestriction (joint_isRestriction hf hf') ho) hA'
      (hπ A' f _ hf fun _ _ _ => rfl)
  rw [π.onAtlas_onAtlas] at h1 ⊢
  exact h1

end Supplements

/-- **It does not depend on the atlas whether a perturbation is good**: for one metric on two
atlases of one oriented bifold. -/
theorem InstantonWeb.isGoodUpTo_iff {B : BifoldAtlas 3 I M S} {h : A.IsJoined B}
    {h' : B.IsJoined A} {g : BifoldMetric A} {g' : BifoldMetric B} (hg : g.Agrees h h' g')
    (ho : (A.joint B h h').IsOriented) (π : Perturbation A U w) (k : ℤ) :
    IsGoodUpTo g' (π.onAtlas B) k ↔ IsGoodUpTo g π k := by
  refine ⟨fun hπ => ?_, Supplements.isGoodUpTo_of_agrees hg ho⟩
  have h1 := Supplements.isGoodUpTo_of_agrees (h := h') (h' := h) hg.symm
    (Sum.rec (fun j => Sum.rec (ho (.inr j) <| .inr ·) (ho (.inr j) <| .inl ·))
      fun i => Sum.rec (ho (.inl i) <| .inr ·) (ho (.inl i) <| .inl ·)) hπ
  rwa [π.onAtlas_onAtlas, π.onAtlas_self] at h1
