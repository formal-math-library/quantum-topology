/-
Marked bundles over the product of the line with a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.FurtherProofs.FoamMaps.TemporalFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts

/-!
# Marked bundles over products are products

A marked bundle over the product of the line with a bifold is the product of the line with its slice
at any time: parallel transport along the lines is an isomorphism.

## Main result

* `GaugeAnalysis.WebProductCylinder.exists_isBundleIso_marked`: the isomorphism.
-/

open scoped ContDiff
open Set InstantonWeb InstantonWeb.CylinderModel
open FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} {g : BifoldMetric A}

/-- **Frames which are parallel along the time** in the charts over all times. -/
private theorem exists_temporal {P : BifoldBundle (atlas A)} {B : FrameOneForm (atlas A)}
    (hB : P.IsConnection B) : ∃ Q B' τ, P.IsBundleIso Q τ ∧ Q.IsConnection B' ∧
      (∀ b i, τ (some b, i) = 1) ∧ ∀ i, ∀ z ∈ (atlas A).domain (none, i), B' (none, i) z 0 = 0 := by
  obtain ⟨Q, τ, h1, h2, h3⟩ := FurtherProofs.FoamMaps.exists_temporal hB
    (K := {a | ∃ i, a = (none, i)}) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨univ, A.domain i, isOpen_univ, convex_univ, A.isOpen_domain i, rfl⟩)
  exact ⟨Q, _, τ, h1, Marking.isConnection_carriedForm h1 hB, fun b i => h2 _ fun ⟨_, e⟩ =>
    Option.some_ne_none b (congrArg Prod.fst e), fun i => h3 _ ⟨i, rfl⟩⟩

/-- **Bundles over the product** of the line with a bifold are products. -/
private theorem exists_isBundleIso (g : BifoldMetric A) {P : BifoldBundle (atlas A)}
    {B : FrameOneForm (atlas A)} (hB : P.IsConnection B) {P' : BifoldBundle A}
    (hP : IsPullBack P P' (window (some false)) fun i => (some false, i)) :
    ∃ τ, (bundle P').IsBundleIso P τ ∧
      ∀ i x, A.IsRegularPoint i x → τ (some false, i) (timeCons (-1) x) = 1 := by
  obtain ⟨Q, B, θ, hQ, hB, hθ, h0⟩ := exists_temporal hB
  -- the changes of frames between the windows
  choose h hh using fun a : (atlas A).Index => exists_isFrameChange Q
    (show (atlas A).IsLift (none, a.2) a ((atlas A).domain a) id from
      ⟨(atlas A).isOpen_domain a, fun z hz => ⟨trivial, hz.2⟩, mapsTo_id _, contDiffOn_id,
        fun _ _ => rfl⟩)
  choose f hf using fun i => exists_isFrameChange Q
    (show (atlas A).IsLift (some false, i) (none, i) ((atlas A).domain (some false, i)) id from
      ⟨(atlas A).isOpen_domain _, Subset.rfl, fun z hz => ⟨trivial, hz.2⟩, contDiffOn_id,
        fun _ _ => rfl⟩)
  have h1 : (-1 : ℝ) ∈ window (some false) := show (-1 : ℝ) < 0 from neg_one_lt_zero
  have hr {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x) :
    (atlas A).IsRegularPoint (some false, i) (timeCons (-1) x) := isRegularPoint_join h1 hx
  have hn {a : (atlas A).Index} {z : Coord 4} (hz : (atlas A).IsRegularPoint a z) :
    (atlas A).IsRegularPoint (none, a.2) z := ⟨⟨trivial, hz.1.2⟩, hz.2⟩
  -- parallel transport from the slice at the time `-1`
  have hs {i j : A.Index} {x y : Coord 3} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
      (e : A.chart i x = A.chart j y) (t : ℝ) :
      Q.transition (none, i) (none, j) (timeCons t x) (timeCons t y) * f i (timeCons (-1) x) =
        f j (timeCons (-1) y) * P'.transition i j x y := by
    obtain ⟨O, ψ, hO, hxO, hOi, rfl, hψj, hψ, hψe⟩ := A.exists_lift i j x hx.1 y hy.1 e
    obtain ⟨k, hk⟩ := exists_isFrameChange Q (((productEnd g none).isPiece isOpen_univ).isLift
      ⟨hO, hOi, hψj, hψ, hψe⟩)
    have h2 (t : ℝ) : k (timeCons t x) = Q.transition (none, i) (none, j) (timeCons t x)
      (timeCons t (ψ x)) :=
      hk.apply_eq ⟨trivial, hxO⟩ (isRegularPoint_join (p := (none, i)) trivial hx).2
    have h3 : k (timeCons t x) = k (timeCons (-1) x) := IsFrameChange.timeCons_eq hB (h0 i) (h0 j)
      (T := univ) (θ := id) convex_univ hk trivial trivial hxO
    have e' : (atlas A).chart (some false, i) (timeCons (-1) x) =
      (atlas A).chart (some false, j) (timeCons (-1) (ψ x)) := Prod.ext rfl e
    have h4 := hQ.2.2 _ _ _ _ (hr hx) (hr hy) e'
    rw [hθ, hθ, Pi.one_apply, Pi.one_apply, mul_one, one_mul, hP i j x (ψ x) hx hy e _ h1] at h4
    rw [← h2, h3, h2, ← h4, (hf i).apply_eq (hr hx).1 (hr hx).2,
      (hf j).apply_eq (hr hy).1 (hr hy).2]
    exact (Q.transition_comp _ _ _ _ _ _ (hr hx) (hn (hr hx)) (hn (hr hy)) rfl e').trans
      (Q.transition_comp _ _ _ _ _ _ (hr hx) (hr hy) (hn (hr hy)) e' rfl).symm
  have hσ : (bundle P').IsBundleIso Q fun a z => h a z * f a.2 (timeCons (-1) (spacePart z)) := by
    refine ⟨fun a => (hh a).contDiffOn.clm_comp ((hf a.2).contDiffOn.comp
      (contDiff_joinTime.comp (contDiff_const.prodMk spaceProj.contDiff)).contDiffOn
        fun z hz => ⟨h1, hz.2⟩), fun a z hz => isRotation_mul ((hh a).isRotation hz)
          ((hf a.2).isRotation ⟨h1, hz.2⟩), fun a b z z' hz hz' e => ?_⟩
    have h2 := hs (isRegularPoint_snd hz) (isRegularPoint_snd hz') (congrArg Prod.snd e) (z 0)
    have h3 : timeCons (z 0) (spaceProj z) = z := joinTime_spaceProj z
    have h4 : timeCons (z 0) (spaceProj z') = z' :=
      (congrArg (timeCons · _) (congrArg Prod.fst e)).trans (joinTime_spaceProj z')
    rw [h3, h4] at h2
    beta_reduce
    rw [(hh a).apply_eq hz.1 hz.2, (hh b).apply_eq hz'.1 hz'.2, mul_assoc]
    refine Eq.trans ?_ (congrArg (Q.transition (none, b.2) b z' z' * ·) h2)
    beta_reduce
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (· * f a.2 _) ((Q.transition_comp _ _ _ _ _ _ (hn hz) hz hz' rfl e).trans
      (Q.transition_comp _ _ _ _ _ _ (hn hz) (hn hz') hz' e rfl).symm)
  refine ⟨_, BifoldConnection.isBundleIso_trans hσ (isBundleIso_star hQ), fun i x hx => ?_⟩
  beta_reduce
  rw [hθ, Pi.one_apply, star_one, one_mul, (hh (some false, i)).apply_eq (hr hx).1 (hr hx).2]
  refine (congrArg _ ((hf i).apply_eq (hr hx).1 (hr hx).2)).trans ?_
  exact (Q.transition_comp _ _ _ _ _ _ (hr hx) (hn (hr hx)) (hr hx) rfl rfl).trans
    (Q.transition_self _ _ (hr hx))

/-- **Marked bundles over the product** of the line with a bifold are products. -/
theorem exists_isBundleIso_marked {c : MarkedConnection (atlas A) (univ ×ˢ U) (univ ×ˢ w)}
    {α : MarkedConnection A U w} {T : Set ℝ}
    (hα : (productEnd g (some false)).IsAsymptotic c α T) :
    ∃ τ, (marked α).bundle.IsBundleIso c.bundle τ ∧ (marked α).spin.IsCompatible c.spin
      ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w)) τ := by
  obtain ⟨τ, hτ, hτ1⟩ := exists_isBundleIso g c.isConnection hα.1
  refine ⟨τ, hτ, isCompatible_of_homotopy hτ (T₀ := id '' ({-1} ×ˢ (U \ (S ∪ w))))
    (h := fun q => (q.2.1 + q.1 * (-1 - q.2.1), q.2.2)) (isOpen_iff_mem_nhds.2 fun m hm => ?_)
      (fun m hm => ⟨hm, hm⟩) ?_ (by fun_prop) (fun q hq => by simpa using hq.2) (by simp) (by simp)⟩
  · obtain ⟨p, hp, x, hx, rfl⟩ := c.spin.exists_piece m hm
    obtain ⟨ho, hp'⟩ := c.spin.isOpen_piece p hp
    exact Filter.mem_of_superset (((atlas A).isOpen_image p.1 p.2 ho fun y hy =>
      (hp' y hy).1.1).mem_nhds ⟨x, hx, rfl⟩) (image_subset_iff.2 fun y hy => (hp' y hy).2)
  have h2 := isAsymptotic_marked (g := g) (c := α) (some false) Subset.rfl
  refine (((productEnd g (some false)).isPiece isOpen_Iio).isCompatible_slice_iff hα.1
    ⟨h2.2.1, h2.2.2.1⟩ ⟨hα.2.1, hα.2.2.1⟩ hτ (show (-1 : ℝ) < 0 from neg_one_lt_zero)
      fun m hm => ⟨hm, hm⟩).1 ⟨α.spin.lift, fun p hp q hq x hx y hy e _ => ?_,
        fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ => ?_,
          fun p hp q hq V ψ hψ => (α.spin.continuousOn_lift p hp q hq V ψ hψ).mono
            fun r hr => ⟨hr.1, hr.2.1⟩⟩
  · have h3 : τ (some false, p.1) (timeCons (-1) x) = 1 :=
      hτ1 _ _ ((α.spin.isOpen_piece p hp).2 x hx).1
    exact (congrArg (LiftsRotation _) ((congrArg _ h3).trans (mul_one _))).mpr
      (α.spin.liftsRotation p hp q hq x hx y hy e)
  · rw [α.spin.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
      α.spin.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' (e'.symm.trans e'')]

end GaugeAnalysis.WebProductCylinder
