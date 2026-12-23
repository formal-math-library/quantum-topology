/-
The two-forms of the unit fields before and after an excision.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.FurtherProofs.Excision.CutBoxes
import Canon.Lemmas.FurtherProofs.Excision.PositiveFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsLift
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldDual
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame

/-!
# Two-forms of fields which are carried by an excision

The identification of the complements of the tori carries the unit field before the excision to the
one after it.  So it carries their two-forms on the cylinders to each other, whatever the metrics
are.

## Main result

* `FarTopology.Excision.TorusExcision.IsTransported.exists_isPulledBackAt`
-/

open scoped Manifold ContDiff Topology Matrix
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (cylinderTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

/-- The derivative of a map of the slices, together with a change of the time. -/
theorem derivMatrix_cylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} (T' : MetricFrame I' N n)
    (T : MetricFrame I M n) {r : N → M} {τ : ℝ → ℝ} {p : ℝ × N} (hτ : DifferentiableAt ℝ τ p.1)
    (hr : MDifferentiableAt I' I r p.2) :
    T'.cylinder.derivMatrix T.cylinder (Prod.map τ r) p =
      cylinderTurn (T'.derivMatrix T r p.2) * Matrix.diagonal (Fin.cons (deriv τ p.1) 1) := by
  rw [← derivMatrix_prodMap T' T hr, ← derivMatrix_prodMap_id T (p := (p.1, r p.2)) hτ]
  exact derivMatrix_comp (f := Prod.map id r) (g := Prod.map τ id) (x := p)
    (hτ.mdifferentiableAt.prodMap mdifferentiableAt_id) (mdifferentiableAt_id.prodMap hr)

end FurtherProofs.InstantonKnot.MetricFrame

namespace FarTopology.Excision.TorusExcision

/-- The dual two-forms of corresponding one-forms. -/
private theorem dualForm_vecMul (C : Matrix (Fin 3) (Fin 3) ℝ) (s t : ℝ) (v : Fin 3 → ℝ) :
    cylinderTurn C * Matrix.diagonal (Fin.cons t 1) * dualForm (s • v ᵥ* C) *
      (cylinderTurn C * Matrix.diagonal (Fin.cons t 1))ᵀ = (s * C.det) • dualForm v := by
  have h1 : cylinderTurn C * Matrix.diagonal (Fin.cons t 1) = !![t, 0, 0, 0;
      0, C 0 0, C 0 1, C 0 2; 0, C 1 0, C 1 1, C 1 2; 0, C 2 0, C 2 1, C 2 2] := by
    rw [show cylinderTurn C = !![1, 0, 0, 0; 0, C 0 0, C 0 1, C 0 2; 0, C 1 0, C 1 1, C 1 2;
        0, C 2 0, C 2 1, C 2 2] by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      show (Fin.cons t 1 : Fin 4 → ℝ) = ![t, 1, 1, 1] by ext i; fin_cases i <;> rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualForm, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.det_fin_three,
      Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

variable {X X' : TwistedLink} {D : TorusExcision X X'} {a : TwistedFloerData X (dualClasses D.tori)}
  {b : TwistedFloerData X' (dualClasses D.symm.tori)}

variable (D a b) in
/-- The identification of the complements of the links and the tori. -/
def bifoldMap : OpenPartialHomeomorph (Bifold b.atlas) (Bifold a.atlas) :=
  D.symm.complements.restrOpen X'.linkᶜ X'.isClosed_link.isOpen_compl

/-- The components of fields which are carried by an excision. -/
theorem IsTransported.exists_fieldValue_eq (h : D.IsTransported a b)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (hB : ∀ i, Convex ℝ (b.atlas.domain i))
    {y : Bifold b.atlas} {e : OpenPartialHomeomorph (Over b.atlas) (Over a.atlas)}
    (he : IsLift (I := 𝓘(ℝ, Coord 3)) (I' := 𝓘(ℝ, Coord 3)) (bifoldMap D a b) y e) :
    ∃ s > (0 : ℝ), fieldValue hA a.field (bifoldMap D a b y) = s • fieldValue hB b.field y ᵥ*
      (metricFrame b.metric b.bifold.isOriented hB).cover.derivMatrix
        (metricFrame a.metric a.bifold.isOriented hA).cover e (lift y) := by
  set T := (metricFrame a.metric a.bifold.isOriented hA).cover
  set T' := (metricFrame b.metric b.bifold.isOriented hB).cover
  set C := T'.derivMatrix T e (lift y)
  set c := bifoldMap D a b
  obtain ⟨hy, hy'⟩ : y ∈ c.source := he.mem_source
  have hr' : (lift y : Over b.atlas) ∈ (regular : Set (Over b.atlas)) :=
    (lift_mem_regular_iff_notMem y).2 hy'
  have hr : (lift (c y) : Over a.atlas) ∈ (regular : Set (Over a.atlas)) :=
    he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hr'
  let P : Coord 3 →L[ℝ] Coord 3 :=
    mfderiv (𝓡 3) (𝓡 3) (proj : Over a.atlas → Bifold a.atlas) (lift (c y))
  let P' : Coord 3 →L[ℝ] Coord 3 :=
    mfderiv (𝓡 3) (𝓡 3) (proj : Over b.atlas → Bifold b.atlas) (lift y)
  let L : Coord 3 →L[ℝ] Coord 3 := mfderiv (𝓡 3) (𝓡 3) e (lift y)
  let Q : Coord 3 →L[ℝ] Coord 3 := mfderiv (𝓡 3) (𝓡 3) D.uncut y
  let S : Coord 3 →L[ℝ] Coord 3 := mfderiv (𝓡 3) (𝓡 3) D.cut (D.uncut y)
  have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ D.uncut y :=
    D.contMDiffOn_uncut.contMDiffAt (D.symm.complements.open_source.mem_nhds hy)
  have hp : D.uncut y ∈ D.toriᶜ := D.mapsTo_uncut hy
  have h1 (v : Coord 3) : P (L v) = Q (P' v) := by
    have h7 : (proj ∘ e : Over b.atlas → Bifold a.atlas) =ᶠ[𝓝 (lift y)] D.uncut ∘ proj :=
      Filter.eventually_of_mem (e.open_source.mem_nhds he.lift_mem_source) fun z hz =>
        he.proj_apply hz
    have h8 := mfderiv_comp_of_eq (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) (x := lift y)
      ((isLocalDiffeomorphAt_proj hr).mdifferentiableAt (by simp))
      ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)) he.apply_lift
    have h9 := mfderiv_comp_of_eq (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) (x := lift y)
      (hd.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_proj hr').mdifferentiableAt (by simp)) (proj_lift y)
    refine (congrArg (fun z => (mfderiv (𝓡 3) (𝓡 3) (proj : Over a.atlas → Bifold a.atlas) z :
      Coord 3 →L[ℝ] Coord 3) (L v)) he.apply_lift).symm.trans (Eq.trans ?_ (congrArg (fun z =>
        (mfderiv (𝓡 3) (𝓡 3) D.uncut z : Coord 3 →L[ℝ] Coord 3) (P' v))
          (proj_lift (I := 𝓘(ℝ, Coord 3)) y)))
    exact congrArg (fun B : Coord 3 →L[ℝ] Coord 3 => B v) (h8.symm.trans (h7.mfderiv_eq.trans h9))
  have h2 (v : Coord 3) : Q (S v) = v := by
    have h7 : D.uncut ∘ D.cut =ᶠ[𝓝 (D.uncut y)] id :=
      Filter.eventually_of_mem (D.complements.open_source.mem_nhds hp) D.uncut_cut
    have h8 := mfderiv_comp_of_eq (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) (x := D.uncut y)
      (hd.mdifferentiableAt (by simp)) ((D.contMDiffOn_cut.contMDiffAt
        (D.complements.open_source.mem_nhds hp)).mdifferentiableAt (by simp)) (D.cut_uncut y hy)
    refine (congrArg (fun z => (mfderiv (𝓡 3) (𝓡 3) D.uncut z : Coord 3 →L[ℝ] Coord 3) (S v))
      (D.cut_uncut y hy)).symm.trans ?_
    exact congrArg (fun B : Coord 3 →L[ℝ] Coord 3 => B v)
      (h8.symm.trans (h7.mfderiv_eq.trans mfderiv_id))
  obtain ⟨s, hs, h3⟩ : ∃ s > (0 : ℝ),
      S (P (∑ j, fieldValue hA a.field (c y) j • T.frame j (lift (c y)))) =
        s • P' (∑ j, fieldValue hB b.field y j • T'.frame j (lift y)) := by
    have h7 := h _ _ (Over.coord_mem (lift (c y) : Over a.atlas)) _ _
      (Over.coord_mem (lift y : Over b.atlas))
    rw [chart_coord, chart_coord, proj_lift, proj_lift] at h7
    obtain ⟨s, hs, h8⟩ := h7 hp ((lift_mem_regular_iff_notMem (c y)).1 hr) (D.cut_uncut y hy).symm
    exact ⟨s, hs, (congrArg S (mfderiv_proj_field a.bifold.isOriented hA a.field hr)).trans
      (h8.trans (congrArg (fun v : Coord 3 => s • v)
        (mfderiv_proj_field b.bifold.isOriented hB b.field hr').symm))⟩
  have h4 : L (∑ j, fieldValue hB b.field y j • T'.frame j (lift y)) =
      ∑ j, (fieldValue hB b.field y ᵥ* C) j • T.frame j (lift (c y)) := by
    have h7 (i : Fin 3) : L (T'.frame i (lift y)) = ∑ j, C i j • T.frame j (lift (c y)) :=
      he.apply_lift ▸ FurtherProofs.InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T' T e _ i
    exact (map_sum L _ _).trans ((Finset.sum_congr rfl fun i _ => (map_smul L _ _).trans
      (congrArg _ (h7 i))).trans (FurtherProofs.InstantonKnot.sum_mul_smul
        (fun _ => fieldValue hB b.field y) C (fun j => T.frame j (lift (c y))) 0).symm)
  have h5 : Function.Injective P :=
    ((isLocalDiffeomorphAt_proj hr).mfderivToContinuousLinearEquiv (by simp)).injective
  have h6 : ∑ j, fieldValue hA a.field (c y) j • T.frame j (lift (c y)) =
      ∑ j, (s • fieldValue hB b.field y ᵥ* C) j • T.frame j (lift (c y)) := by
    refine h5 ((h2 _).symm.trans ((congrArg Q h3).trans ((map_smul Q s _).trans ?_)))
    refine (congrArg (s • ·) ((h1 _).symm.trans (congrArg P h4))).trans ((map_smul P s _).symm.trans
      (congrArg P ?_))
    exact (Finset.smul_sum (r := s) (s := Finset.univ)
      (f := fun j => ((fieldValue hB b.field y ᵥ* C) j • T.frame j (lift (c y)) : Coord 3))).trans
        (Finset.sum_congr rfl fun j _ => smul_smul s _ _)
  exact ⟨s, hs, congrFun (T.eq_of_sum_smul_frame_eq (A := fun _ => fieldValue hA a.field (c y))
    (B := fun _ => s • fieldValue hB b.field y ᵥ* C) fun _ => h6) 0⟩

/-- The identification keeps the orientation. -/
theorem isPositive_bifoldMap (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    (hB : ∀ i, Convex ℝ (b.atlas.domain i)) :
    (metricFrame b.metric b.bifold.isOriented hB).IsPositive
      (metricFrame a.metric a.bifold.isOriented hA) (bifoldMap D a b) := by
  refine (b.bifold.isOver_metricFrame b.metric hB).isPositive_of_isLift
    (a.bifold.isOver_metricFrame a.metric hA)
    (fun y hy => (isLocalDiffeomorphAt_proj hy).mdifferentiableAt (by simp))
    (fun y hy => (isLocalDiffeomorphAt_proj hy).mdifferentiableAt (by simp))
    (fun y _ hy => ⟨(D.contMDiffOn_uncut.contMDiffAt (D.symm.complements.open_source.mem_nhds
      hy.1)).mdifferentiableAt (by simp), D.preserves_uncut _ hy.1⟩) fun y hy => ?_
  set c := bifoldMap D a b
  have hr' {z : Bifold b.atlas} (hz : z ∈ c.source) :
      (lift z : Over b.atlas) ∈ (regular : Set (Over b.atlas)) :=
    (lift_mem_regular_iff_notMem z).2 hz.2
  have hr {z : Bifold b.atlas} (hz : z ∈ c.source) :
      (lift (c z) : Over a.atlas) ∈ (regular : Set (Over a.atlas)) :=
    (lift_mem_regular_iff_notMem _).2 fun h =>
      hz.2 (D.image_link ▸ ⟨_, h, D.cut_uncut _ hz.1⟩)
  obtain ⟨Φ, hΦ, hΦ'⟩ := isLocalDiffeomorphAt_proj (hr hy)
  have h1 : c y ∈ Φ.target := (hΦ' hΦ).symm.trans (proj_lift (c y)) ▸ Φ.map_source hΦ
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c y :=
    ⟨⟨c.toPartialEquiv, c.open_source, c.open_target, D.contMDiffOn_uncut.mono inter_subset_left,
      D.contMDiffOn_cut.mono fun z hz => hz.1⟩, hy, fun _ _ => rfl⟩
  have h3 := (isLocalDiffeomorphAt_proj (hr' hy)).contMDiffAt.continuousAt
  have hy' : proj (lift y : Over b.atlas) = y := proj_lift y
  refine OrbifoldSpace.exists_isLift hy (φ := Φ.symm ∘ c ∘ proj)
    ((isLocalDiffeomorphAt_proj (hr' hy)).comp _ _ ((hy'.symm ▸ h2).comp _ _
      ⟨Φ.symm, hy'.symm ▸ h1, fun _ _ => rfl⟩)) ?_
  filter_upwards [h3.eventually_mem (hy'.symm ▸ c.open_source.mem_nhds hy),
    h3.eventually (hy'.symm ▸ (c.continuousAt hy).eventually_mem (Φ.open_target.mem_nhds h1))]
    with z hz hz'
  have h4 : proj (Φ.symm (c (proj z))) = c (proj z) :=
    (hΦ' (Φ.map_target hz')).trans (Φ.right_inv hz')
  exact ⟨h4, iff_of_true (lift_mem_regular_iff.1 (h4 ▸ hr hz)) (lift_mem_regular_iff.1 (hr' hz))⟩

/-- **Fields which are carried by an excision** have the same two-forms on the cylinders, up to
positive factors.  The time may be changed, too. -/
theorem IsTransported.exists_isPulledBackAt (h : D.IsTransported a b)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (hB : ∀ i, Convex ℝ (b.atlas.domain i))
    {τ : OpenPartialHomeomorph ℝ ℝ} (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) (h0 : ∀ t ∈ τ.source, 0 < deriv τ t)
    {q : ℝ × Bifold b.atlas} (hq : q.1 ∈ τ.source) (hqX : (q.2 : X'.Y) ∉ X'.link ∪ D.symm.tori) :
    ∃ k : OpenPartialHomeomorph (ℝ × Bifold b.atlas) (ℝ × Bifold a.atlas), q ∈ k.source ∧
      (∀ p ∈ k.source, k p = (τ p.1, D.uncut p.2)) ∧
      (metricFrame b.metric b.bifold.isOriented hB).cylinder.IsPositive
        (metricFrame a.metric a.bifold.isOriented hA).cylinder k ∧
      IsPulledBackAt (metricFrame b.metric b.bifold.isOriented hB).cylinder
        (metricFrame a.metric a.bifold.isOriented hA).cylinder k (fieldDual hA a.field) q
          (fieldDual hB b.field q) := by
  have hc := isPositive_bifoldMap (D := D) (a := a) (b := b) hA hB
  have hqc : q.2 ∈ (bifoldMap D a b).source := ⟨fun h => hqX (.inr h), fun h => hqX (.inl h)⟩
  obtain ⟨e, he, -⟩ := hc q.2 hqc
  obtain ⟨s, hs, h3⟩ := h.exists_fieldValue_eq hA hB he
  refine ⟨τ.prod (bifoldMap D a b), ⟨hq, hqc⟩, fun p _ => rfl, hc.prod hτ hτ' h0, _,
    he.prod hτ hτ' hq, _, mul_pos hs (hc.det_pos he he.lift_mem_source), ?_⟩
  set T := (metricFrame a.metric a.bifold.isOriented hA).cover
  set T' := (metricFrame b.metric b.bifold.isOriented hB).cover
  set C := T'.derivMatrix T e (lift q.2)
  have h1 : T'.cylinder.derivMatrix T.cylinder (τ.prod e) (q.1, lift q.2) =
      cylinderTurn C * Matrix.diagonal (Fin.cons (deriv τ q.1) 1) :=
    FurtherProofs.InstantonKnot.MetricFrame.derivMatrix_cylinder T' T (p := (q.1, lift q.2))
      ((hτ.contDiffAt (τ.open_source.mem_nhds hq)).differentiableAt (by simp))
      ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp))
  have h2 := dualForm_vecMul C s (deriv τ q.1) (-fieldValue hB b.field q.2)
  rw [Matrix.neg_vecMul, smul_neg, ← h3, ← h1] at h2
  exact h2.symm

end FarTopology.Excision.TorusExcision
