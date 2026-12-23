/-
The product cobordism of a web as a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ModelSymmetry
import Canon.Lemmas.FurtherProofs.Webs.EndGroups
import Canon.Lemmas.FurtherProofs.Webs.ProductCobordism
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The product cobordism as a cylinder

The product cobordism of a web is an orbifold with cylindrical ends, which begin before the time `0`
and after the time `1`.  After a change of the times it is the cylinder over the slice.

## Main result

* `InstantonWeb.FloerData.exists_isEquivalence_cylinder`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter GaugeAnalysis.WebProductCylinder FurtherProofs.Orbifold
  FurtherProofs.Orbifold.Official
open InstantonWeb.CylinderModel (window)
open FurtherProofs.InstantonKnot (changeTime)
open FurtherProofs.InstantonKnot.Official (quaternionTurn quaternionTurn_mul)
open FurtherProofs.Orbifold.OrbifoldSpace (base isLift_changeTime lift proj proj_lift regular)

noncomputable section

namespace InstantonWeb

/-- A change of the times which moves the ends of the product to those of the cylinder. -/
private theorem exists_times {δ : ℝ} (hδ : 0 < δ) : ∃ f : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ f ∧
    ContDiff ℝ ∞ f.symm ∧ (∀ t ≤ -δ, f t = t + (δ - 1)) ∧ ∀ t, 1 + δ ≤ t → f t = t + -δ := by
  have hd (c t : ℝ) : deriv (fun t => t + c) t = 1 := by rw [deriv_add_const, deriv_id'']
  obtain ⟨f, hf, hp, hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun t => t + (δ - 1)) (g := fun t => t + -δ) (by fun_prop) (by fun_prop)
    (fun t => (hd _ t).symm ▸ one_pos) (fun t => (hd _ t).symm ▸ one_pos) (a := -δ) (b := 1 + δ)
    (by linarith) (by linarith)
  have hs : Function.Surjective f := hf.continuous.surjective
    ((tendsto_atTop_add_const_right _ (-δ) tendsto_id).congr'
      ((eventually_ge_atTop _).mono fun t ht => (hr t ht).symm))
    ((tendsto_atBot_add_const_right _ (δ - 1) tendsto_id).congr'
      ((eventually_le_atBot _).mono fun t ht => (hl t ht).symm))
  exact ⟨((strictMono_of_deriv_pos hp).orderIsoOfSurjective f hs).toHomeomorph, hf,
    Homeomorph.contDiff_symm_deriv _ (fun t => (hp t).ne')
      (fun t => (hf.differentiable (by simp) t).hasDerivAt) hf, hl, hr⟩

/-- A change of the times of a cylinder is covered by the identity. -/
private theorem isCovered_changeTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] {n : ℕ}
    {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) {f : ℝ ≃ₜ ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f.symm) :
    F.cylinder.IsCovered F.cylinder (changeTime N f) fun _ => .refl ℝ V := fun p _ =>
  ⟨_, fun _ => .refl ℝ V, isLift_changeTime hf hf' p, fun k l q _ =>
    F.cover.isIdentification_refl.isCovered.prod f.toOpenPartialHomeomorph k l q
      ⟨mem_univ _, mem_univ _⟩, fun _ _ => rfl⟩

/-- The fibres over the product with the line are turned in the same way in all windows of time. -/
private theorem pieceTurn_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [LindelofSpace M] [T2Space M] [LindelofSpace (ℝ × M)] {S : Set M}
    {A : BifoldAtlas 3 I M S} (P : BifoldBundle A) {o : Option Bool} {t : ℝ} (ht : t ∈ window o)
    {y : Bifold A} (hy : y ∉ S) : pieceTurn (A' := A) (bundle P) (fun i => (o, i)) (t, y) =
      pieceTurn (A' := A) (bundle P) (fun i => (none, i)) (t, y) := by
  set z : Over A := lift y
  have hz : A.IsRegularPoint z.index z.coord :=
    ⟨z.coord_mem, mem_regular_iff.1 ((lift_mem_regular_iff_notMem y).2 hy)⟩
  set u := chosen (A := atlas A) (none, z.index) (timeCons t z.coord)
  have h1 {o} (ht : t ∈ window o) := transition_eq (y := u) (P := bundle P)
    (isRegularPoint_join (p := (o, z.index)) ht hz) (proj_lift _)
  have h2 := congrArg (star (Official.rotation (bundle P) (base u) (lift (proj u))) * ·)
    ((h1 ht).symm.trans (h1 (o := none) (mem_univ t)))
  simp only [← mul_assoc, (isRotation_rotation_base (bundle P) u).1, one_mul] at h2
  exact congrArg quaternionTurn h2

namespace FloerData

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] {S U w : Set M} {a : FloerData (𝓡 3) S U w}
  {l r : CollarPerturbation a.atlas U w} {ha : ∀ i, Convex ℝ (a.atlas.domain i)}
  {α : MarkedConnection a.atlas U w}

local instance : BorelSpace M := ⟨rfl⟩

/-- **The models of the product cobordism** are equivalent to the cylinder over the slice. -/
theorem exists_isEquivalence_cylinder
    {hα : (a.product l r).left.IsAsymptotic (marked α) α (Iic (-1))}
    {hβ : (a.product l r).right.IsAsymptotic (marked α) α (Ici 2)}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions} {δ : ℝ} (hδ : 0 < δ)
    {hX : ∀ i, Convex ℝ ((a.product l r).atlas.domain i)}
    (m : ((a.product l r).bifoldEnds ha ha hα hβ).Model (a.product l r).isOriented hX
      ((a.product l r).sliceTerm ha ha T T) δ) :
    ∃ (W : ((markedSlice a.metric a.isOriented ha α).datum T).bundle.cylinder.Ends (fun e =>
        ((a.product l r).slices ha ha α α e).datum ((a.product l r).sliceTerm ha ha T T e))
        (Sum.elim (fun _ => -1) fun _ => 1))
      (j : OpenPartialHomeomorph (Bifold (a.product l r).atlas)
        (ℝ × (markedSlice a.metric a.isOriented ha α).Slice)) (V : _ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      W.IsReindexed ((markedSlice a.metric a.isOriented ha α).datum T).cylinder (.refl _) ∧
      (∀ e t y, 0 < Sum.elim (fun _ => -1) (fun _ => 1) e * t →
        j ((m.ends.endAt e).map (t, y)) = (W.endAt e).map (t, y)) ∧
      m.bundle.IsEquivalence ((markedSlice a.metric a.isOriented ha α).datum T).bundle.cylinder j V
        {x | m.ends.time x ≤ 0} := by
  obtain ⟨W, hW⟩ := ((markedSlice a.metric a.isOriented ha α).datum T).cylinder.exists_isReindexed
    (N' := fun e => ((a.product l r).slices ha ha α α e).datum
      ((a.product l r).sliceTerm ha ha T T e))
    (ε' := Sum.elim (fun _ => -1) fun _ => 1) (.refl _) (by rintro (i | i) <;> rfl) fun _ => rfl
  obtain ⟨f, hf, hf', hl, hr⟩ := exists_times hδ
  have hp : IsPiece (a.product l r).metric a.metric univ id fun i => (none, i) :=
    (productEnd a.metric none).isPiece isOpen_univ
  have hp' (x : ℝ × M) : hp.map.symm x = x := hp.map.left_inv (x := x) ⟨mem_univ _, mem_univ _⟩
  have h1 := (m.isBundleMap.isCovered.trans (hp.isCovered
    (isAsymptotic_marked (g := a.metric) none Subset.rfl).1 (a.product l r).isOriented hX
      a.isOriented ha m.isConnection α.isConnection).symm).trans (isCovered_changeTime _ hf hf')
  simp only [OpenPartialHomeomorph.refl_trans] at h1
  have h2 : ∀ e t y, 0 < Sum.elim (fun _ => -1) (fun _ => 1) e * t →
      hp.map.symm.trans (changeTime (Bifold a.atlas) f) ((m.ends.endAt e).map (t, y)) =
        (W.endAt e).map (t, y) := by
    rintro (i | i) t y ht
    · have ht' : 0 < -1 * t := ht
      rw [eq_of_heq (hW.endAt_heq (.inl i))]
      refine (congrArg (changeTime (Bifold a.atlas) f) ((hp' _).trans
        (m.map_eq (.inl i) (t, y) ht))).trans (Prod.ext ((hl _ ?_).trans ?_) rfl)
      · show t + -1 * (0 + δ) ≤ -δ
        linarith
      · show t + -1 * (0 + δ) + (δ - 1) = t + -1
        ring
    · have ht' : 0 < 1 * t := ht
      rw [eq_of_heq (hW.endAt_heq (.inr i))]
      refine (congrArg (changeTime (Bifold a.atlas) f) ((hp' _).trans
        (m.map_eq (.inr i) (t, y) ht))).trans (Prod.ext ((hr _ ?_).trans ?_) rfl)
      · show 1 + δ ≤ t + 1 * (1 + δ)
        linarith
      · show t + 1 * (1 + δ) + -δ = t + 1
        ring
  have : PreconnectedSpace (Bifold (a.product l r).atlas) :=
    inferInstanceAs (PreconnectedSpace (ℝ × M))
  refine ⟨W, _, (m.ends.exists_isEquivalence W
    (j := hp.map.symm.trans (changeTime (Bifold a.atlas) f))
    (eq_univ_of_forall fun x => ⟨hp.map.map_source (x := x) ⟨mem_univ _, mem_univ _⟩, mem_univ _⟩)
    (eq_univ_of_forall fun x => ⟨mem_univ _, mem_univ _, mem_univ _⟩) h1 (fun x p q => ?_) h2
    (fun e t y ht hr => ?_) ?_).imp fun V hV => ⟨hW, h2, hV⟩⟩
  · refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    simp [m.isBundleMap.map_mul, pieceTurn, quaternionTurn_mul]
  · -- at the regular points of the ends the isomorphism is the identity
    have h3 {o : Option Bool} {s : ℝ} {y : Bifold a.atlas} {x : Bifold (a.product l r).atlas}
        (hx : x = (s, y)) (hs : s ∈ window o) (hr : lift x ∈ (regular : Set (Over _)))
        (hm : y ∉ S → m.turn x = pieceTurn (marked α).bundle (fun i => (o, i)) (s, y)) :
        m.turn x = pieceTurn (marked α).bundle (fun i => (none, i)) (hp.map.symm x) := by
      subst hx
      have hy : y ∉ S := fun hy =>
        (lift_mem_regular_iff_notMem (A := (a.product l r).atlas) (s, y)).1 hr ⟨mem_univ _, hy⟩
      exact (hm hy).trans ((pieceTurn_eq α.bundle hs hy).trans (congrArg _ (hp' (s, y)).symm))
    refine LinearIsometryEquiv.ext fun v => (LinearIsometryEquiv.symm_apply_eq _).2
      (congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L v) ?_)
    rcases e with i | i
    · have ht' : 0 < -1 * t := ht
      refine h3 (o := some false) (m.map_eq (.inl i) (t, y) ht) ?_ hr (m.turn_map ht ?_)
      · show t + -1 * (0 + δ) < 0
        linarith
      · show 0 < -1 * (t + -1 * (0 + δ))
        linarith
    · have ht' : 0 < 1 * t := ht
      refine h3 (o := some true) (m.map_eq (.inr i) (t, y) ht) ?_ hr (m.turn_map ht ?_)
      · show 1 < t + 1 * (1 + δ)
        linarith
      · show 1 < 1 * (t + 1 * (1 + δ))
        linarith
  · obtain ⟨y⟩ : Nonempty M := inferInstance
    have h3 : (0 : ℝ) < 1 * 1 := by norm_num
    exact ⟨_, h3.trans_eq (m.ends.isEndSystem.apply_map (.inr 0) (1, y)
      (((m.ends.endAt (.inr 0)).mem_source_map (1, y)).2 h3)).symm⟩

end FloerData

end InstantonWeb
