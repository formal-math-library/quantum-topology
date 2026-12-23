/-
Bundles over one bifold in the charts of two atlases.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionAtlas
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ModelSymmetry

/-!
# Two atlases of one bifold

Let a bundle be given in the charts of two atlases of one bifold.  Then the bundles of quaternion
algebras over the two orbifolds are isomorphic.  For bifolds of dimension four with cylindrical ends
the orbifolds with their ends are equivalent.  If the two atlases only agree over an open set, the
bundles are isomorphic over this set.

## Main definition

* `FurtherProofs.Orbifold.Official.identity A' A`: the identity between the orbifolds.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isLift_identity`: the identity lifts near each point.
* `FurtherProofs.Orbifold.Official.exists_isCovered_restrOpen`: the isomorphism of the bundles.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isCovered_restrOpen`: models.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isEquivalence`: the equivalence.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open GaugeAnalysis (isRegularPoint_of_chart_eq)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn quaternionTurn
  quaternionTurn_mul quaternionTurn_mul_apply quaternionTurn_spinValue_of_mul)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- The same space as a bifold with two atlases. -/
def identity (A' A : BifoldAtlas n I M S) : OpenPartialHomeomorph (Bifold A') (Bifold A) :=
  OpenPartialHomeomorph.refl M

private theorem restrOpen_univ (A A' : BifoldAtlas n I M S) :
    (identity A' A).restrOpen univ isOpen_univ = identity A' A :=
  OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (inter_univ _)

variable [LindelofSpace M] [T2Space M] {A A' B : BifoldAtlas n I M S}

private theorem chart_lift (x : Bifold A) :
    A.chart (Over.index (lift x : Over A)) (Over.coord (lift x : Over A)) = x :=
  (chart_coord _).trans (proj_lift x)

private theorem isRegularPoint_of_mem {y : Over A} (hy : y ∈ regular) :
    A.IsRegularPoint y.index y.coord := ⟨y.coord_mem, mem_regular_iff.1 hy⟩

variable {O : Set M} {f : A.Index → B.Index} {f' : A'.Index → B.Index}

omit [LindelofSpace M] [T2Space M] in
private theorem mem_domain_iff (hf : A.IsPart B f O) {i : A.Index} {z : Coord n}
    (hz : A.chart i z ∈ O) : z ∈ B.domain (f i) ↔ z ∈ A.domain i := by
  simpa [hz] using Set.ext_iff.1 (hf.domain_inter_eq i) z

omit [LindelofSpace M] [T2Space M] in
/-- The regular points over `O` are regular points of the larger atlas. -/
private theorem isRegularPoint_of_isPart (hf : A.IsPart B f O) {i : A.Index} {z : Coord n}
    (h : A.IsRegularPoint i z) {x : M} (hzx : A.chart i z = x) (hx : x ∈ O) :
    B.IsRegularPoint (f i) z ∧ B.chart (f i) z = x :=
  ⟨⟨(mem_domain_iff hf (hzx ▸ hx)).2 h.1, hf.axes_eq i ▸ h.2⟩,
    (congrFun (hf.chart_eq i) z).trans hzx⟩

variable (hf : A.IsPart B f O) (hf' : A'.IsPart B f' O) (hO : IsOpen O)
include hf hf' hO

/-- The chosen points over a point of `O` in the two atlases correspond under a change of charts. -/
private theorem exists_isLift_chosen {x : Bifold A'} (hx : x ∈ O) :
    ∃ V ψ, B.IsLift (f' (Over.index (lift x : Over A')).1)
      (f (Over.index (lift (identity A' A x) : Over A)).1) V ψ ∧
        V ⊆ A'.chart (Over.index (lift x : Over A')).1 ⁻¹' O ∧ Over.coord (lift x : Over A') ∈ V ∧
          ψ (Over.coord (lift x : Over A')) = Over.coord (lift (identity A' A x) : Over A) := by
  have h1 := chart_lift x
  have h2 := chart_lift (identity A' A x)
  have h3 : A'.chart (Over.index (lift x : Over A')) (Over.coord (lift x : Over A')) ∈ O :=
    h1.symm ▸ hx
  obtain ⟨V, ψ, hV, hxV, hd, hψ, hm, hs, hc⟩ := B.exists_lift
    (f' (Over.index (lift x : Over A')).1) (f (Over.index (lift (identity A' A x) : Over A)).1)
      _ ((mem_domain_iff hf' h3).2 (Over.coord_mem (lift x : Over A'))) _
        ((mem_domain_iff hf (h2.symm ▸ hx)).2 (Over.coord_mem (lift (identity A' A x) : Over A)))
          (by rw [hf.chart_eq, hf'.chart_eq]; exact h1.trans h2.symm)
  refine ⟨V ∩ A'.chart _ ⁻¹' O, ψ, ⟨?_, inter_subset_left.trans hd, fun _ h => hm h.1,
    hs.mono inter_subset_left, fun r h => hc r h.1⟩, inter_subset_right, ⟨hxV, h3⟩, hψ⟩
  exact ((hf'.chart_eq _ ▸ B.continuousOn_chart _).mono hd).isOpen_inter_preimage hV hO

/-- The change of charts is a lift of the identity. -/
private theorem exists_isLift_of_isLift {x : Bifold A'} {V : Set (Coord n)} {ψ : Coord n → Coord n}
    (hψ : B.IsLift (f' (Over.index (lift x : Over A')).1)
      (f (Over.index (lift (identity A' A x) : Over A)).1) V ψ)
    (hVO : V ⊆ A'.chart (Over.index (lift x : Over A')).1 ⁻¹' O)
    (hx : Over.coord (lift x : Over A') ∈ V)
    (hψx : ψ (Over.coord (lift x : Over A')) = Over.coord (lift (identity A' A x) : Over A)) :
    ∃ e : OpenPartialHomeomorph (Over A') (Over A), OrbifoldSpace.IsLift (I' := 𝓘(ℝ, Coord n))
      (I := 𝓘(ℝ, Coord n)) ((identity A' A).restrOpen O hO) x e ∧ ∀ y ∈ e.source,
        Over.index y = Over.index (lift x : Over A') ∧ Over.coord y ∈ V ∧
          ψ (Over.coord y) ∈ A.domain (Over.index (lift (identity A' A x) : Over A)) ∧
            e y = Over.mk (Over.index (lift (identity A' A x) : Over A)) (ψ (Over.coord y)) := by
  obtain ⟨θ, hxθ, hθV, -, rfl, hθ⟩ := exists_localInverse hψ hx
  set i' := Over.index (lift x : Over A') with hi'
  set i := Over.index (lift (identity A' A x) : Over A) with hi
  let e : OpenPartialHomeomorph (Over A') (Over A) :=
    (Over.diffeomorph A' i').toOpenPartialHomeomorph.symm.trans
      (θ.trans (Over.diffeomorph A i).toOpenPartialHomeomorph)
  have he (y : Over A') : e y = Over.mk i (θ (Over.coord y)) := rfl
  have hs {y : Over A'} (hy : y ∈ e.source) : Over.index y = i' ∧ Over.coord y ∈ θ.source :=
    ⟨hy.1, hy.2.1⟩
  have hd {y : Over A'} (hy : y ∈ e.source) : θ (Over.coord y) ∈ A.domain i := hy.2.2
  have hc {y : Over A'} (hy : y ∈ e.source) : A'.chart i' (Over.coord y) = proj y := by
    rw [← chart_coord, (hs hy).1]
  have hxi : θ (Over.coord (lift x : Over A')) ∈ A.domain i :=
    hψx ▸ Over.coord_mem (lift (identity A' A x) : Over A)
  refine ⟨e, ⟨?_, ?_, ⟨hi'.symm, hxθ, hxi⟩, ?_, fun {y} hy => ⟨mem_univ _, ?_⟩,
    fun {y} hy => ?_, fun {y} hy => ?_⟩, fun y hy => ⟨(hs hy).1, hθV (hs hy).2, hd hy, he y⟩⟩
  · exact (Over.contMDiffOn_mk i).comp ((hψ.2.2.2.1.mono hθV).contMDiffOn.comp
      Over.contMDiff_coord.contMDiffOn fun y hy => (hs hy).2) fun y hy => hd hy
  · exact (Over.contMDiffOn_mk i').comp (hθ.contMDiffOn.comp Over.contMDiff_coord.contMDiffOn
      fun y hy => hy.1.2) fun y hy => hy.2
  · rw [he, hψx, hi, Over.mk_coord]
    rfl
  · exact hc hy ▸ hVO (hθV (hs hy).2)
  · rw [he]
    refine (proj_mk (hd hy)).trans (.trans ?_ (hc hy))
    rw [← hf.chart_eq, ← hf'.chart_eq]
    exact hψ.2.2.2.2 _ (hθV (hs hy).2)
  · rw [he, mem_regular_iff, Over.index_mk, Over.coord_mk (hd hy), mem_regular_iff, (hs hy).1,
      ← hf.axes_eq, ← hf'.axes_eq]
    exact isFree_iff_of_isLift hψ (hθV (hs hy).2)

/-- **The identity between the orbifolds** lifts near each point of `O`. -/
theorem exists_isLift_restrOpen {x : Bifold A'} (hx : x ∈ O) :
    ∃ e, OrbifoldSpace.IsLift (I' := 𝓘(ℝ, Coord n)) (I := 𝓘(ℝ, Coord n))
      ((identity A' A).restrOpen O hO) x e := by
  obtain ⟨V, ψ, hl, hVO, hV, hψ⟩ := exists_isLift_chosen hf hf' hO hx
  exact (exists_isLift_of_isLift hf hf' hO hl hVO hV hψ).imp fun _ => And.left

omit hf hf' hO in
/-- **The identity between the orbifolds** lifts near each point. -/
theorem exists_isLift_identity (h : A.HasLifts A') (h' : A'.HasLifts A) (x : Bifold A') :
    ∃ e, OrbifoldSpace.IsLift (I' := 𝓘(ℝ, Coord n)) (I := 𝓘(ℝ, Coord n)) (identity A' A) x e :=
  restrOpen_univ A A' ▸ exists_isLift_restrOpen (BifoldAtlas.isPart_inl h h')
    (BifoldAtlas.isPart_inr h h') isOpen_univ (mem_univ x)

/-- **Bundles in the charts of two atlases** which over `O` are parts of one bundle `R` are
isomorphic there. -/
theorem exists_isCovered_restrOpen {R : BifoldBundle B} {P : BifoldBundle A} {P' : BifoldBundle A'}
    (hP : P.IsPart R f) (hP' : P'.IsPart R f') (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (g' : BifoldMetric A') (ho' : A'.IsOriented)
    (hA' : ∀ i, Convex ℝ (A'.domain i)) {C : FrameOneForm A} (hC : P.IsConnection C)
    {C' : FrameOneForm A'} (hC' : P'.IsConnection C') : ∃ U : Bifold A' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (quaternionBundle g' ho' hA' hC').toMetricBundle.IsCovered
      (quaternionBundle g ho hA hC).toMetricBundle ((identity A' A).restrOpen O hO) U ∧
    (∀ x p q, U x (p * q) = U x p * U x q) ∧
    ∀ x : Bifold A', x ∈ O → lift x ∈ (regular : Set (Over A')) → U x =
      quaternionTurn (R.transition (f' (Over.index (lift x : Over A')).1)
        (f (Over.index (lift (identity A' A x) : Over A)).1) (Over.coord (lift x : Over A'))
          (Over.coord (lift (identity A' A x) : Over A))) := by
  -- the change of frames between the chosen points
  have h1 (x : Bifold A') : ∃ T : End3, x ∈ O → ∃ V ψ r, IsFrameChange R
      (f' (Over.index (lift x : Over A')).1) (f (Over.index (lift (identity A' A x) : Over A)).1)
        V ψ r ∧ V ⊆ A'.chart (Over.index (lift x : Over A')).1 ⁻¹' O ∧
          Over.coord (lift x : Over A') ∈ V ∧
            ψ (Over.coord (lift x : Over A')) = Over.coord (lift (identity A' A x) : Over A) ∧
              r (Over.coord (lift x : Over A')) = T := by
    by_cases hx : x ∈ O
    · obtain ⟨V, ψ, hl, hVO, hV, hψ⟩ := exists_isLift_chosen hf hf' hO hx
      obtain ⟨r, hr⟩ := exists_isFrameChange R hl
      exact ⟨_, fun _ => ⟨V, ψ, r, hr, hVO, hV, hψ, rfl⟩⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  choose T hT using h1
  have hTr {x : Bifold A'} (hx : x ∈ O) (hxr : lift x ∈ (regular : Set (Over A'))) :
      T x = R.transition (f' (Over.index (lift x : Over A')).1)
        (f (Over.index (lift (identity A' A x) : Over A)).1) (Over.coord (lift x : Over A'))
          (Over.coord (lift (identity A' A x) : Over A)) := by
    obtain ⟨V, ψ, r, hr, -, hV, hψ, h1⟩ := hT x hx
    rw [← h1, hr.apply_eq hV (hf'.axes_eq _ ▸ mem_regular_iff.1 hxr), hψ]
  refine ⟨fun x => quaternionTurn (T x), fun m hm => ?_, fun _ => quaternionTurn_mul _,
    fun x hx hxr => congrArg _ (hTr hx hxr)⟩
  obtain ⟨V, ψ, r, hr, hVO, hV, hψ, hm'⟩ := hT m hm.2
  obtain ⟨e, he, hq⟩ := exists_isLift_of_isLift hf hf' hO hr.isLift hVO hV hψ
  have h1 := (isCovered_over_iff (e := e) (W := fun q => quaternionTurn (r (Over.coord q))) g' hA'
    hC' g hA hC).2 fun q hqe => by
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    refine ((hΛ.contDiffAt.comp _ (hr.contDiffOn.contDiffAt
      (hr.isLift.1.mem_nhds (hq q hqe).2.1))).contMDiffAt.comp q
        Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hqe] with z hz
    exact ContinuousLinearMap.ext fun v => (hΛ' _ (hr.isRotation (hq z hz).2.1) v).symm
  have h2 := ((isCovered_cover g' ho' hA' hC').trans
    (h1.trans ((isCovered_cover g ho hA hC).symm contMDiffOn_id) he.contMDiffOn) contMDiffOn_id)
  refine ⟨e, _, he, fun a b q hqe => h2 a b q ⟨mem_univ _, hqe, mem_univ _⟩, fun {q} hqe hq' =>
    LinearIsometryEquiv.ext fun v => (LinearIsometryEquiv.symm_apply_eq _).2 ?_⟩
  show quaternionTurn (r (Over.coord q)) (quaternionTurn (rotation P' (base q) (lift (proj q))) v) =
    quaternionTurn (rotation P (base (e q)) (lift (proj (e q)))) (quaternionTurn (T (proj q)) v)
  obtain ⟨hqi, hqV, hqd, hqe'⟩ := hq q hqe
  rcases hq' with rfl | hq'
  · rw [show e (lift m) = lift (identity A' A m) from he.apply_lift, proj_lift, proj_lift,
      (isInvariant_overQuaternions g ho hA hC).apply_lift,
      (isInvariant_overQuaternions g' ho' hA' hC').apply_lift, hm']
  -- the four points in the charts
  have h3 := (he.mem_regular_iff hqe).2 hq'
  have h4 : identity A' A (proj q) = proj (e q) := (he.proj_apply hqe).symm
  have hqO : (proj q : Bifold A') ∈ O := (he.proj_mem_source hqe).2
  obtain ⟨r1, c1⟩ := isRegularPoint_of_isPart hf' (isRegularPoint_of_mem hq') (chart_coord q) hqO
  obtain ⟨r2, c2⟩ := isRegularPoint_of_isPart hf'
    (isRegularPoint_of_mem (lift_mem_regular_iff.2 hq')) (chart_lift _) hqO
  obtain ⟨r3, c3⟩ := isRegularPoint_of_isPart hf (isRegularPoint_of_mem h3)
    ((chart_coord _).trans h4.symm) hqO
  obtain ⟨r4, c4⟩ := isRegularPoint_of_isPart hf
    (isRegularPoint_of_mem (lift_mem_regular_iff.2 h3)) ((chart_lift _).trans h4.symm) hqO
  have h5 : r (Over.coord q) = R.transition (f' (Over.index q).1) (f (Over.index (e q)).1)
      (Over.coord q) (Over.coord (e q)) := by
    rw [hr.apply_eq hqV (hqi ▸ r1.2), hqe', Over.index_mk, Over.coord_mk hqd, hqi]
  rw [rotation_base P' hq', rotation_base P h3, h5, hTr hqO (lift_mem_regular_iff.2 hq'), ← hP',
    ← hP, h4, ← quaternionTurn_mul_apply (R.isRotation _ _ _ _ r1 r3 (c1.trans c3.symm))
      (R.isRotation _ _ _ _ r2 r1 (c2.trans c1.symm)), ← quaternionTurn_mul_apply
        (R.isRotation _ _ _ _ r4 r3 (c4.trans c3.symm))
          (R.isRotation _ _ _ _ r2 r4 (c2.trans c4.symm)),
    R.transition_comp _ _ _ _ _ _ r2 r1 r3 (c2.trans c1.symm) (c1.trans c3.symm),
    R.transition_comp _ _ _ _ _ _ r2 r4 r3 (c2.trans c4.symm) (c4.trans c3.symm)]

end

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R₀ : Set W} {A A' B : BifoldAtlas 4 I W R₀} {κ : Type*}
  {g : BifoldMetric A} {g' : BifoldMetric A'} {P : BifoldBundle A} {P' : BifoldBundle A'}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ} {D' : BifoldEnds g' P' N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {ho' : A'.IsOriented} {hA' : ∀ i, Convex ℝ (A'.domain i)} {S : ∀ e, SliceTerm (N e).quaternions}
  {δ : ℝ}

/-- At a regular point of an end the fibres of a model are turned by the change of frames from the
chart of the slice to the chosen point. -/
private theorem Model.turn_eq (m : D.Model ho hA S δ) {e : κ} {t : ℝ} {y : (N e).Slice}
    (ht : 0 < ε e * t) (ht' : ρ e < ε e * D.time δ e t) {z : Over (N e).atlas} (hz : lift y = z)
    {x : Bifold A} (hx : (m.ends.endAt e).map (t, y) = x)
    (hr : lift x ∈ (regular : Set (Over A))) : (N e).atlas.IsRegularPoint z.index z.coord ∧
      A.IsRegularPoint (D.index e z.index) (timeCons (D.time δ e t) z.coord) ∧
      A.chart (D.index e z.index) (timeCons (D.time δ e t) z.coord) = x ∧
      m.turn x = quaternionTurn (P.transition (D.index e z.index) (Over.index (lift x : Over A))
        (timeCons (D.time δ e t) z.coord) (Over.coord (lift x : Over A))) := by
  have hzy : (N e).atlas.chart z.index z.coord = y := hz ▸ chart_lift y
  have h1 : A.chart (D.index e z.index) (timeCons (D.time δ e t) z.coord) = x :=
    ((D.isPiece e).chart_timeCons _ ht' z.coord_mem).trans
      (((congrArg (fun y => D.collar e (_, y)) hzy)).trans ((m.map_eq e (t, y) ht).symm.trans hx))
  have h2 := isRegularPoint_of_chart_eq (isRegularPoint_of_mem hr)
    ((D.isPiece e).timeCons_mem ht' z.coord_mem) ((chart_lift x).trans h1.symm)
  have h3 : (N e).atlas.IsRegularPoint z.index z.coord :=
    ⟨z.coord_mem, (D.isPiece e).isFree_iff.1 h2.2⟩
  refine ⟨h3, h2, h1, ?_⟩
  obtain ⟨U, k, hk, hU, hx', hkr⟩ := exists_isFrameChange_toChosen P h2.1
  have h4 := hk.apply_eq hU h2.2
  rw [hx', hkr, chosen, h1] at h4
  rw [← hx, m.turn_map ht ht' ((lift_mem_regular_iff_notMem y).1 (hz ▸ mem_regular_iff.2 h3.2)), hx,
    ← h4, pieceTurn, hz]

variable {O : Set W} {f : A.Index → B.Index} {f' : A'.Index → B.Index} {R : BifoldBundle B}

/-- The models are isomorphic over `O`, and at the regular points of the ends the isomorphism is the
identity. -/
private theorem Model.exists_isCovered_regular (m : D.Model ho hA S δ) (m' : D'.Model ho' hA' S δ)
    (hδ : 0 ≤ δ) (hf : A.IsPart B f O) (hf' : A'.IsPart B f' O) (hO : IsOpen O)
    (hOt : ∀ x : Bifold A', 0 < m'.ends.time x → x ∈ O) (hP : P.IsPart R f) (hP' : P'.IsPart R f')
    (hD : ∀ e, EqOn (D'.collar e) (D.collar e) {p | ρ e < ε e * p.1})
    (hR : ∀ e i x t, (N e).atlas.IsRegularPoint i x → ρ e < ε e * t →
      R.transition (f (D.index e i)) (f' (D'.index e i)) (timeCons t x) (timeCons t x) = 1) :
    (∀ e t y, 0 < ε e * t →
      identity A' A ((m'.ends.endAt e).map (t, y)) = (m.ends.endAt e).map (t, y)) ∧
    ∃ U, m'.bundle.toMetricBundle.IsCovered m.bundle.toMetricBundle
        ((identity A' A).restrOpen O hO) U ∧ (∀ x p q, U x (p * q) = U x p * U x q) ∧
      ∀ e t y, 0 < ε e * t → lift ((m'.ends.endAt e).map (t, y)) ∈ (regular : Set (Over A')) →
        U ((m'.ends.endAt e).map (t, y)) = .refl ℝ ℍ[ℝ] := by
  have ht' {e : κ} {t : ℝ} (ht : 0 < ε e * t) : ρ e < ε e * D.time δ e t := by
    linarith [sign_mul_time D δ e t]
  have h1 (e : κ) (t : ℝ) (y : (N e).Slice) (ht : 0 < ε e * t) :
      identity A' A ((m'.ends.endAt e).map (t, y)) = (m.ends.endAt e).map (t, y) :=
    (m'.map_eq e (t, y) ht).trans ((hD e (ht' ht)).trans (m.map_eq e (t, y) ht).symm)
  obtain ⟨U, hU, hm, hr⟩ := exists_isCovered_restrOpen hf hf' hO hP hP' g ho hA g' ho' hA'
    m.isConnection m'.isConnection
  have h2 := (m'.isBundleMap.isCovered.trans hU).trans m.isBundleMap.isCovered.symm
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl,
    OpenPartialHomeomorph.refl_trans] at h2
  refine ⟨h1, _, h2, fun x p q => ?_, fun e t y ht hr' => ?_⟩
  · refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    simp [m.isBundleMap.map_mul, m'.isBundleMap.map_mul, hm]
  -- at the regular points of the ends the isomorphism is the identity
  have hxO := hOt _ (ht.trans_eq (m'.ends.isEndSystem.apply_map e (t, y)
    (((m'.ends.endAt _).mem_source_map _).2 ht)).symm)
  set x := (m'.ends.endAt e).map (t, y) with hx
  have hr₁ : lift (identity A' A x) ∈ (regular : Set (Over A)) :=
    (lift_mem_regular_iff_notMem (A := A) x).2 ((lift_mem_regular_iff_notMem (A := A') x).1 hr')
  obtain ⟨hz, r1, c1, e1⟩ := m'.turn_eq ht (ht' ht) rfl hx.symm hr'
  obtain ⟨-, r2, c2, e2⟩ := m.turn_eq ht (ht' ht) rfl (h1 e t y ht).symm hr₁
  rw [show D'.time δ e t = D.time δ e t from rfl] at r1 c1 e1
  replace ⟨r1, c1⟩ := isRegularPoint_of_isPart hf' r1 c1 hxO
  replace ⟨r2, c2⟩ := isRegularPoint_of_isPart hf r2 c2 hxO
  obtain ⟨r3, c3⟩ := isRegularPoint_of_isPart hf' (isRegularPoint_of_mem hr') (chart_lift x) hxO
  obtain ⟨r4, c4⟩ := isRegularPoint_of_isPart hf (isRegularPoint_of_mem hr₁) (chart_lift _) hxO
  have h3 := R.transition_comp _ _ _ _ _ _ r2 r1 r4 (c2.trans c1.symm) (c1.trans c4.symm)
  rw [hR e _ _ _ hz (ht' ht), mul_one] at h3
  refine LinearIsometryEquiv.ext fun v => (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  show U x (m'.turn x v) = m.turn (identity A' A x) v
  rw [e1, e2, hr x hxO hr', ← hP', ← hP, ← quaternionTurn_mul_apply
    (R.isRotation _ _ _ _ r3 r4 (c3.trans c4.symm)) (R.isRotation _ _ _ _ r1 r3 (c1.trans c3.symm)),
    R.transition_comp _ _ _ _ _ _ r1 r3 r4 (c1.trans c3.symm) (c3.trans c4.symm), h3]

/-- **Models of bundles in the charts of two atlases** which over the open set `O` are parts of one
bundle are isomorphic over `O`.  On the ends the isomorphism is the identity. -/
theorem Model.exists_isCovered_restrOpen (m : D.Model ho hA S δ) (m' : D'.Model ho' hA' S δ)
    (hδ : 0 ≤ δ) (hf : A.IsPart B f O) (hf' : A'.IsPart B f' O) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hOt : ∀ x : Bifold A', 0 < m'.ends.time x → x ∈ O)
    (hW : ∃ x, 0 < m'.ends.time x) (hP : P.IsPart R f) (hP' : P'.IsPart R f')
    (hD : ∀ e, EqOn (D'.collar e) (D.collar e) {p | ρ e < ε e * p.1})
    (hR : ∀ e i x t, (N e).atlas.IsRegularPoint i x → ρ e < ε e * t →
      R.transition (f (D.index e i)) (f' (D'.index e i)) (timeCons t x) (timeCons t x) = 1) :
    (∀ e t y, 0 < ε e * t →
      identity A' A ((m'.ends.endAt e).map (t, y)) = (m.ends.endAt e).map (t, y)) ∧
    m'.frame.IsPositive m.frame ((identity A' A).restrOpen O hO) ∧
    ∃ V, m'.bundle.toMetricBundle.IsCovered m.bundle.toMetricBundle
        ((identity A' A).restrOpen O hO) V ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      ∀ x, 0 < m'.ends.time x → V x = .refl ℝ ℍ[ℝ] := by
  obtain ⟨h1, U, hU, hm, hr⟩ := m.exists_isCovered_regular m' hδ hf hf' hO hOt hP hP' hD hR
  exact ⟨h1, m'.ends.exists_isCovered m.ends hU hm h1 hr
    ((congrArg IsPreconnected (univ_inter O)).mpr hOc) hW fun x hx => ⟨mem_univ _, hOt x hx⟩⟩

/-- **Models of one bundle in the charts of two atlases** are equivalent. -/
theorem Model.exists_isEquivalence [PreconnectedSpace W] {h : A.HasLifts A'} {h' : A'.HasLifts A}
    {R : BifoldBundle (A.union A' h h')} (m : D.Model ho hA S δ) (m' : D'.Model ho' hA' S δ)
    (hδ : 0 ≤ δ) (hW : ∃ x, 0 < m'.ends.time x) (hP : P.IsPart R Sum.inl)
    (hP' : P'.IsPart R Sum.inr) (hD : ∀ e, EqOn (D'.collar e) (D.collar e) {p | ρ e < ε e * p.1})
    (hR : ∀ e i x t, (N e).atlas.IsRegularPoint i x → ρ e < ε e * t →
      R.transition (.inl (D.index e i)) (.inr (D'.index e i)) (timeCons t x) (timeCons t x) = 1) :
    (∀ e t y, 0 < ε e * t →
      identity A' A ((m'.ends.endAt e).map (t, y)) = (m.ends.endAt e).map (t, y)) ∧
    ∃ U, m'.bundle.IsEquivalence m.bundle (identity A' A) U {x | m'.ends.time x ≤ 0} := by
  obtain ⟨h1, U, hU, hm, hr⟩ := m.exists_isCovered_regular m' hδ (BifoldAtlas.isPart_inl h h')
    (BifoldAtlas.isPart_inr h h') isOpen_univ (fun _ _ => mem_univ _) hP hP' hD hR
  have : PreconnectedSpace (Bifold A') := ‹PreconnectedSpace W›
  exact ⟨h1, m'.ends.exists_isEquivalence m.ends rfl rfl (restrOpen_univ A A' ▸ hU) hm h1 hr hW⟩

end BifoldEnds

end FurtherProofs.Orbifold.Official
