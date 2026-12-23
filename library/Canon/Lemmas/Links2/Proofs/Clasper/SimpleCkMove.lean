/-
Simple `C_k`-moves of knot types: the relation of the proofs, by claspers in hairpin charts, and the
official one on knots of space, by claspers in star charts.
-/
import Canon.Bridge.Proofs.Clasper.KnotMove
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.PureBraid.ModelChange
import Canon.Lemmas.Clasper.LinkSurgeryIndependence

/-!
# Simple `C_k`-moves of knots

The proofs define simple `C_k`-moves between knot types; the official definition is about links in
an oriented 3-manifold.  For knots of space the two agree: the types of two knots are related by the
first exactly when the knots are related by the second.

## Main results

* `isSimpleCkMove_type_iff`: the two relations agree for all knots of space.
* `isSimpleCkMove_iff`: the relation of knot types in terms of the official one.
-/

open Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SimpleCkMove

/-! ### Transport along isotopies -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {a c k : ℕ}
  {P : Fin a × Bool → M} {γ γ₁ γ' δ : Link I M P c}

private theorem mul_pos_iff_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · exact iff_of_true (mul_pos_of_neg_of_neg ha hb) (iff_of_false (lt_asymm ha) (lt_asymm hb))
  · exact iff_of_false (lt_asymm (mul_neg_of_neg_of_pos ha hb)) fun h => lt_asymm ha (h.2 hb)
  · exact iff_of_false (lt_asymm (mul_neg_of_pos_of_neg ha hb)) fun h => lt_asymm hb (h.1 ha)
  · exact iff_of_true (mul_pos ha hb) (iff_of_true ha hb)

private theorem iff_signs {p p' q u v w : Prop} (h₁ : p' ↔ (q ↔ p)) (h₂ : w ↔ (u ↔ v))
    (h₃ : q ↔ v) : (p ↔ u) ↔ (p' ↔ w) := by
  rw [h₁, h₂, ← h₃]
  by_cases hp : p <;> by_cases hq : q <;> by_cases hu : u <;> simp [hp, hq, hu]

/-- A linear equivalence carries one orientation to another according to its determinant. -/
private theorem map_eq_iff_det {A : E →ₗ[ℝ] E} {e : E ≃ₗ[ℝ] E} (he : ∀ v, e v = A v)
    (x y : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E)) e x = y ↔
      (0 < LinearMap.det A ↔ x = y) := by
  obtain rfl : (e : E →ₗ[ℝ] E) = A := LinearMap.ext he
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E := Fintype.card_fin _
  rw [← _root_.Orientation.map_eq_iff_det_pos x e hc]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    exact eq_comm
  · by_cases hxy : x = y
    · exact (h.2 hxy).trans hxy
    · have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ E)) e x ≠ x :=
        fun h' => hxy (h.1 h')
      exact ((_root_.Orientation.ne_iff_eq_neg _ _ hc).1 h1).trans
        ((_root_.Orientation.ne_iff_eq_neg _ _ hc).1 (Ne.symm hxy)).symm

private theorem orientation_eq_iff (x y z : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    x = z ↔ (x = y ↔ y = z) := by
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E := Fintype.card_fin _
  by_cases hxy : x = y
  · subst hxy
    simp
  · by_cases hyz : y = z
    · subst hyz
      simp [hxy]
    · exact iff_of_true (((_root_.Orientation.ne_iff_eq_neg x y hc).1 hxy).trans
        ((_root_.Orientation.ne_iff_eq_neg z y hc).1 (Ne.symm hyz)).symm) (iff_of_false hxy hyz)

variable (I) in
/-- The differential, as an endomorphism of the model space. -/
private def diffAt (f : M → M) (x : M) : E →L[ℝ] E := mfderiv I I f x

/-- The orientation at a point, as one of the model space. -/
private def orientAt (o : Manifold.Orientation I M) (x : M) :
    _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)) := o.toFun x

private theorem preservesAt_iff_det (o : Manifold.Orientation I M) {f : M → M} {x : M}
    (hf : Bijective (diffAt I f x)) :
    o.PreservesAt o f x ↔
      (0 < LinearMap.det (diffAt I f x).toLinearMap ↔ orientAt o x = orientAt o (f x)) := by
  have h : o.PreservesAt o f x ↔ Canon.PreservesOrientation (diffAt I f x).toLinearMap
      (orientAt o x) (orientAt o (f x)) := o.preservesAt_iff_other o f x
  rw [h, Canon.preservesOrientation_self_iff_exists_linearEquiv]
  exact ⟨fun ⟨_, he, ho⟩ => (map_eq_iff_det he _ _).1 ho, fun h' =>
    ⟨LinearEquiv.ofBijective (diffAt I f x).toLinearMap hf, fun _ => rfl,
      (map_eq_iff_det (A := (diffAt I f x).toLinearMap) (fun _ => rfl) _ _).2 h'⟩⟩

private theorem det_coordChange_mul {x y : M} (hy : y ∈ (chartAt H x).source) :
    LinearMap.det (tangentCoordChange I y x y).toLinearMap *
      LinearMap.det (tangentCoordChange I x y y).toLinearMap = 1 := by
  have hx : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hyy : y ∈ (extChartAt I y).source := by
    rw [extChartAt_source]
    exact mem_chart_source H y
  have h : (tangentCoordChange I y x y).toLinearMap ∘ₗ (tangentCoordChange I x y y).toLinearMap =
      LinearMap.id := LinearMap.ext fun v => by
    have hv : tangentCoordChange I y x y (tangentCoordChange I x y y v) = v :=
      (tangentCoordChange_comp ⟨⟨hx, hyy⟩, hx⟩).trans (tangentCoordChange_self hx)
    exact hv
  rw [← LinearMap.det_comp, h, LinearMap.det_id]

/-- Near a point the orientation changes with the sign of the change of coordinates. -/
private theorem eventually_orientAt (o : Manifold.Orientation I M) (x : M) :
    ∀ᶠ y in nhds x, (0 < LinearMap.det (tangentCoordChange I y x y).toLinearMap ↔
      orientAt o y = orientAt o x) := by
  filter_upwards [o.locally_const x, chart_source_mem_nhds H x] with y hy hyx
  have hm := det_coordChange_mul (I := I) hyx
  have hsign : 0 < LinearMap.det (tangentCoordChange I y x y).toLinearMap ↔
      0 < LinearMap.det (tangentCoordChange I x y y).toLinearMap :=
    (mul_pos_iff_iff (left_ne_zero_of_mul_eq_one hm) (right_ne_zero_of_mul_eq_one hm)).1
      (by rw [hm]; exact one_pos)
  obtain ⟨e, he, ho⟩ := hy
  exact (map_eq_iff_det (A := (tangentCoordChange I y x y).toLinearMap) he
    (orientAt o y) (orientAt o x)).1 ho

/-- The determinants of the differentials of a family, in fixed coordinates, are continuous. -/
private theorem exists_det_family {f : ℝ → M → M}
    (hf : ContMDiff (𝓘(ℝ).prod I) I ∞ fun q : ℝ × M => f q.1 q.2) (s : ℝ) (p : M) :
    ∃ B : ℝ → ℝ, ContinuousAt B s ∧ ∀ r, f r p ∈ (chartAt H (f s p)).source →
      B r = LinearMap.det (tangentCoordChange I (f r p) (f s p) (f r p)).toLinearMap *
        LinearMap.det (diffAt I (f r) p).toLinearMap := by
  have hd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E →L[ℝ] E) 0 (inTangentCoordinates I I (fun _ : ℝ => p)
      (fun r : ℝ => f r p) (fun r : ℝ => mfderiv I I (f r) p) s) s :=
    ContMDiffAt.mfderiv f (fun _ => p) hf.contMDiffAt contMDiffAt_const
      (by first | simp | exact mod_cast le_top)
  refine ⟨fun r => ContinuousLinearMap.det (inTangentCoordinates I I (fun _ : ℝ => p)
      (fun r : ℝ => f r p) (fun r : ℝ => mfderiv I I (f r) p) s r),
    ContinuousLinearMap.continuous_det.continuousAt.comp hd.continuousAt, fun r hr => ?_⟩
  have heq : inTangentCoordinates I I (fun _ : ℝ => p) (fun r : ℝ => f r p)
      (fun r : ℝ => mfderiv I I (f r) p) s r =
      (tangentCoordChange I (f r p) (f s p) (f r p)).comp
        ((diffAt I (f r) p).comp (tangentCoordChange I p p p)) :=
    inTangentCoordinates_eq (I := I) (I' := I) _ _ _ (mem_chart_source H p) hr
  have hid : tangentCoordChange I p p p = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (by
      rw [extChartAt_source]
      exact mem_chart_source H p)
  rw [hid, ContinuousLinearMap.comp_id] at heq
  exact (congrArg ContinuousLinearMap.det heq).trans (LinearMap.det_comp _ _)

/-- In a smooth family with bijective differentials at a point, all members preserve the
orientation there when one does. -/
private theorem preservesAt_of_family (o : Manifold.Orientation I M) {f : ℝ → M → M}
    (hf : ContMDiff (𝓘(ℝ).prod I) I ∞ fun q : ℝ × M => f q.1 q.2) {p : M}
    (hb : ∀ t, Bijective (mfderiv I I (f t) p)) {t₀ : ℝ} (h : o.PreservesAt o (f t₀) p) (t : ℝ) :
    o.PreservesAt o (f t) p := by
  have hb' : ∀ t, Bijective (diffAt I (f t) p) := hb
  have hA : ∀ r, LinearMap.det (diffAt I (f r) p).toLinearMap ≠ 0 := fun r =>
    (LinearEquiv.ofBijective (diffAt I (f r) p).toLinearMap (hb' r)).isUnit_det'.ne_zero
  have hT : ∀ x y : M, y ∈ (chartAt H x).source →
      LinearMap.det (tangentCoordChange I y x y).toLinearMap ≠ 0 := fun x y hy =>
    left_ne_zero_of_mul_eq_one (det_coordChange_mul hy)
  have hlc : IsLocallyConstant fun r => o.PreservesAt o (f r) p := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨B, hB, hBr⟩ := exists_det_family hf s p
    have hpair : Continuous fun r : ℝ => (r, p) := by fun_prop
    have hc : ContinuousAt (fun r => f r p) s := (hf.continuous.comp hpair).continuousAt
    have hs : f s p ∈ (chartAt H (f s p)).source := mem_chart_source H (f s p)
    have hTs := (eventually_orientAt o (f s p)).self_of_nhds.2 rfl
    have hBs : B s ≠ 0 := by
      rw [hBr s hs]
      exact mul_ne_zero (hT _ _ hs) (hA s)
    have hsign : ∀ᶠ r in nhds s, (0 < B r ↔ 0 < B s) := by
      rcases lt_or_gt_of_ne hBs with h0 | h0
      · filter_upwards [hB.preimage_mem_nhds (Iio_mem_nhds h0)] with r hr
        have hr' : B r < 0 := hr
        exact iff_of_false (lt_asymm hr') (lt_asymm h0)
      · filter_upwards [hB.preimage_mem_nhds (Ioi_mem_nhds h0)] with r hr
        have hr' : 0 < B r := hr
        exact iff_of_true hr' h0
    filter_upwards [hsign, hc.tendsto.eventually (eventually_orientAt o (f s p)),
      hc.preimage_mem_nhds (chart_source_mem_nhds H (f s p))] with r h1 h2 h3
    have h3' : f r p ∈ (chartAt H (f s p)).source := h3
    have e1 := mul_pos_iff_iff (hT _ _ h3') (hA r)
    rw [← hBr r h3'] at e1
    have e2 := mul_pos_iff_iff (hT _ _ hs) (hA s)
    rw [← hBr s hs] at e2
    have hAs : 0 < LinearMap.det (diffAt I (f s) p).toLinearMap ↔ 0 < B s :=
      ⟨fun h => e2.2 (iff_of_true hTs h), fun h => (e2.1 h).1 hTs⟩
    refine propext ?_
    show o.PreservesAt o (f r) p ↔ o.PreservesAt o (f s) p
    rw [preservesAt_iff_det o (hb' r), preservesAt_iff_det o (hb' s)]
    exact iff_signs (hAs.trans (h1.symm.trans e1))
      (orientation_eq_iff (orientAt o p) (orientAt o (f r p)) (orientAt o (f s p))) h2
  exact (hlc.apply_eq_of_preconnectedSpace t₀ t).mp h

/-- An ambient isotopy from `γ` to `δ` carries a clasper for `γ` to one for `δ`, and the results of
surgery on the two are equivalent. -/
theorem exists_isSurgery_of_equivalent {T : GraphClasper o γ.carrier} (h : γ.IsSurgery T γ₁)
    (he : γ.Equivalent δ) :
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hor : o.Preserves o Φ) (hγ : ∀ x, Φ x ∈ δ.carrier ↔ x ∈ γ.carrier)
      (δ₁ : Link I M P c), δ.IsSurgery (T.mapDiffeomorph Φ hor hγ) δ₁ ∧ γ₁.Equivalent δ₁ := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := he
  obtain ⟨f, hf, hfa, hfc⟩ := h
  have hor : ∀ t, o.Preserves o (ψ t) := fun t p => by
    refine preservesAt_of_family o (f := fun s => ψ s) (t₀ := 0) hsm
      (fun s => ((ψ s).mfderivToContinuousLinearEquiv (by simp) p).bijective) ?_ t
    rw [h0]
    exact Manifold.Orientation.preserves_diffeomorph_refl _ p
  have hγ : ∀ x, ψ 1 x ∈ δ.carrier ↔ x ∈ γ.carrier := fun x => by
    rw [Link.mem_carrier, Link.mem_carrier]
    refine or_congr (exists_congr fun i => ?_) (exists_congr fun j => ?_)
    · obtain ⟨φ, -, hφ⟩ := harc i
      refine ⟨fun ⟨t, ht⟩ => ⟨φ t, (ψ 1).injective ((hφ t).symm.trans ht)⟩, fun ⟨t, ht⟩ =>
        ⟨φ.symm t, by rw [hφ, φ.apply_symm_apply, ht]⟩⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      refine ⟨fun ⟨t, ht⟩ => ⟨φ t, (ψ 1).injective ((hφ t).symm.trans ht)⟩, fun ⟨t, ht⟩ =>
        ⟨φ.symm t, by rw [hφ, φ.apply_symm_apply, ht]⟩⟩
  obtain ⟨δ₁, hδ, ha, hc⟩ := Link.exists_isSurgery_of_isSurgeryMap
    (hf.mapDiffeomorph (ψ 1) (hor 1) (hor 1).diffeomorph_symm hγ)
  refine ⟨ψ 1, hor 1, hγ, δ₁, hδ, ψ, hsm, h0, hfix, fun i => ?_, fun j => ?_⟩
  · obtain ⟨φ, hφ0, hφ⟩ := harc i
    exact ⟨φ, hφ0, fun t => by simp [ha, hφ, hfa]⟩
  · obtain ⟨φ, hφp, hφ⟩ := hcirc j
    exact ⟨φ, hφp, fun s => by simp [hc, hφ, hfc]⟩

/-- A simple `C_k`-move on a link is one on every equivalent link. -/
theorem isSimpleCMove_of_equivalent (h : γ.IsSimpleCMove o k γ') (he : γ.Equivalent δ) :
    δ.IsSimpleCMove o k γ' := by
  obtain ⟨T, γ₁, hT, hS, hs, hk, hsurg, h₁⟩ := h
  obtain ⟨Φ, hor, hγ, δ₁, hδ, h₂⟩ := exists_isSurgery_of_equivalent hsurg he
  refine ⟨_, δ₁, hT.mapDiffeomorph Φ hor hγ, hS.mapDiffeomorph Φ hor hγ, fun d => ?_, hk, hδ,
    h₂.symm.trans h₁⟩
  obtain ⟨x, hx⟩ := hs d
  refine ⟨Φ x, ?_⟩
  rw [← image_singleton, ← hx]
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hy⟩
    exact ⟨z, ⟨hz, (hγ z).1 hy⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, rfl⟩, (hγ z).2 hz.2⟩

end Transport

/-! ### Surgery in star charts as surgery in hairpin charts -/

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {a c : ℕ} {P₀ : Fin a × Bool → M}

/-- A simple strict tree clasper for a link has a counterpart in hairpin charts, for the same link
and of the same degree, and the results of surgery on the two are equivalent. -/
theorem exists_toOther_isTamingMap {γ γ₁ : Link (𝓡 3) M P₀ c} {T : GraphClasper o γ.carrier}
    (hT : T.IsTree) (hS : T.IsStrict) (hs : T.IsSimple) (h : γ.IsSurgery T γ₁) :
    ∃ (P : Canon.GraphClasper o.toOther) (ψ : M → M) (γ₂ : Link (𝓡 3) M P₀ c),
      P.IsTree ∧ P.IsStrict ∧ P.treeDegree = T.degree ∧ P.IsSimpleFor γ.carrier ∧
        P.IsTamingMap ψ ∧ (∀ i t, γ₂.arc i t = ψ (γ.arc i t)) ∧
        (∀ j s, γ₂.toFun j s = ψ (γ.toFun j s)) ∧ γ₁.Equivalent γ₂ := by
  obtain ⟨U, κ, hκ, n, e₀, L, R, hR, hRo⟩ := T.exists_isSurgeryTube_tube
  have hRκ : ∀ y, R.circleTube (e₀.symm y) = tubeCircleForm κ y := fun y => funext fun p => by
    show R (e₀.symm y) (_, p.2) = κ y (_, p.2)
    rw [hR, e₀.apply_symm_apply]
  have hl : Canon.IsFramedLinkTubes o.toOther (tubeCircleForm κ) := by
    have hl := R.isFramedLinkTubes_circleTube (o := o) hRo
    exact
      { tube := fun y => hRκ y ▸ hl.tube (e₀.symm y)
        disjoint := fun y y' hy => by
          show Disjoint (range (tubeCircleForm κ y)) (range (tubeCircleForm κ y'))
          rw [← hRκ y, ← hRκ y']
          exact hl.disjoint (e₀.symm.injective.ne hy)
        finite := inferInstance }
  obtain ⟨ends, twist, χ, hχ, hN, hτ⟩ := hκ.exists_isAtlas_circleForm
  obtain ⟨P, e, i, Φ, hk, hne, hnn, hadj, hfor, hsimple, hreg, hor, -, hΦγ, ⟨K, hK, hKN, hfix⟩,
    hcar⟩ := hχ.exists_toOther ModelBridge.forthModel hl hτ
  have hkl : ∀ v, P.kind v = .leaf ↔ ∃ l, e v = Sum.inl l := fun v => by
    rw [hk]
    rcases e v with l | d | u <;> simp [kindOf]
  have hkd : ∀ v, P.kind v = .diskLeaf ↔ ∃ d, e v = Sum.inr (Sum.inl d) := fun v => by
    rw [hk]
    rcases e v with l | d | u <;> simp [kindOf]
  have hPT : P.IsTree := (T.isTree_iff_other P hχ (fun v w _ => hadj v w) hne.symm).1 hT
  have hPS : P.IsStrict := (T.isStrict_iff_other P hχ hkl hkd fun v w _ => hadj v w).1 hS
  obtain ⟨ψ, τ, σ, hPτ, g, hψ⟩ := Canon.GraphClasper.exists_isTamingMap_of_isAdmissible hPT hPS.1
  -- the same map on the link realises surgery in star charts
  set C := P.region ∪ K
  have hγ : IsClosed γ.carrier := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (γ.arc_contMDiff i).continuous).isClosed).union γ.toLink.isClosed_carrier
  have hCN : C ⊆ U := hN ▸ union_subset hreg hKN
  have hd : ∀ j, Disjoint (P.halfEdgeImage j Canon.Clasper.hairpin)
      (γ.carrier ∪ (interior C)ᶜ) := fun j => by
    refine disjoint_union_right.2 ⟨disjoint_left.2 fun p hp =>
      Canon.GraphClasper.notMem_halfEdgeImage_hairpin hfor j hp, ?_⟩
    rw [← (hPτ.2 j).2.1]
    exact disjoint_compl_right.mono_left ((Canon.coreCircle_subset_range _).trans
      ((hPτ.2 j).1.trans (interior_mono subset_union_left)))
  obtain ⟨σ', f, gf, hf⟩ := hcar.exists_gluing hor hPτ g
    (hγ.union isOpen_interior.isClosed_compl) hd
  have hfγ : ∀ p ∈ γ.carrier, f p = ψ p := fun p hp => by
    rw [hf p (by rw [hΦγ p hp]; exact Or.inl hp), hΦγ p hp]
  have hfC : ∀ p ∉ C, f p = p := fun p hp => by
    have hΦp : Φ p = p := hfix p fun h => hp (Or.inr h)
    rw [hf p (by rw [hΦp]; exact Or.inr fun h => hp (interior_subset h)), hΦp]
    exact hψ p fun h => hp (Or.inl h)
  have hsurg : T.IsSurgeryMap f := ⟨U, _, _, ⟨ends, twist, χ, hχ, hN, hτ⟩,
    ⟨C, P.isCompact_region.union hK, hCN, hfC⟩, gf.isFramedSurgery⟩
  obtain ⟨γ₂, h₂, ha, hc⟩ := Link.exists_isSurgery_of_isSurgeryMap hsurg
  exact ⟨P, ψ, γ₂, hPT, hPS, (T.degree_eq_other P hkl hkd hPT.1).symm, hsimple hs,
    ⟨τ, σ, hPτ, g, hψ⟩, fun i t => (ha i t).trans (hfγ _ (γ.arc_mem_carrier i t)),
    fun j s => (hc j s).trans (hfγ _ (γ.circle_mem_carrier j s)), h.equivalent h₂⟩

/-! ### Knots of space -/

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} {k : ℕ}

/-- A simple `C_k`-move of knots of space is one of their types. -/
theorem isSimpleCkMove_of_isSimpleCMove
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : (Link.ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1).IsSimpleCMove
      (Manifold.Orientation.euclidean 3) k (Link.ofLink L')) :
    Canon.IsSimpleCkMove k L.toPeriodOneKnot.type L'.toPeriodOneKnot.type := by
  obtain ⟨T, γ₁, hT, hS, hs, hk, hsurg, h₁⟩ := h
  obtain ⟨G, ψ, γ₂, hGT, hGS, hGk, hGs, hψ, -, hc, h₂⟩ := exists_toOther_isTamingMap hT hS hs hsurg
  unfold Canon.IsSimpleCkMove
  rw [← Manifold.Orientation.toOther_euclidean 3]
  refine ⟨L.toPeriodOneKnot, γ₂.toLink.toPeriodOneKnot, G, rfl,
    Knot.Link.type_toPeriodOneKnot_eq_iff.2 (h₂.symm.trans h₁).isotopic_toLink, hGT, hGS,
    hGk.trans hk, ?_, ψ, hψ, funext fun t => hc 0 _⟩
  convert hGs using 1
  rw [Link.carrier_eq_toLink_carrier, Link.toLink_ofLink]
  ext p
  rw [Knot.Link.mem_carrier]
  refine ⟨fun ⟨t, ht⟩ => ⟨0, _, ht⟩, fun ⟨j, s, hs⟩ => ⟨(2 * Real.pi)⁻¹ * s, ?_⟩⟩
  rw [Knot.Link.toPeriodOneKnot_curve, mul_inv_cancel_left₀ (by positivity), ← hs,
    Subsingleton.elim j 0]

/-- **Simple `C_k`-moves of knots.** The types of two knots of space are related by a simple
`C_k`-move of the proofs exactly when the knots are related by an official one. -/
theorem isSimpleCkMove_type_iff {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    Canon.IsSimpleCkMove k L.toPeriodOneKnot.type L'.toPeriodOneKnot.type ↔
      (Link.ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1).IsSimpleCMove
        (Manifold.Orientation.euclidean 3) k (Link.ofLink L') := by
  refine ⟨fun h => ?_, isSimpleCkMove_of_isSimpleCMove⟩
  obtain ⟨ψ, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  obtain ⟨K, K', hK, hK', h⟩ := Link.exists_isSimpleCMove_of_starModel (P₀ := P) hψ
    ModelBridge.backModel_axis ModelBridge.forthModel h
  have he : ∀ {K L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1},
      K.toPeriodOneKnot.type = L.toPeriodOneKnot.type →
        (Link.ofLink K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1).Equivalent (Link.ofLink L) :=
    fun h => Link.equivalent_of_isotopic_toLink (Knot.Link.type_toPeriodOneKnot_eq_iff.1 h)
  obtain ⟨T, γ₁, hT, hS, hs, hk, hsurg, h₁⟩ := isSimpleCMove_of_equivalent h (he hK)
  exact ⟨T, γ₁, hT, hS, hs, hk, hsurg, h₁.trans (he hK')⟩

/-- Two knot types are related by a simple `C_k`-move of the proofs exactly when some knots of
these types, equivalently all of them, are related by an official one. -/
theorem isSimpleCkMove_iff {κ κ' : Canon.KnotType} :
    Canon.IsSimpleCkMove k κ κ' ↔ ∃ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot.type = κ ∧ L'.toPeriodOneKnot.type = κ' ∧
        (Link.ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1).IsSimpleCMove
          (Manifold.Orientation.euclidean 3) k (Link.ofLink L') := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := ModelBridge.exists_backModel_isCarrying
    exact Link.exists_isSimpleCMove_of_starModel hψ ModelBridge.backModel_axis
      ModelBridge.forthModel h
  · rintro ⟨L, L', rfl, rfl, h⟩
    exact isSimpleCkMove_of_isSimpleCMove h

end Published2.Links.SimpleCkMove
