/-
An orientation on chains of a smooth manifold is that of one orientation of its tangent spaces.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.ReverseOrientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.OrientationAlong
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Have

/-!
# From orientations on chains to orientations of tangent spaces

Two orientations on chains with a common representative at a point have the same representatives
there, and on a preconnected manifold two orientations are equal or opposite.  Hence on a smooth
manifold without boundary an orientation on chains is represented by exactly one orientation of
the tangent spaces, and a map which keeps the orientations on chains preserves these.

## Main results

* `AlgebraicTopology.IsOrientation.eq_or_eq_reverse`.
* `Manifold.exists_orientation_isLocalCycleAt_iff`.
* `Manifold.Orientation.preservesAt_of_mapsOrientation`.
-/

open Set Module Topology Filter TopologicalSpace
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

variable {X : Type} [TopologicalSpace X] {n : ℕ} {O O' : singularChain X n → X → Prop}

/-- A chain represents an orientation at a point as soon as it is homologous to one which
does. -/
theorem IsOrientation.iff_of_common (hO : IsOrientation O) (hO' : IsOrientation O') {x : X}
    (h : ∃ w, O w x ∧ O' w x) (z : singularChain X n) : O z x ↔ O' z x := by
  obtain ⟨w, hw, hw'⟩ := h
  exact ⟨fun hz => hO'.of_homologousRel hw' (hO.homologousRel hw hz),
    fun hz => hO.of_homologousRel hw (hO'.homologousRel hw' hz)⟩

/-- No chain represents an orientation and its opposite. -/
theorem IsOrientation.not_neg [T2Space X] (hn : n ≠ 0) (hO : IsOrientation O) {x : X}
    {z : singularChain X n} (hz : O z x) : ¬ O (-z) x := fun hz' => by
  have h := (hO.homologousRel hz hz').sub_zero
  rw [show -z - z = (-2 : ℤ) • z by rw [neg_smul, two_smul, neg_add', ]] at h
  exact neg_ne_zero.2 two_ne_zero (hO.eq_zero_of_homologousRel_zsmul hn hz h)

/-- The points at which two orientations have a common representative form an open set. -/
theorem isOpen_setOf_exists_common [T2Space X] (hO : IsOrientation O) (hO' : IsOrientation O') :
    IsOpen {x | ∃ w, O w x ∧ O' w x} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨w, hw, hw'⟩ := hx
  obtain ⟨N, hN, z, -, hz⟩ := hO.exists_nhds x
  obtain ⟨N', hN', z', -, hz'⟩ := hO'.exists_nhds x
  have h : HomologousRel {x}ᶜ z z' :=
    (hO.homologousRel (hz x (mem_of_mem_nhds hN)) hw).trans
      (hO'.homologousRel hw' (hz' x (mem_of_mem_nhds hN')))
  filter_upwards [hN, hN', (isOpen_setOf_homologousRel_compl_singleton z z').mem_nhds h]
    with y hy hy' hyy
  exact ⟨z', hO.of_homologousRel (hz y hy) hyy, hz' y hy'⟩

/-- At a point two orientations have a common representative, or a representative of one is the
negative of one of the other. -/
theorem IsOrientation.exists_common_or_exists_neg [T2Space X] (hn : n ≠ 0) (hO : IsOrientation O)
    (hO' : IsOrientation O') (x : X) : (∃ w, O w x ∧ O' w x) ∨ ∃ w, O w x ∧ O' (-w) x := by
  obtain ⟨N, hN, z, hb, hz⟩ := hO.exists_nhds x
  obtain ⟨N', hN', z', hb', hz'⟩ := hO'.exists_nhds x
  have hx := hz x (mem_of_mem_nhds hN)
  have hx' := hz' x (mem_of_mem_nhds hN')
  have hsub : ∀ {S : Set X}, S ∈ 𝓝 x → Sᶜ ⊆ ({x}ᶜ : Set X) := fun hS =>
    compl_subset_compl.2 (singleton_subset_iff.2 (mem_of_mem_nhds hS))
  obtain ⟨m, hm⟩ := hO'.exists_homologousRel_zsmul hn hx' z
    (singularChainsIn_mono (hsub hN) _ hb)
  obtain ⟨m', hm'⟩ := hO.exists_homologousRel_zsmul hn hx z'
    (singularChainsIn_mono (hsub hN') _ hb')
  have h2 := (hm.trans (hm'.zsmul m)).sub_zero
  rw [show m • m' • z - z = (m * m' - 1) • z by rw [sub_smul, one_smul, mul_smul]] at h2
  have h4 : m * m' = 1 := by
    have := hO.eq_zero_of_homologousRel_zsmul hn hx h2
    omega
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with rfl | rfl
  · rw [one_smul] at hm
    exact Or.inl ⟨z, hx, hO'.of_homologousRel hx' hm.symm⟩
  · rw [neg_smul, one_smul] at hm
    have h5 := hm.neg
    rw [neg_neg] at h5
    exact Or.inr ⟨z, hx, hO'.of_homologousRel hx' h5.symm⟩

/-- **On a preconnected manifold two orientations are equal or opposite.** -/
theorem IsOrientation.eq_or_eq_reverse [T2Space X] [PreconnectedSpace X] (hn : n ≠ 0)
    (hO : IsOrientation O) (hO' : IsOrientation O') :
    (∀ z x, O z x ↔ O' z x) ∨ ∀ z x, O z x ↔ O' (-z) x := by
  have hr := hO'.reverse hn
  set A := {x | ∃ w, O w x ∧ O' w x}
  have hA : IsClopen A := by
    refine ⟨isOpen_compl_iff.1 ?_, isOpen_setOf_exists_common hO hO'⟩
    have hc : Aᶜ = {x | ∃ w, O w x ∧ O' (-w) x} := by
      ext x
      refine ⟨fun hx => (hO.exists_common_or_exists_neg hn hO' x).resolve_left hx, ?_⟩
      rintro ⟨w, hw, hw'⟩ h
      exact hO'.not_neg hn ((hO.iff_of_common hO' h w).1 hw) hw'
    rw [hc]
    exact isOpen_setOf_exists_common hO hr
  rcases isClopen_iff.1 hA with h | h
  · refine Or.inr fun z x => hO.iff_of_common hr ?_ z
    exact (hO.exists_common_or_exists_neg hn hO' x).resolve_left
      (show x ∉ A by rw [h]; exact notMem_empty x)
  · exact Or.inl fun z x => hO.iff_of_common hO' (show x ∈ A by rw [h]; exact mem_univ x) z

/-- A chain which an injective map carries to a representative represents the pull-back. -/
theorem pullbackOrientation_of_push {Y : Type} [TopologicalSpace Y] {f : C(Y, X)}
    (hf : Function.Injective f) {z : singularChain Y n} {y : Y}
    (hz : O (singularChainPush n f z) (f y)) : pullbackOrientation f O z y :=
  ⟨univ, isOpen_univ, mem_univ y, hf.injOn, z,
    (mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _, HomologousRel.refl _ _, hz⟩

end FurtherProofs.RationalSurgery.AlgebraicTopology

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open FurtherProofs.RationalSurgery
open _root_.AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M] {n : ℕ}

/-- Orientations of the tangent spaces with a common representative at a point agree there. -/
theorem Orientation.toFun_eq_of_isLocalCycleAt (hn : finrank ℝ E = n) (h0 : n ≠ 0)
    {o o' : Manifold.Orientation I M} {z : singularChain M n} {x : M} (h : IsLocalCycleAt o z x)
    (h' : IsLocalCycleAt o' z x) : o.toFun x = o'.toFun x := by
  rcases Orientation.toFun_eq_or_eq_neg o o' x with h1 | h1
  · exact h1
  have hO' := isOrientation_isLocalCycleAt o' hn h0 fun y => BoundarylessManifold.isInteriorPoint
  refine absurd (h.neg_of_toFun_eq_neg ?_) (hO'.not_neg h0 h')
  rw [h1]
  exact (_root_.neg_neg (o'.toFun x)).symm

omit [T2Space M] [BoundarylessManifold I M] in
/-- An orientation near each point. -/
theorem exists_orientation_chartSource (x₀ : M) :
    Nonempty (Manifold.Orientation I (⟨(chartAt H x₀).source, (chartAt H x₀).open_source⟩ : Opens
        M)) := by
  let U : Opens M := ⟨(chartAt H x₀).source, (chartAt H x₀).open_source⟩
  let f : U → E := fun y => extChartAt I x₀ y
  have hf : ContMDiff I 𝓘(ℝ, E) 1 f := fun y =>
    (contMDiffAt_extChartAt' (n := 1) y.2).comp y contMDiff_subtype_val.contMDiffAt
  have hf' : ∀ y, Function.Bijective (mfderiv I 𝓘(ℝ, E) f y) := fun y => by
    set T : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) f y
    suffices hs : Function.Surjective T from
      ⟨(LinearMap.injective_iff_surjective (f := (T : E →ₗ[ℝ] E))).2 hs, hs⟩
    have h := mfderiv_comp y
      ((contMDiffAt_extChartAt' (n := 1) y.2).mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (I := I) (U := U) (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h
    intro v
    have hy : (y : M) ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact y.2
    obtain ⟨S, hS⟩ : ∃ S : E →L[ℝ] E,
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (y : M)).comp S = ContinuousLinearMap.id ℝ E :=
      ⟨_, mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hy⟩
    exact ⟨S v, (congrArg (fun A : E →L[ℝ] E => A (S v)) h).trans
      (congrArg (fun A : E →L[ℝ] E => A v) hS)⟩
  exact ⟨(Orientation.ofModel 𝓘(ℝ, E) (finBasis ℝ E).orientation).comap f hf hf'⟩

omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The orientation of a smaller open subset. -/
theorem exists_orientation_of_le {V U : Opens M} (hle : V ≤ U) (oU : Manifold.Orientation I U) :
    ∃ oV : Manifold.Orientation I V, (∀ q : V, (oV.toFun q : _root_.Orientation ℝ E
        (Fin (finrank ℝ E))) =
      oU.toFun ⟨q, hle q.2⟩) ∧ oV.Preserves oU (Opens.inclusion hle) := by
  have hc : Continuous (Opens.inclusion hle) := continuous_inclusion hle
  refine ⟨⟨fun q => oU.toFun (Opens.inclusion hle q), fun q₀ => ?_⟩, fun q => rfl, ?_⟩
  · filter_upwards [hc.continuousAt.eventually (oU.locally_const (Opens.inclusion hle q₀))]
      with q hq
    obtain ⟨A, hA, hAo⟩ := hq
    refine ⟨A, fun v => ?_, hAo⟩
    have h := hA v
    rw [tangentCoordChange_opens] at h ⊢
    exact h
  · refine Orientation.preserves_iff_forall_preservesAt.2 fun q => ?_
    refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
    · have h := mfderiv_comp q
        ((contMDiff_subtype_val (I := I) (U := U) (n := 1)).mdifferentiableAt one_ne_zero
          (x := Opens.inclusion hle q))
        ((contMDiff_inclusion (I := I) (n := 1) hle).mdifferentiableAt one_ne_zero (x := q))
      rw [show (Subtype.val : U → M) ∘ Opens.inclusion hle = Subtype.val from rfl,
        mfderiv_opens_subtype_val, mfderiv_opens_subtype_val] at h
      exact (congrArg (fun T : E →L[ℝ] E => T v) h :)
    · exact (Orientation.reindex_finCongr_self _ _).trans (Orientation.map_refl_apply (V := E) _)

/-- **An orientation on chains comes from one orientation of the tangent spaces.** -/
theorem exists_orientation_isLocalCycleAt_iff [LocallyConnectedSpace M] (hn : finrank ℝ E = n)
    (h0 : n ≠ 0) {O : singularChain M n → M → Prop} (hO : IsOrientation O) :
    ∃ o : Manifold.Orientation I M, ∀ z x, O z x ↔ IsLocalCycleAt o z x := by
  let U : M → Opens M := fun x =>
    ⟨connectedComponentIn (chartAt H x).source x, (chartAt H x).open_source.connectedComponentIn⟩
  have hxU : ∀ x, x ∈ U x := fun x => mem_connectedComponentIn (mem_chart_source H x)
  let j : ∀ V : Opens M, C(V, M) := fun V => ⟨Subtype.val, continuous_subtype_val⟩
  have hj : ∀ V : Opens M, IsOpenEmbedding (j V) := fun V => V.2.isOpenEmbedding_subtypeVal
  have hint : ∀ (V : Opens M) (p : V), I.IsInteriorPoint p := fun V p =>
    BoundarylessManifold.isInteriorPoint
  -- the orientation near a point
  have hloc : ∀ x, ∃ o : Manifold.Orientation I (U x),
      MapsOrientation (j (U x)) (fun z p => IsLocalCycleAt o z p) O := by
    intro x
    obtain ⟨o₀⟩ := exists_orientation_chartSource (I := I) x
    let W : Opens M := ⟨(chartAt H x).source, (chartAt H x).open_source⟩
    have hle : U x ≤ W := connectedComponentIn_subset _ _
    obtain ⟨o, -⟩ := exists_orientation_of_le hle o₀
    have : PreconnectedSpace (U x) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    have hC := isOrientation_isLocalCycleAt o hn h0 (hint _)
    rcases hC.eq_or_eq_reverse h0 (hO.pullback (hj (U x)).isLocalHomeomorph) with h | h
    · exact ⟨o, fun z p hz =>
        mapsOrientation_pullbackOrientation_self hO (hj _).injective z p ((h z p).1 hz)⟩
    · refine ⟨-o, fun z p hz => ?_⟩
      have h1 : IsLocalCycleAt o (-z) p := hz.neg_of_toFun_eq_neg (_root_.neg_neg (o.toFun p)).symm
      have h2 := (h (-z) p).1 h1
      rw [neg_neg] at h2
      exact mapsOrientation_pullbackOrientation_self hO (hj _).injective z p h2
  choose o ho using hloc
  -- two of them agree at common points
  have hagree : ∀ x y (p : M) (hx : p ∈ U x) (hy : p ∈ U y),
      ((o x).toFun ⟨p, hx⟩ : _root_.Orientation ℝ E (Fin (finrank ℝ E))) =
        (o y).toFun ⟨p, hy⟩ := by
    intro x y p hx hy
    obtain ⟨_, hN, z, -, hz⟩ := (hO.pullback (hj (U x ⊓ U y)).isLocalHomeomorph).exists_nhds
      ⟨p, hx, hy⟩
    have hzp := hz _ (mem_of_mem_nhds hN)
    -- the two restrictions have a common representative
    have key : ∀ (v : M) (hV : U x ⊓ U y ≤ U v),
        ∃ oW : Manifold.Orientation I (U x ⊓ U y : Opens M),
          (∀ q, (oW.toFun q : _root_.Orientation ℝ E (Fin (finrank ℝ E))) =
            (o v).toFun ⟨q, hV q.2⟩) ∧ IsLocalCycleAt oW z ⟨p, hx, hy⟩ := by
      intro v hV
      obtain ⟨oW, hoW, hpres⟩ := exists_orientation_of_le hV (o v)
      let i : C((U x ⊓ U y : Opens M), U v) := ⟨Opens.inclusion hV, continuous_inclusion hV⟩
      refine ⟨oW, hoW, ?_⟩
      have hCW := isOrientation_isLocalCycleAt oW hn h0 (hint _)
      refine (hCW.iff_of_common (hO.pullback (hj _).isLocalHomeomorph) ?_ z).2 hzp
      obtain ⟨_, hN', z', -, hz'⟩ := hCW.exists_nhds ⟨p, hx, hy⟩
      have hz'p := hz' _ (mem_of_mem_nhds hN')
      refine ⟨z', hz'p, pullbackOrientation_of_push (hj _).injective ?_⟩
      rw [show j (U x ⊓ U y) = (j (U v)).comp i from rfl, singularChainPush_comp]
      exact ho v _ _ (IsLocalCycleAt.push hn i (hint _ _) (hint _ _)
        ((contMDiff_inclusion (I := I) (n := 1) hV).mdifferentiableAt one_ne_zero)
        (Orientation.preserves_iff_forall_preservesAt.1 hpres _)
        (fun q hq => Subtype.ext (congrArg Subtype.val hq :)) hz'p)
    obtain ⟨o₁, h₁, hz₁⟩ := key x inf_le_left
    obtain ⟨o₂, h₂, hz₂⟩ := key y inf_le_right
    exact (h₁ ⟨p, hx, hy⟩).symm.trans
      ((Orientation.toFun_eq_of_isLocalCycleAt hn h0 hz₁ hz₂).trans (h₂ ⟨p, hx, hy⟩))
  let og : Manifold.Orientation I M := ⟨fun p => (o p).toFun ⟨p, hxU p⟩, fun p₀ => by
    have h1 := ((hj (U p₀)).isOpenMap.nhds_le ⟨p₀, hxU p₀⟩)
      (Filter.image_mem_map ((o p₀).locally_const ⟨p₀, hxU p₀⟩))
    filter_upwards [h1] with p hp
    obtain ⟨q, ⟨A, hA, hAo⟩, rfl⟩ := hp
    refine ⟨A, fun v => ?_, ?_⟩
    · have h := hA v
      rw [tangentCoordChange_opens] at h
      exact h
    · show _root_.Orientation.map _ A ((o q.1).toFun ⟨q.1, _⟩) = _
      rw [show ((o q.1).toFun ⟨q.1, hxU q.1⟩ : _root_.Orientation ℝ E (Fin (finrank ℝ E))) =
        (o p₀).toFun q from hagree _ _ q.1 (hxU _) q.2]
      exact hAo⟩
  refine ⟨og, fun z p => ?_⟩
  have hU : og.restrictOpens (U p) = o p := Orientation.ext fun q =>
    (hagree q.1 p q.1 (hxU _) q.2 :)
  have hC := isOrientation_isLocalCycleAt og hn h0 fun y => BoundarylessManifold.isInteriorPoint
  refine (hC.iff_of_common hO ?_ z).symm
  obtain ⟨_, hN, w, -, hw⟩ :=
    (isOrientation_isLocalCycleAt (o p) hn h0 (hint _)).exists_nhds ⟨p, hxU p⟩
  have hwp : IsLocalCycleAt (o p) w ⟨p, hxU p⟩ := hw _ (mem_of_mem_nhds hN)
  refine ⟨singularChainPush n (j (U p)) w, ?_, ho p w _ hwp⟩
  exact IsLocalCycleAt.push hn (j (U p)) (hint _ _) BoundarylessManifold.isInteriorPoint
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (hU ▸ Orientation.preserves_iff_forall_preservesAt.1 (og.restrictOpens_preserves (U p)) _)
    (fun q hq => Subtype.ext hq) hwp

omit [T2Space M] in
/-- **A map which keeps the orientations on chains keeps those of the tangent spaces.** -/
theorem Orientation.preservesAt_of_mapsOrientation (hn : finrank ℝ E = n) (h0 : n ≠ 0)
    {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M'] [T2Space M']
    [BoundarylessManifold I M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'} (f :
        C(M, M'))
    (hf : Function.Injective f) {x : M} (hd : MDifferentiableAt I I f x)
    (hbij : Function.Bijective (mfderiv I I f x))
    (h : MapsOrientation (n := n) f (fun z y => IsLocalCycleAt o z y)
      fun z y => IsLocalCycleAt o' z y) :
    o.PreservesAt o' f x := by
  rcases Orientation.preservesAt_or_neg o o' hbij with h1 | h1
  · exact h1
  obtain ⟨_, hN, z, -, hz⟩ := (isOrientation_isLocalCycleAt o hn h0
    fun y => BoundarylessManifold.isInteriorPoint).exists_nhds x
  have hzx := hz x (mem_of_mem_nhds hN)
  have h2 := hzx.push hn f BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint hd h1 (fun y hy => hf hy)
  have h3 : o'.toFun (f x) = (-o').toFun (f x) :=
    Orientation.toFun_eq_of_isLocalCycleAt hn h0 (h z x hzx) h2
  exact absurd h3 (Module.Ray.ne_neg_self _)

end FurtherProofs.RationalSurgery.Manifold
