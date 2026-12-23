/-
Isomorphisms of bundles over orbifolds are maps of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# Isomorphisms are maps of bundles

An isomorphism of two bundles of quaternion algebras over a partial homeomorphism of orbifolds which
keeps the orientation is a map of bundles: it determines matrices between the frames and a one-form,
the difference of the connections.  At regular points these do not depend on the lift, and at the
singular points they belong to the lift of the isomorphism.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap`
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_derivMatrix`: the matrices of
  given lifts.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_one`: two bundles over one
  orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X'}
  {e e₁ : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
  {W W₁ : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C C₁ : Cover I' X' → Matrix (Fin n) (Fin n) ℝ}
  {c c₁ : Cover I' X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {y : Cover I' X'}

/-- A map of the bundles over the manifolds which is given by the isomorphisms `U` at the regular
points and at the chosen point over `x`. -/
private structure IsLocalMap (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph X' X) (U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : X')
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) (W : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (C : Cover I' X' → Matrix (Fin n) (Fin n) ℝ)
    (c : Cover I' X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop extends OrbifoldSpace.IsLift j x e where
  isBundleMap : F'.onCover.IsBundleMap F.onCover e W C c
  apply_eq {y : Cover I' X'} : y ∈ e.source → y ∈ insert (lift x) regular → W y = U (proj y)

/-- A section over the manifold with a given value. -/
private theorem exists_isSmoothAt (F : QuaternionBundle T) (z : Cover I X) (v : ℍ[ℝ]) :
    ∃ φ, F.cover.IsSmoothAt φ z ∧ φ z = v :=
  ⟨fun w => (F.cover.turn (T.cover.index z) w).symm (F.cover.turn (T.cover.index z) z v),
    (contMDiffAt_const (c := F.cover.turn (T.cover.index z) z v)).congr_of_eventuallyEq
      (.of_forall fun w => (F.cover.turn (T.cover.index z) w).apply_symm_apply _),
    (F.cover.turn (T.cover.index z) z).symm_apply_apply _⟩

/-- **At regular points** the matrices and the difference of the connections do not depend on the
lift. -/
private theorem IsLocalMap.eq_of_regular (h : F'.IsLocalMap F j U x e W C c)
    (h₁ : F'.IsLocalMap F j U (proj y) e₁ W₁ C₁ c₁) (hy : y ∈ e.source) (hr : y ∈ regular) :
    C y = C₁ (lift (proj y)) ∧ c y = c₁ (lift (proj y)) := by
  have hC : C y = C₁ (lift (proj y)) := by
    rw [← derivMatrix_eq_of_isBundleMap h.isBundleMap hy,
      ← derivMatrix_eq_of_isBundleMap h₁.isBundleMap h₁.lift_mem_source,
      h.toIsLift.derivMatrix_eq T' T hy hr h₁.toIsLift]
  refine ⟨hC, PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)⟩
  · rw [Quaternion.re_sub, h.isBundleMap.re_eq_zero, h₁.isBundleMap.re_eq_zero, sub_zero]
  have hz := (h.mem_regular_iff hy).2 hr
  have h0 : e₁ (lift (proj y)) = lift (proj (e y)) :=
    h₁.apply_lift.trans (congrArg lift (h.proj_apply hy).symm)
  have hWW : W₁ (lift (proj y)) = W y := by
    rw [h.apply_eq hy (.inr hr), h₁.apply_eq h₁.lift_mem_source (mem_insert _ _), proj_lift]
  obtain ⟨φ, hφ, hφ'⟩ := exists_isSmoothAt F (e y) (W y v)
  have h1 := h.isBundleMap.deriv_comp i hy hφ.isDiffAt
  -- the section at the chosen point
  have hm : lift (proj (e y)) ∈
      ((move (base (e y))).restrOpen regular isOpen_regular).source :=
    ⟨lift_mem_source _, lift_mem_regular_iff.2 hz⟩
  have hm' : lift (proj y) ∈ ((move (base y)).restrOpen regular isOpen_regular).source :=
    ⟨lift_mem_source _, lift_mem_regular_iff.2 hr⟩
  have h2 : F.cover.IsDiffAt φ
      ((move (base (e y))).restrOpen regular isOpen_regular (lift (proj (e y)))) := by
    show F.cover.IsDiffAt φ (move (base (e y)) (lift (proj (e y))))
    rw [move_base]
    exact hφ.isDiffAt
  have h3 (l : Fin n) : F.cover.deriv l (φ ∘ move (base (e y))) (lift (proj (e y))) =
      F.cover.deriv l φ (e y) := by
    refine ((F.isIdentification_move _).deriv_comp hm h2 l).trans ?_
    show F.cover.deriv l φ (move (base (e y)) (lift (proj (e y)))) = _
    rw [move_base]
  have h4 : F.cover.IsDiffAt (φ ∘ move (base (e y))) (e₁ (lift (proj y))) := by
    rw [h0]
    exact ((F.isIdentification_move _).isDiffAt_comp_iff hm).2 h2
  have h5 := h₁.isBundleMap.deriv_comp i h₁.lift_mem_source h4
  -- the sections on the first orbifold correspond
  have h6 := h.isBundleMap.isSmoothAt_comp hy hφ
  have h7 : F'.cover.deriv i (fun w => (W₁ w).symm ((φ ∘ move (base (e y))) (e₁ w)))
      (lift (proj y)) = F'.cover.deriv i (fun w => (W w).symm (φ (e w))) y := by
    have h8 : F'.cover.IsDiffAt (fun w => (W w).symm (φ (e w)))
        ((move (base y)).restrOpen regular isOpen_regular (lift (proj y))) := by
      show F'.cover.IsDiffAt _ (move (base y) (lift (proj y)))
      rw [move_base]
      exact h6.isDiffAt
    have h9 := (F'.isIdentification_move (base y)).deriv_comp hm' h8 i
    have h10 : (move (base y)).restrOpen regular isOpen_regular (lift (proj y)) = y := move_base y
    rw [h10] at h9
    refine Eq.trans (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq ?_ i) h9
    have h11 : Tendsto (move (base y)) (𝓝 (lift (proj y))) (𝓝 y) := by
      have h12 := ((move (base y)).continuousAt (lift_mem_source y)).tendsto
      rwa [move_base] at h12
    filter_upwards [h.toIsLift.comp_move_eventuallyEq hy hr h₁.toIsLift,
      ((move (base y)).restrOpen regular isOpen_regular).open_source.mem_nhds hm',
      e₁.open_source.mem_nhds h₁.lift_mem_source, h11.eventually (e.open_source.mem_nhds hy)]
      with w hw hwm hw₁ hwe
    have h12 : W₁ w = W (move (base y) w) := by
      rw [h₁.apply_eq hw₁ (.inr hwm.2),
        h.apply_eq hwe (.inr ((move_mem_regular_iff _ hwm.1).2 hwm.2)), proj_move _ hwm.1]
    show (W₁ w).symm (φ (move (base (e y)) (e₁ w))) =
      (W (move (base y) w)).symm (φ (e (move (base y) w)))
    rw [h12]
    exact congrArg (fun z => (W (move (base y) w)).symm (φ z)) hw.symm
  have h8 : (φ ∘ move (base (e y))) (lift (proj (e y))) = W y v := by
    rw [Function.comp_apply, move_base, hφ']
  have h9 : ∑ l, C y i l • F.onCover.deriv l (φ ∘ move (base (e y))) (lift (proj (e y))) =
      ∑ l, C y i l • F.onCover.deriv l φ (e y) :=
    Finset.sum_congr rfl fun l _ => congrArg (C y i l • ·) (h3 l)
  have h10 := h5.symm.trans (h7.trans h1)
  rw [h0, h8, hWW, ← hC, h9, hφ', LinearIsometryEquiv.symm_apply_apply] at h10
  have h11 := sub_right_inj.1 h10
  rw [Ring.lie_def, Ring.lie_def] at h11
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, ← h11, sub_self]

/-- Maps of the bundles over lifts fit together. -/
private theorem isBundleMap_of_forall (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    {B : X' → Matrix (Fin n) (Fin n) ℝ} {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hb : ∀ x i, (b x i).re = 0) (h : ∀ x ∈ j.source, ∃ e W C c, F'.IsLocalMap F j U x e W C c ∧
      C (lift x) = B x ∧ c (lift x) = b x) : F'.IsBundleMap F j U B b where
  exists_lift {x} hx := by
    obtain ⟨e, W, C, c, h1, hC, hc⟩ := h x hx
    refine ⟨e, W, C, c, h1.toIsLift, h1.isBundleMap, fun {y} hy hy' => ⟨h1.apply_eq hy hy', ?_⟩⟩
    obtain rfl | hr := hy'
    · rw [proj_lift]
      exact ⟨hC, hc⟩
    · obtain ⟨e₁, W₁, C₁, c₁, h2, hC, hc⟩ := h (proj y) (h1.proj_mem_source hy)
      rw [← hC, ← hc]
      exact h1.eq_of_regular h2 hy hr
  map_mul := hmul
  re_eq_zero := hb

variable [I'.Boundaryless]

/-- Isomorphisms over a lift are multiplicative if they are so at the regular points. -/
theorem map_mul_of_isCoveredLift
    (h : F'.toMetricBundle.IsCoveredLift F.toMetricBundle j U x e W)
    (hmul : ∀ z ∈ e.source, z ∈ regular → ∀ p q, U (proj z) (p * q) = U (proj z) p * U (proj z) q)
    (hy : y ∈ e.source) (p q : ℍ[ℝ]) :
    W y (p * q) = W y p * W y q := by
  set k := T.cover.index (e y)
  set l := T'.cover.index y
  let f (p : ℍ[ℝ]) (z : Cover I' X') : ℍ[ℝ] :=
    F.cover.turn k (e z) (W z ((F'.cover.turn l z).symm p))
  have hf (p : ℍ[ℝ]) : ContinuousAt (f p) y := (h.isCovered k l y hy (T.cover.mem_source_index _)
    (T'.cover.mem_source_index _)).continuousAt.clm_apply continuousAt_const
  have hf' (p : ℍ[ℝ]) : f (F'.cover.turn l y p) y = F.cover.turn k (e y) (W y p) :=
    congrArg (fun q => F.cover.turn k (e y) (W y q)) ((F'.cover.turn l y).symm_apply_apply p)
  have h1 (z : Cover I' X') (p q : ℍ[ℝ]) : F.cover.turn k (e z) (p * q) =
      F.cover.turn k (e z) p * F.cover.turn k (e z) q := F.onCover.turn_mul k (e z) p q
  have h2 (z : Cover I' X') (p q : ℍ[ℝ]) : F'.cover.turn l z (p * q) =
      F'.cover.turn l z p * F'.cover.turn l z q := F'.onCover.turn_mul l z p q
  have h3 (z : Cover I' X') (p q : ℍ[ℝ]) : (F'.cover.turn l z).symm (p * q) =
      (F'.cover.turn l z).symm p * (F'.cover.turn l z).symm q :=
    (F'.cover.turn l z).injective (by simp [h2])
  have h4 (p q : ℍ[ℝ]) : f (p * q) y = f p y * f q y := by
    refine tendsto_nhds_unique_of_frequently_eq (hf _) ((hf p).mul (hf q))
      (((mem_closure_iff_frequently.1 (dense_regular y)).and_eventually
        (e.open_source.mem_nhds hy)).mono fun z hz => ?_)
    show F.cover.turn k (e z) _ = F.cover.turn k (e z) _ * F.cover.turn k (e z) _
    rw [h3, h.apply_eq hz.2 (.inr hz.1), hmul z hz.2 hz.1, h1]
  refine (F.cover.turn k (e y)).injective ?_
  rw [h1, ← hf', ← hf', ← hf', ← h4, h2]

/-- An isomorphism over a lift is a map of the bundles. -/
private theorem exists_isLocalMap (hj : T'.IsPositive T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (h : F'.toMetricBundle.IsCoveredLift F.toMetricBundle j U x e W) :
    ∃ W₁ C c, F'.IsLocalMap F j U x e W₁ C c := by
  classical
  let W₁ (y : Cover I' X') : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if y ∈ e.source then W y else .refl ℝ ℍ[ℝ]
  have h1 {y : Cover I' X'} (hy : y ∈ e.source) : W₁ y = W y := if_pos hy
  have h2 : F'.cover.IsCovered F.cover e W₁ := fun k l y hy hk hl =>
    (h.isCovered k l y hy hk hl).congr_of_eventuallyEq <| by
      filter_upwards [e.open_source.mem_nhds hy] with z hz
      rw [InstantonKnot.MetricBundle.readMap, h1 hz]
      rfl
  have h3 (y : Cover I' X') (p q : ℍ[ℝ]) : W₁ y (p * q) = W₁ y p * W₁ y q := by
    by_cases hy : y ∈ e.source
    · rw [h1 hy, map_mul_of_isCoveredLift h (fun z _ _ => hmul (proj z)) hy]
    · simp only [W₁, if_neg hy, LinearIsometryEquiv.coe_refl, id]
  obtain ⟨C, c, h4⟩ := InstantonKnot.QuaternionBundle.exists_isBundleMap (F := F.onCover)
    (F' := F'.onCover) (hj.cover h.toIsLift) h3 h2
  exact ⟨W₁, C, c, h.toIsLift, h4, fun hy hy' => (h1 hy).trans (h.apply_eq hy hy')⟩

/-- Where the bundles are identified and the isomorphisms are the identity, the frames and the
connections correspond. -/
private theorem IsLocalMap.eq_of_isLift {i : OpenPartialHomeomorph X' X}
    (h : F'.IsLocalMap F j U x e₁ W C c) (he : F'.toMetricBundle.IsLift F.toMetricBundle i x e)
    (hs : e₁.source ⊆ e.source) (he₁ : ⇑e₁ = e) (hU : ∀ y ∈ e.source, U (proj y) = .refl ℝ ℍ[ℝ]) :
    C (lift x) = 1 ∧ c (lift x) = 0 := by
  have hC {y : Cover I' X'} (hy : y ∈ e₁.source) (hy' : y ∈ insert (lift x) regular) : C y = 1 := by
    rw [← derivMatrix_eq_of_isBundleMap h.isBundleMap hy, he₁]
    refine T.cover.eq_of_sum_smul_frame_eq (x := e y) fun i => ?_
    refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y i).symm.trans
      ((he.mfderiv_frame i (hs hy) hy').trans ?_)
    simp [Matrix.one_apply]
  have hc {y : Cover I' X'} (hy : y ∈ e₁.source) (hr : y ∈ regular) : c y = 0 := by
    refine PiLp.ext fun i => InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      (h.isBundleMap.re_eq_zero y i) fun v => ?_
    obtain ⟨φ, hφ, hφ'⟩ := exists_isSmoothAt F (e y) v
    have h1 := h.isBundleMap.deriv_comp (φ := φ) i hy (by rw [he₁]; exact hφ.isDiffAt)
    rw [he₁] at h1
    have h2 : (fun y => (W y).symm (φ (e y))) =ᶠ[𝓝 y] φ ∘ e := by
      filter_upwards [e₁.open_source.mem_nhds hy, isOpen_regular.mem_nhds hr] with z hz hz'
      rw [h.apply_eq hz (.inr hz'), hU z (hs hz)]
      rfl
    have h3 : F'.cover.deriv i (φ ∘ e) y = F.cover.deriv i φ (e y) :=
      he.isIdentification.deriv_comp ⟨hs hy, hr⟩ hφ.isDiffAt i
    have h4 : F.cover.deriv i φ (e y) =
        (W y).symm (∑ l, C y i l • F.cover.deriv l φ (e y)) - ⁅c y i, (W y).symm (φ (e y))⁆ :=
      ((InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h2 i).trans h3).symm.trans h1
    rw [hC hy (.inr hr), h.apply_eq hy (.inr hr), hU y (hs hy), hφ'] at h4
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h4
    exact sub_eq_self.1 h4.symm
  refine ⟨hC h.lift_mem_source (mem_insert _ _), ?_⟩
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  have h1 := ContMDiffAt.continuousAt (h.isBundleMap.isSmoothAt_shift h.lift_mem_source)
  have h2 := tendsto_nhds_unique (h1.continuousWithinAt (s := regular)).tendsto
    (tendsto_const_nhds.congr' (f₁ := fun _ => 0) ?_)
  · exact (F'.forms.cover.turn (T'.cover.index (lift x)) (lift x)).map_eq_zero_iff.1 h2
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (e₁.open_source.mem_nhds h.lift_mem_source)] with y hr hy
    rw [InstantonKnot.MetricBundle.read, hc hy hr, map_zero]

/-- **Isomorphisms of bundles** are maps of bundles.  The matrices at a singular point may be those
of any lift of the isomorphism. -/
theorem exists_isBundleMap_of_derivMatrix (hj : T'.IsPositive T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) {B : X' → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ x ∈ j.source, ∃ e W, F'.toMetricBundle.IsCoveredLift F.toMetricBundle j U x e W ∧
      T'.cover.derivMatrix T.cover e (lift x) = B x) : ∃ b, F'.IsBundleMap F j U B b := by
  have h (x : X') : ∃ b : PiLp 2 fun _ : Fin n => ℍ[ℝ], (∀ i, (b i).re = 0) ∧ (x ∈ j.source →
      ∃ e W C c, F'.IsLocalMap F j U x e W C c ∧ C (lift x) = B x ∧ c (lift x) = b) := by
    by_cases hx : x ∈ j.source
    · obtain ⟨e, W, h1, hB⟩ := hU x hx
      obtain ⟨W₁, C, c, h2⟩ := exists_isLocalMap hj hmul h1
      exact ⟨c (lift x), h2.isBundleMap.re_eq_zero _, fun _ => ⟨e, W₁, C, c, h2,
        (derivMatrix_eq_of_isBundleMap h2.isBundleMap h2.lift_mem_source).symm.trans hB, rfl⟩⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h hx⟩
  choose b hb h using h
  exact ⟨b, isBundleMap_of_forall hmul hb h⟩

/-- **Isomorphisms of two bundles over an orbifold** are maps of bundles if they are given near each
point over the identity of the manifold. -/
theorem exists_isBundleMap_one [I.Boundaryless] {F F' : QuaternionBundle T}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : ∀ x, ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F.toMetricBundle.IsCoveredLift F'.toMetricBundle (.refl X) U x (.ofSet s hs) W) :
    ∃ b, F.IsBundleMap F' (.refl X) U (fun _ => 1) b := by
  have h1 (x : X) : T.cover.derivMatrix T.cover id (lift x) = 1 := by
    refine T.cover.eq_of_sum_smul_frame_eq (x := lift x) fun i => ?_
    have h2 : ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • T.cover.frame j (lift x) =
      T.cover.frame i (lift x) := by simp [Matrix.one_apply]
    exact (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T.cover _ _ i).symm.trans
      ((congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i (lift x))) mfderiv_id).trans h2.symm)
  refine exists_isBundleMap_of_derivMatrix (MetricFrame.isPositive_of_det_pos fun x _ => ?_) hmul
    fun x _ => ?_
  all_goals obtain ⟨s, hs, W, h⟩ := hU x
  exacts [⟨_, h.toIsLift, by simp [h1]⟩, ⟨_, W, h, h1 x⟩]

/-- **Isomorphisms of bundles** are maps of bundles.  Where the bundles are identified and the
isomorphisms are the identity, the frames and the connections correspond. -/
theorem exists_isBundleMap (hj : T'.IsPositive T j) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U) :
    ∃ B b, F'.IsBundleMap F j U B b ∧ ∀ s, ∀ hs : IsOpen s,
      F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen s hs) →
        (∀ x ∈ s, U x = .refl ℝ ℍ[ℝ]) → ∀ x ∈ j.source ∩ s, B x = 1 ∧ b x = 0 := by
  have h (x : X') : ∃ (B : Matrix (Fin n) (Fin n) ℝ) (b : PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      (∀ i, (b i).re = 0) ∧ (x ∈ j.source → (∃ e W C c, F'.IsLocalMap F j U x e W C c ∧
        C (lift x) = B ∧ c (lift x) = b) ∧ ∀ s, ∀ hs : IsOpen s,
          F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen s hs) →
            (∀ x ∈ s, U x = .refl ℝ ℍ[ℝ]) → x ∈ s → B = 1 ∧ b = 0) := by
    by_cases hx : x ∈ j.source
    swap
    · exact ⟨1, 0, fun _ => rfl, fun h => absurd h hx⟩
    by_cases h0 : ∃ s, ∃ hs : IsOpen s,
        F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen s hs) ∧
          (∀ x ∈ s, U x = .refl ℝ ℍ[ℝ]) ∧ x ∈ s
    · obtain ⟨s, hs, hF, hUs, hxs⟩ := h0
      obtain ⟨e, he⟩ := hF x ⟨hx, hxs⟩
      obtain ⟨s₁, hs₁, W, -, h1⟩ := he.exists_isCoveredLift
      obtain ⟨W₁, C, c, h2⟩ := exists_isLocalMap hj hmul (U := U) (h1.congr fun y hy =>
        ⟨(he.proj_mem_source hy.1).1, rfl, hUs _ (he.proj_mem_source hy.1).2⟩)
      exact ⟨1, 0, fun _ => rfl, fun _ => ⟨⟨_, W₁, C, c, h2, h2.eq_of_isLift he
        inter_subset_left rfl fun y hy => hUs _ (he.proj_mem_source hy).2⟩,
          fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨e, W, h1⟩ := hU x hx
      obtain ⟨W₁, C, c, h2⟩ := exists_isLocalMap hj hmul h1
      exact ⟨C (lift x), c (lift x), h2.isBundleMap.re_eq_zero _, fun _ => ⟨⟨_, W₁, C, c, h2, rfl,
        rfl⟩, fun s hs hF hUs hxs => absurd ⟨s, hs, hF, hUs, hxs⟩ h0⟩⟩
  choose B b hb h using h
  exact ⟨B, b, isBundleMap_of_forall hmul hb fun x hx => (h x hx).1, fun s hs hF hUs x hx =>
    (h x hx.1).2 s hs hF hUs hx.2⟩

end FurtherProofs.Orbifold.QuaternionBundle
