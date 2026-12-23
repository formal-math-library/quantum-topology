/-
Isomorphic bundles over an orbifold whose metric stays the same.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation

/-!
# Isomorphic bundles over a given metric

A bundle over an orbifold may be carried to another orbifold with a metric.  Let it be isomorphic to
a second bundle there, and over an open set let the isomorphism be the conjugation by a section of
unit quaternions.  Then the carried bundle may be chosen such that it is the second bundle with its
connection near a closed part of the open set.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_agreesAlong_of_conj`
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Isomorphisms with a bundle whose fibres are identified anew. -/
private theorem isCoveredLift_withFibres {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {S : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F'.IsCoveredLift F.toMetricBundle j U x e S) {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((R (proj y)).symm p))
    (hmul : ∀ x p q, R x (p * q) = R x p * R x q) {Y : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hY : ∀ y ∈ j.source, Y y = (U y).trans (R (j y))) :
    F'.IsCoveredLift (F.withFibres R hR hmul).toMetricBundle j Y x e
      fun y => (S y).trans (R (proj (e y))) where
  toIsLift := h.toIsLift
  isCovered a l y hy ha hl := by
    refine (h.isCovered a l y hy ha hl).congr_of_eventuallyEq (.of_forall fun z => ?_)
    refine ContinuousLinearMap.ext fun p => ?_
    show F.cover.turn a (e z) ((R (proj (e z))).symm (R (proj (e z))
      (S z ((F'.cover.turn l z).symm p)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  apply_eq hy hy' := by rw [h.apply_eq hy hy', h.proj_apply hy, hY _ (h.proj_mem_source hy)]

/-- The conjugation by a section of unit quaternions is an automorphism of the bundle. -/
private theorem isCoveredLift_conj {O : Set X} (hO : IsOpen O) {w : X → ℍ[ℝ]} (hw : F.IsSmooth w)
    {K : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hK : ∀ y ∈ O, w y ≠ 0 ∧ ∀ q, K y q = w y * q * (w y)⁻¹) {x : X} (hx : x ∈ O) :
    F.IsCoveredLift F.toMetricBundle (.ofSet O hO) K x
      (.ofSet (proj ⁻¹' O) (hO.preimage continuous_proj)) (K ∘ proj) where
  toIsLift := isLift_ofSet hO hx
  isCovered := InstantonKnot.MetricBundle.isCovered_of_forall fun f y hy hf => by
    have h1 : F.cover.IsSmoothAt (w ∘ proj) y := InstantonKnot.MetricBundle.isSmooth_iff.1 hw y
    refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
      (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
        (InstantonKnot.QuaternionBundle.isSmoothAt_inv (Q := F.onCover) h1 (hK _ hy).1) hf)
          h1).congr_of_eventuallyEq ?_
    filter_upwards [(hO.preimage continuous_proj).mem_nhds hy] with z hz
    obtain ⟨h2, h3⟩ := hK _ hz
    refine (K (proj z)).injective ?_
    rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, h3]
    simp [mul_assoc, h2]
  apply_eq _ _ := rfl

/-- The identity is a lift of the identity, with the frames. -/
private theorem derivMatrix_id (T : MetricFrame I X n) (y : Cover I X) :
    T.cover.derivMatrix T.cover id y = 1 := by
  refine T.cover.eq_of_sum_smul_frame_eq (x := y) fun i => ?_
  have h2 : ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • T.cover.frame j y = T.cover.frame i y := by
    simp [Matrix.one_apply]
  exact (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T.cover _ _ i).symm.trans
    ((congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i y)) mfderiv_id).trans h2.symm)

variable [I'.Boundaryless]

/-- An isomorphism which is over `O` the conjugation by `w`, at the singular points as well. -/
private theorem exists_conjFibre (hj : j.target = univ) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.IsCovered F.toMetricBundle j U) {O : Set X} (hO : IsOpen O) {w : X → ℍ[ℝ]}
    (hw : F.IsSmooth w) (hw1 : ∀ y ∈ O, ‖w y‖ = 1)
    (hF : ∀ x ∈ j.source, j x ∈ O → F'.AgreesAt F.toMetricBundle j x)
    (hUw : ∀ x ∈ j.source, j x ∈ O → lift x ∈ (regular : Set (Cover I' X')) →
      ∀ q, U x q = w (j x) * q * (w (j x))⁻¹) :
    ∃ R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ y p q, R y (p * q) = R y p * R y q) ∧
      (∀ p, @Measurable X ℍ[ℝ] (borel X) (borel ℍ[ℝ]) fun y => R y p) ∧
      F'.IsCovered F.toMetricBundle j (fun x => R (j x)) ∧
      EqOnRegular I' (fun x => R (j x)) U j.source ∧
      ∀ y ∈ O, ∀ q, R y q = w y * q * (w y)⁻¹ := by
  classical
  obtain ⟨R₀, hR₀, hc₀, h₀⟩ := hU.exists_measurable_fibre
  have hR (y : X) : ∃ R : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (y ∈ O → ∀ q, R q = w y * q * (w y)⁻¹) ∧ (y ∉ O → R = R₀ y) := by
    by_cases hy : y ∈ O
    · exact (exists_forall_eq_mul_mul_inv (hw1 y hy)).imp fun R hR => ⟨fun _ => hR, absurd hy⟩
    · exact ⟨R₀ y, fun h => absurd h hy, fun _ => rfl⟩
  choose R hRO hRO' using hR
  have hRU : EqOnRegular I' (fun x => R (j x)) U j.source := fun z hz hzj => by
    by_cases hy : j (proj z) ∈ O
    · exact LinearIsometryEquiv.ext fun q =>
        (hRO _ hy q).trans (hUw _ hzj hy (lift_mem_regular_iff.2 hz) q).symm
    · exact (hRO' _ hy).trans (h₀ z hz hzj)
  have hOj : IsOpen (j.source ∩ j ⁻¹' O) := j.isOpen_inter_preimage hO
  have hcO : F'.IsCovered F.toMetricBundle (j.restrOpen _ hOj) fun x => R (j x) :=
    .of_forall fun x hx => by
      obtain ⟨i, hi, hij, hi'⟩ := hF x hx.1 hx.2.2
      have h1 : i x = j x := hij.eq_of_nhds
      have h2 : F.IsCovered F.toMetricBundle (.ofSet O hO) R := fun y hy =>
        ⟨_, _, isCoveredLift_conj hO hw
          (fun y hy => ⟨norm_ne_zero_iff.1 (by simp [hw1 y hy]), hRO y hy⟩) hy⟩
      refine ⟨fun x => (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans (R (i x)), ?_,
        i.trans (.ofSet O hO), ⟨hi, (h1 ▸ hx.2.2 : i x ∈ O)⟩, hij, hi'.isCovered.trans h2⟩
      filter_upwards [hij] with y hy
      rw [hy]
      rfl
  have hc : F'.IsCovered F.toMetricBundle j fun x => R (j x) := fun x hx => by
    by_cases hxO : j x ∈ O
    · obtain ⟨e, S, he⟩ := hcO x ⟨hx, hx, hxO⟩
      exact ⟨e, S, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl, rfl⟩⟩
    · obtain ⟨e, S, he⟩ := hc₀ x hx
      refine ⟨e, S, he.toIsLift, he.isCovered, fun {y} hy hy' => (he.apply_eq hy hy').trans ?_⟩
      obtain rfl | hr := hy'
      · rw [proj_lift, hRO' _ hxO]
      · exact (h₀ y hr (he.proj_mem_source hy)).trans (hRU y hr (he.proj_mem_source hy)).symm
  refine ⟨R, fun y p q => ?_, fun p => ?_, hc, hRU, hRO⟩
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y :=
      ⟨j.symm y, j.map_target (hj ▸ mem_univ y), j.right_inv (hj ▸ mem_univ y)⟩
    obtain ⟨e, S, he⟩ := hc x hx
    have h2 := he.apply_eq he.lift_mem_source (mem_insert _ _)
    rw [proj_lift] at h2
    rw [← h2]
    refine map_mul_of_isCoveredLift he (fun z hz hr p q => ?_) he.lift_mem_source p q
    rw [show R (j (proj z)) = U (proj z) from hRU z hr (he.proj_mem_source hz), hmul]
  · borelize X ℍ[ℝ]
    have h1 : (fun y => R y p) = fun y => if y ∈ O then w y * p * (w y)⁻¹ else R₀ y p :=
      funext fun y => by
        by_cases hy : y ∈ O
        · rw [hRO y hy, if_pos hy]
        · rw [hRO' y hy, if_neg hy]
    have h2 := hw.stronglyMeasurable.measurable
    exact h1 ▸ Measurable.ite hO.measurableSet ((h2.mul_const p).mul h2.inv) (hR₀ p)

variable [I.Boundaryless] [T2Space X]

/-- Where the bundles `F` and `G` on the same orbifold have the same sections, the connection of `G`
may be changed to that of `F`. -/
private theorem exists_recentred {G : QuaternionBundle T} {O C : Set X}
    (hO : IsOpen O) (hC : IsClosed C) (hCO : C ⊆ O) (h : ∀ x ∈ O, ∃ S,
      F.IsCoveredLift G.toMetricBundle (.ofSet O hO) (fun _ => .refl ℝ ℍ[ℝ]) x
        (.ofSet (proj ⁻¹' O) (hO.preimage continuous_proj)) S) :
    ∃ A, ∃ hA : G.IsConnection A, ∀ s, ∀ hs : IsOpen s, s ⊆ C →
      F.IsIdentification (G.recentre hA.1).toMetricBundle (.ofSet s hs) := by
  have hp : T.IsPositive T (.ofSet O hO) := MetricFrame.isPositive_of_det_pos fun x hx =>
    ⟨_, isLift_ofSet hO hx, (congrArg Matrix.det (derivMatrix_id T (lift x))).trans_gt (by simp)⟩
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (F' := F) (F := G) (B := fun _ => 1) hp
    (fun _ _ _ => rfl) fun x hx => (h x hx).elim fun S hS => ⟨_, S, hS, derivMatrix_id T (lift x)⟩
  obtain ⟨φ, hφ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl hC
    (disjoint_compl_left_iff_subset.2 hCO)
  have h2 (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v := PiLp.ext fun i => by
    rw [InstantonKnot.formMap_apply_eq]
    simp [Matrix.one_apply]
  have h3 := hb.symm hp
  simp only [inv_one] at h3
  have hA : G.IsConnection fun y => φ y • -b y := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => by simp [hb.re_eq_zero]⟩
    by_cases hy : y ∈ O
    · refine ((h3.isSmoothAt_shift (x := y) hy).smul
        (hφ.isSmoothFunctionAt y)).congr_of_eventuallyEq (.of_forall fun z => ?_)
      exact congrArg (fun v => φ z • -v) (h2 (b z)).symm
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 y hy] with z hz
      simp [hz]
  refine ⟨_, hA, fun s hs hsC => (((hb.recentre hA).restrOpen hs).isIdentification fun x hx =>
    ⟨rfl, rfl, ?_⟩).of_eqOnSource ⟨?_, fun _ _ => rfl⟩⟩
  · show b x + formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (φ x • -b x) = 0
    rw [h2, h1.self_of_nhdsSet x (hsC hx.2), one_smul, add_neg_cancel]
  · exact (inter_eq_right.2 (hsC.trans hCO)).symm

/-- **A bundle which is carried to an orbifold with a metric.**  It is isomorphic to the bundle `F`
there.  Over `O` the bundles have the same sections, and the isomorphism is the conjugation by `w`.
So near the closed set `C` the carried bundle may have the connection of `F`. -/
theorem exists_agreesAlong_of_conj (hp : T'.IsPositive T j) (hj : j.target = univ)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hU : F'.IsCovered F.toMetricBundle j U)
    {O C : Set X} (hO : IsOpen O) (hC : IsClosed C) (hCO : C ⊆ O) {w : X → ℍ[ℝ]}
    (hw : F.IsSmooth w) (hw1 : ∀ y ∈ O, ‖w y‖ = 1)
    (hF : ∀ x ∈ j.source, j x ∈ O → F'.AgreesAt F.toMetricBundle j x)
    (hUw : ∀ x ∈ j.source, j x ∈ O → lift x ∈ (regular : Set (Cover I' X')) →
      ∀ q, U x q = w (j x) * q * (w (j x))⁻¹) :
    ∃ (G : QuaternionBundle T) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ y p q, V y (p * q) = V y p * V y q) ∧
      (∀ y, ∃ e S, F.IsCoveredLift G.toMetricBundle (.refl X) V y e S ∧
        T.cover.derivMatrix T.cover e (lift y) = 1) ∧
      EqOnRegular I' (fun x => V (j x)) (fun x => (U x).symm) j.source ∧
      F'.AgreesAlong G.toMetricBundle j ∧
      ∀ s, ∀ hs : IsOpen s, s ⊆ C → F.IsIdentification G.toMetricBundle (.ofSet s hs) := by
  obtain ⟨R, hR, hRm, hc, hRU, hRO⟩ := exists_conjFibre hj hmul hU hO hw hw1 hF hUw
  have hs (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hRm p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have hR' (y : X) (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
    (R y).injective (by simp [hR])
  have h1 (x : X) (hx : x ∈ O) := isCoveredLift_withFibres (R := fun y => (R y).symm)
    (Y := fun _ => .refl ℝ ℍ[ℝ]) (isCoveredLift_conj (K := R) hO hw
      (fun y hy => ⟨norm_ne_zero_iff.1 (by simp [hw1 y hy]), hRO y hy⟩) hx) hs hR' fun y _ =>
        (LinearIsometryEquiv.self_trans_symm (R y)).symm
  obtain ⟨A, hA, hid⟩ := exists_recentred hO hC hCO fun x hx => ⟨_, h1 x hx⟩
  refine ⟨_, fun y => (R y).symm, hR', fun y => ?_, fun z hz hzj => ?_, ⟨hp, fun x hx => ?_⟩, hid⟩
  · have h1 : F.IsCoveredLift F.toMetricBundle (.refl X) (fun _ => .refl ℝ ℍ[ℝ]) y _
        fun _ => .refl ℝ ℍ[ℝ] :=
      ⟨isLift_refl y, fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl⟩
    have h2 := isCoveredLift_withFibres (R := fun y => (R y).symm) (Y := fun y => (R y).symm) h1 hs
      hR' fun _ _ => rfl
    exact ⟨_, _, ⟨h2.toIsLift, h2.isCovered, h2.apply_eq⟩, derivMatrix_id T _⟩
  · exact congrArg LinearIsometryEquiv.symm (hRU z hz hzj)
  · obtain ⟨e, S, he⟩ := hc x hx
    have h2 := isCoveredLift_withFibres (R := fun y => (R y).symm) (Y := fun _ => .refl ℝ ℍ[ℝ]) he
      hs hR' fun y _ => (LinearIsometryEquiv.self_trans_symm _).symm
    exact ⟨_, _, h2.toIsLift, h2.isCovered, h2.apply_eq⟩

end FurtherProofs.Orbifold.QuaternionBundle
