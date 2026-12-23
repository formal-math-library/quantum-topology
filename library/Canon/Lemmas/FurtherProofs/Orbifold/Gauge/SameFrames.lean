/-
Bundles over an orbifold with the same frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Bundles over the same frames

Two bundles of quaternion algebras over orbifolds with the same frames are isomorphic over an open
piece.  The isomorphism is given near each point by a lift which keeps the frames.  So one of the
bundles may be replaced by an isomorphic one, with the same frames, which is the other bundle on a
smaller piece.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_isBundleMap`: isomorphisms keep the
  frames.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_isIdentification`: a bundle with the
  same frames which is prescribed on a piece.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_one_id)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

omit [I'.Boundaryless] in
/-- An isomorphism of bundles is given over each lift of the map of the orbifolds. -/
private theorem exists_isCovered_restrOpen {x : X'}
    {e e₁ : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {W₁ : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (he : OrbifoldSpace.IsLift j x e)
    (h₁ : F'.toMetricBundle.IsCoveredLift F.toMetricBundle j U x e₁ W₁) :
    ∃ W, F'.cover.IsCovered F.cover (e.restrOpen e₁.source e₁.open_source) W ∧
      ∀ y ∈ e.source ∩ e₁.source, y ∈ regular → W y = U (proj y) := by
  obtain ⟨V, hV, hV1⟩ := (F.isIdentificationOn_of_isMove (φ := e₁.symm.trans e)
    ⟨he.contMDiffOn.comp' h₁.contMDiffOn_symm, h₁.contMDiffOn.comp' he.contMDiffOn_symm,
      fun {w} hw => by
        have h2 := h₁.proj_apply (e₁.map_target hw.1)
        rw [e₁.right_inv hw.1] at h2
        exact (he.proj_apply hw.2).trans h2.symm⟩).exists_isCovered
  have h2 := h₁.isCovered.trans hV h₁.contMDiffOn
  refine ⟨fun z => (W₁ z).trans (V (e₁ z)), .of_forall fun z hz => ⟨_, .rfl, _, ?_, ?_, h2⟩,
    fun y hy hr => ?_⟩
  · have h3 : z ∈ e₁.source := hz.2
    have h4 : z ∈ e.source := hz.1
    simp [h3, e₁.map_source h3, e₁.left_inv h3, h4]
  · filter_upwards [e₁.open_source.mem_nhds hz.2] with w hw
    simp [e₁.left_inv hw]
  · have h3 : e₁ y ∈ (e₁.symm.trans e).source := ⟨e₁.map_source hy.2, by
      show e₁.symm (e₁ y) ∈ e.source
      rw [e₁.left_inv hy.2]
      exact hy.1⟩
    show (W₁ y).trans (V (e₁ y)) = _
    rw [hV1 _ ⟨h3, (h₁.mem_regular_iff hy.2).2 hr⟩, h₁.apply_eq hy.2 (.inr hr)]
    rfl

/-- **Isomorphisms of bundles over identified frames** are given by the identity of the frames, if
the isomorphisms of the fibres over the singular points are chosen for these lifts. -/
theorem MetricFrame.IsIdentification.exists_isBundleMap (hT : T'.IsIdentification T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U) :
    ∃ U' b, F'.IsBundleMap F j U' (fun _ => 1) b ∧
      ∀ x ∈ j.source, lift x ∈ (regular : Set (Cover I' X')) → U' x = U x := by
  classical
  have hD : Dense (proj ⁻¹' {x : X' | lift x ∈ (regular : Set (Cover I' X'))} :
      Set (Cover I' X')) := dense_regular.mono fun y => lift_mem_regular_iff.2
  have h (x : X') (hx : x ∈ j.source) : ∃ e W, T'.IsLift T j x e ∧ F'.cover.IsCovered F.cover e W ∧
      ∀ y ∈ e.source, y ∈ regular → W y = U (proj y) := by
    obtain ⟨e, he⟩ := hT x hx
    obtain ⟨e₁, W₁, h₁⟩ := hU x hx
    obtain ⟨W, hW, h2⟩ := exists_isCovered_restrOpen he.toIsLift h₁
    exact ⟨_, W, ⟨he.toIsLift.restr _ h₁.lift_mem_source, fun i {y} hy hy' =>
      he.mfderiv_frame i hy.1 hy'⟩, hW, h2⟩
  choose e W₀ he hW hWU using h
  let W (x : X') : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if hx : x ∈ j.source then W₀ x hx else fun _ => .refl ℝ ℍ[ℝ]
  have hW₀ {x : X'} (hx : x ∈ j.source) : W x = W₀ x hx := dif_pos hx
  have h1 {x : X'} (hx : x ∈ j.source) := MetricBundle.isCoveredLift_of_dense
    (F := F.toMetricBundle) (F' := F'.toMetricBundle) (U := U) hD (e := e) (W := W)
      (fun x hx => ⟨(he x hx).toIsLift, hW₀ hx ▸ hW x hx, fun y hy hy' =>
        hW₀ hx ▸ hWU x hx y hy (lift_mem_regular_iff.1 hy')⟩) hx
  have h2 {x : X'} (hx : x ∈ j.source) (hr : lift x ∈ (regular : Set (Cover I' X'))) :
      W x (lift x) = U x := by
    rw [hW₀ hx, hWU x hx _ (he x hx).lift_mem_source hr, proj_lift]
  have h3 (x : X') (p q : ℍ[ℝ]) : W x (lift x) (p * q) = W x (lift x) p * W x (lift x) q := by
    by_cases hx : x ∈ j.source
    · exact QuaternionBundle.map_mul_of_dense hD (fun x hx => ⟨_, _, h1 hx⟩)
        (fun x hx hr p q => by rw [h2 hx hr, hmul]) hx p q
    · rw [show W x = _ from dif_neg hx]
      rfl
  obtain ⟨b, hb⟩ := QuaternionBundle.exists_isBundleMap_of_derivMatrix (B := fun _ => 1)
    hT.isPositive h3 fun x hx => ⟨e x hx, W x, h1 hx,
      T.cover.eq_of_sum_smul_frame_eq (x := e x hx (lift x)) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover _ _ i).symm.trans
          (((he x hx).mfderiv_frame i (he x hx).lift_mem_source (mem_insert _ _)).trans
            (by simp [Matrix.one_apply]))⟩
  exact ⟨_, b, hb, fun x hx => h2 hx⟩

variable {T₂ : MetricFrame I X n} {F₂ : QuaternionBundle T₂} {O C : Set X}
  {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} [T2Space X]

/-- **A bundle over the same frames which is prescribed on a piece.** -/
theorem MetricFrame.IsIdentification.exists_isIdentification (hT : T₂.IsIdentification T (.refl X))
    (hO : IsOpen O) (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hV : F.toMetricBundle.IsCovered F₂.toMetricBundle (.ofSet O hO) V) (hC : IsClosed C)
    (hCO : C ⊆ O) : ∃ (T₃ : MetricFrame I X n) (F₃ : QuaternionBundle T₃) (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (D : Set X) (hD : IsOpen D), T₃.IsIdentification T (.refl X) ∧
        (∀ x p q, R x (p * q) = R x p * R x q) ∧
        F₂.toMetricBundle.IsCovered F₃.toMetricBundle (.refl X) R ∧
        (∀ x ∈ O, lift x ∈ (regular : Set (Cover I X)) → R x = (V x).symm) ∧ C ⊆ D ∧ D ⊆ O ∧
        F.toMetricBundle.IsIdentification F₃.toMetricBundle (.ofSet D hD) := by
  have hT' : T.IsIdentification T₂ (.ofSet O hO) :=
    (hT.symm.restrOpen hO).of_eqOnSource ⟨(univ_inter O).symm, fun _ _ => rfl⟩
  obtain ⟨S, hS, hm, R, hR, hRm, hb, hRV, hoff⟩ := QuaternionBundle.exists_forall_isBundleMap
    (κ := Unit) (F := F₂) (F' := fun _ => F) (j := fun _ => .ofSet O hO) (U := fun _ => V)
      (fun _ => hT'.isIsometry) (fun _ => hmul) (fun _ => hV) (fun _ _ h => (h rfl).elim)
  obtain ⟨b, hb⟩ := hb ()
  replace hRV {x : X} (hx : x ∈ O) (hr : lift x ∈ (regular : Set (Cover I X))) :
      R x = (V x).symm := by
    have h1 := hRV () (lift x) hr (by rwa [proj_lift])
    rwa [proj_lift] at h1
  replace hoff {x : X} (hx : x ∉ O) : S x = 1 := (hoff x fun _ => hx).1
  obtain ⟨V', b', hb', hV'⟩ := hT'.exists_isBundleMap hmul hV
  have h1 := hb'.regauge hS hm hR hRm
  have h2 {x : X} (hr : lift x ∈ (regular : Set (Cover I X))) : S x = 1 := by
    by_cases hx : x ∈ O
    · have h3 := (h1.eq_of_regular hx hb hr fun y hy hyr => by
        rw [hV' y hy hyr]
        exact (congrArg (V y).trans (hRV hy hyr)).trans (V y).self_trans_symm).1
      simpa using h3
    · exact hoff hx
  set T₃ := T₂.regauge S hS hm
  set F₃ := F₂.regauge hS hm R hR hRm
  have hT₃ : T₃.IsIdentification T (.refl X) := fun x _ => by
    by_cases hx : x ∈ O
    · obtain ⟨e, W, C, c, he⟩ := hb.exists_lift hx
      have h3 : T.IsLift T₃ (.ofSet O hO) x e := ⟨he.toIsLift, fun i y hy hy' => by
        refine (he.isBundleMap.mfderiv_frame i hy).trans ?_
        rw [(he.apply_eq hy hy').2.1]
        show ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T₃.cover.frame l (e y) =
          T₃.cover.frame i (e y)
        simp [Matrix.one_apply]⟩
      exact ⟨_, h3.symm.toIsLift.congr fun y _ => ⟨mem_univ _, rfl⟩, h3.symm.mfderiv_frame⟩
    · obtain ⟨e, he⟩ := hT x (mem_univ x)
      refine ⟨e, he.toIsLift, fun i {y} hy hy' => ?_⟩
      have h3 : S (proj y) = 1 := by
        rcases hy' with rfl | hr
        · exact hoff (by rwa [proj_lift])
        · exact h2 (lift_mem_regular_iff.2 hr)
      refine Eq.trans ?_ (he.mfderiv_frame i hy hy')
      show mfderiv I I e y (∑ l, S (proj y) i l • T₂.cover.frame l y) = _
      rw [h3]
      simp [Matrix.one_apply]
  obtain ⟨ψ, hψ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl hC
    (disjoint_compl_left_iff_subset.2 hCO)
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hψO : tsupport ψ ⊆ O := fun y hy => by_contra fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy
  have hWO : W ⊆ O := fun y hy => hψO (subset_tsupport ψ (by
    rw [Function.mem_support, hW1 y hy]
    exact one_ne_zero))
  -- there the connection becomes that of the other bundle
  have h3 (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v :=
    congrArg (fun L : _ →L[ℝ] _ => L v) formMap_one_id
  have hA : F₃.IsConnection fun y => ψ y • -b y := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => by simp [hb.re_eq_zero]⟩
    by_cases hy : y ∈ tsupport ψ
    · have h4 := (hb.symm ((hT₃.symm.restrOpen hO).of_eqOnSource (i := .ofSet O hO)
        ⟨(univ_inter O).symm, fun _ _ => rfl⟩).isPositive).isSmoothAt_shift (x := y) (hψO hy)
      simp only [inv_one, h3] at h4
      exact h4.smul (hψ.isSmoothFunctionAt y)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  have h4 := ((hb.recentre hA).restrOpen hW).isIdentification fun x hx => ⟨rfl, rfl, by
    rw [OpenPartialHomeomorph.ofSet_apply, id, hW1 x hx.2, one_smul]
    exact (congrArg (b x + ·) (h3 _)).trans (add_neg_cancel _)⟩
  have h5 := (F₂.isBundleMap_regauge hS hm hR hRm).isCovered.symm
  refine ⟨T₃, F₃.recentre hA.1, R, W, hW, hT₃, hRm, fun x hx => ?_, fun x hx => hRV hx, hCW, hWO,
    h4.of_eqOnSource ⟨(inter_eq_right.2 hWO).symm, fun _ _ => rfl⟩⟩
  obtain ⟨e, W, he⟩ := h5 x hx
  exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩

end FurtherProofs.Orbifold
