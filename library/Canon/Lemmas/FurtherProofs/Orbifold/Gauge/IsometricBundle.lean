/-
A bundle is carried to an isometric orbifold with given frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap

/-!
# Bundles on isometric orbifolds with given frames

A bundle over an orbifold is isomorphic to a bundle over an isometric orbifold.  Then the fibres of
the latter are turned and its reference connection is changed, so that the bundles have the same
fibres and the same connection.  The frames of both orbifolds are kept.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_isIsometry`
-/

open scoped Manifold Quaternion Matrix MeasureTheory
open Set
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_id)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- Frames which are turned by the identity are the same. -/
theorem MetricFrame.regauge_one (T : MetricFrame I X n)
    (hS : ∀ _ : X, (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel X] fun _ : X => (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    T.regauge (fun _ => 1) hS hm = T := by
  have h : T.cover.regauge (fun _ => 1) (fun _ => one_mem _) (fun _ _ => measurable_const) =
      T.cover := by
    obtain ⟨frame, Index, h1, source, h2, h3, turn, h4, h5, h6⟩ := T.cover
    simp [InstantonKnot.MetricFrame.regauge, Matrix.one_apply]
  have key (C : InstantonKnot.MetricFrame I (Cover I X) n) (c : Move I X → C.Index → C.Index)
      (h1 h2 h3) (hC : C = T.cover) (hc : HEq c T.carry) : MetricFrame.mk C c h1 h2 h3 = T := by
    subst hC
    obtain rfl := eq_of_heq hc
    rfl
  exact key _ _ _ _ _ h HEq.rfl

variable [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {K : Set X'}

/-- **Measurable isomorphisms** which are given by lifts that keep the frames off a closed set. -/
private theorem exists_measurable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {U : X' → V ≃ₗᵢ[ℝ] V}
    (ht : j.target = univ) (hj : T'.IsIsometry T j) (hK : IsClosed K)
    (hjK : T'.IsIdentification T (j.restrOpen Kᶜ hK.isOpen_compl)) (hU : F'.IsCovered F j U) :
    ∃ (D : X' → Matrix (Fin n) (Fin n) ℝ) (R : X → V ≃ₗᵢ[ℝ] V),
      (∀ p, @Measurable X V (borel X) (borel V) fun y => R y p) ∧ (∀ x ∉ K, D x = 1) ∧
      (∀ x ∈ j.source, ∃ e W, F'.IsCoveredLift F j (R ∘ j) x e W ∧
        T'.cover.derivMatrix T.cover e (lift x) = D x) ∧
      ∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → R (j (proj z)) = U (proj z) := by
  classical
  obtain ⟨S, R₀, -, hm₀, hlift₀, hU₀, -⟩ := hU.exists_measurable hj
  obtain ⟨R₁, hm₁, hlift₁, hU₁⟩ := hjK.exists_measurable (F := F) (F' := F') (U := U)
    fun x hx => by
      obtain ⟨e, W, he⟩ := hU x hx.1
      exact ⟨_, W, he.toIsLift.restrOpen hK.isOpen_compl hx.2,
        fun k l y hy => he.isCovered k l y hy.1, fun hy => he.apply_eq hy.1⟩
  let R : X → V ≃ₗᵢ[ℝ] V := (j.symm ⁻¹' K).piecewise R₀ R₁
  have hR₀ {x : X'} (hx : x ∈ j.source) (hxK : x ∈ K) : R (j x) = R₀ (j x) :=
    piecewise_eq_of_mem _ _ _ (by rwa [mem_preimage, j.left_inv hx])
  have hR₁ {x : X'} (hx : x ∈ j.source) (hxK : x ∉ K) : R (j x) = R₁ (j x) :=
    piecewise_eq_of_notMem _ _ _ (by rwa [mem_preimage, j.left_inv hx])
  have hR {z : Cover I' X'} (hz : z ∈ regular) (hx : proj z ∈ j.source) :
      R (j (proj z)) = U (proj z) := by
    by_cases hzK : proj z ∈ K
    · rw [hR₀ hx hzK, hU₀ z hz hx]
    · rw [hR₁ hx hzK]
      exact hU₁ z hz ⟨hx, hzK⟩
  refine ⟨K.piecewise (S ∘ j) fun _ => 1, R, fun p => ?_,
    fun x hx => piecewise_eq_of_notMem _ _ _ hx, fun x hx => ?_, fun z => hR⟩
  · borelize X V
    have h1 : IsClosed (j.symm ⁻¹' K) :=
      hK.preimage (continuousOn_univ.1 (ht ▸ j.continuousOn_symm))
    rw [show (fun y => R y p) = _ from funext fun y =>
      apply_piecewise (j.symm ⁻¹' K) _ _ fun _ (W : V ≃ₗᵢ[ℝ] V) => W p]
    exact (hm₀ p).piecewise h1.measurableSet (hm₁ p)
  by_cases hxK : x ∈ K
  · obtain ⟨e, W, he, h1⟩ := hlift₀ x hx
    refine ⟨e, W, ⟨he.toIsLift, he.isCovered, fun {z} hz hz' => ?_⟩,
      h1.trans (piecewise_eq_of_mem K (S ∘ j) _ hxK).symm⟩
    rw [he.apply_eq hz hz']
    obtain rfl | hr := hz'
    · rw [proj_lift]
      exact (hR₀ hx hxK).symm
    · exact (hU₀ z hr (he.proj_mem_source hz)).trans (hR hr (he.proj_mem_source hz)).symm
  · obtain ⟨e, W, he, h1⟩ := hlift₁ x ⟨hx, hxK⟩
    refine ⟨e, W, ⟨he.toIsLift.congr fun z hz => ⟨(he.proj_mem_source hz).1, rfl⟩, he.isCovered,
      fun {z} hz hz' => ?_⟩, h1.trans (piecewise_eq_of_notMem K (S ∘ j) (fun _ => 1) hxK).symm⟩
    rw [he.apply_eq hz hz']
    obtain rfl | hr := hz'
    · rw [proj_lift]
      exact (hR₁ hx hxK).symm
    · exact (hU₁ z hr (he.proj_mem_source hz)).trans (hR hr (he.proj_mem_source hz).1).symm

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A bundle is carried to an isometric orbifold with given frames.**  The frames agree off the
closed set `K`.  The carried bundle has the same fibres and the same connection, and it is
isomorphic to the bundles to which the given one is isomorphic. -/
theorem QuaternionBundle.exists_isBundleMap_of_isIsometry (hs : j.source = univ)
    (ht : j.target = univ) (hj : T'.IsIsometry T j) (hK : IsClosed K)
    (hjK : T'.IsIdentification T (j.restrOpen Kᶜ hK.isOpen_compl))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U) :
    ∃ (F₁ : QuaternionBundle T) (D : X' → Matrix (Fin n) (Fin n) ℝ) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (d : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]), (∀ x ∉ K, D x = 1) ∧
      F'.IsBundleMap F₁ j (fun _ => .refl ℝ ℍ[ℝ]) D 0 ∧
      F₁.IsBundleMap F (.refl X) V (fun _ => 1) d ∧
      ∀ x, lift x ∈ (regular : Set (Cover I' X')) → V (j x) = U x := by
  have hj' (y : X) : ∃ x, j x = y := ⟨j.symm y, j.right_inv (ht ▸ mem_univ y)⟩
  -- the fibres
  obtain ⟨D, R, hRm, hD, hlift, hRU⟩ := exists_measurable ht hj hK hjK hU
  have hRmul (y : X) (p q : ℍ[ℝ]) : R y (p * q) = R y p * R y q := by
    obtain ⟨x, rfl⟩ := hj' y
    obtain ⟨e, W, he, -⟩ := hlift x (hs ▸ mem_univ x)
    have h2 := he.apply_eq he.lift_mem_source (mem_insert _ _)
    rw [proj_lift] at h2
    rw [← Function.comp_apply (f := R) (g := j), ← h2]
    refine map_mul_of_isCoveredLift he (fun z hz hr p q => ?_) he.lift_mem_source p q
    rw [Function.comp_apply, hRU z hr (he.proj_mem_source hz), hmul]
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (F := F) hj.isPositive
    (fun x => hRmul (j x)) hlift
  have hR (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hRm p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have hRmul' (y : X) (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
    (R y).injective (by simp [hRmul])
  have h2 := hb.regauge (R := fun y => (R y).symm) (S := fun _ => 1) (fun _ => one_mem _)
    (fun _ _ => measurable_const) hR hRmul'
  have h3 := F.isBundleMap_regauge (S := fun _ => 1) (R := fun y => (R y).symm) (fun _ => one_mem _)
    (fun _ _ => measurable_const) hR hRmul'
  have h4 : (fun x => D x * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ) = D := by simp
  simp only [LinearIsometryEquiv.self_trans_symm] at h2
  simp only [LinearIsometryEquiv.symm_symm] at h3
  rw [h4] at h2
  have h4 : ∃ F₁ : QuaternionBundle (T.regauge (fun _ => 1) (fun _ => one_mem _)
      fun _ _ => measurable_const), F'.IsBundleMap F₁ j (fun _ => .refl ℝ ℍ[ℝ]) D b ∧
        F₁.IsBundleMap F (.refl X) R (fun _ => 1) 0 := ⟨_, h2, h3⟩
  rw [T.regauge_one] at h4
  obtain ⟨F₁, h2, h3⟩ := h4
  -- the connection
  have h4 := h2.symm hj.isPositive
  have hA : F₁.IsConnection _ :=
    ⟨MetricBundle.isSmooth_iff.2 fun y => h4.isSmoothAt_shift (ht.ge (mem_univ y)), h4.re_eq_zero⟩
  have h5 := h2.recentre hA
  have hT := F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
  have h6 := ((h3.symm hT).recentre hA).symm hT
  simp only [inv_one, LinearIsometryEquiv.symm_symm] at h6
  refine ⟨F₁.recentre hA.1, D, R, _, hD, ?_, h6, fun x hx => ?_⟩
  · refine Eq.subst (motive := F'.IsBundleMap (F₁.recentre hA.1) j (fun _ => .refl ℝ ℍ[ℝ]) D)
      (funext fun x => ?_) h5
    have hx := hs.ge (mem_univ x)
    have h7 : D x * (D x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (h2.det_pos hj.isPositive hx).ne'.isUnit
    rw [j.left_inv hx, map_neg, formMap_formMap, h7]
    refine (congrArg (b x - ·) ?_).trans (sub_self (b x))
    exact congrArg (fun L : _ →L[ℝ] _ => L (b x)) formMap_one_id
  · have h7 := hRU (lift x) hx (by rw [proj_lift]; exact hs.ge (mem_univ x))
    rwa [proj_lift] at h7

end FurtherProofs.Orbifold
