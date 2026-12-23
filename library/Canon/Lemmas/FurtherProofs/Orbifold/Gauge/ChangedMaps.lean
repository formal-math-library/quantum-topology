/-
Maps of bundles over orbifolds after a change of the metric or of the reference connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap

/-!
# Maps between a bundle and the same bundle with another metric or connection

The identity is a map of bundles from a bundle to the same bundle with another metric, and with
another reference connection.  Composites with identifications are simpler than those of two
arbitrary maps of bundles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isBundleMap_stretch`: another metric.
* `FurtherProofs.Orbifold.QuaternionBundle.isBundleMap_recentre`: another reference connection.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isIsometry`: maps whose matrices are
  rotations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.formMap_add_eq`: connections which are
  carried over only depend on the isomorphisms of the fibres at regular points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Another metric**: the identity is a map of bundles. -/
theorem isBundleMap_stretch [I.Boundaryless] (F : QuaternionBundle T) (G : T.Stretch) :
    (F.stretch G).IsBundleMap F (.refl X) (fun _ => .refl ℝ ℍ[ℝ]) G.toFun 0 where
  exists_lift {x} _ := by
    refine ⟨_, fun _ => .refl ℝ ℍ[ℝ], fun y => G.toFun (proj y), 0, isLift_refl x, ⟨
      contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun {y} i _ => ?_, fun _ _ _ => rfl,
        fun k l y _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl,
          fun {y φ} i _ _ => ?_⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · show mfderiv I I id y (∑ l, G.toFun (proj y) i l • T.cover.frame l y) = _
      rw [mfderiv_id]
      rfl
    · refine (F.cover.deriv_stretch G.cover i φ y).trans (sub_eq_self.2 ?_).symm
      exact (congrArg₂ (· - ·) (zero_mul _) (mul_zero _)).trans (sub_zero 0)
  map_mul _ _ _ := rfl
  re_eq_zero _ _ := rfl

/-- **Another reference connection**: the identity is a map of bundles. -/
theorem isBundleMap_recentre (F : QuaternionBundle T) {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) : (F.recentre hA.1).IsBundleMap F (.refl X)
      (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) (-A) where
  exists_lift {x} _ := by
    refine ⟨_, fun _ => .refl ℝ ℍ[ℝ], fun _ => 1, -A ∘ proj, isLift_refl x, ⟨
      contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun {y} i _ => ?_, fun _ _ _ => rfl,
        fun k l y _ hk hl => F.cover.contMDiffAt_change hk hl, fun y i => ?_,
          fun {y φ} i _ _ => ?_⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · show mfderiv I I id y (T.cover.frame i y) = _
      rw [mfderiv_id]
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rfl
    · simp [hA.2]
    · refine (InstantonKnot.QuaternionBundle.deriv_recentre (F := F.onCover) hA.1 i φ y).trans ?_
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      show _ = F.onCover.deriv i φ y - ⁅-A (proj y) i, φ y⁆
      rw [Ring.lie_def, Ring.lie_def]
      noncomm_ring
  map_mul _ _ _ := rfl
  re_eq_zero _ _ := by simp [hA.2]

/-- The identity carries one-forms to themselves. -/
private theorem formMap_refl_symm (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    formMap 1 ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v :=
  congrArg (fun L : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] => L v)
    InstantonKnot.formMap_one_id

namespace IsBundleMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U U' : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B B' : X' → Matrix (Fin n) (Fin n) ℝ} {b b' : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F'.IsBundleMap F j U B b)
include h

/-- Maps of bundles whose matrices are rotations are isometries. -/
theorem isIsometry (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    T'.IsIsometry T j := fun x hx => by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  refine ⟨e, he.toIsLift, he.isBundleMap.contMDiffOn, he.isBundleMap.contMDiffOn_symm,
    fun y hy => ⟨_, he.toIsLift.derivMatrix_mem (T := T) (T' := T') (fun z hz hr => ?_) hy,
      InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y⟩⟩
  rw [derivMatrix_eq_of_isBundleMap he.isBundleMap hz, (he.apply_eq hz (.inr hr)).2.1]
  exact hB _ (he.proj_mem_source hz)

/-- **Connections which are carried over** by maps of bundles with the same isomorphisms of the
fibres at regular points are the same. -/
theorem formMap_add_eq [I.Boundaryless] [T2Space X] (h' : F'.IsBundleMap F j U' B' b')
    (hU : ∀ y ∈ j.source, lift y ∈ (regular : Set (Cover I' X')) → U y = U' y)
    {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X'} (hx : x ∈ j.source)
    (hA : F.forms.IsSmoothAt A (j x)) :
    formMap (B x) (U x).symm (A (j x)) + b x = formMap (B' x) (U' x).symm (A (j x)) + b' x := by
  have h1 := OrbifoldSpace.eq_of_eventually_regular
    ((h.isSmoothAt_form hx hA).add (h.isSmoothAt_shift hx)).continuousAt
    ((h'.isSmoothAt_form hx hA).add (h'.isSmoothAt_shift hx)).continuousAt ?_
  · rw [InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read, Function.comp_apply,
      Function.comp_apply, proj_lift] at h1
    exact (LinearIsometryEquiv.injective _) h1
  · have h2 : ∀ᶠ y : Cover I' X' in 𝓝 (lift x), proj y ∈ j.source :=
      (j.open_source.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift])
    filter_upwards [h2] with y hy hr
    have hr' := lift_mem_regular_iff.2 hr
    have h3 := h.eq_of_regular hy h' hr' hU
    simp only [InstantonKnot.MetricBundle.read, Function.comp_apply, h3.1, h3.2, hU _ hy hr']

omit [I'.Boundaryless] in
/-- **Another metric** on the second orbifold. -/
theorem trans_stretch [I.Boundaryless] (G : T.Stretch) :
    F'.IsBundleMap (F.stretch G) j U (fun x => B x * (G.toFun (j x))⁻¹) b := by
  have h1 := h.trans ((F.isBundleMap_stretch G).symm
    (MetricFrame.isPositive_of_det_pos fun x hx => by
      obtain ⟨e, W, C, c, he⟩ := (F.isBundleMap_stretch G).exists_lift hx
      exact ⟨e, he.toIsLift, he.derivMatrix_eq ▸ G.det_pos x⟩))
  simp only [Pi.zero_apply, map_zero, neg_zero, add_zero, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.trans_refl] at h1
  exact h1

omit [I'.Boundaryless] in
/-- A map of bundles only depends on the map of the orbifolds on its domain. -/
theorem of_eqOnSource {i : OpenPartialHomeomorph X' X} (hi : i ≈ j) :
    F'.IsBundleMap F i U B b where
  exists_lift {x} hx := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift (hi.1 ▸ hx)
    exact ⟨e, W, C, c, he.toIsLift.of_eqOnSource hi, he.isBundleMap, he.apply_eq⟩
  map_mul := h.map_mul
  re_eq_zero := h.re_eq_zero

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {T'' : MetricFrame I'' X'' n}
  {F'' : QuaternionBundle T''}

omit [I'.Boundaryless] in
/-- A map of bundles after an identification. -/
theorem comp_isIdentification [I''.Boundaryless] {i : OpenPartialHomeomorph X'' X'}
    (hi : F''.toMetricBundle.IsIdentification F'.toMetricBundle i) :
    F''.IsBundleMap F (i.trans j) (U ∘ i) (B ∘ i) (b ∘ i) := by
  have h1 := (isBundleMap_of_isIdentification hi).trans h
  simp only [one_mul, Pi.zero_apply, zero_add, LinearIsometryEquiv.refl_trans,
    formMap_refl_symm] at h1
  exact h1

omit [I'.Boundaryless] in
/-- An identification after a map of bundles. -/
theorem trans_isIdentification [I.Boundaryless] {i : OpenPartialHomeomorph X X''}
    (hi : F.toMetricBundle.IsIdentification F''.toMetricBundle i) :
    F'.IsBundleMap F'' (j.trans i) U B b := by
  have h1 := h.trans (isBundleMap_of_isIdentification hi)
  simp only [mul_one, Pi.zero_apply, add_zero, LinearIsometryEquiv.trans_refl, map_zero] at h1
  exact h1

end IsBundleMap

end FurtherProofs.Orbifold.QuaternionBundle
