/-
Cokernels over the product of a surface and a flat plane with odd tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.TorusFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneCokernel

/-!
# Cokernels over the product of a surface and a flat plane

A four-manifold which is locally the product of a surface and a flat plane contains a piece of a
cylinder, whose slices are filled by tori in the directions of the plane.  Let a bundle be odd over
these tori, and let an anti-self-dual connection have small curvature on them.  Then the connection
is regular, whatever the curvature of the surface is: two components of an element of the cokernel
are harmonic, so parallel, and the other two are a harmonic pair on each torus.  So all of them
vanish on the piece, and everywhere by unique continuation.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.eq_zero_of_hasOddOrbits`: the cokernel
  is zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  {T' : MetricFrame J S 3} {F' : QuaternionBundle T'} {m : OpenPartialHomeomorph (ℝ × S) M}

/-- A connection as the reference connection on both sides of an identification. -/
private theorem isIdentification_recentre {B : ℝ × S → FormSpace}
    (hm : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle m) (hA : F.forms.IsSmooth A)
    (hB : F'.cylinder.forms.IsSmooth B) (hBA : ∀ p ∈ m.source, B p = A (m p)) :
    (F'.cylinder.recentre hB).toMetricBundle.IsIdentification (F.recentre hA).toMetricBundle m :=
  MetricBundle.isIdentification_of_forall hm.toIsIdentification fun φ p hp hφ =>
    ⟨(hm.isSmoothAt_comp_iff hp).2 hφ, fun i => by
      rw [QuaternionBundle.deriv_recentre, QuaternionBundle.deriv_recentre, hBA p hp]
      exact congrArg (· + _) (hm.deriv_comp hp hφ.isDiffAt i)⟩

/-- The values of the deformation operator on a slice of a neck with a parallel frame. -/
private theorem covForm_slice [BoundarylessManifold J S] (hT : T'.IsParallel)
    (hm : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle m) (hA : F.forms.IsSmooth A)
    {w : M → FormSpace} (hw : F.values.IsSmooth w) {B : ℝ × S → FormSpace}
    (hB : F'.cylinder.forms.IsSmooth B) {t : ℝ} {y : S} (hp : (t, y) ∈ m.source)
    (hBA : B =ᶠ[𝓝 (t, y)] A ∘ m) (k : Fin 4) : F'.IsSmoothAt (fun y => w (m (t, y)) k) y ∧
      ∀ i : Fin 3, F'.covForm (timeSlice B t) (fun y => w (m (t, y)) k) y i =
        (F.recentre hA).values.deriv i.succ w (m (t, y)) k := by
  obtain ⟨s, hs, hso, hps⟩ := eventually_nhds_iff.1 hBA
  have h1 := (isIdentification_recentre (hm.restrOpen hso) hA hB fun p hp => hs p hp.2).values
  have hp' : (t, y) ∈ (m.restrOpen s hso).source := ⟨hp, hps⟩
  have hw' : (F.recentre hA).values.IsSmoothAt w (m (t, y)) := hw.isSmoothAt _
  have h2 := (h1.isSmoothAt_comp_iff hp').2 hw'
  have h3 := hT.cylinder.isParallel_values_proj (F'.cylinder.recentre hB).toMetricBundle k
  have h4 : F'.cylinder.IsSmoothAt (fun q => w (m q) k) (t, y) := h3.isSmoothAt h2
  refine ⟨ContMDiffAt.comp y h4 (contMDiffAt_const.prodMk contMDiffAt_id), fun i => ?_⟩
  refine Eq.trans ?_ ((h3.deriv h2.isDiffAt i.succ).trans
    (congrArg (fun a : FormSpace => a k) (h1.deriv_comp hp' hw'.isDiffAt i.succ)))
  refine Eq.trans ?_ (QuaternionBundle.deriv_recentre hB i.succ (fun q => w (m q) k) (t, y)).symm
  exact congrArg (· + ⁅B (t, y) i.succ, w (m (t, y)) k⁆)
    (MetricBundle.cylinder_deriv_succ h4.isDiffAt i).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [PreconnectedSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace S] [BorelSpace S] [T2Space S] [CompactSpace S]
  [BoundarylessManifold J S] [Nonempty S]

/-- **The cokernel over the product of a surface and a flat plane** is zero, if the manifold
contains a piece of a cylinder with odd tori in the directions of the plane, and the connection has
small curvature on these tori. -/
theorem MetricFrame.HasPlaneFactor.eq_zero_of_hasOddOrbits {κ : M → ℝ} (hT : T.HasPlaneFactor κ)
    {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (hA : F.IsSolution 0 A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {ℓ ℓ' : ℝ} {θ : ℝ × ℝ → S → S} (hF : F'.HasOddOrbits 1 2 ℓ ℓ' θ)
    (hm : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle m) {a b δ : ℝ} (hab : a < b)
    (hs : Ioo a b ×ˢ univ ⊆ m.source)
    (hδ : ∀ t ∈ Ioo a b, ∀ y, ‖F.curvature A 2 3 (m (t, y))‖ ≤ δ)
    (hℓ : 4 * (ℓ ^ 2 + ℓ' ^ 2) * δ < 1) {q : Lp (ImaginaryForm 4) 2 T.volume}
    (hq : ∀ J, ⟪q, F.deformationOperator hA.isConnection hb J⟫ = 0) : q = 0 := by
  obtain ⟨w, hw, hre, hqw, h0⟩ :=
    QuaternionBundle.exists_isSmooth_of_inner_deformationOperator hA.isConnection hb hq
  have hw2 : MemLp w 2 T.volume :=
    (memLp_congr_ae hqw).1 (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp q))
  have hpar (x : M) (i : Fin 4) := hT.deriv_apply_eq_zero hw hA h0 hτ hw2 i x
  have hO : IsOpen (Ioo a b ×ˢ (univ : Set S)) := isOpen_Ioo.prod isOpen_univ
  -- the section vanishes on the slices
  have hslice (t : ℝ) (ht : t ∈ Ioo a b) (y : S) : w (m (t, y)) = 0 := by
    obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_cylinder (hm.restrOpen hO)
      (inter_eq_right.2 hs) hA.isConnection isClosed_singleton (singleton_subset_iff.2 ht)
    have h1 (k : Fin 4) (y : S) := covForm_slice hF.isParallel hm hA.isConnection.1 hw hB.1
      (hs ⟨ht, mem_univ y⟩) (hBA (t, y) rfl) k
    have h2 (k : Fin 4) : F'.IsSmooth fun y => w (m (t, y)) k :=
      MetricBundle.isSmooth_iff.2 fun y => (h1 k y).1
    have h3 (y : S) : ‖F'.curvature (timeSlice B t) 1 2 y‖ ≤ δ := by
      refine le_trans (le_of_eq (congrArg _ ?_)) (hδ t ht y)
      refine (QuaternionBundle.curvature_cylinder_succ (p := (t, y)) (hB.1.isDiffAt _)
        1 2).symm.trans ?_
      rw [QuaternionBundle.curvature_congr (hBA (t, y) rfl)]
      exact QuaternionBundle.curvature_comp (F' := F'.cylinder) hm (hs ⟨ht, mem_univ y⟩)
        (hA.isConnection.1.isDiffAt _) 2 3
    have h4 := hB.isConnectionPath_timeSlice.isConnection t
    have h5 := hF.eq_zero h4 h3 hℓ (h2 0) (h2 1) (fun y => hre _ 0) (fun y => hre _ 1)
      (fun y => by
        rw [(h1 0 y).2, (h1 1 y).2, (hpar _ _).1, (hpar _ _).2, neg_zero])
      fun y => by rw [(h1 0 y).2, (h1 1 y).2, (hpar _ _).1, (hpar _ _).2]
    have h6 (y : S) := hT.deriv_two_eq hw hA h0 hτ hw2 (m (t, y))
    have h7 := hF.eq_zero h4 h3 hℓ (h2 2) (h2 3) (fun y => hre _ 2) (fun y => hre _ 3)
      (fun y => by
        rw [(h1 2 y).2, (h1 3 y).2]
        exact (h6 y).1)
      fun y => by
        rw [(h1 2 y).2, (h1 3 y).2]
        exact (h6 y).2
    ext k : 1
    fin_cases k
    exacts [congrFun h5.1 y, congrFun h5.2 y, congrFun h7.1 y, congrFun h7.2 y]
  -- unique continuation
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  obtain ⟨y⟩ := ‹Nonempty S›
  have h1 := QuaternionBundle.eq_zero_of_isOpen hw hA.isConnection h0
    (m.isOpen_image_of_subset_source hO hs) ⟨m (t, y), _, ⟨ht, mem_univ y⟩, rfl⟩ (by
      rintro _ ⟨p, hp, rfl⟩
      exact hslice p.1 hp.1 p.2)
  refine Lp.ext ?_
  filter_upwards [hqw, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h3 h4
  rw [h4]
  exact toForm.injective (h3.trans ((congrFun h1 x).trans (map_zero _).symm))

end FurtherProofs.InstantonKnot
