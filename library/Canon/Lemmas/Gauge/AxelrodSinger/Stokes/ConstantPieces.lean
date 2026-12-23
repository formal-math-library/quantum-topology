/-
The pieces whose places are one point and the integral over the manifold.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.Configurations
import Canon.Lemmas.Manifold3.KKT.Anomaly.OnePointIntegral
import Canon.Lemmas.Manifold3.KKT.Stokes.FullFaceSum

/-!
# The pieces along the small diagonal

The weights of the pieces whose places are all one point add up to one on the configurations of
coincident points.  So the integral of a three-form over the manifold is the sum over these pieces
of its weighted integrals in their coordinates, every piece with a parametrisation of its own.

## Main results

* `Gauge.AxelrodSinger.integral_eq_sum_constant_pieces`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology
open Manifold3.KKT (pieceBox pieceMap pieceFrame pieceWeight pieceSign placeSign pieceIntegral
  IsPieceSupported IsSmoothOnTuples)
open Jacobi.Diagram (IsLinearTopForm IsIntegralOverConfigurations)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A three-form as a form on configurations of one point is of top degree. -/
theorem isLinearTopForm_onePoint (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) :
    IsLinearTopForm fun (x : Fin 1 → M) u => β (x 0) fun i => u (0, i) := by
  intro x u G
  let A : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ := (β (x 0)).toAlternatingMap
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  show A ((G 0) ∘ fun i => u (0, i)) = _ * A fun i => u (0, i)
  rw [A.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, smul_eq_mul, Fin.prod_univ_one]
  ring

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] {e : ι → E3 → M} {r : ℝ} {z : ι → Fin m → M}
  {ε : ι → ℝ} {ρ : ι → (Fin m → M) → ℝ}

open scoped Classical in
/-- **The pieces along the small diagonal give the integral over the manifold.** -/
theorem integral_eq_sum_constant_pieces (he : ∀ k, IsEndParametrisation o (e k)) (hr : r ≤ 1)
    (hε : ∀ k, IsRadius (e k) r (z k) (ε k)) (hρ1 : ∀ x, ∑ k, ρ k x = 1)
    (hρs : ∀ k, IsSmoothOnTuples (ρ k))
    (hρK : ∀ k, IsPieceSupported (e k) (z k) (ε k) (ρ k))
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hβ : ContinuousInCharts (𝓡 3) β) :
    Manifold.integral (𝓡 3) o β = ∑ k ∈ Finset.univ.filter (fun k => ∀ v, z k v = z k 0),
      placeSign o (e k) (z k 0) *
        ∫ p, pieceWeight (e k) (z k) (ε k) (ρ k) (fun _ => p) *
          β (placeMap (e k) (z k 0) p) (fun i =>
            mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap (e k) (z k 0)) p (EuclideanSpace.single i 1)) := by
  have hc := Manifold3.KKT.isIntegralOverConfigurations_onePoint o hβ
  set F : (Fin 1 → M) → (Fin 1 × Fin 3 → E3) → ℝ := fun x u => β (x 0) fun i => u (0, i)
  have hF : IsLinearTopForm F := isLinearTopForm_onePoint β
  let κ := {k : ι // ∀ v, z k v = z k 0}
  let z' : κ → Fin 1 → M := fun k _ => z k.1 0
  let ρ' : κ → (Fin 1 → M) → ℝ := fun k x => ρ k.1 fun _ => x 0
  have hplace : ∀ (k : κ) (a : Option (Fin 1)),
      place (e k.1) (z' k) a = place (e k.1) (z k.1) (a.map fun _ => 0) := fun k a => by
    cases a <;> rfl
  have hε' : ∀ k : κ, IsRadius (e k.1) r (z' k) (ε k.1) := fun k =>
    ⟨(hε k.1).pos, (hε k.1).lt_radius,
      fun a ha u hu => by
        rw [hplace] at ha hu ⊢
        exact (hε k.1).mem_target _ ha u hu,
      fun a b hab u hu w hw => by
        rw [hplace k a, hplace k b] at hab ⊢
        rw [hplace k a] at hu
        rw [hplace k b] at hw
        exact (hε k.1).ne_of_place_ne _ _ hab u hu w hw⟩
  have hzero : ∀ k, (¬∀ v, z k v = z k 0) → ∀ y : M, ρ k (fun _ => y) = 0 := by
    intro k hk y
    obtain ⟨v, hv⟩ := not_forall.1 hk
    refine (hρK k).eq_zero ?_
    rintro ⟨w, hw, hwx⟩
    exact (hε k).ne_of_place_ne (some v) (some 0) hv (w v)
      (Manifold3.KKT.mem_closedBall_of_mem_pieceBox hw v) (w 0)
      (Manifold3.KKT.mem_closedBall_of_mem_pieceBox hw 0)
      ((congrFun hwx v).trans (congrFun hwx 0).symm)
  have hρ1' : ∀ x, ∑ k, ρ' k x = 1 := fun x => by
    rw [← hρ1 fun _ => x 0]
    refine (Finset.sum_subtype (p := fun k => ∀ v, z k v = z k 0)
      (Finset.univ.filter fun k => ∀ v, z k v = z k 0)
      (fun k => by simp) fun k => ρ k fun _ => x 0).symm.trans ?_
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk =>
      hzero k (fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)) _
  have hK' : ∀ k : κ, IsPieceSupported (e k.1) (z' k) (ε k.1) (ρ' k) := fun k => by
    obtain ⟨K, hKc, hKB, h0⟩ := hρK k.1
    refine ⟨(fun w (_ : Fin 1) => w 0) '' K,
      hKc.image (continuous_pi fun _ => continuous_apply 0), ?_, fun x hx => h0 _ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact Manifold3.KKT.mem_pieceBox.2 fun _ => Manifold3.KKT.mem_pieceBox.1 (hKB hw) 0
    · rintro ⟨w, hw, hwx⟩
      refine hx ⟨_, ⟨w, hw, rfl⟩, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact congrFun hwx 0
  have hρs' : ∀ k, IsSmoothOnTuples (ρ' k) := fun k {Q} _ _ g q hg =>
    hρs k.1 (fun q _ => g q 0) q fun _ => hg 0
  have hs : ∀ k : κ, pieceSign o (e k.1) (z' k) = placeSign o (e k.1) (z k.1 0) := fun k =>
    Fin.prod_univ_one _
  have hint : ∀ k : κ, IntegrableOn (fun w => ρ' k (pieceMap (e k.1) (z' k) w) *
      F (pieceMap (e k.1) (z' k) w) (pieceFrame (e k.1) (z' k) w))
      (pieceBox (e k.1) (z' k) (ε k.1)) := by
    intro k
    have hW := Manifold3.KKT.contDiff_pieceWeight (he k.1) hr (hε' k) (hρs' k) (hK' k)
    obtain ⟨C, hC⟩ := hW.continuous.bounded_above_of_compact_support
      (Manifold3.KKT.hasCompactSupport_pieceWeight (he k.1) hr (hε' k) (hK' k))
    have h := (Manifold3.KKT.integrableOn_piece_of_isIntegralOverConfigurations (he k.1) hr (hε' k)
      hF hc).bdd_mul (c := C) hW.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    refine IntegrableOn.congr_fun (h.const_mul (pieceSign o (e k.1) (z' k))) (fun w hw => ?_)
      (Manifold3.KKT.isOpen_pieceBox _ _ _).measurableSet
    show pieceSign o (e k.1) (z' k) *
      (pieceWeight (e k.1) (z' k) (ε k.1) (ρ' k) w * _) = _
    rw [Manifold3.KKT.pieceWeight_of_mem hw, hs]
    linear_combination (ρ' k (pieceMap (e k.1) (z' k) w) *
      F (pieceMap (e k.1) (z' k) w) (pieceFrame (e k.1) (z' k) w)) *
        Manifold3.KKT.placeSign_mul_self (o := o) (e := e k.1) (z k.1 0)
  rw [(Manifold3.KKT.isIntegralOverConfigurations_iff_sum_ownPieces (fun k : κ => he k.1) hr hε'
    hF hρ1' (fun k x hx => (hK' k).eq_zero hx) hint _).1 hc,
    Finset.sum_subtype (p := fun k => ∀ v, z k v = z k 0)
      (Finset.univ.filter fun k => ∀ v, z k v = z k 0) (fun k => by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pieceIntegral, hs]
  refine congrArg _ (((volume_preserving_funUnique (Fin 1) E3).symm.setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) _ _).symm.trans ?_)
  have hbox : (MeasurableEquiv.funUnique (Fin 1) E3).symm ⁻¹' pieceBox (e k.1) (z' k) (ε k.1) =
      Metric.ball (placeCentre (e k.1) (z k.1 0)) (ε k.1) := by
    ext p
    simp [Manifold3.KKT.mem_pieceBox, z']
  have hmem : ∀ p, (fun _ => p) ∈ pieceBox (e k.1) (z k.1) (ε k.1) ↔
      p ∈ Metric.ball (placeCentre (e k.1) (z k.1 0)) (ε k.1) := fun p => by
    simp [Manifold3.KKT.mem_pieceBox, k.2]
  rw [hbox, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.ball (placeCentre (e k.1) (z k.1 0)) (ε k.1))
    (f := fun p => pieceWeight (e k.1) (z k.1) (ε k.1) (ρ k.1) (fun _ => p) * _) fun p hp => ?_]
  swap
  · exact mul_eq_zero_of_left (indicator_of_notMem (fun h => hp ((hmem p).1 h)) _) _
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun p hp => ?_
  show _ = pieceWeight (e k.1) (z k.1) (ε k.1) (ρ k.1) (fun _ => p) * _
  rw [Manifold3.KKT.pieceWeight_of_mem ((hmem p).2 hp)]
  refine congrArg₂ (· * ·) (congrArg (ρ k.1) (funext fun v => ?_)) rfl
  show placeMap (e k.1) (z k.1 0) p = placeMap (e k.1) (z k.1 v) p
  rw [k.2 v]

end Gauge.AxelrodSinger

end
