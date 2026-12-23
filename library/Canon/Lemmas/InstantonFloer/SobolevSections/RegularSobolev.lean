/-
Regular trajectories of singular connections in Sobolev spaces of connections.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderForms
import Canon.Lemmas.InstantonFloer.SobolevSections.JoiningConnection
import Canon.Lemmas.InstantonFloer.SobolevSections.RegularTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ConjugatedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.GainingPaths
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevValues
import Canon.Lemmas.FurtherProofs.SingularForms.LineTerm

/-!
# Regular trajectories in Sobolev spaces of connections

A solution `A` of class `L²_k` of the perturbed equation of anti-self-duality over the cylinder is
regular if the linearised operator `D_A` with gauge fixing is onto from `L²_k` to `L²_{k-1}`.  Over
the orbifold of the link these operators and spaces are those of the linearised equation of a
connection which differs from a smooth one by a form of class `L²_k`.  For a trajectory this
equation gains derivatives, so it is onto exactly when it is onto on smooth sections which decay.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isSobolevValue_iff`: values of the linearised operator.
* `FurtherProofs.Orbifold.IsSphere.isSobolevRegular_iff`: regular solutions of class `L²_k`.
* `SingularInstanton.IsFlowLine.isSobolevRegular_iff`: **trajectories.**
-/

open scoped Manifold Quaternion Topology NNReal
open Filter SingularInstanton MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm pathForm readPath readPath_productGram readValue)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ B₁ B₀ : Form} {f : Form → ℝ}
  {r : N.Slice → ℍ[ℝ]} {k : ℕ}

/-- Over a cylinder pairs of a function and a self-dual form are read as one-forms. -/
private theorem readValue_productGram (u : PairPath) (p : ℝ × N.Slice) :
    readValue (fun _ x => productGram (R x)) (Prod.map id r) u p =
      readPath (fun _ x => productGram (R x)) (Prod.map id r) u p := by
  refine PiLp.ext (Fin.cases ?_ fun i => ?_) <;>
    simp [readValue, readPath, Fin.sum_univ_succ (n := 3), productGram, InstantonKnot.component]

/-- Relations which are onto between sets of sections, and operators which are so between spaces of
jets. -/
private theorem forall_exists_iff {U X Y : Type*} {S S' : Set U} {T T' : Set X} {Z : Set Y}
    {r : X → U → Prop} {v D : X → Y} {P : U → U → Prop} (hS : ∀ w, w ∈ S ↔ ∃ L ∈ T, r L w)
    (hS' : ∀ u, u ∈ S' ↔ ∃ K ∈ T', r K u) (hr : ∀ K, ∃ u, r K u)
    (hZ : ∀ y, y ∈ Z ↔ ∃ L ∈ T, v L = y)
    (hP : ∀ {K L u w}, K ∈ T' → r K u → r L w → (P u w ↔ D K = v L)) :
    (∀ w ∈ S, ∃ u ∈ S', P u w) ↔ ∀ y ∈ Z, ∃ K ∈ T', D K = y := by
  refine ⟨fun h y hy => ?_, fun h w hw => ?_⟩
  · obtain ⟨L, hL, rfl⟩ := (hZ y).1 hy
    obtain ⟨w, hw⟩ := hr L
    obtain ⟨u, hu, h1⟩ := h w ((hS w).2 ⟨L, hL, hw⟩)
    obtain ⟨K, hK, hKu⟩ := (hS' u).1 hu
    exact ⟨K, hK, (hP hK hKu hw).1 h1⟩
  · obtain ⟨L, hL, hLw⟩ := (hS w).1 hw
    obtain ⟨K, hK, h1⟩ := h _ ((hZ _).2 ⟨L, hL, rfl⟩)
    obtain ⟨u, hu⟩ := hr K
    exact ⟨u, (hS' u).2 ⟨K, hK, hu⟩, (hP hK hu hLw).2 h1⟩

section

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)]
  {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {X Y : {B // N.term.IsCritical B}}
  {ρ : ℝ} {C : ℝ≥0} {A u w : PairPath} {J K : N.bundle.cylinder.imaginaryForms.jets}
  {y : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}

omit [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] in
/-- Connections which are critical at both ends are static there. -/
private theorem exists_static (hb : N.bundle.IsConnectionPath b) (hX : ∀ t ≤ -ρ, b t = X.1)
    (hY : ∀ t, ρ ≤ t → b t = Y.1) : ∃ ρ, ∀ k y s t, ρ < Sum.elim (fun _ => -1) (fun _ => 1) k * s →
      ρ < Sum.elim (fun _ => -1) (fun _ => 1) k * t → pathForm b ((N.cylinder.endAt k).map (s, y)) =
        pathForm b ((N.cylinder.endAt k).map (t, y)) := by
  obtain ⟨-, ρ', h1⟩ := SliceDatum.pathForm_mem_constant hb hX hY
  exact ⟨ρ', fun k y s t h2 h3 => (h1 k s y h2).trans (h1 k t y h3).symm⟩

omit [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] in
/-- Connections which are critical at both ends are bounded. -/
private theorem exists_norm_pathForm_le (hb : N.bundle.IsConnectionPath b)
    (hX : ∀ t ≤ -ρ, b t = X.1) (hY : ∀ t, ρ ≤ t → b t = Y.1) : ∃ K, ∀ p, ‖pathForm b p‖ ≤ K := by
  obtain ⟨hb', ρ', h1⟩ := SliceDatum.pathForm_mem_constant hb hX hY
  obtain ⟨K, hK⟩ := QuaternionBundle.Ends.exists_orderSize_le_of_sub_mem (W := N.cylinder)
    (A := pathForm b) hb' h1 ((sub_self (pathForm b)).symm ▸ zero_mem _) 0
  refine ⟨K, fun p => ?_⟩
  have h2 := hK p
  rwa [MetricBundle.orderSize_zero, enorm_le_coe] at h2

variable (h : IsSphere V G A₀ R N.bundle r) (hb : N.bundle.IsConnectionPath b)
  (hX : ∀ t ≤ -ρ, b t = X.1) (hY : ∀ t, ρ ≤ t → b t = Y.1)
  (hbr : ∀ p : ℝ × N.Slice, r p.2 ∈ V → pathForm b p = readPath (fun _ x => productGram (R x))
    (Prod.map id r) (joiningConnection A₀ B₁ B₀ - fun _ => (0, A₀)) p)
include h hb hX hY hbr

/-- **Sections of class `L²_k`** over the cylinder. -/
theorem IsSphere.mem_cylinderSpace_iff (hk : 1 ≤ k) : u ∈ cylinderSpace V G A₀ B₁ B₀ k ↔
    ∃ K ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize k), ∀ᵐ p ∂N.frame.cylinder.volume,
      InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue K p) =
        readPath (fun _ x => productGram (R x)) (Prod.map id r) u p :=
  (Supplements.isCobordism_cylinder h).mem_sobolevForms_iff hb.isConnection_pathForm hbr
    (exists_static hb hX hY) (fun _ => h.mem_cylinderForms_iff) hk

variable (hT : IsTermOf V R r G A₀ f N.term) (hbb : ∃ K, ∀ p, ‖pathForm b p‖ ≤ K)
  (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C)
  (hA : ∀ᵐ p ∂N.frame.cylinder.volume,
    InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue J p) =
      readPath (fun _ x => productGram (R x)) (Prod.map id r) (A - joiningConnection A₀ B₁ B₀) p)
include hT hA

/-- **Values of the linearised operator** at sections of class `L²_k`. -/
theorem IsSphere.isSobolevValue_iff (hk : 1 ≤ k)
    (hJ : J ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize k))
    (hK : K ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize k))
    (hu : ∀ᵐ p ∂N.frame.cylinder.volume,
      InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue K p) =
        readPath (fun _ x => productGram (R x)) (Prod.map id r) u p)
    (hw : ∀ᵐ p ∂N.frame.cylinder.volume, InstantonKnot.toForm (y p) =
      readPath (fun _ x => productGram (R x)) (Prod.map id r) w p) :
    IsSobolevValue V G A₀ f B₁ B₀ k A u w ↔
      N.perturbation.gaugedDeriv hb.isConnection_pathForm hbb hC J K = y := by
  have h' := Supplements.isCobordism_cylinder h
  have hb1 := hb.isConnection_pathForm
  have hs := exists_static hb hX hY
  have key {v : ℕ → N.cylinder.decayingForms} {u : PairPath}
      {K : N.bundle.cylinder.imaginaryForms.jets} (hv : IsSobolevLimit (fun _ => V)
        (fun _ x => productGram (G x)) (joiningConnection A₀ B₁ B₀) k
          (fun n => ofPath (fun _ => V) (fun _ x => productGram (R x)) (Prod.map id r) (v n)) u)
      (hu : ∀ᵐ p ∂N.frame.cylinder.volume,
        InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue K p) =
          readPath (fun _ x => productGram (R x)) (Prod.map id r) u p) :
      Tendsto (fun n => N.cylinder.formJet (v n)) atTop (𝓝 K) := by
    obtain ⟨K', hK', h2⟩ := h'.exists_tendsToBy hb1 hbr hs hk hv
    have h3 : K' = K := N.bundle.cylinder.imaginaryForms.injective_jetValue <| Lp.ext <| by
      filter_upwards [h2, hu] with p e1 e2 using InstantonKnot.toForm.injective (e1.trans e2.symm)
    exact h3 ▸ hK'.tendsto
  have iff {v z : ℕ → N.cylinder.decayingForms} (hv : IsSobolevLimit (fun _ => V)
        (fun _ x => productGram (G x)) (joiningConnection A₀ B₁ B₀) k
          (fun n => ofPath (fun _ => V) (fun _ x => productGram (R x)) (Prod.map id r) (v n))
            (A - joiningConnection A₀ B₁ B₀))
      (hz : IsSobolevLimit (fun _ => V) (fun _ x => productGram (G x))
        (joiningConnection A₀ B₁ B₀) k
          (fun n => ofPath (fun _ => V) (fun _ x => productGram (R x)) (Prod.map id r) (z n)) u) :=
    h'.tendsto_cobordismOperator_iff (h.isPathTermOf_line hT) hb1 hbr hbb hC
      (fun u p _ => readValue_productGram u p) (fun n => (v n).2.1) (fun n => (z n).2.1)
      (fun n => N.cylinder.isJet_formJet (v n)) (fun n => N.cylinder.isJet_formJet (z n))
      (key hv hA) (key hz hu) hw
  constructor
  · intro h2
    obtain ⟨v, hvc, hv⟩ := h'.exists_isSobolevLimit hb1 hbr hs hJ hA
    obtain ⟨z, hzc, hz⟩ := h'.exists_isSobolevLimit hb1 hbr hs hK hu
    exact (iff hv hz).1 (h2 _ _ (fun n => ⟨h.mem_cylinderForms_iff.2 ⟨v n, (v n).2.1, hvc n, rfl⟩,
      h.mem_cylinderForms_iff.2 ⟨z n, (z n).2.1, hzc n, rfl⟩⟩) hv hz)
  · intro h2 ψ φ hψφ hψ hφ
    choose v hv hvc hvψ using fun n => h.mem_cylinderForms_iff.1 (hψφ n).1
    choose z hz hzc hzφ using fun n => h.mem_cylinderForms_iff.1 (hψφ n).2
    obtain rfl := funext hvψ
    obtain rfl := funext hzφ
    exact (iff (v := fun n => ⟨v n, hv n, exists_orderSize_le_exp_of_hasCompactSupport N.cylinder
      (hv n).1 (hvc n)⟩) (z := fun n => ⟨z n, hz n, exists_orderSize_le_exp_of_hasCompactSupport
        N.cylinder (hz n).1 (hzc n)⟩) hψ hφ).2 h2

/-- **Regular solutions of class `L²_k`** are those at which the linearised equation over the
orbifold is onto. -/
theorem IsSphere.isSobolevRegular_iff
    (hJ : J ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize (k + 2))) :
    IsSobolevRegular V G A₀ f B₁ B₀ (k + 2) A ↔
      ∀ y ∈ limitSpace N.cylinder.valueClass (N.cylinder.valueSize (k + 1)),
        ∃ K ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize (k + 2)),
          N.perturbation.gaugedDeriv hb.isConnection_pathForm hbb hC J K = y := by
  have hF := N.bundle.toMetricBundle.cylinder_values
  have h' := Supplements.isCobordism_cylinder h
  have hr (K : N.bundle.cylinder.imaginaryForms.jets) : ∃ u, ∀ᵐ p ∂N.frame.cylinder.volume,
      InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue K p) =
        readPath (fun _ x => productGram (R x)) (Prod.map id r) u p := by
    refine ⟨ofPath (fun _ => V) (fun _ x => productGram (R x)) (Prod.map id r) fun p =>
      InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue K p), ?_⟩
    filter_upwards [h'.ae_mem] with p hp
    exact (h'.readPath_ofPath (a := fun p =>
      InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue K p)) hp).symm
  have hm (k : ℕ) (u : PairPath) := h.mem_cylinderSpace_iff (u := u) (k := k + 1) hb hX hY hbr
    (by omega)
  have hv {u w : PairPath} {K L : N.bundle.cylinder.imaginaryForms.jets} :=
    h.isSobolevValue_iff (u := u) (w := w) (K := K)
      (y := N.bundle.cylinder.imaginaryForms.jetValue L) hb hX hY hbr hT hbb hC hA (by omega) hJ
  exact forall_exists_iff (hm k) (hm (k + 1)) hr (fun y =>
    ⟨fun hy => QuaternionBundle.Ends.exists_jetValue_eq (W := N.cylinder) hF hy, by
      rintro ⟨L, hL, rfl⟩
      exact (QuaternionBundle.Ends.jetValue_mem_limitSpace_iff (W := N.cylinder) hF).2 hL⟩)
    fun hK hu hw => hv hK hu hw

omit hA in
/-- **Regular trajectories** over the orbifold are regular solutions of class `L²_k`. -/
theorem IsSphere.isSobolevRegular_iff_isOntoAlong [Nonempty N.Slice] (hN : N.term.IsRegular)
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ht : N.term.IsTrajectory X.1 Y.1 a)
    (haA : ∀ p : ℝ × N.Slice, r p.2 ∈ V → pathForm a p = readPath (fun _ x => productGram (R x))
      (Prod.map id r) (A - fun _ => (0, A₀)) p) : IsSobolevRegular V G A₀ f B₁ B₀ (k + 2) A ↔
        N.term.IsOntoAlong ht.isFlowLine.isConnectionPath := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hd := SliceDatum.pathForm_sub_mem_decayingForms ht hb hX hY
  have ha := SliceDatum.isField_pathForm hE ht
  have hbb := exists_norm_pathForm_le hb hX hY
  have hi (p : ℝ × N.Slice) := InstantonKnot.toForm_imaginaryPart (hd.1.2 p)
  have e : N.perturbation.gaugedDeriv hb.isConnection_pathForm hbb hC
      (N.cylinder.formJet ⟨_, hd⟩) = N.operator (pathForm a) := by
    refine (Perturbation.gaugedDeriv_eq_sliceDeriv _ _ hC (N.cylinder.isJet_formJet ⟨_, hd⟩) ha.1
      ha.2 fun p => ?_).trans (SliceDatum.operator_eq ha hC).symm
    rw [hi, Pi.sub_apply, add_sub_cancel]
  have h1 := h.isSobolevRegular_iff hb hX hY hbr hT hbb hC (A := A) ?_
    (mem_limitSpace (N.cylinder.formSize (k + 2)) ⟨_, hd⟩)
  · rw [e] at h1
    exact h1.trans (SliceDatum.isOntoAlong_iff_limitSpace hN ht hb hX hY (k + 1)).symm
  · filter_upwards [(N.cylinder.isJet_formJet ⟨_, hd⟩).fst_ae_eq,
      (Supplements.isCobordism_cylinder h).ae_mem] with p h2 hp
    refine (congrArg InstantonKnot.toForm h2).trans ((hi p).trans ?_)
    rw [Pi.sub_apply, haA p hp, hbr p hp, ← InstantonKnot.readPath_sub, sub_sub_sub_cancel_right]

end

end FurtherProofs.Orbifold

namespace SingularInstanton

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {A₀ α β : Form} {f : Form → ℝ} {A : ℝ → Form} {k : ℕ}

/-- **A trajectory is regular exactly when it is so in Sobolev spaces**: the linearised operator
with gauge fixing is onto from `L²_k` to `L²_{k-1}`. -/
theorem IsFlowLine.isSobolevRegular_iff (hA : IsFlowLine Γ.complement G A₀ f α β A)
    (hf : IsTame Γ.complement G A₀ f) (hG : IsOrbifoldMetric Γ G) (hA₀ : IsSingularModel Γ A₀)
    (h : ∀ β ∈ criticalSet Γ.complement G A₀ f, HasInjectiveHessian Γ.complement G A₀ f β)
    (hα : α ∈ criticalSet Γ.complement G A₀ f) (hβ : β ∈ criticalSet Γ.complement G A₀ f)
    (hk : 2 ≤ k) : IsSobolevRegular Γ.complement G A₀ f α β k (fun t => (0, A t)) ↔
      IsRegularPath Γ.complement G A₀ f A := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  obtain ⟨N, R, r, v, -, _, hN, hT, -, -⟩ := hf.exists_sliceDatum hG hA₀ J
  have : Nonempty N.Slice := by
    obtain ⟨x, hx⟩ := ComplementaryLemmas.nonempty_complement Γ
    obtain ⟨y, -⟩ := hN.subset_range hx
    exact ⟨y⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have ht := hN.isTrajectory_toForm hT hα.1 hβ.1 hA
  have hc := ht.isFlowLine.isConnectionPath
  obtain ⟨b, hb, hX, hY, hbr⟩ := hN.exists_isConnectionPath_joining hα.1 hβ.1
  rw [hN.isRegularPath_iff hT hA.2.2.1 hc]
  refine hN.isSobolevRegular_iff_isOntoAlong (X := ⟨_, (ht.exists_orderSize_left_le hE).1⟩)
    (Y := ⟨_, (ht.exists_orderSize_right_le hE).1⟩) hb hX hY hbr hT (hN.isRegular hT h) ht
    fun p hp => ?_
  rw [readPath_productGram]
  refine PiLp.ext (Fin.cases (sub_zero (0 : ℍ[ℝ])).symm fun i => ?_)
  exact congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (toForm_apply (A p.1 - A₀) hp)

end SingularInstanton
