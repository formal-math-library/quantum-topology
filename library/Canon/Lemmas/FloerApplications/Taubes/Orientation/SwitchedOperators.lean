/-
Framings of the operators of ends, and their transport.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Gap
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.NearPotential
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CylinderScale

/-!
# Operators of ends

The operator of an end has a potential that is switched from a nondegenerate loop to another loop.
It has framings by functions of compact support, and along a path of nondegenerate loops the
framings of the two ends differ by a sign.

## Main results

* `FarFloer.Taubes.exists_isFraming_switched`: framings exist.
* `FarFloer.Taubes.exists_transportSign_switched`: transport.
-/

open EmbeddedContact.Ends (IsSymmetricLoop)
open FarTopology.InstantonClosed (exists_transportSign_of_local)
open Filter Set SingularInstanton Topology
open FurtherProofs.InstantonKnot
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

variable {S S₀ : ℝ → ℂ →L[ℝ] ℂ}

private theorem abs_one_sub_smoothTransition_le (x : ℝ) : |1 - Real.smoothTransition x| ≤ 1 :=
  abs_le.2 ⟨by linarith [Real.smoothTransition.le_one x],
    by linarith [Real.smoothTransition.nonneg x]⟩

/-- A switched potential has limits at both ends. -/
theorem isEndPotential_switchedPotential (hS : IsSymmetricLoop S) (hS₀ : IsSymmetricLoop S₀) :
    IsEndPotential (switchedPotential S S₀) S S₀ where
  smooth := by
    have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (-q.1) :=
      Real.smoothTransition.contDiff.comp contDiff_fst.neg
    exact ((contDiff_const.sub hχ).smul (hS.contDiff.comp contDiff_snd)).add
      (hχ.smul (hS₀.contDiff.comp contDiff_snd))
  periodic s t := by simp only [switchedPotential, hS.periodic t, hS₀.periodic t]
  bounded := by
    obtain ⟨C, hC⟩ := (IsCylinderPotential.of_periodic hS.contDiff hS.periodic).bounded
    obtain ⟨D, hD⟩ := (IsCylinderPotential.of_periodic hS₀.contDiff hS₀.periodic).bounded
    refine ⟨C + D, fun q => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · exact (norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _)
        (abs_one_sub_smoothTransition_le _)).trans (hC q))
    · refine (norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hD q))
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  right := hS
  left := hS₀
  exists_right {ε} hε := ⟨0, fun s hs t => by
    have h1 : switchedPotential S S₀ s t = S t := by
      rw [switchedPotential, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs)]
      module
    rw [h1, sub_self, norm_zero]
    exact hε.le⟩
  exists_left {ε} hε := ⟨-1, fun s hs t => by
    have h1 : switchedPotential S S₀ s t = S₀ t := by
      rw [switchedPotential, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ -s)]
      module
    rw [h1, sub_self, norm_zero]
    exact hε.le⟩

section Family

variable {Λ : Type*} [TopologicalSpace Λ] {I : Set Λ} {P : Λ → ℝ → ℂ →L[ℝ] ℂ}
  (hP : ContinuousOn (fun q : Λ × ℝ => P q.1 q.2) (I ×ˢ univ))
include hP

/-- Loops that depend continuously on a parameter do so uniformly. -/
theorem eventually_forall_norm_sub_le (h : ∀ r ∈ I, Function.Periodic (P r) 1) {r₀ : Λ}
    (hr₀ : r₀ ∈ I) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝[I] r₀, ∀ t, ‖P r t - P r₀ t‖ ≤ ε := by
  obtain ⟨v, hv, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).mem_uniformity_of_prod
    (f := P) (s := I) (hP.mono (prod_mono subset_rfl (subset_univ _))) hr₀
      (Metric.dist_mem_uniformity hε)
  filter_upwards [hv, self_mem_nhdsWithin] with r hr hrI t
  obtain ⟨y, hy, h2⟩ := ((h r hrI).sub (h r₀ hr₀)).exists_mem_Ico₀ one_pos t
  have h3 : dist (P r y) (P r₀ y) < ε := h1 r hr y (Ico_subset_Icc_self hy)
  rw [dist_eq_norm] at h3
  exact (congrArg norm h2).trans_le h3.le

variable (h : ∀ r ∈ I, IsSymmetricLoop (P r) ∧ IsNondegeneratePotential (P r)) (hI : IsCompact I)
include h hI

/-- Small shifts of a compact family of nondegenerate loops are nondegenerate. -/
theorem exists_forall_nondegenerate_sub : ∃ δ > 0, ∀ r ∈ I, ∀ c : ℝ, |c| ≤ δ →
    IsNondegeneratePotential fun t => P r t - c • .id ℝ ℂ := by
  refine hI.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun r hr => hr.elim⟩
  · exact fun J K hJK ⟨δ, hδ, h1⟩ => ⟨δ, hδ, fun r hr => h1 r (hJK hr)⟩
  · rintro J K ⟨δ, hδ, h1⟩ ⟨δ', hδ', h2⟩
    exact ⟨min δ δ', lt_min hδ hδ', fun r hr c hc => hr.elim
      (fun hr => h1 r hr c (hc.trans (min_le_left _ _)))
      fun hr => h2 r hr c (hc.trans (min_le_right _ _))⟩
  · intro r₀ hr₀
    obtain ⟨ε, hε, h1⟩ := exists_forall_isNondegeneratePotential (h r₀ hr₀).1 (h r₀ hr₀).2
    refine ⟨_, (eventually_forall_norm_sub_le hP (fun r hr => (h r hr).1.periodic) hr₀
      (half_pos hε)).and self_mem_nhdsWithin, ε / 2, half_pos hε, fun r hr c hc =>
        h1 _ ((h r hr.2).1.contDiff.sub contDiff_const) fun t => ?_⟩
    rw [sub_right_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hr.1 t) ?_).trans_eq (add_halves ε))
    refine (norm_smul _ _).trans_le ?_
    rwa [ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

/-- **The operators of ends** in Banach spaces. -/
theorem exists_realisesScale_switched (hS₀ : IsSymmetricLoop S₀) :
    ∃ (V : ℕ → Submodule ℝ CylinderField)
      (W : ∀ n, WeakSpaces (V n) cylinderSpace.fields cylinderSpace.values)
      (L : ℕ → Λ → cylinderSpace.fields →L[ℝ] cylinderSpace.values),
      RealisesScale cylinderSubmodule W cylinderForms I
        (fun r => cylinderOperator (switchedPotential (P r) S₀)) L := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_nondegenerate_sub hP h hI
  obtain ⟨δ', hδ', h2⟩ := exists_nondegenerate_sub hS₀.contDiff hS₀.periodic hS₀.inner_apply
  refine exists_realisesScale (A := P) (B := fun _ => S₀)
    (fun r hr => isEndPotential_switchedPotential (h r hr).1 hS₀) (fun r₀ hr₀ ε hε => ?_)
    (fun r hr c hc => ⟨h1 r hr c ?_, h2 c hc.1.ne' ?_⟩) (lt_min hδ hδ')
  · filter_upwards [eventually_forall_norm_sub_le hP (fun r hr => (h r hr).1.periodic) hr₀ hε]
      with r hr x y
    rw [switchedPotential, switchedPotential, add_sub_add_right_eq_sub]
    refine (congrArg norm (smul_sub _ _ _).symm).trans_le ((norm_smul _ _).trans_le ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_one_sub_smoothTransition_le _)).trans (hr y)
  · exact (abs_of_pos hc.1).trans_le (hc.2.trans (min_le_left _ _))
  · exact (abs_of_pos hc.1).trans_le (hc.2.trans (min_le_right _ _))

end Family

/-- **Other vectors.**  A framing can be changed to one whose vectors lie in a set that meets all
classes of right-hand sides up to images. -/
theorem exists_isFraming_of_sub_mem {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] {U : Submodule ℝ X} {V : Submodule ℝ Y} {Q₀ : Set (X → ℝ)} {D : X → Y}
    (hD : IsLinearMap ℝ fun u : U => D u) {f : Border X Y} (hf : f.IsFraming D U V Q₀) {K : Set Y}
    (hK : K ⊆ V) (h : ∀ y ∈ V, ∃ u ∈ U, y - D u ∈ K) :
    ∃ g : Border X Y, g.IsFraming D U V Q₀ ∧ ∀ j, g.ψ j ∈ K := by
  obtain ⟨hψ, hQ, hadd, hsmul, hs⟩ := id hf
  choose u hu hu' using fun j => h _ (hψ j)
  let QL : U →ₗ[ℝ] Fin f.n → ℝ :=
    { toFun := fun u => f.Q u
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  refine ⟨⟨f.m, f.n, fun j => f.ψ j - D (u j), f.Q, f.M - Matrix.of fun i j => f.Q (u j) i⟩,
    isFraming_of_injective hD hf rfl (fun j => hK (hu' j)) hQ hadd hsmul ?_, hu'⟩
  rintro ⟨z, p⟩ hz h0
  change Fin f.m → ℝ at p
  have h1 : D z + ∑ j, p j • (f.ψ j - D (u j)) = 0 := congrArg Prod.fst h0
  have h2 : f.Q z + (f.M - Matrix.of fun i j => f.Q (u j) i).mulVec p = 0 := congrArg Prod.snd h0
  let w : U := ⟨z, hz⟩ - ∑ j, p j • ⟨u j, hu j⟩
  have e1 : D w = D z - ∑ j, p j • D (u j) := by
    refine ((hD.mk' _).map_sub ⟨z, hz⟩ _).trans (congrArg (D z - ·) ?_)
    simp only [map_sum, map_smul]
    rfl
  have e2 : f.Q w = f.Q z - ∑ j, p j • f.Q (u j) := by
    refine (QL.map_sub ⟨z, hz⟩ _).trans (congrArg (f.Q z - ·) ?_)
    simp only [map_sum, map_smul]
    rfl
  have e3 : (Matrix.of fun i j => f.Q (u j) i).mulVec p = ∑ j, p j • f.Q (u j) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  simp only [smul_sub, Finset.sum_sub_distrib, Matrix.sub_mulVec, e3] at h1 h2
  have h3 : ((w : X), p) = (0, 0) := (hs 0 V.zero_mem 0).unique ⟨w.2, Prod.ext
    (by simp only [Border.extend, e1, ← h1]; abel) (by simp only [Border.extend, e2, ← h2]; abel)⟩
    ⟨U.zero_mem, Prod.ext ?_ ?_⟩
  · obtain rfl : p = 0 := congrArg Prod.snd h3
    have h4 : (w : X) = 0 := congrArg Prod.fst h3
    simp only [w, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at h4
    exact Prod.ext h4 rfl
  · simpa [Border.extend] using hD.map_zero
  · have h4 : f.Q 0 = 0 := QL.map_zero
    simp [Border.extend, h4]

/-- A field is determined by the test forms. -/
theorem eq_zero_of_cylinderForms {u : CylinderField} (h : ∀ q ∈ cylinderForms, q u = 0) : u = 0 :=
  funext₂ fun s t => Complex.ext (h _ ⟨s, t, Complex.reCLM, rfl⟩) (h _ ⟨s, t, Complex.imCLM, rfl⟩)

/-- **Framings exist**, with vectors of compact support. -/
theorem exists_isFraming_switched (hS : IsSymmetricLoop S) (hn : IsNondegeneratePotential S)
    (hS₀ : IsSymmetricLoop S₀) : ∃ b : Border CylinderField CylinderField,
      b.IsFraming (cylinderOperator (switchedPotential S S₀)) cylinderFields cylinderFields
        cylinderForms ∧ ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0 := by
  obtain ⟨V, W, L, h⟩ := exists_realisesScale_switched (I := univ) (P := fun _ : Unit => S)
    (hS.contDiff.continuous.comp continuous_snd).continuousOn (fun _ _ => ⟨hS, hn⟩) isCompact_univ
    hS₀
  obtain ⟨f, hf⟩ := h.exists_isFraming (fun u _ => eq_zero_of_cylinderForms) (mem_univ ())
  have key := exists_isFraming_of_sub_mem (h.isLinearMap (mem_univ ())) hf
    (K := {f | IsPeriodicField f ∧ ∃ R, ∀ s t, R < |s| → f s t = 0})
    (fun f ⟨h1, R, h2⟩ => decayingFields_le one_pos (mem_decayingFields_of_forall_eq_zero h1 h2))
    fun y hy => ?_
  · exact key.imp fun g hg => ⟨hg.1, fun j => (hg.2 j).2⟩
  · obtain ⟨δ, hδ, h1⟩ := exists_nondegenerate_sub hS.contDiff hS.periodic hS.inner_apply
    obtain ⟨δ', hδ', h2⟩ := exists_nondegenerate_sub hS₀.contDiff hS₀.periodic hS₀.inner_apply
    obtain ⟨r, hr, h3⟩ := exists_mem_decayingFields hy
    have h4 : 0 < min r (min δ δ') := lt_min hr (lt_min hδ hδ')
    have h6 := (isEndPotential_switchedPotential hS hS₀).exists_sub_eq_zero
      (δ := min r (min δ δ')) (fun c hc => ⟨h1 c hc.1.ne' ?_, h2 c hc.1.ne' ?_⟩) h4
      (monotone_decayingFields (min_le_left _ _) h3)
    · exact h6.imp fun u hu => ⟨decayingFields_le h4 hu.1, hu.2⟩
    · exact (abs_of_pos hc.1).trans_le (hc.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (abs_of_pos hc.1).trans_le (hc.2.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- **Transport of framings** along a path of nondegenerate loops. -/
theorem exists_transportSign_switched {P : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hP : ContinuousOn (fun q : ℝ × ℝ => P q.1 q.2) (Icc 0 1 ×ˢ univ))
    (h : ∀ r ∈ Icc (0 : ℝ) 1, IsSymmetricLoop (P r) ∧ IsNondegeneratePotential (P r))
    (hS₀ : IsSymmetricLoop S₀) {f g : Border CylinderField CylinderField}
    (hf : f.IsFraming (cylinderOperator (switchedPotential (P 0) S₀)) cylinderFields
      cylinderFields cylinderForms)
    (hg : g.IsFraming (cylinderOperator (switchedPotential (P 1) S₀)) cylinderFields
      cylinderFields cylinderForms) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ TransportSign
      (fun r => cylinderOperator (switchedPotential (P r) S₀)) cylinderFields cylinderFields
      cylinderForms f g s := by
  obtain ⟨V, W, L, h1⟩ := exists_realisesScale_switched hP h isCompact_Icc hS₀
  have key := exists_transportSign_of_local (U0 := cylinderSubmodule)
    (T0 := cylinderSubmodule) (fun t ht => h1.isLinearMap ht) (fun t ht => ?_) hf hg
  · exact key.imp fun s hs => ⟨Int.isUnit_iff.1 hs.1, hs.2⟩
  · obtain ⟨b, hb⟩ := h1.exists_isFraming (fun u _ => eq_zero_of_cylinderForms) ht
    obtain ⟨J, hJ, -, hc⟩ := h1.exists_isContinuousFraming ht hb
    exact ⟨b, J, hJ, hc⟩

end FarFloer.Taubes
