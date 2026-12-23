/-
Bundles of rotations over convex open sets are trivial.
-/
import Canon.Lemmas.Analysis.ProjectionTransport
import Canon.Lemmas.Analysis.SquarePartition
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Field

/-!
# Frames of bundles over convex sets

A bundle with structure group `SO(3)` over an open set, given by its changes of frames on an open
cover, embeds into a trivial bundle of Hilbert spaces.  Over a convex set the projections to its
fibres are conjugate to a constant one, and this gives a frame of the bundle.

## Main definitions

* `InstantonWeb.IsRotationCocycle D U h`: changes of frames on an open cover.

## Main results

* `InstantonWeb.IsRotationCocycle.exists_frames`: over a convex open set there are smooth frames.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace InstantonWeb

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Rotations `h a b` on the intersections of an open cover `U` of the open set `D`, with the
cocycle law: the changes of frames of a bundle over `D`. -/
structure IsRotationCocycle (D : Set E) (U : ι → Set E) (h : ι → ι → E → End3) : Prop where
  /-- The sets are open. -/
  isOpen : ∀ a, IsOpen (U a)
  /-- They cover. -/
  subset_iUnion : D ⊆ ⋃ a, U a
  /-- The changes of frames are rotations. -/
  isRotation : ∀ a b, ∀ x ∈ D, x ∈ U a → x ∈ U b → IsRotation (h a b x)
  /-- The cocycle law. -/
  mul_eq : ∀ a b c, ∀ x ∈ D, x ∈ U a → x ∈ U b → x ∈ U c → h b c x * h a b x = h a c x
  /-- They are smooth. -/
  contDiffAt : ∀ a b, ∀ x ∈ D, x ∈ U a → x ∈ U b → ContDiffAt ℝ ∞ (h a b) x

/-- The Hilbert sum of one copy of the fibre for every piece. -/
abbrev FibreSum (ι : Type*) : Type _ := lp (fun _ : ι => EuclideanSpace ℝ (Fin 3)) 2

/-- The adjoint of an operator depends smoothly on it. -/
theorem contDiff_adjoint {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] :
    ContDiff ℝ ∞ fun T : V →L[ℝ] W => ContinuousLinearMap.adjoint T :=
  let L : (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) :=
    { toFun := fun T => ContinuousLinearMap.adjoint T
      map_add' := map_add _
      map_smul' := fun c T => by simp
      cont := ContinuousLinearMap.adjoint.continuous }
  L.contDiff

namespace IsRotationCocycle

variable {D : Set E} {U : ι → Set E} {h : ι → ι → E → End3}

/-- A bundle over an open set, given by changes of frames, embeds into a trivial one. -/
theorem exists_embedding (H : IsRotationCocycle D U h) (hD : IsOpen D) :
    ∃ e : ι → E → (EuclideanSpace ℝ (Fin 3) →L[ℝ] FibreSum ι),
      (∀ b, ∀ x ∈ D, x ∈ U b → ContDiffAt ℝ ∞ (e b) x) ∧
      (∀ b, ∀ x ∈ D, x ∈ U b → ContinuousLinearMap.adjoint (e b x) ∘L e b x = 1) ∧
      ∀ b c, ∀ x ∈ D, x ∈ U b → x ∈ U c → e b x = e c x ∘L h b c x := by
  classical
  obtain ⟨σ, hσ, hF⟩ := hD.exists_square_partition H.isOpen H.subset_iUnion
  let S : ι → (EuclideanSpace ℝ (Fin 3) →L[ℝ] FibreSum ι) := fun a =>
    lp.singleContinuousLinearMap ℝ (fun _ : ι => EuclideanSpace ℝ (Fin 3)) 2 a
  let e : ι → E → (EuclideanSpace ℝ (Fin 3) →L[ℝ] FibreSum ι) := fun b x =>
    ∑ᶠ a, σ a x • (S a ∘L h b a x)
  have he : ∀ x ∈ D, ∃ F : Finset ι, (∀ a ∈ F, x ∈ U a) ∧ ∀ᶠ y in 𝓝 x,
      ∑ a ∈ F, σ a y ^ 2 = 1 ∧ ∀ b, e b y = ∑ a ∈ F, σ a y • (S a ∘L h b a y) := fun x hx => by
    obtain ⟨F, hFU, hF⟩ := hF x hx
    refine ⟨F, hFU, hF.mono fun y hy => ⟨hy.2, fun b => ?_⟩⟩
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    by_contra h0
    exact ha (show σ a y • _ = _ by rw [hy.1 a h0, zero_smul])
  refine ⟨e, fun b x hx hb => ?_, fun b x hx hb => ?_, fun b c x hx hb hc => ?_⟩
  · obtain ⟨F, hFU, hF⟩ := he x hx
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hF.mono fun y hy => hy.2 b)
    exact ContDiffAt.sum fun a ha => ((hσ a).contDiffAt (hD.mem_nhds hx)).smul
      (contDiffAt_const.clm_comp (H.contDiffAt b a x hx hb (hFU a ha)))
  · obtain ⟨F, hFU, hF⟩ := he x hx
    obtain ⟨h1, h2⟩ := hF.self_of_nhds
    refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun v => ?_
    have hv : e b x v = ∑ a ∈ F, lp.single 2 a (σ a x • h b a x v) := by
      rw [h2 b, sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lp.single_smul]
      rfl
    have hn := lp.norm_sum_single (E := fun _ : ι => EuclideanSpace ℝ (Fin 3)) (p := 2) (by simp)
      (fun a => σ a x • h b a x v) F
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hn
    rw [← hv] at hn
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hn.trans ?_)
    rw [← one_mul (‖v‖ ^ 2), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2
        (H.isRotation b a x hx hb (hFU a ha)).1 v]
  · obtain ⟨F, hFU, hF⟩ := he x hx
    obtain ⟨-, h2⟩ := hF.self_of_nhds
    rw [h2 b, h2 c]
    ext v : 1
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← H.mul_eq b c a x hx hb hc (hFU a ha)]
    rfl

/-- **Every bundle over a convex open set is trivial**: it has smooth frames, which the changes of
frames carry into each other. -/
theorem exists_frames (H : IsRotationCocycle D U h) (hD : IsOpen D) (hc : Convex ℝ D) :
    ∃ f : ι → E → End3, ∀ a, ∀ x ∈ D, x ∈ U a → ContDiffAt ℝ ∞ (f a) x ∧ IsRotation (f a x) ∧
      ∀ b, x ∈ U b → f b x = h a b x * f a x := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ _ => 1, fun a x hx => hx.elim⟩
  obtain ⟨e, hes, he1, heh⟩ := H.exists_embedding hD
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (H.subset_iUnion hx₀)
  have : Nonempty ι := ⟨k₀⟩
  choose! k hk using fun x (hx : x ∈ D) => mem_iUnion.1 (H.subset_iUnion hx)
  have : Nontrivial (FibreSum ι) := ⟨⟨lp.single 2 k₀ (EuclideanSpace.single 0 1), 0, fun h => by
    have h' := congrArg norm h
    rw [lp.norm_single (by simp)] at h'
    simp at h'⟩⟩
  -- the adjoint of an embedding changes by the change of frames
  have had : ∀ b c, ∀ x ∈ D, x ∈ U b → x ∈ U c → ContinuousLinearMap.adjoint (e c x) =
      h b c x ∘L ContinuousLinearMap.adjoint (e b x) := fun b c x hx hb hc => by
    have h1 : h b c x ∘L star (h b c x) = 1 :=
      (Unitary.mem_iff.1 (GaugeAnalysis.mem_unitary_of_isRotation (H.isRotation b c x hx hb hc))).2
    rw [heh b c x hx hb hc, ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.star_eq_adjoint (h b c x), h1]
    rfl
  let p : E → (FibreSum ι →L[ℝ] FibreSum ι) := fun x =>
    e (k x) x ∘L ContinuousLinearMap.adjoint (e (k x) x)
  have hp : ∀ b, ∀ x ∈ D, x ∈ U b → p x = e b x ∘L ContinuousLinearMap.adjoint (e b x) :=
    fun b x hx hb => by
    rw [had (k x) b x hx (hk x hx) hb, ← ContinuousLinearMap.comp_assoc,
      ← heh (k x) b x hx (hk x hx) hb]
  have hpe : ∀ b, ∀ x ∈ D, x ∈ U b → p x ∘L e b x = e b x := fun b x hx hb => by
    rw [hp b x hx hb, ContinuousLinearMap.comp_assoc, he1 b x hx hb]
    rfl
  have hps : ContDiffOn ℝ ∞ p D := fun x hx => ContDiffAt.contDiffWithinAt <| by
    refine ContDiffAt.congr_of_eventuallyEq ((hes (k x) x hx (hk x hx)).clm_comp
      (contDiff_adjoint.contDiffAt.comp x (hes (k x) x hx (hk x hx)))) ?_
    filter_upwards [hD.mem_nhds hx, (H.isOpen (k x)).mem_nhds (hk x hx)] with y hy hyU
    exact hp (k x) y hy hyU
  obtain ⟨u, hu, hu0, hu1⟩ := LinearTransport.exists_orthogonal_intertwiner hD hc hx₀ hps
    (fun x hx => congrArg (· ∘L ContinuousLinearMap.adjoint (e (k x) x)) (hpe _ x hx (hk x hx)))
    (fun x hx => by
      simp only [p, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint])
  let f : ι → E → End3 := fun b x => ContinuousLinearMap.adjoint (e b x) ∘L u x ∘L e k₀ x₀
  have hfh : ∀ a b, ∀ x ∈ D, x ∈ U a → x ∈ U b → f b x = h a b x * f a x :=
    fun a b x hx ha hb => congrArg (· ∘L u x ∘L e k₀ x₀) (had a b x hx ha hb)
  have hfs : ∀ a, ∀ x ∈ D, x ∈ U a → ContDiffAt ℝ ∞ (f a) x := fun a x hx ha =>
    (contDiff_adjoint.contDiffAt.comp x (hes a x hx ha)).clm_comp
      ((hu.contDiffAt (hD.mem_nhds hx)).clm_comp contDiffAt_const)
  have hf1 : ∀ b, ∀ x ∈ D, x ∈ U b → star (f b x) * f b x = 1 := fun b x hx hb => by
    refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun v => ?_
    have h1 : p x (u x (e k₀ x₀ v)) = u x (e k₀ x₀ v) := by
      have h2 := congrArg (fun T : FibreSum ι →L[ℝ] FibreSum ι => T (e k₀ x₀ v)) (hu1 x hx).2
      have h3 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] FibreSum ι => T v)
        (hpe k₀ x₀ hx₀ hk₀)
      exact h2.trans (congrArg (u x) h3)
    have h4 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 (he1 b x hx hb) (f b x v)
    have h5 : e b x (f b x v) = p x (u x (e k₀ x₀ v)) := by
      rw [hp b x hx hb]
      rfl
    rw [← h4, h5, h1, (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 (hu1 x hx).1,
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 (he1 k₀ x₀ hx₀ hk₀)]
  let δ : E → ℝ := fun x => (f (k x) x).det
  have hδ : ∀ b, ∀ x ∈ D, x ∈ U b → (f b x).det = δ x := fun b x hx hb => by
    rw [hfh (k x) b x hx (hk x hx) hb, GaugeAnalysis.det_mul_end,
      (H.isRotation (k x) b x hx (hk x hx) hb).2, one_mul]
  have hδ1 : EqOn δ 1 D := by
    refine hc.isPreconnected.eq_of_sq_eq (fun x hx => ContinuousAt.continuousWithinAt ?_)
      continuousOn_const (fun x hx => ?_) (fun _ => one_ne_zero) hx₀ ?_
    · refine (ContinuousLinearMap.continuous_det.continuousAt.comp
        (hfs (k x) x hx (hk x hx)).continuousAt).congr ?_
      filter_upwards [hD.mem_nhds hx, (H.isOpen (k x)).mem_nhds (hk x hx)] with y hy hyU
      exact hδ (k x) y hy hyU
    · have h1 := congrArg ContinuousLinearMap.det (hf1 (k x) x hx (hk x hx))
      rw [GaugeAnalysis.det_mul_end, GaugeAnalysis.det_star_end, GaugeAnalysis.det_one_end] at h1
      simpa [sq] using h1
    · rw [← hδ k₀ x₀ hx₀ hk₀]
      have h1 : f k₀ x₀ = 1 := by
        simp only [f, hu0]
        exact he1 k₀ x₀ hx₀ hk₀
      rw [h1, GaugeAnalysis.det_one_end]
      rfl
  exact ⟨f, fun a x hx ha => ⟨hfs a x hx ha, ⟨hf1 a x hx ha, (hδ a x hx ha).trans (hδ1 hx)⟩,
    fun b hb => hfh a b x hx ha hb⟩⟩

end IsRotationCocycle

end InstantonWeb
