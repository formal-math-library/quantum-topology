/-
Isotopies of a surface which scale the tangent plane at a point.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# Scaling the tangent plane at a point of a surface

The centre of a disc in an oriented surface is fixed by an isotopy that multiplies its tangent
plane by positive numbers, ends with a prescribed one, and does nothing near finitely many
further points.

## Main results

* `Published.Links.exists_scaling_isotopy`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Published.Links

open Surface

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- **An isotopy which scales the tangent plane at a point.**  It fixes the centre of a disc,
multiplies the tangent vectors there by a positive number which ends at `c`, and does nothing near
the points of a given finite set. -/
theorem exists_scaling_isotopy (o : Manifold.Orientation (𝓡 2) S) {e : E2 → S}
    (he : Injective e) (hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (hbij : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) e z)) {Q : Set S} (hQ : Q.Finite)
    (h0 : e 0 ∉ Q) {c : ℝ} (hc : 0 < c) :
    ∃ H : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ t, o.Preserves o (H t)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ t, ∀ x ∈ Q, ∀ᶠ y in 𝓝 x, H t y = y) ∧ (∀ t, H t (e 0) = e 0) ∧
      ∃ a : ℝ → ℝ, (∀ t, 0 < a t) ∧ a 1 = c ∧ ∀ t (v : E2),
        (mfderiv (𝓡 2) (𝓡 2) (H t) (e 0) v : E2) = a t • v := by
  have hcont : Continuous e := hsm.continuous
  have hO : IsOpen (e ⁻¹' Qᶜ) := hQ.isClosed.isOpen_compl.preimage hcont
  let f : ℝ → E2 → E2 := fun s y => Real.exp (s * Real.log c) • y
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    (Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).smul contDiff_snd
  have hfd : ∀ s y, HasFDerivAt (f s) (Real.exp (s * Real.log c) • ContinuousLinearMap.id ℝ E2) y :=
    fun s y => (Real.exp (s * Real.log c) • ContinuousLinearMap.id ℝ E2).hasFDerivAt
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ :=
    Manifold.exists_supportedFamily_extending (K := {(0 : E2)}) (W := univ) (O := e ⁻¹' Qᶜ)
      (V := ∅) isCompact_singleton isOpen_univ (subset_univ _) (f := f)
      hf.contDiffOn (fun y _ => by simp [f]) hO isOpen_empty (by simp) (fun s _ => by simp)
      (fun s _ y _ => by
        rw [(hfd s y).fderiv]
        have hne := (Real.exp_pos (s * Real.log c)).ne'
        exact ⟨fun u v h => smul_right_injective E2 hne h,
          fun v => ⟨(Real.exp (s * Real.log c))⁻¹ • v, smul_inv_smul₀ hne v⟩⟩)
      (fun s _ y hy => Or.inl (by
        obtain rfl : y = 0 := hy
        simpa [f] using h0))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  let Φ : ℝ → E2 ≃ₜ E2 := fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      continuous_toFun := (hΘ.contDiff t).continuous
      continuous_invFun := (hΘ'.contDiff t).continuous }
  have hC' : C ≠ univ := fun h => noncompact_univ E2 (h ▸ hC)
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := AnnulusExtension.exists_extend_family o (P := ∅) he hsm hC hC'
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun z _ => hbij z) (disjoint_empty _)
    (Φ := Φ) (hΘ.1.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun t => (hΘ'.contDiff t).contMDiff) hid
  let H : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S := fun t =>
    { toEquiv := (F t).toEquiv
      contMDiff_toFun := (hF t).1.1.1
      contMDiff_invFun := (hF t).1.1.2.1 }
  have hH : ∀ t z, H t (e z) = e (Θ t z) := hFe
  have hoff : ∀ t x, x ∉ e '' C → H t x = x := fun t x hx => by
    by_cases hr : x ∈ range e
    · obtain ⟨z, rfl⟩ := hr
      rw [hH, hid t z fun hz => hx (mem_image_of_mem e hz)]
    · exact hFo t x hr
  have hΘ0 : ∀ t, Θ t =ᶠ[𝓝 0] fun y => Real.exp (τ t * Real.log c) • y := fun t => by
    rw [nhdsSet_singleton] at hev
    exact hev.mono fun y hy => hy t
  have hzero : ∀ t, Θ t 0 = 0 := fun t => (hΘ0 t).self_of_nhds.trans (smul_zero _)
  refine ⟨H, fun t => (hF t).1.1.2.2, hFs, fun x => ?_, fun t x hx => ?_,
    fun t => by rw [hH, hzero], fun t => Real.exp (τ t * Real.log c), fun t => Real.exp_pos _, ?_,
    fun t v => ?_⟩
  · by_cases hr : x ∈ range e
    · obtain ⟨z, rfl⟩ := hr
      rw [hH, hΘ.2.1]
    · exact hFo 0 x hr
  · have hcl : IsClosed (e '' C) := (hC.image hcont).isClosed
    have hxC : x ∉ e '' C := by
      rintro ⟨z, hz, rfl⟩
      exact hCO hz hx
    exact eventually_of_mem (hcl.isOpen_compl.mem_nhds hxC) fun y hy => hoff t y hy
  · simp only [hτ1, one_mul]
    exact Real.exp_log hc
  · obtain ⟨w, rfl⟩ := (hbij 0).2 v
    have hd : HasFDerivAt (Θ t) (Real.exp (τ t * Real.log c) • ContinuousLinearMap.id ℝ E2) 0 :=
      (hfd (τ t) 0).congr_of_eventuallyEq (hΘ0 t)
    have key : ∀ z : E2, z = 0 → ∀ u : E2, (mfderiv (𝓡 2) (𝓡 2) e z u : E2) =
        (mfderiv (𝓡 2) (𝓡 2) e 0 u : E2) := by
      rintro _ rfl u
      rfl
    have h1 : (mfderiv (𝓡 2) (𝓡 2) (H t ∘ e) 0 w : E2) = mfderiv (𝓡 2) (𝓡 2) (e ∘ Θ t) 0 w := by
      rw [show H t ∘ e = e ∘ Θ t from funext (hH t)]
    have h2 := DFunLike.congr_fun (mfderiv_comp (0 : E2)
      ((H t).mdifferentiable (by simp) (e 0)) (hsm.mdifferentiable (by simp) 0)) w
    have h3 := DFunLike.congr_fun (mfderiv_comp (0 : E2)
      (hsm.mdifferentiable (by simp) (Θ t 0)) hd.differentiableAt.mdifferentiableAt) w
    refine h2.symm.trans (h1.trans (h3.trans ((key _ (hzero t) _).trans ?_)))
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact map_smul (mfderiv (𝓡 2) (𝓡 2) e 0) _ w

end Published.Links
