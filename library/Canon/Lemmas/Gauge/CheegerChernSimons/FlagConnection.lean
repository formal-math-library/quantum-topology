/-
Flat connections that are strictly upper triangular on a collar of the boundary, from parallel
flags on the boundary.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.FlagFrame
import Canon.Lemmas.Gauge.CheegerChernSimons.FromPrimitives
import Canon.Lemmas.Gauge.CheegerChernSimons.Transport
import Canon.Lemmas.Manifold.BoundaryRetraction

/-!
# The connection of parallel flags on the boundary

For a path transport with values in `SL(n, ℂ)` on a compact three-manifold with boundary and
cosets of the unitriangular group parallel along the boundary, the adapted frame is pulled back
by the retraction of a collar, carried along the homotopy to the identity. The connection of the
new frame is flat, strictly upper triangular on a collar, and has a conjugate holonomy.

## Main results

* `Gauge.exists_collar_frame`: the frame, parallel in cosets over a collar.
* `Gauge.exists_connection_of_parallel_flag`: the connection.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set Filter Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ}
  (τ : PathTransport M (SpecialLinearGroup (Fin n) ℂ))

/-- **The frame over a collar.** Cosets parallel along the boundary are those of a frame of
determinant one, smooth in every potential, whose cosets are parallel over an open neighbourhood
of the boundary. -/
theorem exists_collar_frame {f : M → SpecialLinearGroup (Fin n) ℂ}
    (hf : ∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
      (f a)⁻¹ * τ.toFun γ * f b ∈ Ptolemy.unipotentSubgroup n) :
    ∃ (U : Set M) (k : M → SpecialLinearGroup (Fin n) ℂ),
      IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧
      (∀ x ∈ (𝓡∂ 3).boundary M, (f x)⁻¹ * k x ∈ Ptolemy.unipotentSubgroup n) ∧
      (∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ U) →
        (k a)⁻¹ * τ.toFun γ * k b ∈ Ptolemy.unipotentSubgroup n) ∧
      ∀ (W : Set M) (u : M → SpecialLinearGroup (Fin n) ℂ), IsOpen W → τ.IsPotentialOn W u →
        ∀ x ∈ W, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
          (fun y => (u y * k y).1) x := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨U, r, H, hUo, hBU, hr, hH0, hH1, hrU, hfix⟩ :=
    Manifold.exists_boundary_retraction (m := 2) (M := M)
  obtain ⟨k, hkf, hks⟩ := exists_flag_frame τ hf
  let rc : C(M, M) := ⟨r, hr.continuous⟩
  let F : (ContinuousMap.id M).Homotopy rc := ⟨H, hH0, hH1⟩
  have hnat : ∀ {a b : M} (γ : Path a b), τ.toFun γ * τ.toFun (F.evalAt b) =
      τ.toFun (F.evalAt a) * τ.toFun (γ.map rc.continuous) := by
    intro a b γ
    have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt F γ)
    rw [τ.map_trans, τ.map_trans] at h
    exact h
  have hone : ∀ {a b : M} (p : Path a b), (∀ s, p s = a) → τ.toFun p = 1 := by
    intro a b p hp
    obtain rfl : b = a := p.target.symm.trans (hp 1)
    rw [show p = Path.refl b from Path.ext (funext hp), τ.map_refl]
  refine ⟨U, fun y => τ.toFun (F.evalAt y) * k (r y), hUo, hBU, fun x hx => ?_, fun a b γ hγ => ?_,
    fun W u hW hu x hx => ?_⟩
  · show (f x)⁻¹ * (τ.toFun (F.evalAt x) * k (r x)) ∈ _
    rw [hone (F.evalAt x) fun s => hfix x hx s, one_mul,
      show r x = x from (hH1 x).symm.trans (hfix x hx 1)]
    exact hkf x hx
  · have hrγ : ∀ t, (γ.map rc.continuous) t ∈ (𝓡∂ 3).boundary M := fun t => hrU _ (hγ t)
    have hra : r a ∈ (𝓡∂ 3).boundary M := by simpa [rc] using hrγ 0
    have hrb : r b ∈ (𝓡∂ 3).boundary M := by simpa [rc] using hrγ 1
    have hf' : (f (r a))⁻¹ * τ.toFun (γ.map rc.continuous) * f (r b) ∈
        Ptolemy.unipotentSubgroup n := hf _ _ _ hrγ
    have h := mul_mem (mul_mem (inv_mem (hkf _ hra)) hf') (hkf _ hrb)
    have e : τ.toFun γ = τ.toFun (F.evalAt a) * τ.toFun (γ.map rc.continuous) *
        (τ.toFun (F.evalAt b))⁻¹ := by rw [← hnat γ, mul_inv_cancel_right]
    rw [e]
    convert h using 1
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  · obtain ⟨W', u', hW', hxW', hu'⟩ := τ.exists_isPotentialOn_nhds
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M) (r x)
    have hV : IsOpen (W ∩ r ⁻¹' W') := hW.inter (hW'.preimage hr.continuous)
    have hxV : x ∈ W ∩ r ⁻¹' W' := ⟨hx, hxW'⟩
    set C := u x * τ.toFun (F.evalAt x) * (u' (r x))⁻¹ with hC
    refine (((contDiff_const (c := C.1)).mul contDiff_id).comp_contMDiffAt
      ((hks W' u' hW' hu' (r x) hxW').comp x hr.contMDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [(hV.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hxV)] with y hy
    have hy' : JoinedIn (W ∩ r ⁻¹' W') x y := hy
    have h := hnat hy'.somePath
    rw [hu hy'.somePath fun t => (hy'.somePath_mem t).1,
      hu' (hy'.somePath.map rc.continuous) fun t => (hy'.somePath_mem t).2] at h
    show (u y * (τ.toFun (F.evalAt y) * k (r y))).1 = (C * (u' (r y) * k (r y))).1
    congr 1
    have h' : u y * τ.toFun (F.evalAt y) = C * u' (r y) := by
      calc u y * τ.toFun (F.evalAt y) = u x * ((u x)⁻¹ * u y * τ.toFun (F.evalAt y)) := by group
        _ = u x * (τ.toFun (F.evalAt x) * ((u' (r x))⁻¹ * u' (r y))) := congrArg (u x * ·) h
        _ = C * u' (r y) := by rw [hC]; group
    rw [← mul_assoc, h', mul_assoc]

/-- **The connection of parallel flags.** Cosets parallel along the boundary give a flat
connection, strictly upper triangular on an open neighbourhood of the boundary, of which the
products of potentials and a frame are primitives; its holonomy is conjugate to that of the
transport. -/
theorem exists_connection_of_parallel_flag {f : M → SpecialLinearGroup (Fin n) ℂ}
    (hf : ∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
      (f a)⁻¹ * τ.toFun γ * f b ∈ Ptolemy.unipotentSubgroup n) (x₀ : M) :
    ∃ (U : Set M) (k : M → SpecialLinearGroup (Fin n) ℂ)
      (A : Connection (𝓡∂ 3) M (specialLinearMker n)),
      IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧ A.IsFlat ∧
      (∀ x ∈ U, ∀ (v : TangentSpace (𝓡∂ 3) x) (i j : Fin n), j ≤ i → A x ![v] i j = 0) ∧
      (∀ x ∈ (𝓡∂ 3).boundary M, (f x)⁻¹ * k x ∈ Ptolemy.unipotentSubgroup n) ∧
      (∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ U) →
        (k a)⁻¹ * τ.toFun γ * k b ∈ Ptolemy.unipotentSubgroup n) ∧
      (∀ (W : Set M) (u : M → SpecialLinearGroup (Fin n) ℂ), IsOpen W → τ.IsPotentialOn W u →
        IsUnitPrimitiveOn A W fun y => SpecialLinearGroup.toGL (u y * k y)) ∧
      ∀ σ : FundamentalGroup M x₀ →* specialLinearMker n,
        (∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑((k x₀)⁻¹ * τ.holonomyHom x₀ p * k x₀)) →
          A.HasHolonomy x₀ σ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨U, k, hUo, hBU, hkf, hkU, hks⟩ := exists_collar_frame τ hf
  have hex := τ.exists_isPotentialOn_nhds
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)
  let θ : SpecialLinearGroup (Fin n) ℂ →* (Matrix (Fin n) (Fin n) ℂ)ˣ := SpecialLinearGroup.toGL
  let ι := {p : Set M × (M → SpecialLinearGroup (Fin n) ℂ) //
    IsOpen p.1 ∧ τ.IsPotentialOn p.1 p.2}
  have hq : ∀ i j : ι, ∀ x ∈ i.1.1 ∩ j.1.1, ∀ᶠ y in 𝓝 x,
      θ (j.1.2 y * k y) * (θ (i.1.2 y * k y))⁻¹ = θ (j.1.2 x * k x) * (θ (i.1.2 x * k x))⁻¹ := by
    intro i j x hx
    filter_upwards [i.2.2.eventually_mul_inv_eq i.2.1 j.2.1 j.2.2 hx] with y hy
    simp only [← map_inv, ← map_mul, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left, hy]
  obtain ⟨A, hA, hprim⟩ := exists_connection_of_unitPrimitives (U := fun i : ι => i.1.1)
    (fun i => i.2.1) (fun x => let ⟨W, u, hW, hxW, hu⟩ := hex x; ⟨⟨(W, u), hW, hu⟩, hxW⟩)
    (h := fun i y => θ (i.1.2 y * k y)) (fun i x hx => hks _ _ i.2.1 i.2.2 x hx)
    (fun i x _ => (i.1.2 x * k x).2) hq
  refine ⟨U, k, A, hUo, hBU, hA, fun x hx v i j hij => ?_, hkf, hkU,
    fun W u hW hu => hprim ⟨(W, u), hW, hu⟩, fun σ hσ => ?_⟩
  · -- the values on the collar
    obtain ⟨W, u, hW, hxW, hu⟩ := hex x
    set h : M → (Matrix (Fin n) (Fin n) ℂ)ˣ := fun y => θ (u y * k y) with hh
    have hp : IsUnitPrimitiveOn A W h := hprim ⟨(W, u), hW, hu⟩
    let E : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).comp
        (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ) ((u x * k x)⁻¹).1)
    have hconst : (fun y => E (h y : Matrix (Fin n) (Fin n) ℂ)) =ᶠ[𝓝 x]
        fun _ => if i = j then 1 else 0 := by
      filter_upwards [((hUo.inter hW).pathComponentIn x).mem_nhds
        (mem_pathComponentIn_self ⟨hx, hxW⟩)] with y hy
      have hy' : JoinedIn (U ∩ W) x y := hy
      have h1 := hkU x y hy'.somePath fun t => (hy'.somePath_mem t).1
      rw [hu hy'.somePath fun t => (hy'.somePath_mem t).2] at h1
      show ((u x * k x)⁻¹ * (u y * k y)).1 i j = _
      rw [show (u x * k x)⁻¹ * (u y * k y) = (k x)⁻¹ * ((u x)⁻¹ * u y) * k y by group]
      exact mem_unipotentSubgroup_iff_entries.1 h1 i j hij
    have hd := (E.hasFDerivAt.hasMFDerivAt.comp x (hp.hasMFDerivAt hxW)).mfderiv
    have h0 : E (NormedSpace.fromTangentSpace (h x : Matrix (Fin n) (Fin n) ℂ)
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
          (fun z => (h z : Matrix (Fin n) (Fin n) ℂ)) x v)) = 0 :=
      (congrArg (fun T : TangentSpace (𝓡∂ 3) x →L[ℝ] ℂ => T v) hd).symm.trans
        (congrArg (fun T : TangentSpace (𝓡∂ 3) x →L[ℝ] ℂ => T v)
          (hconst.mfderiv_eq.trans mfderiv_const))
    rw [hp.deriv_eq x hxW v] at h0
    change (((u x * k x)⁻¹).1 * ((u x * k x).1 * A x ![v])) i j = 0 at h0
    rw [← mul_assoc] at h0
    change (((u x * k x)⁻¹ * (u x * k x)).1 * A x ![v]) i j = 0 at h0
    rw [inv_mul_cancel] at h0
    change ((1 : Matrix (Fin n) (Fin n) ℂ) * A x ![v]) i j = 0 at h0
    rwa [one_mul] at h0
  · -- the holonomy
    let τk : PathTransport M (Matrix (Fin n) (Fin n) ℂ)ˣ :=
      { toFun := fun γ => θ ((τ.gauge k).toFun γ)
        map_trans := fun γ γ' => by rw [(τ.gauge k).map_trans, map_mul]
        map_homotopic := fun hγ => by rw [(τ.gauge k).map_homotopic hγ] }
    have hτk : IsUnitTransport A τk := IsUnitTransport.of_forall_exists fun x => by
      obtain ⟨W, u, hW, hxW, hu⟩ := hex x
      refine ⟨W, fun y => θ (u y * k y), hW, hxW, hprim ⟨(W, u), hW, hu⟩, fun a b γ hγ => ?_⟩
      show θ ((τ.gauge k).toFun γ) = _
      rw [PathTransport.gauge_toFun, hu γ hγ]
      simp only [← map_inv, ← map_mul, _root_.mul_inv_rev, mul_assoc]
    refine hτk.hasHolonomy (fun z => ?_) fun p => ?_
    · obtain ⟨W, u, hW, hzW, hu⟩ := hex z
      exact ⟨W, _, hW, hzW, hprim ⟨(W, u), hW, hu⟩⟩
    rw [hσ p, ← PathTransport.holonomyHom_gauge]
    induction p using Quotient.inductionOn with
    | _ γ =>
      show (((τ.gauge k).toFun γ)⁻¹).1 = ((θ ((τ.gauge k).toFun γ))⁻¹ :
        (Matrix (Fin n) (Fin n) ℂ)ˣ).1
      rw [← map_inv]
      rfl

end Gauge

end
