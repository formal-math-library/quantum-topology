/-
Framings of surfaces with the points of flat cores.
-/
import Canon.Lemmas.Lasagna.CoreFilling.Flat
import Canon.Lemmas.Manifold.InverseWithin

/-!
# Framings of surfaces with the points of flat cores

The normal field of a filling whose surface has the points of flat discs and whose ball is that of
the filling by these discs is, in the coordinates of the handles, a smooth field on each closed
disc that is not tangent to it and is the framing of the discs on the outer circle, where both
fillings have the framing of the cable.

## Main results

* `Lasagna.HandleChart.IsCores.exists_normal_field`
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {r : ℝ}

/-- **The normal field in the coordinates of the handles.** -/
theorem IsCores.exists_normal_field
    {C F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C)
    (hF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    (hS : F.surface.carrier = H.coreCarrier k r) :
    ∃ n : Strand k → ℂ → ℂ × ℂ,
      (∀ a, ContDiffOn ℝ ∞ (n a) (closedBall 0 (2 - r))) ∧
      (∀ a, ∀ w ∈ closedBall (0 : ℂ) (2 - r), (n a w).2 ≠ 0) ∧
      (∀ a, ∀ w ∈ sphere (0 : ℂ) (2 - r), n a w = (0, Complex.I)) ∧
      F.surface.normal = {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r ∧
        x = H.push a.1 (w, a.point) (n a w)} := by
  classical
  have hr := hC.1
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, idx, φ, ⟨-, hν, hνp, hνn, -, hSn⟩, hlc, hφ, hφd, hφι, hdι,
    hfib⟩ := H.exists_flat_parametrization hr hS
  have hr2 : r < 2 := by linarith [hr.2]
  have hR : (0 : ℝ) < 2 - r := by linarith
  have : Nonempty W := ⟨g 0⟩
  have hdom : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r → (w, a.point) ∈ handleDomain := fun a w hw =>
    mem_handleDomain (by linarith [hr.1]) a.norm_point_lt
  have hle : ∀ s, ‖coreLift r (idx s) (φ s)‖ ≤ 2 - r := fun s => by
    rw [norm_coreLift hr2]
    exact mul_le_of_le_one_right hR.le (hφι s).1
  have hHi : ∀ i, InjOn (H i) handleDomain := fun i x hx y hy e =>
    (H.injective' i i x hx y hy e).2
  let V : Fin m → Set W := fun i => H i '' handleDomain
  let G : Fin m → W → ℂ × ℂ := fun i => invFunOn (H i) handleDomain
  have hV : ∀ i, IsOpen (V i) := fun i =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_handleDomain (H.isLocalDiffeomorphAt' i)
  have hG : ∀ i, ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (G i) (V i) := fun i => by
    rintro _ ⟨q, hq, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_handleDomain (hHi i) hq
      (H.isLocalDiffeomorphAt' i q hq)).contMDiffAt.contMDiffWithinAt
  have hGd : ∀ (i) (q : ℂ × ℂ), q ∈ handleDomain → ∀ v,
      tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (G i) (H.push i q v) = ⟨q, v⟩ := fun i q hq v => by
    have he : G i ∘ H i =ᶠ[𝓝 q] _root_.id :=
      eventually_of_mem (isOpen_handleDomain.mem_nhds hq) fun x hx =>
        (hHi i).leftInvOn_invFunOn hx
    rw [push, ← tangentMap_comp_at (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
      (((hG i).contMDiffAt ((hV i).mem_nhds ⟨q, hq, rfl⟩)).mdifferentiableAt (by simp))
      (H.mdifferentiableAt i hq)]
    refine Bundle.TotalSpace.ext he.eq_of_nhds (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (G i ∘ H i) q v = v
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  -- the vector over a point
  have hex : ∀ s, ∃ u : ℂ × ℂ,
      ν s = H.push (idx s).1 (coreLift r (idx s) (φ s), (idx s).point) u ∧ u.2 ≠ 0 := fun s => by
    set q : ℂ × ℂ := (coreLift r (idx s) (φ s), (idx s).point)
    have hq : q ∈ handleDomain := hdom _ _ (hle s)
    obtain ⟨u, hu⟩ := ((H.isLocalDiffeomorphAt' (idx s).1 q hq).mfderivToContinuousLinearEquiv
      (by simp)).surjective (ν s).2
    have he : ν s = H.push (idx s).1 q u :=
      Bundle.TotalSpace.ext ((hνp s).trans (hφι s).2) (heq_of_eq hu.symm)
    refine ⟨u, he, fun h0 => ?_⟩
    obtain ⟨y, hy⟩ := exists_coreLift_eq hr2 (idx s) u.1
    obtain ⟨v, hv⟩ := (hφd s).2 y
    refine hνn s v (he.trans (Bundle.TotalSpace.ext (hφι s).2.symm (heq_of_eq ?_)))
    refine Eq.trans ?_ (hdι s v).symm
    show (H.push (idx s).1 q u).snd = _
    rw [show coreLift r (idx s) (mvfderiv (𝓡∂ 2) φ s v) = u.1 from (congrArg _ hv).trans hy,
      show (u.1, (0 : ℂ)) = u from Prod.ext rfl h0.symm]
  choose u hu hu0 using hex
  -- the piece of the surface over a disc
  let N : Strand k → Set X := fun a => {s | idx s = a}
  let π : Strand k → X → ℂ := fun a s => coreLift r a (φ s)
  have hNe : ∀ a, Nonempty X := fun a => by
    obtain ⟨s, -⟩ := (hfib a).1 0 (by simp)
    exact ⟨s⟩
  choose Li hLi hLi' using fun a : Strand k => exists_coreLift_inverse (r := r) hr2 a
  have hinj : ∀ a, InjOn (π a) (N a) := fun a s hs s' hs' e => (hfib a).2.1 hs hs' (by
    rw [← hLi a (φ s), ← hLi a (φ s')]
    exact congrArg (Li a) e)
  have himg : ∀ a, π a '' N a = closedBall (0 : ℂ) (2 - r) := fun a => by
    ext w
    constructor
    · rintro ⟨s, rfl, rfl⟩
      exact mem_closedBall_zero_iff.2 (hle s)
    · intro hw
      have hy : ‖Li a w‖ ≤ 1 := by
        have := mem_closedBall_zero_iff.1 hw
        rw [← hLi' a w, norm_coreLift hr2] at this
        exact le_of_mul_le_mul_left (by simpa using this) hR
      obtain ⟨s, hs, he⟩ := (hfib a).1 _ hy
      exact ⟨s, hs, by simp only [π, he, hLi']⟩
  let n : Strand k → ℂ → ℂ × ℂ := fun a w =>
    haveI := hNe a
    u (invFunOn (π a) (N a) w)
  have hn : ∀ s, n (idx s) (π (idx s) s) = u s := fun s => by
    have := hNe (idx s)
    exact congrArg u ((hinj _).leftInvOn_invFunOn (show s ∈ N (idx s) from rfl))
  have hnorm : F.surface.normal = {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r ∧
      x = H.push a.1 (w, a.point) (n a w)} := by
    rw [hSn]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨idx s, _, hle s, (hu s).trans (by rw [← hn s])⟩
    · rintro ⟨a, w, hw, rfl⟩
      obtain ⟨s, rfl, rfl⟩ := (himg a).symm.subset (mem_closedBall_zero_iff.2 hw)
      exact ⟨s, (hu s).trans (by rw [← hn s])⟩
  refine ⟨n, fun a => ?_, fun a w hw => ?_, fun a w hw => ?_, hnorm⟩
  · have := hNe a
    have hNo : IsOpen (N a) := hlc.isOpen_fiber a
    have hP : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFunOn (π a) (N a))
        (closedBall (0 : ℂ) (2 - r)) := by
      rw [← himg a]
      refine Manifold.contMDiffOn_invFunOn_of_bijective_mfderiv hNo
        (hlc.isClosed_fiber a).isCompact
        (fun s _ => (coreLift r a).contMDiff.contMDiffAt.comp s (hφ s)) (hinj a) (fun s _ => ?_) ?_
      · have e : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (π a) s =
            (coreLift r a).comp (mvfderiv (𝓡∂ 2) φ s) :=
          ((coreLift r a).hasFDerivAt.hasMFDerivAt.comp s
            ((hφ s).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        rw [e]
        exact (bijective_iff_has_inverse.2 ⟨Li a, hLi a, hLi' a⟩).comp (hφd s)
      · rw [himg a]
        exact uniqueDiffOn_convex (convex_closedBall _ _)
          ⟨0, ball_subset_interior_closedBall (mem_ball_self hR)⟩
    have hmem : ∀ w ∈ closedBall (0 : ℂ) (2 - r), invFunOn (π a) (N a) w ∈ N a ∧
        π a (invFunOn (π a) (N a) w) = w := fun w hw => by
      rw [← himg a] at hw
      exact ⟨invFunOn_mem hw, invFunOn_eq hw⟩
    have hT : ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ, ℂ × ℂ).tangent ∞
        (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (G a.1)) (Bundle.TotalSpace.proj ⁻¹' V a.1) :=
      ((hG a.1).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        (hV a.1).uniqueMDiffOn).congr fun q hq =>
          (tangentMapWithin_eq_tangentMap ((hV a.1).uniqueMDiffOn _ hq)
            (((hG a.1).contMDiffAt ((hV a.1).mem_nhds hq)).mdifferentiableAt (by simp))).symm
    have hmaps : MapsTo (fun w => ν (invFunOn (π a) (N a) w)) (closedBall (0 : ℂ) (2 - r))
        (Bundle.TotalSpace.proj ⁻¹' V a.1) := fun w hw => by
      obtain ⟨hs, hw'⟩ := hmem w hw
      show (ν _).proj ∈ V a.1
      rw [hνp, (hφι _).2, show idx _ = a from hs]
      exact mem_image_of_mem _ (hdom a _ (by
        rw [show coreLift r a (φ _) = w from hw']
        exact mem_closedBall_zero_iff.1 hw))
    have hsnd := (contMDiff_snd_tangentBundle_modelSpace (n := (∞ : WithTop ℕ∞)) (ℂ × ℂ)
      𝓘(ℝ, ℂ × ℂ)).comp_contMDiffOn (hT.comp (hν.comp_contMDiffOn hP) hmaps)
    refine contMDiffOn_iff_contDiffOn.1 (hsnd.congr fun w hw => ?_)
    obtain ⟨hs, hw'⟩ := hmem w hw
    show n a w = (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (G a.1) (ν (invFunOn (π a) (N a) w))).snd
    rw [hu, show idx _ = a from hs, show coreLift r a (φ _) = w from hw',
      hGd _ _ (hdom a w (mem_closedBall_zero_iff.1 hw))]
  · obtain ⟨s, rfl, rfl⟩ := (himg a).symm.subset hw
    rw [hn]
    exact hu0 s
  · -- both fillings have the framing of the cable on the circle
    set v := T.parallelField a.point Complex.I a.1 w.arg
    have hv : v ∈ (cable T k).framing := ⟨a, w.arg, rfl⟩
    have h1 := (F.crosses' 0).2.2 ⟨v, hv, rfl⟩
    have h2 := (C.crosses' 0).2.2 ⟨v, hv, rfl⟩
    have hsph : (F.ball 0).sphereMap = (C.ball 0).sphereMap := funext fun p =>
      (hF p (sphere_subset_closedBall p.2)).trans (hC.2.1 p (sphere_subset_closedBall p.2)).symm
    rw [hsph, hnorm] at h1
    rw [hC.2.2.2.2] at h2
    have hwn : ‖w‖ = 2 - r := mem_sphere_zero_iff_norm.1 hw
    have hpt : (C.ball 0).sphereMap v.proj = H a.1 (w, a.point) := by
      show (C.ball 0).toFun _ = _
      rw [hC.2.1 _ (sphere_subset_closedBall v.proj.2),
        H.eq_radial' a.1 w a.point (by linarith [hr.2]) (by linarith [hr.1]) a.norm_point_lt, hwn,
        sub_sub_cancel]
      rfl
    obtain ⟨a₁, w₁, hw₁, e₁⟩ := h1
    obtain ⟨a₂, w₂, hw₂, e₂⟩ := h2
    have key : ∀ (b : Strand k) (x : ℂ), ‖x‖ ≤ 2 - r → H b.1 (x, b.point) = H a.1 (w, a.point) →
        b = a ∧ x = w := fun b x hx e => by
      obtain ⟨h3, h4⟩ := H.injective' _ _ _ (hdom b x hx) _ (hdom a w hwn.le) e
      exact ⟨Strand.point_injective h3 (congrArg Prod.snd h4), congrArg Prod.fst h4⟩
    obtain ⟨rfl, rfl⟩ := key a₁ w₁ hw₁
      ((congrArg Bundle.TotalSpace.proj e₁).symm.trans hpt)
    obtain ⟨rfl, rfl⟩ := key a₂ w₂ hw₂
      ((congrArg Bundle.TotalSpace.proj e₂).symm.trans hpt)
    exact H.mfderiv_injective _ (hdom _ _ hwn.le)
      (eq_of_heq (Bundle.TotalSpace.ext_iff.1 (e₁.symm.trans e₂)).2)

end HandleChart

end Lasagna

end
