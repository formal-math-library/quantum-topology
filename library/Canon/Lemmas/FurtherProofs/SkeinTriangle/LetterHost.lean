/-
A host of the changes of a crossing whose link consists of circles over a plane.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RingGround
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.ChartEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkSlices
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubePlace
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.LetterTubes
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.SliceHost
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleMaps

/-!
# Circles over a plane as a host

A solid torus goes round the component of a link on which its arc ends.  In this torus two circles
over a plane are added to the link, so that they show a picture of a crossing in a ball.  The new
link has a slice, and this slice is a host of the changes of the crossing.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isHost_of_isLetterChart`: the slice.
-/

open scoped ContDiff Quaternion
open Function Manifold Metric Set SingularInstanton

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold SingularCube

variable {d : ZMod 3} {ε m M δ : ℝ} {κ : ℂ × ℝ → Circle × ℂ} {f : ℂ → ℝ} {C : Bool → Set ℂ}
  {a : Bool → ℂ} {O : Set ℂ} {w : ℂ} {g η : ℂ → ℝ}

/-- **Circles over a plane as a host.**  The solid torus `τ` goes round the component of the link
`Γ` on which the arc ends.  The circles over the plane are added to `Γ`.  On the open set `U`, which
contains a meridian disk and the arc, the link does not change. -/
theorem exists_isHost_of_isLetterChart (Q : SaddleEquations)
    (h : IsLetterChart (d - 1) ε m M δ κ f C a O w g η) (hε : 0 < ε) (hεm : 2 * ε * (m + 1) < 1)
    {n n' : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Ψ : ℍ[ℝ] → ℂ × ℂ}
    {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : SingularModel.IsRingTube Γ Ψ τ)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'} {i : Fin n'} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v)
    (hDΓ : D.arcLink.link.carrier = Γ.link.carrier)
    (hDΓ' : D.arcLink.arc '' Icc 0 1 = Γ.arc '' Icc 0 1)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hDU : D '' closedBall 0 1 ⊆ U) (hΓU : Γ.arc '' Icc 0 1 ⊆ U)
    (hUκ : ∀ z, ∀ u ≤ δ, τ (κ (z, u)) ∉ U) :
    ∃ (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (N : G.LinkSlice FloerSlice),
      G.base = sphereFrame ∧ G.link.zeros = Γ.link.carrier ∧ G.core ⊆ U ∧
      (∀ {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hV : IsOpen V) (hGV : G.core ⊆ V)
        {C' : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {T : MetricFrame (𝓡 3) (ConeManifold C') 3} {F : QuaternionBundle T},
        (G.restrict hV hGV).IsLink F →
        ∀ {m : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A' : Form},
        IsSingularModel Γ' A' → C'.zeros = Γ'.link.carrier →
        Γ'.arc '' Icc 0 1 = Γ.arc '' Icc 0 1 → F.IsModelledBy Γ' A') ∧
      N.link.zeros = planeLink (τ ∘ κ) Γ.link.carrier (f ⁻¹' {0}) ∧
      IsHost N.slice.bundle G.base N.link N.point ε m τ ∧ ShowsPicture Q d N.link ε m τ := by
  have hτc := hτ.isLocalDiffeomorph.contMDiff.continuous
  have hT := isLocalDiffeomorph_tonguePoint_of_ne_zero hε.ne'
  obtain ⟨C₀, hC₀, hC₀τ⟩ := hτ.exists_coneStructure
  -- the circles and the ball do not meet the ground
  set S : Set (Circle × ℂ) := (fun z => κ (z, 0)) '' (f ⁻¹' {0}) ∪ tonguePoint ε '' closedBall 0 m
  have hS : IsClosed (τ '' S) := ((((h.isPicture.isCompact h.eventually_ne_zero).image
    (h.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))).union
      ((isCompact_closedBall 0 m).image hT.contMDiff.continuous)).image hτc).isClosed
  have hS1 {x} (hx : x ∈ S) : 1 < ‖x.2‖ := by
    have h1 {x} (hx : x ∈ tonguePoint ε '' closedBall 0 m) : 1 < ‖x.2‖ := by
      obtain ⟨p, hp, rfl⟩ := hx
      exact one_lt_norm_tonguePoint hε (by nlinarith) (mem_closedBall_zero_iff.1 hp)
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact lt_of_not_ge fun h2 => h2.not_gt (h1 (h.mem_closedBall hz (.inl h2)))
    · exact h1 hx
  have hS2 {x} (hx : x ∈ S) {r : ℝ} (hr : 0 ≤ r) : x.2 ≠ r := by
    rcases hx with ⟨z, hz, rfl⟩ | ⟨p, hp, rfl⟩
    · exact fun h1 => h.disjoint_closure.le_bot ⟨subset_closure ⟨(z, 0), h.pos.le, rfl⟩, r, hr, h1⟩
    · intro h1
      have h2 (i) : |ε * p i| < 1 / 2 := by
        rw [abs_mul, abs_of_pos hε]
        nlinarith [PiLp.norm_apply_le p i, Real.norm_eq_abs (p i), mem_closedBall_zero_iff.1 hp]
      have h3 := abs_lt.1 (h2 1)
      have h4 := (im_eq_zero_of_corePoint_eq (p := (p 0, ⟨p 1, p 2⟩)) hε
        ((h2 2).trans (by linarith [Real.two_le_pi])) hr (by
          rw [corePoint_eq_tonguePoint (by linarith [h3.1])]
          exact h1)).2
      have h5 := mul_le_mul_of_nonneg_left h4 hε.le
      rw [mul_neg, mul_div_cancel₀ _ hε.ne'] at h5
      linarith [h3.1]
  have hΓS : Γ.arc '' Icc 0 1 ∪ τ '' {x | ‖x.2‖ ≤ 1} ⊆ (τ '' S)ᶜ := by
    refine subset_compl_comm.1 ?_
    rintro _ ⟨x, hx, rfl⟩ (h1 | h1)
    · obtain ⟨-, r, hr, h2⟩ := (hτ.mem_arc_iff x).1 h1
      exact hS2 hx hr h2
    · exact (hS1 hx).not_ge (hτ.injective.mem_set_image.1 h1)
  obtain ⟨G, j, hb, rfl, -, hGU, hτG, hGO, -, hG, -, hj, hjτ, hjF⟩ :=
    exists_ground_ring hτ hC₀ hC₀τ hU hΓU hS.isOpen_compl hΓS
  -- the link
  have hK : IsLink U Γ.link.carrier Γ.link.carrier := ⟨hC₀ ▸ G.link.isSubmanifoldAt, fun _ => .rfl⟩
  have hL := h.isLink hτ.isLocalDiffeomorph hτ.injective hK hτ.mem_carrier_iff hUκ
  have hLτ (x : Circle × ℂ) : τ x ∈ planeLink (τ ∘ κ) Γ.link.carrier (f ⁻¹' {0}) ↔
      x.2 = 0 ∨ ∃ z, f z = 0 ∧ κ (z, 0) = x :=
    or_congr (hτ.mem_carrier_iff x) (exists_congr fun z => and_congr .rfl hτ.injective.eq_iff)
  have hTG (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ closedBall 0 m) :
      τ (tonguePoint ε p) ∉ closure G.region := fun h1 =>
    hGO h1 (mem_image_of_mem τ (.inr (mem_image_of_mem _ hp)))
  have hφi : InjOn (τ ∘ tonguePoint ε) (ball 0 (m + 1)) := by
    have h1 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (m + 1)) : ε • p ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hp ⊢
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith
    refine hτ.injective.comp_injOn fun p hp q hq h2 =>
      smul_right_injective _ hε.ne' (injOn_tonguePoint (h1 hp) (h1 hq) ?_)
    rwa [tonguePoint_smul, tonguePoint_smul]
  have hQ := Q.isEquation_still (d - 1)
  obtain ⟨C₁, hC₁, hGC, hCQ⟩ := Ground.exists_coneStructure_of_chart (G := G) hL.isSubmanifoldAt
    hS.isOpen_compl hGO (fun y hy => by
      rw [hC₀]
      exact or_iff_left fun ⟨z, hz, h1⟩ => hy ⟨κ (z, 0), .inl (mem_image_of_mem _ hz), h1⟩)
    (fun p => (hT p).comp _ _ (hτ.isLocalDiffeomorph _)) isOpen_ball hφi hQ.contMDiff.contMDiffOn
    (fun p hp => by
      rw [hQ.eq_zero_iff, comp_apply, hLτ, or_iff_right (by simp [tonguePoint])]
      exact (h.turnEquation_eq_zero_iff (mem_ball_zero_iff.1 hp)).symm)
    (fun p _ h1 => hQ.surjective p ((hQ.eq_zero_iff p).1 h1)) (isCompact_closedBall 0 m)
    (closedBall_subset_ball (lt_add_one m)) hTG
  obtain ⟨n₁, K₁, i₁, t₁, v₁, D₁, hD₁, hDD₁⟩ := exists_meridianDisk_of_isSubmanifoldAt D hU hDU
    hL.isSubmanifoldAt fun x hx => hDΓ ▸ hL.mem_iff hx
  obtain ⟨A, hA⟩ := SingularModel.exists_isSingularModel D₁
  have hDD₁' : D₁.arcLink.arc '' Icc 0 1 = D.arcLink.arc '' Icc 0 1 :=
    image_congr fun s _ => hDD₁ s
  obtain ⟨N, rfl⟩ := Ground.exists_linkSlice_of_isModelled hGC (Γ := D₁.arcLink) fun {S F} hF =>
    (hG isOpen_univ (subset_univ _) (hF.restrict isOpen_univ (subset_univ _)) hA
      (hC₁.trans hD₁.symm) (hDD₁'.trans hDΓ')).isModelled hA
  refine ⟨G, N, hb, hC₀, hGU, hG, hC₁, ?_,
    fun p k hp hk => hCQ k p (mem_closedBall_zero_iff.2 hp) hk⟩
  refine N.isSlice.isHost hτ.isLocalDiffeomorph hτ.injective ⟨sphereOrientation 3, ?_, hτ.preserves⟩
    (fun x hx hx' => ?_) (fun p hp h1 => hTG p (mem_closedBall_zero_iff.2 hp)
      (subset_closure (G.core_subset h1)))
    (.of_forall fun x => ⟨hj ▸ mem_univ x, hjτ x⟩) (fun x hx => hτG (mem_image_of_mem τ hx))
    fun o ho => hjF o fun x => ?_
  · rw [hb]
    exact ⟨finrank_euclideanSpace_fin, frameSign_quatFrame _⟩
  · rw [hC₁, hLτ] at hx'
    exact hx'.imp_right fun ⟨z, hz, h1⟩ => h1 ▸ h.mem_closedBall hz (h1 ▸ hx)
  · exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => hτ.isLocalDiffeomorph x) (mem_univ (tonguePoint 1 0))
      (.of_comp_right (ho 0) (hτ.preserves 0)
        (hτ.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
        (contMDiff_tonguePoint.mdifferentiable (by simp) _)) (mem_univ x)

end FurtherProofs.SkeinTriangle
