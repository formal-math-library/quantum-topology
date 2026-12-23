/-
A ball in which the four fibres have the angles of the matrices of rank one.
-/
import Canon.Lemmas.Manifold.EquationSystem.Compact
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ConeDilation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.RestCover
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusBallEquation

/-!
# The ball with the angles

The straight ball shows the picture of a crossing.  It is changed by a map of the space so that the
four fibres have the angles of the matrices of rank one.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isTorusBall_isConformalAt`
-/

open Kirby (ProjectivePlane)
open FurtherProofs.Orbifold (IsRootAt)
open FurtherProofs.SingularCube (longArcs mem_longArcs_iff pictureHeight_pos)
open scoped Manifold ContDiff Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The ball may be moved by a map `φ` of the space which keeps the arcs, if a map `Φ` moves the
disc. -/
private theorem IsTorusBall.comp {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} (hB : IsTorusBall B)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : φ =ᶠ[𝓝 x] id) (h : ∀ q, φ q ∈ longArcs ↔ q ∈ longArcs)
    (h' : ∀ q ∈ longArcs, ∃ r : ℝ, 0 < r ∧ φ q = r • q) {Φ : CircleSphere → CircleSphere}
    (hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ) (hΦi : Injective Φ)
    (hB' : ∀ q ∈ closedBall 0 1, B (φ q) = Φ (B q))
    (hΦ' : ∀ y, torusEquation (Φ y) = 0 ∨ ¬0 < y.2.1 1 → Φ y = y) : IsTorusBall (B ∘ φ) where
  isOrientedBall := by
    refine ⟨hB.isOrientedBall.1.comp hφ.contMDiff, fun q => (hB.isOrientedBall.2.1 _).comp ?_
      (hB.isLocalDiffeomorph.mdifferentiable (by simp) _) (hφ.mdifferentiable (by simp) _),
      (hB.injective.comp hi).injOn⟩
    exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun q _ => hφ q) (mem_univ x)
        (((Orientation.euclidean 3).preservesAt_id x).congr_of_eventuallyEq hx.symm) (mem_univ q)
  injective := hB.injective.comp hi
  eq_corner_zero_iff q := by
    refine (hB.eq_corner_zero_iff _).trans ?_
    rw [h]
    refine and_congr_right fun hq => ?_
    obtain ⟨r, hr, h1⟩ := h' q hq
    rw [h1]
    exact mul_pos_iff_of_pos_left hr
  eq_corner_one_iff q := by
    refine (hB.eq_corner_one_iff _).trans ?_
    rw [h]
    refine and_congr_right fun hq => ?_
    obtain ⟨r, hr, h1⟩ := h' q hq
    rw [h1]
    exact smul_neg_iff_of_pos_left hr
  fst_ne q := hB.fst_ne _
  pos q := hB.pos _
  exists_disc := by
    obtain ⟨δ, h1, h2, h3⟩ := hB.exists_disc
    refine ⟨Φ ∘ δ, hΦ.comp h1, fun t => ?_, fun w => ⟨fun q hq e => (h3 w).1 q hq
      (hΦi ((hB' q hq).symm.trans e)), fun hw e => ?_⟩⟩
    · refine (congrArg Φ (h2 t)).trans (hΦ' _ (.inr ?_))
      refine (pillow_apply_one_pos_iff _ _).not.2 ?_
      rw [FlatTorus.toPiCircle_proj, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        show 2 * Real.pi * !₂[0, t, 1 / 4] 2 = Real.pi / 2 by simp; ring, Real.cos_pi_div_two]
      exact lt_irrefl 0
    · have h4 : Φ (δ w) = δ w := hΦ' _ (.inl e)
      obtain ⟨q, hq, h5⟩ : δ w ∈ B '' closedBall 0 1 := by
        by_contra h5
        exact (h3 w).2 h5 (h4 ▸ e)
      exact hw ⟨q, hq, (hB' q hq).trans (congrArg Φ h5)⟩

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A radial map onto an open ball which dilates the matrices of the picture and keeps the points of
the unit ball. -/
private theorem IsSaddleRadius.exists_squeeze (hh : IsSaddleRadius h) :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ρ ∧ Injective ρ ∧ (∀ q ∈ closedBall 0 1, ρ q = q) ∧
        (∀ q, ρ q ∈ ball 0 2) ∧
        ∀ q, ∃ r : ℝ, 0 < r ∧ ρ q = r • q ∧
          saddleMap h 2 (0, ρ q) = r • saddleMap h 2 (0, q) := by
  obtain ⟨ρ, σ, hρ, hσ, hρ1, hσρ, -, hρc, hρr⟩ := exists_radialSqueeze
    (E := EuclideanSpace ℝ (Fin 3)) zero_le_one one_lt_two
  refine ⟨ρ, fun q => ?_, LeftInverse.injective hσρ,
    fun q hq => hρc q (mem_closedBall_zero_iff.1 hq), fun q => mem_ball_zero_iff.2 (hρ1 q),
    fun q => ?_⟩
  · refine isLocalDiffeomorphAt_of_forall_eq_zero rfl hρ.contMDiff fun v hv => ?_
    rw [mfderiv_eq_fderiv] at hv
    have h1 := hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hρ1 q)))
    have h2 := ((h1.differentiableAt (by simp)).hasFDerivAt.comp q
      (hρ.differentiable (by simp) q).hasFDerivAt).unique
        ((hasFDerivAt_id q).congr_of_eventuallyEq (.of_forall hσρ))
    exact (congrArg (fun L => L v) h2).symm.trans
      ((congrArg (fderiv ℝ σ (ρ q)) hv).trans (map_zero _))
  · rcases le_or_gt ‖q‖ 1 with hq | hq
    · exact ⟨1, one_pos, by rw [hρc q hq, one_smul], by rw [hρc q hq, one_smul]⟩
    · obtain ⟨r, hr, h1⟩ := hρr q
      have h2 : 1 < ‖ρ q‖ := lt_of_not_ge fun h2 =>
        hq.not_ge (LeftInverse.injective hσρ (hρc _ h2) ▸ h2)
      refine ⟨r, hr, h1, ?_⟩
      rw [saddleMap, saddleMap, hh.eq_zero 0 (by nlinarith), hh.eq_zero 0 (by nlinarith), h1]
      simp [smul_comm r]

variable {ι : Type*} {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))}
  {e : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}

/-- **The ball with the angles.**  For the equations `e` of the matrices of rank one there is a ball
in which the four fibres have the angles of the matrices. -/
theorem exists_isTorusBall_isConformalAt (hh : IsSaddleRadius h)
    (he : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U e) (hU : cone ⊆ ⋃ i, U i)
    (hw : ∀ i, ∀ x : ℝ × ProjectivePlane, 0 < x.1 → coneMap x ∈ U i → ∃ w,
      IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (e i) w x) :
    ∃ B, IsTorusBall B ∧ ∀ i q, saddleMap h 2 (0, q) ∈ U i →
      IsConformalAt (𝓡 3) (torusEquation ∘ B) (fun q => e i (saddleMap h 2 (0, q))) q := by
  obtain ⟨T, hT⟩ := hh.exists_saddleEquations he hU
  obtain ⟨B, hB⟩ := exists_isTorusBall
  obtain ⟨ψ, ⟨-, -, K, hK, hψK⟩, hψ, hψT⟩ := hB.isEquation.exists_isotopy_isCompact
    (T.isEquation_still 2) (isCompact_closedBall 0 2)
  obtain ⟨ρ, hρ, hρi, hρ0, hρ1, hρr⟩ := hh.exists_squeeze
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
  have hψ' (q : EuclideanSpace ℝ (Fin 3)) (hq : ψ 1 q ∈ longArcs) : ψ 1 q = q :=
    (ψ 1).injective (hψ 1 _ hq)
  have hdisj : Pairwise fun _ _ : Unit => Disjoint (B '' univ) (B '' univ) :=
    fun _ _ h => (h rfl).elim
  have hΦ (q : EuclideanSpace ℝ (Fin 3)) :
      implantFamily (fun _ : Unit => B) univ (ψ 1) (B q) = B (ψ 1 q) :=
    implantFamily_apply (q := fun _ : Unit => B) (fun _ => hB.injective.injOn) hdisj _ () trivial
  have hΦ' (y : CircleSphere) (hy : y ∉ range B) :
      implantFamily (fun _ : Unit => B) univ (ψ 1) y = y :=
    implantFamily_of_notMem _ fun _ => by rwa [image_univ]
  have hB₁ : IsTorusBall (B ∘ ψ 1) := by
    refine hB.comp (ψ 1).isLocalDiffeomorph (ψ 1).injective (x := x) ?_ (fun q => ⟨fun hq => ?_,
      fun hq => (hψ 1 q hq).symm ▸ hq⟩) (fun q hq => ⟨1, one_pos, by rw [one_smul, hψ 1 q hq]⟩)
      (Φ := implantFamily (fun _ : Unit => B) univ (ψ 1)) ?_ ?_ (fun q _ => (hΦ q).symm)
      fun y hy => ?_
    · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hψK 1 y hy
    · exact hψ' q hq ▸ hq
    · refine contMDiff_implantFamily isOpen_univ (fun _ q _ => hB.isLocalDiffeomorph q)
        (fun _ => hB.injective.injOn) hdisj (subset_univ K) ?_
        (fun q _ => (ψ 1).contMDiff q) (hψK 1) (mapsTo_univ _ _)
      rw [iUnion_const]
      exact (hK.image hB.isLocalDiffeomorph.contMDiff.continuous).isClosed
    · exact injective_implantFamily (fun _ => hB.injective.injOn) hdisj (ψ 1).injective.injOn
        (mapsTo_univ _ _)
    · by_cases h1 : y ∈ range B
      · obtain ⟨q, rfl⟩ := h1
        rw [hΦ] at hy ⊢
        exact congrArg B (hψ' q ((hB.torusEquation_eq_zero_iff _).1
          (hy.resolve_right (not_not.2 (hB.pos q)))))
      · exact hΦ' y h1
  have hM (q : EuclideanSpace ℝ (Fin 3)) : ρ q ∈ longArcs ↔ q ∈ longArcs := by
    obtain ⟨r, hr, -, h1⟩ := hρr q
    rw [← saddleMap_mem_cone_iff hh, ← saddleMap_mem_cone_iff hh, h1, smul_mem_cone_iff hr]
  have hB₂ : IsTorusBall ((B ∘ ψ 1) ∘ ρ) := hB₁.comp hρ hρi (x := 0)
    (eventually_of_mem (closedBall_mem_nhds 0 one_pos) hρ0) hM (fun q _ => by
      obtain ⟨r, hr, h1, -⟩ := hρr q
      exact ⟨r, hr, h1⟩) contMDiff_id injective_id (fun q hq => congrArg (B ∘ ψ 1) (hρ0 q hq))
        fun _ _ => rfl
  have hMs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) ∞ fun q => saddleMap h 2 (0, q) :=
    ((contDiff_saddleMap hh 2).comp (contDiff_prodMk_right 0)).contMDiff
  refine ⟨_, hB₂, fun i q hi => ?_⟩
  by_cases hq : q ∈ longArcs
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hU ((saddleMap_mem_cone_iff hh _).2 ((hM q).2 hq)))
    have h1 := ((hψT (ρ q) (ball_subset_closedBall (hρ1 q))).trans ((hT j 2).2 (ρ q) hj)).comp
      hρ.contMDiff
    let s (A : ℂ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
      inner ℝ (ρ ((√3)⁻¹ • A.2)) ((√3)⁻¹ • A.2) / ‖(√3)⁻¹ • A.2‖ ^ 2
    have h2 {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) : 0 < s (saddleMap h 2 (0, q)) ∧
        s (saddleMap h 2 (0, q)) • saddleMap h 2 (0, q) = saddleMap h 2 (0, ρ q) := by
      obtain ⟨r, hr, h2, h3⟩ := hρr q
      have h4 : s (saddleMap h 2 (0, q)) = r := by
        have h5 : (√3)⁻¹ • (saddleMap h 2 (0, q)).2 = q := inv_smul_smul₀ (by positivity) q
        simp only [s, h5, h2, real_inner_smul_left, real_inner_self_eq_norm_sq]
        exact mul_div_cancel_right₀ r (by simpa using hq)
      rw [h4]
      exact ⟨hr, h3.symm⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      rcases (mem_longArcs_iff 0).1 hq with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact (pictureHeight_pos _).ne h3
      · exact (pictureHeight_pos _).ne (neg_eq_zero.1 h3.symm).symm
    have h3 : ∀ᶠ A in 𝓝 (saddleMap h 2 (0, q)), ContDiffAt ℝ ∞ s A := by
      have h3 : (saddleMap h 2 (0, q)).2 ≠ 0 := smul_ne_zero (by positivity) hq0
      have h4 : ContDiff ℝ ∞ fun A : ℂ × EuclideanSpace ℝ (Fin 3) => (√3)⁻¹ • A.2 :=
        contDiff_snd.const_smul _
      filter_upwards [continuous_snd.continuousAt.eventually_ne h3] with A hA
      exact ((hρ.contMDiff.contDiff.comp h4).inner ℝ h4).contDiffAt.div (h4.norm_sq ℝ).contDiffAt
        (by simpa using hA)
    have h4 := (isConformalAt_comp_smul he hw ((saddleMap_mem_cone_iff hh q).2 hq) h3 (h2 hq0).1
      (by rwa [(h2 hq0).2]) hi).comp hMs
    exact h1.trans (h4.congr
      ((eventually_ne_nhds hq0).mono fun y hy => congrArg (e j) (h2 hy).2.symm) .rfl)
  · refine .of_ne_zero (.of_forall hB₂.isEquation.contMDiff) ?_
      ((hB₂.torusEquation_eq_zero_iff q).not.2 hq)
        ((he.eq_zero_iff hi).not.2 ((saddleMap_mem_cone_iff hh q).not.2 hq))
    filter_upwards [hMs.continuous.continuousAt.eventually ((he.isOpen i).mem_nhds hi)] with y hy
      using ((he.contMDiffOn i).contMDiffAt ((he.isOpen i).mem_nhds hy)).comp y (hMs y)

end FurtherProofs.SkeinTriangle
