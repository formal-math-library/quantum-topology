import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.FamilyInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The curve `c` moves with the velocity `V` at the times in `s`. -/
def IsTrajectory (V : ℝ × M → E) (c : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (t, c t)))

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The velocity `V`, with the time as first component, is a smooth field of `ℝ × M`. -/
def IsSmoothVelocity (V : ℝ × M → E) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
    fun p : ℝ × M => (⟨p, ((1 : ℝ), V p)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M))

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **The evolution of a velocity that depends on time.** -/
theorem exists_evolution {V : ℝ × M → E} (hV : IsSmoothVelocity V) :
    ∃ φ : ℝ → ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
        (fun p : ℝ × ℝ × M => φ p.1 p.2.1 p.2.2) ∧
      (∀ a x, φ a a x = x) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ x, IsTrajectory V (fun u => φ a u x) (Ioo (-1) 2)) ∧
      ∀ (c : ℝ → M) (l r : ℝ), Ioo l r ⊆ Ioo (-1) 2 → IsTrajectory V c (Ioo l r) →
        ∀ a ∈ Ioo l r, ∀ u ∈ Ioo l r, c u = φ a u (c a) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
  have hb : ∀ t ∈ Ioo (-1 : ℝ) 2, b t = 1 := fun t ht => b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, show b.rIn = 3 from rfl, abs_le]
    constructor <;> linarith [ht.1, ht.2])
  let W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p := fun p => b p.1 • ((1 : ℝ), V p)
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
      (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) :=
    ContMDiff.smul_section (b.contDiff.contMDiff.comp contMDiff_fst) hV
  have hK : IsCompact (Icc (-5 : ℝ) 5 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hKs : ∀ p, p ∉ Icc (-5 : ℝ) 5 ×ˢ (univ : Set M) → W p = 0 := by
    intro p hp
    have hp1 : p.1 < -5 ∨ 5 < p.1 := by
      simp only [mem_prod, mem_univ, and_true, mem_Icc, not_and_or, not_le] at hp
      exact hp
    have h1 : b p.1 = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq, show b.rOut = 4 from rfl]
      rcases hp1 with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _))
    show b p.1 • ((1 : ℝ), V p) = 0
    rw [h1, zero_smul]
  obtain ⟨Θ, hΘ, hΘ0, hΘv, -, -, -, huniq⟩ := Manifold.exists_contMDiff_flow hW hK
    (fun p _ => BoundarylessManifold.isInteriorPoint) hKs
  have hfst : ∀ (p : ℝ × M) s, HasDerivAt (fun s => (Θ s p).1) (b (Θ s p).1) s := by
    intro p s
    have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (Θ s p)).comp s (hΘv p s)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasFDerivAt (fun s => (Θ s p).1) ((1 : ℝ →L[ℝ] ℝ).smulRight (b (Θ s p).1)) s := by
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun (c : ℝ) => ?_)
      show c • (b (Θ s p).1 • (1 : ℝ)) = c • b (Θ s p).1
      simp
    exact h2.hasDerivAt.congr_deriv (by simp)
  obtain ⟨C, hC⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport one_ne_zero
  have htime : ∀ (a : ℝ) (x : M) (s : ℝ), a ∈ Ioo (-1 : ℝ) 2 → a + s ∈ Ioo (-1 : ℝ) 2 →
      (Θ s (a, x)).1 = a + s := by
    intro a x s ha hs
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ y => b y) (s := fun _ => univ) (K := C)
      (a := -1 - a) (b := 2 - a) (t₀ := 0) (fun _ _ => hC.lipschitzOnWith)
      ⟨by linarith [ha.1], by linarith [ha.2]⟩
      (fun t _ => ⟨hfst (a, x) t, mem_univ _⟩) (g := fun t => a + t) (fun t ht => ⟨?_, mem_univ _⟩)
      (by simp [hΘ0]) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hb _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact (hasDerivAt_id t).const_add a
  refine ⟨fun a u x => (Θ (u - a) (a, x)).2, ?_, fun a x => by simp [hΘ0], fun a ha x t ht => ?_,
    fun c l r hlr hc a ha u hu => ?_⟩
  · refine contMDiff_snd.comp (hΘ.comp (ContMDiff.prodMk ?_ (contMDiff_fst.prodMk
      (contMDiff_snd.comp contMDiff_snd))))
    exact (contMDiff_fst.comp contMDiff_snd).sub contMDiff_fst
  · have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (Θ (t - a) (a, x))).comp (t - a)
      (hΘv (a, x) (t - a))
    have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u - a) t (1 : ℝ →L[ℝ] ℝ) :=
      ((hasFDerivAt_id t).sub_const a).hasMFDerivAt
    have h2 := HasMFDerivAt.comp t h1 h0
    have h3 : (Θ (t - a) (a, x)).1 = t := by
      simpa using htime a x (t - a) ⟨by linarith [ha.1], by linarith [ha.2]⟩ (by simpa using ht)
    refine h2.congr_mfderiv (ContinuousLinearMap.ext fun (e : ℝ) => ?_)
    show e • (b (Θ (t - a) (a, x)).1 • V (Θ (t - a) (a, x))) = e • V (t, (Θ (t - a) (a, x)).2)
    rw [h3, hb t ht, one_smul]
    conv_lhs => rw [← Prod.mk.eta (p := Θ (t - a) (a, x)), h3]
  · have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun s => (a + s, c (a + s))) W
        (Ioo (l - a) (r - a)) := by
      intro s hs
      have hs' : a + s ∈ Ioo l r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => a + u) s (1 : ℝ →L[ℝ] ℝ) :=
        ((hasFDerivAt_id s).const_add a).hasMFDerivAt
      have h1 := h0.prodMk ((hc _ hs').comp s h0)
      refine (h1.congr_mfderiv (ContinuousLinearMap.ext fun (e : ℝ) => ?_)).hasMFDerivWithinAt
      show (e, e • V (a + s, c (a + s))) = e • (b (a + s) • ((1 : ℝ), V (a + s, c (a + s))))
      rw [hb _ (hlr hs'), one_smul]
      exact Prod.ext (by simp) rfl
    have h := huniq _ (l - a) (r - a) ⟨by linarith [ha.1], by linarith [ha.2]⟩ hγ (u - a)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h' := congrArg Prod.snd h
    simpa using h'

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The unit velocity of the time. -/
theorem isSmoothVelocity_zero : IsSmoothVelocity (fun _ : ℝ × M => (0 : E)) := by
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
      fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h1 : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      fun x : M => (⟨x, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : M → Type _)
  exact (contMDiff_equivTangentBundleProd_symm.comp ((h0.comp contMDiff_fst).prodMk
    (h1.comp contMDiff_snd)) :)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- A velocity may be multiplied by a smooth function. -/
theorem IsSmoothVelocity.smul {V : ℝ × M → E} (hV : IsSmoothVelocity V) {θ : M → ℝ}
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ) : IsSmoothVelocity (fun p => θ p.2 • V p) := by
  have h := ContMDiff.add_section isSmoothVelocity_zero
    (ContMDiff.smul_section (hθ.comp contMDiff_snd)
      (ContMDiff.sub_section hV isSmoothVelocity_zero))
  refine h.congr fun p => ?_
  congr 1
  show ((1 : ℝ), θ p.2 • V p) = ((1 : ℝ), (0 : E)) + θ p.2 • (((1 : ℝ), V p) - ((1 : ℝ), (0 : E)))
  simp

omit [CompactSpace M] in
/-- **The velocity of an isotopy.** -/
theorem exists_velocity {Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => Ψ p.1 p.2) :
    ∃ V : ℝ × M → E, IsSmoothVelocity V ∧ ∀ x, IsTrajectory V (fun t => Ψ t x) univ := by
  have hinv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => (Ψ p.1).symm p.2 :=
    fun p => Manifold.contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint
  let S : ℝ × M → ℝ × M := fun p => (p.1, Ψ p.1 p.2)
  let T : ℝ × M → ℝ × M := fun p => (p.1, (Ψ p.1).symm p.2)
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ S :=
    contMDiff_fst.prodMk hΨ
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ T :=
    contMDiff_fst.prodMk hinv
  have hST : ∀ p, S (T p) = p := fun p => by simp [S, T]
  have hcurve : ∀ x t, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => Ψ t x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) S (t, x) ((1 : ℝ), (0 : E))).2) := by
    intro x t
    have h1 := (hS.mdifferentiableAt (x := (t, x)) (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun s : ℝ => (s, x)) t
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) :=
      (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const x t)
    have h3 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (S (t, x))).comp t
      (h1.comp t h2)
    refine h3.congr_mfderiv (ContinuousLinearMap.ext fun (e : ℝ) => ?_)
    show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) S (t, x) (e, (0 : E))).2 =
      e • (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) S (t, x) ((1 : ℝ), (0 : E))).2
    have h4 : ((e, (0 : E)) : ℝ × E) = e • ((1 : ℝ), (0 : E)) := by simp
    rw [h4]
    exact congrArg Prod.snd (map_smul (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) S
      (t, x)) e ((1 : ℝ), (0 : E)))
  refine ⟨fun p => (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) S (T p)
    ((1 : ℝ), (0 : E))).2, ?_, fun x t _ => ?_⟩
  · have h := (hS.contMDiff_tangentMap (m := ∞) (by simp)).comp (isSmoothVelocity_zero.comp hT)
    refine h.congr fun p => ?_
    have h1 : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) S (T p)
        ((1 : ℝ), (0 : E))).1 = 1 := by
      have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (S (T p))).comp (T p)
        (hS.mdifferentiableAt (x := T p) (by simp)).hasMFDerivAt
      have h3 := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (T p)
      exact DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) ((1 : ℝ), (0 : E))
    exact congrArg₂ (fun (q : ℝ × M) (v : ℝ × E) =>
      (⟨q, v⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) (hST p).symm (Prod.ext h1.symm rfl)
  · have h := hcurve x t
    have h' : T (t, Ψ t x) = (t, x) := by simp [T]
    refine h.congr_mfderiv ?_
    show _ = (1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) S
      (T (t, Ψ t x)) ((1 : ℝ), (0 : E))).2
    rw [h']
    rfl

end FurtherTheory.FloerNaturality
