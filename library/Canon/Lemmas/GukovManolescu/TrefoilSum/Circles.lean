import Canon.Lemmas.Export.CGP.SphereGluing.TubeIsotopy
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TreeExists

/-!
# Hanging circles at given places

A tree of meridians in the 3-sphere can be grown by a meridian of any component that lies in any
neighbourhood of a given point of that component.  So the circles of the tree can hang on a great
circle at given places.

## Main results

* `GukovManolescu.TrefoilSum.exists_isMeridianTree_snoc`: the new circle.
* `GukovManolescu.TrefoilSum.exists_isMeridianTree_mem`: the tree.
* `GukovManolescu.TrefoilSum.exists_tube_forall_mem`: framed tubes in given neighbourhoods.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff Topology
open Metric Knot Plumbing Filter

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- The shears of the solid torus along its core. -/
theorem isCoreFamily_shear (δ : ℝ) : IsCoreFamily fun (u : ℝ) (p : ℝ × ℂ) =>
    (p.1 + u * (δ * Complex.normSq p.2), p.2) where
  contDiff := by
    have h : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := contDiff_normSq
    exact ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.mul (contDiff_const.mul
      (h.comp (contDiff_snd.comp contDiff_snd))))).prodMk (contDiff_snd.comp contDiff_snd)
  map_add u t w := by simp only [Prod.mk.injEq, and_true]; ring
  core u t := by simp
  inj u p q h := by
    rintro ⟨k, hk⟩
    simp only at h hk
    exact ⟨h, k, by rw [h] at hk; linarith⟩
  fderiv_inj u p v v' h := by
    have hn : HasFDerivAt (fun w : ℂ => Complex.normSq w)
        (fderiv ℝ (fun w : ℂ => Complex.normSq w) p.2) p.2 :=
      ((contDiff_normSq.differentiable (by simp)) p.2).hasFDerivAt
    have hd := (hasFDerivAt_fst.add (((hn.comp p hasFDerivAt_snd).const_mul δ).const_mul u)).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := p))
    rw [show fderiv ℝ (fun p : ℝ × ℂ => (p.1 + u * (δ * Complex.normSq p.2), p.2)) p = _ from
      hd.fderiv] at h
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, ContinuousLinearMap.coe_snd',
      add_apply, ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.comp_apply] at h
    refine Prod.ext ?_ h.2
    have h1 := h.1
    rw [h.2] at h1
    exact add_right_cancel h1

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **A meridian at a given place**: a tree of meridians can be grown by a meridian of the component
`j` near the point at the parameter `s`. -/
theorem exists_isMeridianTree_snoc {T : Tube L} {par : ℕ → ℕ} (h : IsMeridianTree L par)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {j : Fin n} (hj : par n = j)
    (s : ℝ) {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : U ∈ 𝓝 (L j s)) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (T' : Tube L'),
      IsMeridianTree L' par ∧ T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        (∀ a t, L' (Fin.castSucc a) t = L a t) ∧ ∀ t, L' (Fin.last n) t ∈ U := by
  have hc : ContinuousAt (fun w : ℂ => T j (s, w)) 0 :=
    ((T.contMDiff_self j).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (hc.preimage_mem_nhds (t := U) (by rwa [T.core]))
  let A := T.squash (fun _ => r⁻¹ ^ 2) fun _ => by positivity
  have hA : A.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Tube.squash_preservesOrientation hT _ _
  obtain ⟨Ξ, hΞ, hΞA⟩ :=
    Export.SphereGluing.exists_isotopicRefl_of_isCoreFamily A fun _ => isCoreFamily_shear s
  have hΞA' : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Ξ (A i p) = A i (p.1 + s * Complex.normSq p.2, p.2) :=
    fun i p hp => by simpa using hΞA i p hp
  let B := (A.mapDiffeo Ξ).copy L fun i t => by
    have := hΞA' i (t, 0) (by simp)
    rw [A.core, map_zero, mul_zero, add_zero, A.core] at this
    exact this.symm
  have hB : B.PreservesOrientation (Manifold.sphereOrientation 3) :=
    hA.mapDiffeo (Export.SphereGluing.preserves_of_isotopicRefl hΞ _)
  refine ⟨_, B.splitTube j 0 hB,
    Disproofs.GukovManolescu.isMeridianTree_withMeridianLink h hB hj,
    B.preservesOrientation_splitTube j 0 hB, fun a t => B.withMeridianLink_castSucc j a t,
    fun t => ?_⟩
  rw [B.withMeridianLink_last]
  change Ξ (A j (0, Complex.exp (t * Complex.I))) ∈ U
  rw [hΞA' _ _ (by simp [Complex.norm_exp_ofReal_mul_I]), Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, zero_add]
  exact hrU (mem_ball_zero_iff.2 (norm_radialShrink_lt hr le_rfl _))

/-- An oriented tube can be given any framings and squeezed into neighbourhoods of the circles. -/
theorem exists_tube_forall_mem (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (w : Fin n → ℤ)
    {V : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hV : ∀ i, IsOpen (V i))
    (hL : ∀ i t, L i t ∈ V i) :
    ∃ T' : Tube L, T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = w i) ∧ ∀ i x, T' i x ∈ V i := by
  obtain ⟨A, hA, hw⟩ := Disproofs.GukovManolescu.exists_tube_framing T hT w
  have hr : ∀ i, ∃ r > 0, ∀ (t : ℝ) (z : ℂ), ‖z‖ < r → A i (t, z) ∈ V i := fun i => by
    obtain ⟨P, Q, -, hQ, hP, h0, hPQ⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 2 * Real.pi)) (isCompact_singleton (x := (0 : ℂ)))
      ((hV i).preimage (A.contMDiff_self i).continuous) (by
        rintro ⟨t, z⟩ ⟨-, rfl⟩
        change A i (t, 0) ∈ V i
        rw [A.core]
        exact hL i t)
    obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 hQ 0 (h0 rfl)
    refine ⟨r, hr, fun t z hz => ?_⟩
    obtain ⟨s, hs, e⟩ := (show Function.Periodic (fun t => A i (t, z)) (2 * Real.pi) from
      fun t => A.periodic i t z).exists_mem_Ico (by positivity) t 0
    exact e ▸ hPQ ⟨hP (Set.Ico_subset_Icc_self hs), hrQ (mem_ball_zero_iff.2 hz)⟩
  choose r hr hrV using hr
  refine ⟨A.squash (fun i => (r i)⁻¹ ^ 2) fun i => by positivity,
    Tube.squash_preservesOrientation hA _ _, fun i => ?_, fun i x =>
      hrV i _ _ (norm_radialShrink_lt (hr i) le_rfl _)⟩
  rw [Tube.sphereLinkingNumber_corePair_squash, hw]

/-- **A tree of meridians in given places.**  Each circle that hangs on the great circle lies near
a given point of it, and each other one lies near the circle that it hangs on. -/
theorem exists_isMeridianTree_mem (par : ℕ → ℕ) (s : ℕ → ℝ)
    {U : ℕ → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : ∀ i, IsOpen (U i)) : ∀ n : ℕ,
    (∀ i, 0 < i → i ≤ n → par i < i ∧ (par i = 0 → SphereTube.greatCircle 0 (s i) ∈ U i) ∧
      (par i ≠ 0 → U (par i) ⊆ U i)) →
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (T : Tube L),
      IsMeridianTree L par ∧ (∀ t, L 0 t = SphereTube.greatCircle 0 t) ∧
        T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          ∀ i : Fin (n + 1), i.val ≠ 0 → ∀ t, L i t ∈ U i := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨_, SphereTube.tube 0, fun i hi => absurd (by omega) hi, fun t => rfl,
      SphereTube.preservesOrientation_tube 0, fun i hi => absurd (by omega) hi⟩
  | succ n ih =>
    intro hpar
    obtain ⟨L, T, h, h0, hT, hL⟩ := ih fun i h1 h2 => hpar i h1 (by omega)
    obtain ⟨hlt, hp0, hp1⟩ := hpar (n + 1) (by omega) le_rfl
    let j : Fin (n + 1) := ⟨par (n + 1), hlt⟩
    have hj : L j (s (n + 1)) ∈ U (n + 1) := by
      by_cases hz : par (n + 1) = 0
      · rw [show j = 0 from Fin.ext hz, h0]
        exact hp0 hz
      · exact hp1 hz (hL j hz _)
    obtain ⟨L', T', h', hT', hold, hnew⟩ :=
      exists_isMeridianTree_snoc h hT (j := j) rfl (s (n + 1)) ((hU _).mem_nhds hj)
    refine ⟨L', T', h', fun t => (hold 0 t).trans (h0 t), hT', fun i hi t => ?_⟩
    induction i using Fin.lastCases with
    | last => exact hnew t
    | cast a => exact hold a t ▸ hL a hi t

end GukovManolescu.TrefoilSum

end
