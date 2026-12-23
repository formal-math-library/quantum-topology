/-
A positive stabilisation does not change the transverse link type.
-/
import Canon.Braid.PositiveStabilisation
import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Braid.ClosedBraid.BraidedMoves
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Knot.Transverse.TransverseIsotopy

/-!
# Positive stabilisation is a transverse isotopy

A positive stabilisation is a kink next to the axis along which the height increases, and the
straight-line removal of such a kink keeps `z' > 0` inside the cylinder and `x y' - y x' > 0`
outside.  A map `(x, y, z) ↦ (g x, g y, a z)`, where `g` is tiny inside the cylinder and `1` away
from it and `a` is small, turns the whole family into transverse links.

## Main results

* `Knot.Link.exists_transverselyIsotopic_of_split`: a family of links that are of the described
  kind, with braided ends, gives transversely isotopic transverse links.
* `Knot.Link.exists_transverselyIsotopic_of_kinkRelated`: so does a kink of positive sign.
* `Knot.Link.exists_transverselyIsotopic_of_isPositiveStabilisation`: a braid and its positive
  stabilisation have transversely isotopic transverse closed braids.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

variable {m : ℕ}

/-- The square of the distance from the vertical axis. -/
def radiusSq (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2

/-- The map `(x, y, z) ↦ (g x, g y, a z)`, with `g` evaluated at `x² + y²`. -/
def shrinkMap (g : ℝ → ℝ) (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[g (radiusSq p) * p 0, g (radiusSq p) * p 1, a * p 2]

/-- A positive monotone factor makes the radial map injective. -/
theorem shrinkMap_injective {g : ℝ → ℝ} {a : ℝ} (hg : ∀ s, 0 < g s) (hmono : Monotone g)
    (ha : 0 < a) : Function.Injective (shrinkMap g a) := fun p p' h => by
  have h0 : g (radiusSq p) * p 0 = g (radiusSq p') * p' 0 := by
    simpa [shrinkMap] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 : g (radiusSq p) * p 1 = g (radiusSq p') * p' 1 := by
    simpa [shrinkMap] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have h2 : a * p 2 = a * p' 2 := by
    simpa [shrinkMap] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  have key : g (radiusSq p) ^ 2 * radiusSq p = g (radiusSq p') ^ 2 * radiusSq p' := by
    calc g (radiusSq p) ^ 2 * radiusSq p
        = (g (radiusSq p) * p 0) ^ 2 + (g (radiusSq p) * p 1) ^ 2 := by rw [radiusSq]; ring
      _ = g (radiusSq p') ^ 2 * radiusSq p' := by rw [h0, h1, radiusSq]; ring
  have hlt : ∀ x y : ℝ, 0 ≤ x → x < y → g x ^ 2 * x < g y ^ 2 * y := fun x y hx hxy =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg x).le (hmono hxy.le) 2) hx).trans_lt
      (mul_lt_mul_of_pos_left hxy (pow_pos (hg y) 2))
  have hs : radiusSq p = radiusSq p' := by
    have hnn : ∀ q : EuclideanSpace ℝ (Fin 3), 0 ≤ radiusSq q := fun q =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hlt _ _ (hnn p) h').ne key
    · exact (hlt _ _ (hnn p') h').ne key.symm
  rw [hs] at h0 h1
  ext i
  fin_cases i
  exacts [mul_left_cancel₀ (hg _).ne' h0, mul_left_cancel₀ (hg _).ne' h1,
    mul_left_cancel₀ ha.ne' h2]

/-- The velocity of a shrunk curve. -/
theorem deriv_shrinkMap_comp {g : ℝ → ℝ} (hg : Differentiable ℝ g) (a : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv (fun t => shrinkMap g a (γ t)) t 2 = a * deriv γ t 2 ∧
      shrinkMap g a (γ t) 0 * deriv (fun t => shrinkMap g a (γ t)) t 1 -
          shrinkMap g a (γ t) 1 * deriv (fun t => shrinkMap g a (γ t)) t 0 =
        g (radiusSq (γ t)) ^ 2 * (γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0) := by
  have hc : ∀ j : Fin 3, HasDerivAt (fun t => γ t j) (deriv γ t j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
  have hgs : HasDerivAt (fun t => g (radiusSq (γ t)))
      (deriv g (radiusSq (γ t)) * (2 * γ t 0 * deriv γ t 0 + 2 * γ t 1 * deriv γ t 1)) t := by
    refine ((hg _).hasDerivAt).comp t ((((hc 0).pow 2).add ((hc 1).pow 2)).congr_deriv ?_)
    push_cast
    ring
  have hd : DifferentiableAt ℝ (fun t => shrinkMap g a (γ t)) t := by
    refine differentiableAt_piLp 2 |>.2 fun j => ?_
    fin_cases j
    exacts [(hgs.mul (hc 0)).differentiableAt, (hgs.mul (hc 1)).differentiableAt,
      ((hc 2).const_mul a).differentiableAt]
  have hd' : ∀ j : Fin 3, HasDerivAt (fun t => shrinkMap g a (γ t) j)
      (deriv (fun t => shrinkMap g a (γ t)) t j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have e0 := (hd' 0).unique (hgs.mul (hc 0))
  have e1 := (hd' 1).unique (hgs.mul (hc 1))
  have e2 := (hd' 2).unique ((hc 2).const_mul a)
  refine ⟨e2, ?_⟩
  rw [e0, e1]
  simp [shrinkMap]
  ring

/-- A family of shrunk links joins its ends through links with the property. -/
theorem joinedThrough_shrinkMap_family {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m → Prop}
    {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hF : IsSmoothFamily F) {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2) {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hGpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, 0 < G u s)
    (hGmono : ∀ u ∈ Set.Icc (0 : ℝ) 1, Monotone (G u))
    (hApos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < A u)
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (F u i) t 2 ≠ 0 ∨
      F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0 ≠ 0)
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i, (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => shrinkMap (G u) (A u) (F u i t)) →
        P K)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h0 : ∀ i t, shrinkMap (G 0) (A 0) (F 0 i t) = L i t)
    (h1 : ∀ i t, shrinkMap (G 1) (A 1) (F 1 i t) = L' i t) : JoinedThrough P L L' := by
  refine joinedThrough_of_curveFamily L L' (fun u i t => shrinkMap (G u) (A u) (F u i t))
    (fun i => ?_) (fun u hu i t => by simp only [(F u).periodic i t]) (fun u hu i t h => ?_)
    (fun u hu i j s t h =>
      (F u).injective (shrinkMap_injective (hGpos u hu) (hGmono u hu) (hApos u hu) h))
    (fun u hu K hK => hP u hu K fun i => funext (hK i)) h0 h1
  · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 := contMDiff_prod_iff_contDiff.1 (hF i)
    have hx : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hs
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 (radiusSq (F q.1 i q.2)) :=
      hG.comp (contDiff_fst.prodMk (((hx 0).pow 2).add ((hx 1).pow 2)))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [hg.mul (hx 0), hg.mul (hx 1), (hA.comp contDiff_fst).mul (hx 2)]
  · have hg : Differentiable ℝ (G u) :=
      (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hd := deriv_shrinkMap_comp hg (A u) (((F u).contDiff i).differentiable (by simp)) t
    rw [h] at hd
    simp only [PiLp.zero_apply, mul_zero, sub_self] at hd
    rcases hne u hu i t with h2 | h2
    · exact h2 ((mul_eq_zero.1 hd.1.symm).resolve_left (hApos u hu).ne')
    · exact h2 ((mul_eq_zero.1 hd.2.symm).resolve_left (pow_ne_zero 2 (hGpos u hu _).ne'))

/-- A shrunk link exists when the image curves are immersed. -/
theorem exists_shrinkMap_link (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {a : ℝ} (hgpos : ∀ s, 0 < g s) (hmono : Monotone g) (ha : 0 < a)
    (hb : Braid.IsBraided L) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, ∀ i t, K i t = shrinkMap g a (L i t) := by
  refine ⟨ofContDiff (fun i t => shrinkMap g a (L i t)) (fun i => ?_)
    (fun i t => by simp only [L.periodic i t]) (fun i t h => ?_)
    (fun i j s t h => L.injective (shrinkMap_injective hgpos hmono ha h)), fun i t => rfl⟩
  · have hx : ∀ j : Fin 3, ContDiff ℝ ∞ fun t => L i t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (L.contDiff i)
    have hgs : ContDiff ℝ ∞ fun t => g (radiusSq (L i t)) :=
      hg.comp (((hx 0).pow 2).add ((hx 1).pow 2))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [hgs.mul (hx 0), hgs.mul (hx 1), contDiff_const.mul (hx 2)]
  · have hd := (deriv_shrinkMap_comp (hg.differentiable (by simp)) a
      ((L.contDiff i).differentiable (by simp)) t).2
    rw [h] at hd
    simp only [PiLp.zero_apply, mul_zero, sub_self] at hd
    exact (mul_pos (pow_pos (hgpos _) 2) (hb i t)).ne hd

/-- **Constants for the shrinking.**  If along a compact family each point has
`x y' - y x' > 0` outside a cylinder or `z' > 0` inside it, some radial shrinking and squashing
makes the contact form positive everywhere. -/
theorem exists_shrink_transverse {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hF : IsSmoothFamily F) {ρ : ℝ}
    (hsplit : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0 ∧
          ρ ^ 2 < radiusSq (F u i t) ∨
        0 < deriv (F u i) t 2 ∧ radiusSq (F u i t) ≤ ρ ^ 2) :
    ∃ (g : ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ g ∧ (∀ s, 0 < g s) ∧ Monotone g ∧ 0 < a ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, 0 < a * deriv (F u i) t 2 + g (radiusSq (F u i t)) ^ 2 *
        (F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0) := by
  set v : Fin m × ℝ × ℝ → ℝ := fun p => deriv (F p.2.1 p.1) p.2.2 2
  set q : Fin m × ℝ × ℝ → ℝ := fun p =>
    F p.2.1 p.1 p.2.2 0 * deriv (F p.2.1 p.1) p.2.2 1 -
      F p.2.1 p.1 p.2.2 1 * deriv (F p.2.1 p.1) p.2.2 0
  set s : Fin m × ℝ × ℝ → ℝ := fun p => radiusSq (F p.2.1 p.1 p.2.2)
  have hs' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    contMDiff_prod_iff_contDiff.1 (hF i)
  have hder : ∀ i u t, deriv (F u i) t =
      fderiv ℝ (fun p : ℝ × ℝ => F p.1 i p.2) (u, t) (0, 1) := fun i u t =>
    (((hs' i).differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv
  have hx : ∀ i (j : Fin 3), Continuous fun p : ℝ × ℝ => F p.1 i p.2 j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hs' i).continuous
  have hv : ∀ i (j : Fin 3), Continuous fun p : ℝ × ℝ => deriv (F p.1 i) p.2 j := fun i j => by
    simp only [hder]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (((hs' i).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hvc : Continuous v := continuous_prod_of_discrete_left.2 fun i => hv i 2
  have hqc : Continuous q := continuous_prod_of_discrete_left.2 fun i =>
    ((hx i 0).mul (hv i 1)).sub ((hx i 1).mul (hv i 0))
  have hsc : Continuous s := continuous_prod_of_discrete_left.2 fun i =>
    ((hx i 0).pow 2).add ((hx i 1).pow 2)
  set S : Set (Fin m × ℝ × ℝ) :=
    Set.univ ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hS : IsCompact S := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨μ, hμ, hμle⟩ := hS.exists_forall_le' (hvc.max hqc).continuousOn (a := 0)
    fun p hp => by
      rcases hsplit _ hp.2.1 p.1 p.2.2 with h | h
      · exact lt_max_of_lt_right h.1
      · exact lt_max_of_lt_left h.1
  obtain ⟨η, hη, hηle⟩ := hS.exists_forall_le'
    (hvc.max (hsc.sub (continuous_const (y := ρ ^ 2)))).continuousOn (a := 0) fun p hp => by
      rcases hsplit _ hp.2.1 p.1 p.2.2 with h | h
      · exact lt_max_of_lt_right (sub_pos.2 h.2)
      · exact lt_max_of_lt_left h.1
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hvc.continuousOn
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hqc.continuousOn
  have hM0 : (0 : ℝ) < max M 0 + 1 := by positivity
  have hC0 : (0 : ℝ) < max C 0 + 1 := by positivity
  set a := μ / (max M 0 + 1)
  set δ := min 1 (a * μ / (max C 0 + 1))
  have ha : 0 < a := div_pos hμ hM0
  have hδ : 0 < δ := lt_min one_pos (div_pos (mul_pos ha hμ) hC0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set g : ℝ → ℝ := fun x => δ + (1 - δ) * Braid.step (ρ ^ 2) (ρ ^ 2 + η) x
  have hη' : ρ ^ 2 < ρ ^ 2 + η := by linarith
  refine ⟨g, a, contDiff_const.add (contDiff_const.mul (Braid.contDiff_step _ _)),
    fun x => by
      have := mul_nonneg (sub_nonneg.2 hδ1) (Braid.step_nonneg (ρ ^ 2) (ρ ^ 2 + η) x)
      simp only [g]
      linarith,
    fun x y hxy => add_le_add_right
      (mul_le_mul_of_nonneg_left (Braid.monotone_step hη' hxy) (sub_nonneg.2 hδ1)) _,
    ha, fun u hu i t => ?_⟩
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
  have hper := (F u).periodic i
  have hval : F u i (t + k • (2 * Real.pi)) = F u i t := hper.zsmul k t
  have hdval : deriv (F u i) (t + k • (2 * Real.pi)) = deriv (F u i) t :=
    (deriv_periodic_of_periodic hper).zsmul k t
  have hmem : ((i, u, t + k • (2 * Real.pi)) : Fin m × ℝ × ℝ) ∈ S :=
    ⟨trivial, hu, hk.1, by have := hk.2; linarith⟩
  have h1 := hμle _ hmem
  have h2 := hηle _ hmem
  have h3 := hM _ hmem
  have h4 := hC _ hmem
  simp only [v, q, s, Pi.sub_apply, Real.norm_eq_abs, hval, hdval] at h1 h2 h3 h4
  set z := deriv (F u i) t 2
  set w := F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0
  set r := radiusSq (F u i t)
  have h3' := (abs_le.1 (h3.trans (le_max_left M 0))).1
  have h4' := (abs_le.1 (h4.trans (le_max_left C 0))).1
  rcases le_or_gt z 0 with hz | hz
  · have hw : μ ≤ w := (le_max_iff.1 h1).resolve_left (by linarith)
    have hr : η ≤ r - ρ ^ 2 := (le_max_iff.1 h2).resolve_left (by linarith)
    have hg : g r = 1 := by simp [g, Braid.step_of_ge hη' (show ρ ^ 2 + η ≤ r by linarith)]
    have : a * (max M 0 + 1) = μ := div_mul_cancel₀ _ hM0.ne'
    rw [hg]
    nlinarith [mul_le_mul_of_nonneg_left h3' ha.le]
  · rcases le_or_gt 0 w with hw | hw
    · have := mul_nonneg (sq_nonneg (g r)) hw
      nlinarith [mul_pos ha hz]
    · have hz' : μ ≤ z := (le_max_iff.1 h1).resolve_right (by linarith)
      have hr : r ≤ ρ ^ 2 := by
        rcases hsplit u hu i t with h | h
        · exact absurd h.1 hw.not_gt
        · exact h.2
      have hg : g r = δ := by simp [g, Braid.step_of_le hη' hr]
      have h5 : δ * (max C 0 + 1) ≤ a * μ := (le_div_iff₀ hC0).1 (min_le_right _ _)
      have h6 : δ ^ 2 ≤ δ := by nlinarith
      rw [hg]
      nlinarith [mul_le_mul_of_nonneg_left hz' ha.le,
        mul_le_mul_of_nonneg_left h4' (sq_nonneg δ), mul_le_mul_of_nonneg_right h6 hC0.le]

/-- **A split family gives a transverse isotopy.**  If along a family each point has
`x y' - y x' > 0` outside a cylinder or `z' > 0` inside it, and the ends are braided, then the
ends are braid isotopic to transversely isotopic transverse links. -/
theorem exists_transverselyIsotopic_of_split {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hF : IsSmoothFamily F) {ρ : ℝ}
    (hsplit : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0 ∧
          ρ ^ 2 < radiusSq (F u i t) ∨
        0 < deriv (F u i) t 2 ∧ radiusSq (F u i t) ≤ ρ ^ 2)
    (h0 : Braid.IsBraided (F 0)) (h1 : Braid.IsBraided (F 1)) :
    ∃ Y Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, Y.IsTransverse ∧ Y'.IsTransverse ∧
      Braid.BraidIsotopic (F 0) Y ∧ Braid.BraidIsotopic (F 1) Y' ∧ Y.TransverselyIsotopic Y' := by
  obtain ⟨g, a, hg, hgpos, hmono, ha, hpos⟩ := exists_shrink_transverse hF hsplit
  have htr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i, (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => shrinkMap g a (F u i t)) →
        K.IsTransverse := fun u hu K hK i t => by
    obtain ⟨hz, hq⟩ := deriv_shrinkMap_comp (hg.differentiable (by simp)) a
      (((F u).contDiff i).differentiable (by simp)) t
    rw [hK i]
    show 0 < standardContactForm _ _
    have := hpos u hu i t
    simp [standardContactForm]
    linarith
  have hend : ∀ u ∈ Set.Icc (0 : ℝ) 1, Braid.IsBraided (F u) →
      ∀ Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i t, Y i t = shrinkMap g a (F u i t)) → Braid.BraidIsotopic (F u) Y :=
    fun u hu hb Y hY => by
    refine Braid.braidIsotopic_of_joinedThrough (joinedThrough_shrinkMap_family
      (isSmoothFamily_const (F u)) (G := fun v x => 1 - v + v * g x)
      (A := fun v => 1 - v + v * a)
      ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hg.comp contDiff_snd)))
      ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const))
      (fun v hv x => ?_) (fun v hv x y hxy => ?_) (fun v hv => ?_)
      (fun v _ i t => Or.inr (hb i t).ne') (fun v hv K hK i t => ?_)
      (fun i t => ?_) (fun i t => ?_))
    · rcases hv.2.eq_or_lt with rfl | hv'
      · simpa using hgpos x
      · nlinarith [mul_nonneg hv.1 (hgpos x).le]
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (hmono hxy) hv.1) _
    · rcases hv.2.eq_or_lt with rfl | hv'
      · simpa using ha
      · nlinarith [mul_nonneg hv.1 ha.le]
    · obtain ⟨-, hq⟩ := deriv_shrinkMap_comp (g := fun x => 1 - v + v * g x)
        ((contDiff_const.add (contDiff_const.mul hg)).differentiable (n := ∞) (by simp))
        (1 - v + v * a) (((F u).contDiff i).differentiable (by simp)) t
      rw [hK i, hq]
      refine mul_pos (pow_pos ?_ 2) (hb i t)
      rcases hv.2.eq_or_lt with rfl | hv'
      · simpa using hgpos _
      · nlinarith [mul_nonneg hv.1 (hgpos (radiusSq (F u i t))).le]
    · ext j
      fin_cases j <;> simp [shrinkMap]
    · rw [hY]
      simp
  obtain ⟨Y, hY⟩ := exists_shrinkMap_link (F 0) hg hgpos hmono ha h0
  obtain ⟨Y', hY'⟩ := exists_shrinkMap_link (F 1) hg hgpos hmono ha h1
  have hj : JoinedThrough IsTransverse Y Y' :=
    joinedThrough_shrinkMap_family hF (G := fun _ => g) (A := fun _ => a)
      (hg.comp contDiff_snd) contDiff_const (fun _ _ => hgpos) (fun _ _ => hmono)
      (fun _ _ => ha) (fun u hu i t => (hsplit u hu i t).elim (fun h => Or.inr h.1.ne')
        fun h => Or.inl h.1.ne') htr (fun i t => (hY i t).symm) (fun i t => (hY' i t).symm)
  obtain ⟨H, hH, hH0, hH1, hHt⟩ := hj
  exact ⟨Y, Y', hH0 ▸ hHt 0, hH1 ▸ hHt 1, hend 0 (by simp) h0 Y hY, hend 1 (by simp) h1 Y' hY',
    1, H, hH, hH0, hH1, hHt⟩

/-- **A kink of positive sign is a transverse isotopy**, after deformations through braided
links. -/
theorem exists_transverselyIsotopic_of_kinkRelated
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : Braid.KinkRelated 1 L L')
    (hL : Braid.IsBraided L) (hL' : Braid.IsBraided L') :
    ∃ Y Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, Y.IsTransverse ∧ Y'.IsTransverse ∧
      Braid.BraidIsotopic L Y ∧ Braid.BraidIsotopic L' Y' ∧ Y.TransverselyIsotopic Y' := by
  obtain ⟨φ, hφ, hpos, hper, c, a, b, ρ, hoff, hon⟩ := h
  set K := L'.reparam φ hφ hpos hper
  have hK : Braid.IsBraided K := hL'.reparam φ hφ hpos hper
  have hagree : ∀ i t, (i = c → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) →
      K i t = L i t := fun i t h => (hoff i t h).1
  have hLon := fun t ht => hon L (List.mem_cons_self ..) t ht
  have hKon := fun t ht => hon K (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht
  set ℓ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hℓL : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (L c) t) := fun t ht => by
    simpa [ℓ] using (hLon t ht).2
  have hℓK : ∀ t ∈ Set.Icc a b, 0 < ℓ (deriv (K c) t) := fun t ht => by
    simpa [ℓ] using (hKon t ht).2
  have hj : JoinedThrough (fun J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m => ∀ i t,
      0 < J i t 0 * deriv (J i) t 1 - J i t 1 * deriv (J i) t 0 ∧ ρ ^ 2 < radiusSq (J i t) ∨
        0 < deriv (J i) t 2 ∧ radiusSq (J i t) ≤ ρ ^ 2) L K := by
    refine joinedThrough_of_curveFamily L K (fun u i t => (1 - u) • L i t + u • K i t)
      (fun i => ((contDiff_const.sub contDiff_fst).smul ((L.contDiff i).comp contDiff_snd)).add
        (contDiff_fst.smul ((K.contDiff i).comp contDiff_snd)))
      (fun u _ i t => by simp only [L.periodic i t, K.periodic i t])
      (fun u hu i t => by
        rw [deriv_segment]
        exact segment_deriv_ne_zero_of_arc L K c hagree ℓ hℓL hℓK hu i t)
      (fun u hu i j s t h => segment_injective_of_arc L K c hagree (Braid.convex_solidCylinder ρ)
        (fun t ht => (hLon t ht).1) (fun t ht => (hKon t ht).1)
        (fun i t h => not_le.2 (hoff i t h).2) ℓ hℓL hℓK hu i j s t h)
      (fun u hu J hJ i t => ?_) (fun i t => by simp) (fun i t => by simp)
    rw [show (J i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => (1 - u) • L i t + u • K i t from
      funext (hJ i), deriv_segment]
    by_cases hio : i = c → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b
    · left
      simp only []
      rw [hagree i t hio, deriv_eq_off_arc L K c hagree i t hio, ← add_smul, sub_add_cancel,
        one_smul, ← add_smul, sub_add_cancel, one_smul]
      exact ⟨hL i t, (hoff i t hio).2⟩
    · push Not at hio
      obtain ⟨rfl, k, hk⟩ := hio
      right
      refine ⟨by simpa [ℓ] using segment_deriv_pos_of_arc L K i ℓ hℓL hℓK hu hk, ?_⟩
      have h := Braid.convex_solidCylinder ρ (hLon _ hk).1 (hKon _ hk).1
        (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u) hu.1 (by ring)
      rwa [(L.periodic i).int_mul k t, (K.periodic i).int_mul k t] at h
  obtain ⟨F, hF, rfl, h1, hP⟩ := hj
  obtain ⟨Y, Y', hY, hY', e, e', h'⟩ :=
    exists_transverselyIsotopic_of_split hF (fun u _ => hP u) hL (h1.symm ▸ hK)
  rw [h1] at e'
  exact ⟨Y, Y', hY, hY', e, (Braid.braidIsotopic_of_joinedThrough (joinedThrough_reparam
    (fun φ hφ hp hq => hL'.reparam φ hφ hp hq) φ hφ hpos hper)).trans e', h'⟩

/-- A link that is braid isotopic to the closed braid of a word represents the braid. -/
theorem representsBraid_of_braidIsotopic {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {X C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hC : Braid.IsClosedBraid w C)
    (h : Braid.BraidIsotopic C X) :
    X.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  obtain ⟨σ, F, hF, h0, h1, hb⟩ := h.symm
  exact ⟨w, C, σ, F, rfl, hC, hF, h0, h1, hb⟩

/-- **A braid and its positive stabilisation have transversely isotopic transverse closed
braids.** -/
theorem exists_transverselyIsotopic_of_isPositiveStabilisation {x y : Σ n, Braid.BraidGroup n}
    (h : Braid.PositiveMarkovMove x y) :
    ∃ (k : ℕ) (Y Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k), Y.IsTransverse ∧
      Y'.IsTransverse ∧ Y.RepresentsBraid x.2 ∧ Y'.RepresentsBraid y.2 ∧
      Y.TransverselyIsotopic Y' := by
  obtain ⟨n, γ⟩ := x
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective n γ
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨C, f, hC⟩ := Braid.ClosedBraid.exists_isClosedBraid w
  obtain ⟨C', L, L', hC', hj, hk, hj'⟩ := hC.exists_kinkRelated_stabilised i hi true
  obtain ⟨Y, Y', hY, hY', e, e', hiso⟩ :=
    exists_transverselyIsotopic_of_kinkRelated (by simpa using hk) hj.right hj'.right
  refine ⟨_, Y, Y', hY, hY', representsBraid_of_braidIsotopic ⟨f, hC⟩
    ((Braid.braidIsotopic_of_joinedThrough hj).trans e), ?_, hiso⟩
  have hw := representsBraid_of_braidIsotopic ⟨_, hC'⟩
    ((Braid.braidIsotopic_of_joinedThrough hj').trans e')
  rw [Braid.BraidGroup.mk_map_liftLetter_append] at hw
  simpa using hw

end Knot.Link
