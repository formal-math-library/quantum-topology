/-
A torus that touches the level `0` from above along the unit circle of the plane.
-/
import Canon.Knot.Cobordism
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A torus that touches the level `0`

The points of the circle where the torus touches the level are inner points of it: no piece of
the torus parametrized by a piece of a half plane has one of them on its edge.
-/

open scoped ContDiff Topology

namespace Knot

/-- The torus that touches the level `0` from above along the unit circle of the plane
`x 2 = 0`. -/
def touchingTorus : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧ p.1 2 ^ 2 + (p.2 - 1 / 4) ^ 2 = 1 / 16}

/-- No edge point of an immersed half-plane piece that maps open parts onto open parts of the
touching torus lies on the circle of contact. -/
theorem touchingTorus_edge_ne {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hU : IsOpen U) (hφs : ContDiffOn ℝ ∞ φ U)
    (himg : ∀ U' ⊆ U, IsOpen U' → ∃ W : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen W ∧
      φ '' (U' ∩ {r | 0 ≤ r.2}) = touchingTorus ∩ W)
    {q : ℝ × ℝ} (hq : q ∈ U) (h0 : q.2 = 0)
    {ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (hab : 0 < wedge ab (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : x 0 ^ 2 + x 1 ^ 2 = 1) (hx2 : x 2 = 0) :
    φ q ≠ (x, 0) := by
  intro hφ
  have hq0 : 0 ≤ q.2 := h0.ge
  have hmem : ∀ r ∈ U, 0 ≤ r.2 → φ r ∈ touchingTorus := fun r hr hr0 => by
    obtain ⟨W, -, hW⟩ := himg U subset_rfl hU
    have : φ r ∈ touchingTorus ∩ W := hW ▸ ⟨r, ⟨hr, hr0⟩, rfl⟩
    exact this.1
  have hcd : ContDiffAt ℝ ∞ φ q := hφs.contDiffAt (hU.mem_nhds hq)
  have hd : HasFDerivAt φ (fderiv ℝ φ q) q := (hcd.differentiableAt (by simp)).hasFDerivAt
  have hu : UniqueDiffWithinAt ℝ (U ∩ {r : ℝ × ℝ | 0 ≤ r.2}) q := by
    refine (UniqueDiffWithinAt.inter' (s := {r : ℝ × ℝ | 0 ≤ r.2}) ?_
      (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hq))).mono ?_
    · exact uniqueDiffWithinAt_convex (s := {r : ℝ × ℝ | 0 ≤ r.2})
        (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
        ⟨((0, 1) : ℝ × ℝ), interior_maximal
          (s := {r : ℝ × ℝ | 0 ≤ r.2}) (t := {r : ℝ × ℝ | 0 < r.2})
          (fun r (hr : 0 < r.2) => le_of_lt hr)
          (isOpen_lt continuous_const continuous_snd) (by norm_num)⟩
        (subset_closure hq0)
    · exact fun r hr => ⟨hr.2, hr.1⟩
  let c : Fin 3 → (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ := fun i =>
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  let τ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have hc : ∀ i, HasFDerivAt (fun r => c i (φ r)) ((c i).comp (fderiv ℝ φ q)) q := fun i =>
    (c i).hasFDerivAt.comp q hd
  have ht : HasFDerivAt (fun r => τ (φ r)) (τ.comp (fderiv ℝ φ q)) q := τ.hasFDerivAt.comp q hd
  have hhor : ∀ u, x 0 * c 0 (fderiv ℝ φ q u) + x 1 * c 1 (fderiv ℝ φ q u) = 0 ∧
      τ (fderiv ℝ φ q u) = 0 := by
    intro u
    have e1 := hu.eq (((hc 0).pow 2).add ((hc 1).pow 2)).hasFDerivWithinAt
      ((hasFDerivWithinAt_const (1 : ℝ) q _).congr
        (fun r hr => by have := hmem r hr.1 hr.2; simpa [c] using this.1)
        (by have := hmem q hq hq0; simpa [c] using this.1))
    have e2 := hu.eq (((hc 2).pow 2).add ((ht.sub_const (1 / 4)).pow 2)).hasFDerivWithinAt
      ((hasFDerivWithinAt_const (1 / 16 : ℝ) q _).congr
        (fun r hr => by have := hmem r hr.1 hr.2; simpa [c, τ] using this.2)
        (by have := hmem q hq hq0; simpa [c, τ] using this.2))
    have f1 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f u) e1
    have f2 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f u) e2
    simp [c, τ, hφ, hx2] at f1 f2
    exact ⟨by simp [c]; linarith [f1], by simpa [τ] using f2⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun r => (x 0 * c 1 (φ r) - x 1 * c 0 (φ r), c 2 (φ r))
  let D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (x 0 • (c 1).comp (fderiv ℝ φ q) - x 1 • (c 0).comp (fderiv ℝ φ q)).prod
      ((c 2).comp (fderiv ℝ φ q))
  have hD : HasFDerivAt g D q :=
    (((hc 1).const_mul (x 0)).sub ((hc 0).const_mul (x 1))).prodMk (hc 2)
  have hinj : Function.Injective (D : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu0 => ?_
    have e1 : x 0 * c 1 (fderiv ℝ φ q u) - x 1 * c 0 (fderiv ℝ φ q u) = 0 :=
      congrArg Prod.fst hu0
    have e2 : c 2 (fderiv ℝ φ q u) = 0 := congrArg Prod.snd hu0
    have e0 := (hhor u).1
    have d0 : c 0 (fderiv ℝ φ q u) = 0 := by
      linear_combination x 0 * e0 - x 1 * e1 - c 0 (fderiv ℝ φ q u) * hx1
    have d1 : c 1 (fderiv ℝ φ q u) = 0 := by
      linear_combination x 1 * e0 + x 0 * e1 - c 1 (fderiv ℝ φ q u) * hx1
    have hz : fderiv ℝ φ q u = 0 := by
      refine Prod.ext ?_ (hhor u).2
      ext i
      fin_cases i
      · simpa [c] using d0
      · simpa [c] using d1
      · simpa [c] using e2
    have hsum : u = u.1 • ((1, 0) : ℝ × ℝ) + u.2 • ((0, 1) : ℝ × ℝ) := by simp
    rw [hsum, map_add, map_smul, map_smul] at hz
    have hw := hab
    set a := fderiv ℝ φ q (1, 0)
    set b := fderiv ℝ φ q (0, 1)
    have k1 : wedge ab (u.1 • a + u.2 • b) b =
        u.1 * wedge ab a b := by
      simp only [wedge, map_add, map_smul, smul_eq_mul]; ring
    have k2 : wedge ab a (u.1 • a + u.2 • b) =
        u.2 * wedge ab a b := by
      simp only [wedge, map_add, map_smul, smul_eq_mul]; ring
    rw [hz] at k1 k2
    simp [wedge] at k1 k2
    have hu1 : u.1 = 0 := k1.resolve_right hw.ne'
    have hu2 : u.2 = 0 := k2.resolve_right hw.ne'
    exact Prod.ext hu1 hu2
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (D : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) hinj).toContinuousLinearEquiv
  have hgs : HasStrictFDerivAt g (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) q := by
    have he : (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = D := by ext <;> rfl
    rw [he]
    have hgc : ContDiffAt ℝ ∞ g q :=
      ((contDiffAt_const.mul ((c 1).contDiff.contDiffAt.comp q hcd)).sub
        (contDiffAt_const.mul ((c 0).contDiff.contDiffAt.comp q hcd))).prodMk
        ((c 2).contDiff.contDiffAt.comp q hcd)
    exact hgc.hasStrictFDerivAt' hD (by simp)
  set P := hgs.toOpenPartialHomeomorph g
  obtain ⟨W, hW, hWe⟩ := himg (U ∩ P.source) Set.inter_subset_left (hU.inter P.open_source)
  have hqP : q ∈ P.source := hgs.mem_toOpenPartialHomeomorph_source
  let lift : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun w =>
    (!₂[√(1 - w.1 ^ 2) * x 0 - w.1 * x 1, √(1 - w.1 ^ 2) * x 1 + w.1 * x 0, w.2],
      1 / 4 - √(1 / 16 - w.2 ^ 2))
  have hg0 : g q = (0, 0) := by simp [g, c, hφ, hx2]; ring
  have hlift0 : lift (g q) = (x, 0) := by
    rw [hg0]
    have : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have h16 : (√16 : ℝ)⁻¹ = 4⁻¹ := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine Prod.ext ?_ (by simp [lift, h16])
    ext i
    fin_cases i <;> simp [lift, hx2]
  have hl : ContinuousAt (fun v : ℝ => (q.1, v)) 0 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hqe : (q.1, (0 : ℝ)) = q := Prod.ext rfl h0.symm
  have hgl : ContinuousAt (fun v : ℝ => g (q.1, v)) 0 :=
    (hqe.symm ▸ hD.continuousAt : ContinuousAt g (q.1, 0)).comp hl
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), (q.1, v) ∈ U ∩ P.source ∧ lift (g (q.1, v)) ∈ W ∧
      |(g (q.1, v)).1| < 1 / 4 ∧ |(g (q.1, v)).2| < 1 / 4 := by
    have hliftc : Continuous lift := by
      refine Continuous.prodMk ?_ (by fun_prop)
      refine (PiLp.continuous_toLp 2 _).comp ?_
      fun_prop
    have hW0 : lift (g q) ∈ W := by
      rw [hlift0, ← hφ]
      exact (hWe.subset ⟨q, ⟨⟨hq, hqP⟩, hq0⟩, rfl⟩).2
    have hev₁ : ∀ᶠ v in 𝓝 (0 : ℝ), (q.1, v) ∈ U ∩ P.source :=
      hl.preimage_mem_nhds ((hU.inter P.open_source).mem_nhds (hqe.symm ▸ ⟨hq, hqP⟩))
    have hev₂ : ∀ᶠ v in 𝓝 (0 : ℝ), lift (g (q.1, v)) ∈ W :=
      (hliftc.continuousAt.comp hgl).preimage_mem_nhds
        (hW.mem_nhds (by simpa [hqe] using hW0))
    refine hev₁.and (hev₂.and ?_)
    exact (((continuous_abs.comp continuous_fst).continuousAt.comp hgl).eventually_lt
      continuousAt_const (by simp [hqe, hg0])).and
      (((continuous_abs.comp continuous_snd).continuousAt.comp hgl).eventually_lt
      continuousAt_const (by simp [hqe, hg0]))
  obtain ⟨v, ⟨hv, hvW, hw1, hw2⟩, hv0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
  set w := g (q.1, v)
  have hw1' : w.1 ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hw1]
  have hw2' : w.2 ^ 2 ≤ 1 / 16 := by nlinarith [abs_lt.1 hw2]
  have hT : lift w ∈ touchingTorus := by
    have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - w.1 ^ 2 by linarith)
    have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 16 - w.2 ^ 2 by linarith)
    constructor
    · simp [lift]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * e1 + hx1
    · simp [lift]
      linarith [e2]
  obtain ⟨r, ⟨⟨-, hrP⟩, hr0⟩, hr⟩ := hWe.symm.subset ⟨hT, hvW⟩
  have hgr : P r = P (q.1, v) := by
    show g r = w
    have hfst : x 0 * (c 1 (lift w)) - x 1 * (c 0 (lift w)) = w.1 := by
      simp [c, lift]
      linear_combination w.1 * hx1
    simp only [g, hr]
    exact Prod.ext hfst (by simp [c, lift])
  have hrv : r = (q.1, v) := P.injOn hrP hv.2 hgr
  rw [hrv] at hr0
  exact absurd hr0 (not_le.2 (hv0 : v < 0))

end Knot
