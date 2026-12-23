/-
The relations between the monodromies in the exterior of a parallel in a lens space.
-/
import Canon.Lemmas.FloerLinks.Greene.Torsion.Monodromy
import Canon.Lemmas.FloerLinks.Greene.Gamma.LensUnknot
import Canon.Lemmas.Knot.TubeTopology

/-!
# Classes in the pieces

In the setting of `FloerLinks.Greene.exists_pieces` take a covering with commutative group of
a space that contains the exterior of the parallel.  The monodromy of the parallel of the tube
and that of the core are words in the monodromies of the meridian of the tube and of a meridian
of the great circle, and the meridian of the core gives one relation.

## Main results

* `FloerLinks.Greene.monodromy_relations`
-/

open scoped Manifold ContDiff Topology Real unitInterval
open Metric Set Manifold3 Manifold3.UnknotSurgery Knot.SphereTube Topology

noncomputable section

namespace FloerLinks.Greene

open _root_.Knot (Link Tube)

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {n : ℕ} {q : ℤ} {π₀ : S3 → L}

/-- The curves on the tori of a tube have period one. -/
theorem cexp_two_pi_add_one (x : ℝ) : Complex.exp (((2 * π * (x + 1) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) := by
  rw [show (2 * π * (x + 1)) = 2 * π * x + 2 * π by ring]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

omit [IsManifold (𝓡 3) ∞ L] in
/-- **The relations.**  With `l` the linking number of the two components, the parallel of the
tube is `g ^ k * μ ^ l`, the meridian of the core gives `(g ^ l) ^ a * μ ^ n = 1` and the core is
`(g ^ l) ^ b * μ ^ q`, `g` the meridian of the tube. -/
theorem monodromy_relations {a b : ℤ} (hH : Continuous (coreMap π₀ n q))
    (hHper : ∀ t w, coreMap π₀ n q (t + 2 * π, w) = coreMap π₀ n q (t, w))
    {C' : Link (𝓡 3) L 1} (U' : Tube C') {L₂ : Link (𝓡 3) S3 2} (N : Tube L₂)
    (hN : N.PreservesOrientation (Manifold.sphereOrientation 3))
    (hN0 : (N.corePair 0).sphereLinkingNumber 0 1 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (j : ↥N.exterior → ↥U'.exterior) (hj : IsEmbedding j)
    (hj1 : ∀ (y : ↥N.exterior) (t θ : ℝ),
      (y : S3) = N 1 (t, Complex.exp ((θ : ℂ) * Complex.I)) →
      (j y : L) = U' 0 (t, Complex.exp ((θ : ℂ) * Complex.I)))
    (hj0 : ∀ (y : ↥N.exterior) (t θ : ℝ),
      (y : S3) = N 0 ((a : ℝ) * θ + (b : ℝ) * t,
        Complex.exp ((((n : ℝ) * θ + (q : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      (j y : L) = coreMap π₀ n q (t, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (hsol : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 3 * ρ → coreMap π₀ n q (t, w) ∈ U'.exterior)
    {F A G : Type} [TopologicalSpace F] [TopologicalSpace A] [CommGroup G] [MulAction G F]
    {Q : F → A} (hQ : IsQuotientCoveringMap Q G) (ι : ↥U'.exterior → A) (hι : IsEmbedding ι)
    (m p z : ℝ → ↥U'.exterior)
    (hm : ∀ x, (m x : L) = U' 0 (0, Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)))
    (hp : ∀ x, (p x : L) = U' 0 (2 * π * x, 1))
    (hz : ∀ x, (z x : L) = coreMap π₀ n q (2 * π * x, 0)) {g gp gz : G}
    (hg : HasMonodromy Q (fun x => ι (m x)) g) (hgp : HasMonodromy Q (fun x => ι (p x)) gp)
    (hgz : HasMonodromy Q (fun x => ι (z x)) gz) (mA : ℝ → ↥N.exterior)
    (hmA : ∀ x, (mA x : S3) = N 0 (0, Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I))) {μ : G}
    (hμA : HasMonodromy Q (fun x => ι (j (mA x))) μ) :
    gp = g ^ (N.corePair 1).sphereLinkingNumber 0 1 * μ ^ L₂.sphereLinkingNumber 0 1 ∧
      (g ^ L₂.sphereLinkingNumber 0 1) ^ a * μ ^ (n : ℤ) = 1 ∧
      gz = (g ^ L₂.sphereLinkingNumber 0 1) ^ b * μ ^ q := by
  have hexp : ∀ x : ℝ, ‖Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)‖ = 1 := fun x =>
    Complex.norm_exp_ofReal_mul_I _
  have hmem : ∀ i t (w : ℂ), ‖w‖ = 1 → N i (t, w) ∈ N.exterior := fun i t w hw =>
    N.apply_mem_exterior_iff.2 hw.ge
  let τ : Fin 2 → C(ℝ × ℝ, ↥N.exterior) := fun i =>
    ⟨fun p => ⟨N i (2 * π * p.1, Complex.exp (((2 * π * p.2 : ℝ) : ℂ) * Complex.I)),
      hmem _ _ _ (hexp _)⟩, ((N.continuous i).comp (by fun_prop)).subtype_mk _⟩
  have hjι : Continuous fun y => ι (j y) := hι.continuous.comp hj.continuous
  have hτ₁ : ∀ i x y, τ i (x + 1, y) = τ i (x, y) := fun i x y => Subtype.ext (by
    show N i (2 * π * (x + 1), _) = N i (2 * π * x, _)
    rw [mul_add, mul_one, N.periodic])
  have hτ₂ : ∀ i x y, τ i (x, y + 1) = τ i (x, y) := fun i x y => Subtype.ext (by
    show N i (_, Complex.exp _) = N i (_, Complex.exp _)
    rw [cexp_two_pi_add_one])
  have hex : ∀ (f : C(ℝ, ↥N.exterior)), (∀ x, f (x + 1) = f x) →
      ∃ h : G, HasMonodromy Q (fun x => ι (j (f x))) h := fun f hf =>
    exists_hasMonodromy hQ (hjι.comp f.continuous) fun x => congrArg (fun y => ι (j y)) (hf x)
  choose ν hν using fun i => hex ((τ i).comp ⟨fun x => (0, x), by fun_prop⟩) fun x => hτ₂ i 0 x
  choose lam hlam using fun i => hex ((τ i).comp ⟨fun x => (x, 0), by fun_prop⟩) fun x => hτ₁ i x 0
  have hlink := monodromy_parallel_of_isEmbedding N hN (fun y => ι (j y)) (hι.comp hj) hQ
    (fun i x => τ i (0, x)) (fun i x => τ i (x, 0))
    (fun i x => by simp [τ]) (fun i x => by simp [τ]) hν hlam
  -- the second component is the tube
  have hg1 : ν 1 = g := by
    refine HasMonodromy.eq hQ (hν 1) ?_
    convert hg using 3 with x
    refine Subtype.ext ((hj1 _ 0 (2 * π * x) ?_).trans (hm x).symm)
    simp [τ]
  have hgp1 : lam 1 = gp := by
    refine HasMonodromy.eq hQ (hlam 1) ?_
    convert hgp using 3 with x
    refine Subtype.ext ((hj1 _ (2 * π * x) 0 ?_).trans ?_)
    · simp [τ]
    · rw [hp]; simp
  have hsum0 := hlink 0
  have hsum1 := hlink 1
  rw [Fin.prod_univ_two, Knot.Link.linkingMatrix_apply_self,
    Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide), hN0, zpow_zero, one_mul, hg1] at hsum0
  rw [Fin.prod_univ_two, Knot.Link.linkingMatrix_apply_self,
    Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide),
    Knot.Link.sphereLinkingNumber_symm, hg1, hgp1, mul_comm] at hsum1
  have hμ1 : ν 0 = μ := by
    refine HasMonodromy.eq hQ (hν 0) ?_
    convert hμA using 4 with x
    exact Subtype.ext (by simp [τ, hmA])
  rw [hμ1] at hsum1
  refine ⟨hsum1, ?_, ?_⟩
  -- the two lines on the torus about the great circle
  all_goals
    let τA : C(ℝ × ℝ, A) := ⟨fun p => ι (j (τ 0 p)), hjι.comp (τ 0).continuous⟩
    have hline := HasMonodromy.torus hQ τA (fun x y => congrArg (fun y => ι (j y)) (hτ₁ 0 x y))
      (fun x y => congrArg (fun y => ι (j y)) (hτ₂ 0 x y)) (hlam 0) (hν 0)
  · -- the meridian of the core bounds a disc
    specialize hline a (n : ℤ) 0 0
    rw [hsum0, hμ1] at hline
    have hnorm : ∀ (v : I) (x : ℝ), ‖((1 - (v : ℝ)) * ρ : ℂ) *
        Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)‖ ≤ 3 * ρ := fun v x => by
      rw [norm_mul, hexp, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith [v.2.2]) hρ.le)]
      nlinarith [v.2.1]
    let H : I × ℝ → A := fun p => ι ⟨_, hsol 0 _ (hnorm p.1 p.2)⟩
    refine HasMonodromy.eq_of_homotopy hQ H
      (hι.continuous.comp ((hH.comp (by fun_prop)).subtype_mk _)) (fun v x => ?_) (fun x => ?_)
      (fun x => ?_) hline (hasMonodromy_const hQ (ι ⟨_, hsol 0 0 (by simp [hρ.le])⟩))
    · exact congrArg ι (Subtype.ext (by simp only [cexp_two_pi_add_one]))
    · refine congrArg ι (Subtype.ext ?_)
      show coreMap π₀ n q _ = (j (τ 0 ((a : ℝ) * x + 0, ((n : ℤ) : ℝ) * x + 0)) : L)
      rw [hj0 _ 0 (2 * π * x) ?_]
      · simp
      · show N 0 _ = N 0 _
        refine congrArg (N 0) (Prod.ext ?_ ?_) <;> simp only [mul_zero, add_zero, Int.cast_natCast]
        · ring
        · congr 2
          push_cast
          ring
    · exact congrArg ι (Subtype.ext (by simp))
  · -- the parallel of the core
    specialize hline b q 0 0
    rw [hsum0, hμ1] at hline
    have hnorm : ∀ (v : I), ‖((1 - (v : ℝ)) * ρ : ℂ)‖ ≤ 3 * ρ := fun v => by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [v.2.2]) hρ.le)]
      nlinarith [v.2.1]
    let H : I × ℝ → A := fun p => ι ⟨_, hsol (2 * π * p.2) _ (hnorm p.1)⟩
    refine (HasMonodromy.eq_of_homotopy hQ H
      (hι.continuous.comp ((hH.comp (by fun_prop)).subtype_mk _)) (fun v x => ?_) (fun x => ?_)
      (fun x => ?_) hline hgz).symm
    · exact congrArg ι (Subtype.ext (by simp only [mul_add, mul_one, hHper]))
    · refine congrArg ι (Subtype.ext ?_)
      show coreMap π₀ n q _ = (j (τ 0 ((b : ℝ) * x + 0, (q : ℝ) * x + 0)) : L)
      rw [hj0 _ (2 * π * x) 0 ?_]
      · simp
      · show N 0 _ = N 0 _
        refine congrArg (N 0) (Prod.ext ?_ ?_) <;> simp only [mul_zero, add_zero, zero_add]
        · ring
        · congr 2
          push_cast
          ring
    · exact congrArg ι (Subtype.ext (by simp [hz]))

end FloerLinks.Greene

end
