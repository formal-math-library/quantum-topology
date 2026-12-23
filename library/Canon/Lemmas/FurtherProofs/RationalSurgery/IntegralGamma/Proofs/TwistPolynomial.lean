/-
The symmetrised Alexander polynomial of a link after full twists about a component.
-/
import Canon.Bridge.Proofs.Lescop.TwistLink
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.PartPolynomial

/-!
# Full twists and Alexander polynomials

Full twists about a component `u` on the great circle map the complement of a link homeomorphically
to that of the twisted link.  A loop that has linking number `v i` with the component `i` gets the
linking number `v i + m lk (u, i) v u`, and the symmetrised Alexander polynomial changes its
exponents in the same way.

## Main results

* `FurtherProofs.IntegralGamma.isSymmetrizedAlexanderPolynomial_twist`
-/

noncomputable section

open AddMonoidAlgebra Finset Function Knot Real
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {K K' : Link (𝓡 3) S3 n} {u : Fin n} {m : ℤ}

/-- Points off a link with a component on the great circle go to points off the twisted link. -/
theorem fullTwistSphere_mem_complement
    (hu : ∀ t, (K u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K' i t = Kirby.fullTwistSphere m (K i t)) {x : S3} (hx : x ∈ K.complement) :
    Kirby.fullTwistSphere m x ∈ K'.complement ∧ ContinuousAt (Kirby.fullTwistSphere m) x := by
  refine ⟨fun h => ?_, (Kirby.contMDiffAt_fullTwistSphere m
    (Kirby.mem_complement_greatCircle_of_notMem_range hu fun ⟨t, ht⟩ =>
      hx (Set.mem_iUnion.2 ⟨u, t, ht⟩))).continuousAt⟩
  obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 h
  exact hx (Set.mem_iUnion.2 ⟨i, t, Kirby.fullTwistSphere_injective m ((hK i t).symm.trans ht)⟩)

/-- Full twists map the complement of a link to that of the twisted link. -/
theorem exists_homeomorph_twist
    (hu : ∀ t, (K u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K' i t = Kirby.fullTwistSphere m (K i t)) :
    ∃ h : K.complement ≃ₜ K'.complement, ∀ x, (h x : S3) = Kirby.fullTwistSphere m x := by
  have hinv : ∀ (a : ℤ) x, Kirby.fullTwistSphere (-a) (Kirby.fullTwistSphere a x) = x :=
    fun a x => by
      rw [Kirby.fullTwistSphere_fullTwistSphere, neg_add_cancel]
      exact Subtype.ext (Kirby.fullTwist_zero _)
  have hinv' : ∀ x, Kirby.fullTwistSphere m (Kirby.fullTwistSphere (-m) x) = x := fun x => by
    simpa only [neg_neg] using hinv (-m) x
  have h1 := fun x : K.complement => fullTwistSphere_mem_complement hu hK x.2
  have h2 := fun x : K'.complement => fullTwistSphere_mem_complement (K := K') (K' := K) (m := -m)
    (fun t => by rw [hK, Kirby.fullTwistSphere_greatCircle m (hu t), hu])
    (fun i t => by rw [hK, hinv]) x.2
  exact ⟨{
    toFun := fun x => ⟨_, (h1 x).1⟩
    invFun := fun x => ⟨_, (h2 x).1⟩
    left_inv := fun x => Subtype.ext (hinv m x)
    right_inv := fun x => Subtype.ext (hinv' x)
    continuous_toFun := (continuous_iff_continuousAt.2 fun x =>
      (h1 x).2.comp continuous_subtype_val.continuousAt).subtype_mk _
    continuous_invFun := (continuous_iff_continuousAt.2 fun x =>
      (h2 x).2.comp continuous_subtype_val.continuousAt).subtype_mk _ }, fun x => rfl⟩

/-- The change of exponents under full twists about the component `u`. -/
def twistVector (u : Fin n) (c : Fin n → ℤ) : (Fin n → ℚ) →+ (Fin n → ℚ) :=
  AddMonoidHom.mk' (fun v i => v i + c i * v u) fun v w => funext fun i => by
    simp only [Pi.add_apply]
    ring

theorem twistVector_apply (u : Fin n) (c : Fin n → ℤ) (v : Fin n → ℚ) (i : Fin n) :
    twistVector u c v i = v i + c i * v u :=
  rfl

/-- **Full twists** about a component change the exponents of the symmetrised polynomial. -/
theorem isSymmetrizedAlexanderPolynomial_twist
    (hu : ∀ t, (K u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K' i t = Kirby.fullTwistSphere m (K i t))
    {p : AddMonoidAlgebra ℤ (Fin n → ℚ)} (hp : K.IsSymmetrizedAlexanderPolynomial p) :
    K'.IsSymmetrizedAlexanderPolynomial
      (mapDomain (twistVector u fun i => m * K.sphereLinkingNumber u i) p) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_twist hu hK
  refine isSymmetrizedAlexanderPolynomial_of_homeomorph h
    { toFun := fun v i => v i + m * K.sphereLinkingNumber u i * v u
      invFun := fun v i => v i - m * K.sphereLinkingNumber u i * v u
      left_inv := fun v => funext fun i => by simp
      right_inv := fun v => funext fun i => by simp
      map_add' := fun v w => funext fun i => by
        simp only [Pi.add_apply]
        ring } (fun j => ?_) _ (fun v => funext fun i => ?_) hp
  · obtain ⟨M, hM, hl⟩ := exists_snoc_single K j
    have hu' : ∀ t, (M u.castSucc t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0] :=
      fun t => by rw [hM, hu]
    obtain ⟨M', hM'⟩ := Kirby.exists_twistedLink hu' m
    refine ⟨M, M', hM, fun i t => ?_, fun y t hy => ?_, hl, fun i => ?_⟩
    · rw [hM', hM, hK]
    · rw [hh, hM', hy]
    · have hMK : M.sphereLinkingNumber i.castSucc u.castSucc = K.sphereLinkingNumber u i := by
        rw [← Link.ext (L := M.sublink Fin.castSuccEmb) hM, Link.sphereLinkingNumber_sublink,
          Link.sphereLinkingNumber_symm]
        rfl
      rw [Kirby.sphereLinkingNumber_twistedLink hu' hM' (Fin.castSucc_ne_last i), hl, hl, hMK]
      rfl
  · show (v i : ℚ) + (m * K.sphereLinkingNumber u i : ℤ) * v u =
      ((v i + m * K.sphereLinkingNumber u i * v u : ℤ) : ℚ)
    push_cast
    rfl

end FurtherProofs.RationalSurgery.IntegralGamma

end
