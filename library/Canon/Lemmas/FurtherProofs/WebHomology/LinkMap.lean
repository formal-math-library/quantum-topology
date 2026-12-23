/-
The complex functions of a link with a Hopf link in a ball.
-/
import Canon.Lemmas.GaugeAnalysis.RegularZeroSet
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSphere
import Canon.Lemmas.FurtherProofs.TightWeb.Link
import Canon.Lemmas.FurtherProofs.WebHomology.GreatBall

/-!
# The functions of a link with a Hopf link

Add a Hopf link in a small ball to a link in the 3-sphere.  The first of two complex functions
vanishes along the link and one circle of the Hopf link, and the second one along the other circle.
On the ball they are the functions of the Hopf link, up to factors with a positive real part.

## Main result

* `FurtherProofs.WebHomology.exists_isHopfMap_link`: the functions.
-/

open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace
open Set Metric Function

noncomputable section

open Manifold in
/-- **Links in the 3-sphere have equations.** -/
private theorem Knot.Link.exists_isEquation {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ g, IsEquation (𝓡 3) K.carrier g := by
  classical
  choose f hf hf0 hfd using fun i => GaugeAnalysis.exists_regular_zeroSet_knot (K.component i)
  have hmem (i x) : x ∈ (K.component i).carrier ↔ ∃ t, K i t = x := by
    rw [Knot.Link.mem_carrier]
    exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hp (s : Finset (Fin n)) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => ∏ i ∈ s, f i x :=
    (contDiff_prod fun i _ => contDiff_apply ℝ ℂ i).contMDiff.comp (contMDiff_pi_space.2 hf)
  refine ⟨fun x => ∏ i, f i x, hp _, fun x => ?_, fun x hx c => ?_⟩
  · rw [Finset.prod_eq_zero_iff, Knot.Link.mem_carrier]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, (hmem i x).1 ((hf0 i x).1 h)⟩,
      fun ⟨i, h⟩ => ⟨i, Finset.mem_univ i, (hf0 i x).2 ((hmem i x).2 h)⟩⟩
  · obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 hx
    have hi : f i x = 0 := (hf0 i x).2 ((hmem i x).2 ⟨t, ht⟩)
    have hR : ∏ j ∈ Finset.univ.erase i, f j x ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj e => by
      obtain ⟨s, hs⟩ := (hmem j x).1 ((hf0 j x).1 e)
      exact (Finset.mem_erase.1 hj).1 (K.injective (hs.trans ht.symm)).1
    have h1 := ((hp (Finset.univ.erase i)).mdifferentiable (by simp) x).hasMFDerivAt.mul
      ((hf i).mdifferentiable (by simp) x).hasMFDerivAt
    have h2 : ((fun x => ∏ j ∈ Finset.univ.erase i, f j x) * f i) = fun x => ∏ j, f j x :=
      funext fun x => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    have h3 (r : ℂ) (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (hr : r ≠ 0) (hA : Surjective A)
        (c : ℂ) : ∃ v, (r • A + (0 : ℂ) • B) v = c := by
      obtain ⟨v, hv⟩ := hA (r⁻¹ * c)
      exact ⟨v, by simp [hv, hr]⟩
    rw [h2, hi] at h1
    rw [h1.mfderiv]
    exact h3 _ _ _ hR (hfd i x hi) c

namespace FurtherProofs.WebHomology

open Orbifold TightWeb
open InstantonWeb (ThreeSphere)
open Manifold (IsConformalAt contMDiffAt_complex_mul contMDiffAt_complex_conj)

/-- A factor with a positive real part keeps the side of a number. -/
private theorem inner_mul_smul_pos {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : 0 < z.re) (hw : w ≠ 0) :
    0 < ⟪z * (r • w), w⟫ := by
  have h : ⟪z * (r • w), w⟫ = r * z.re * Complex.normSq w := by
    rw [Complex.inner, Complex.normSq_apply]
    simp
    ring
  rw [h]
  exact mul_pos (mul_pos hr hz) (Complex.normSq_pos.2 hw)

/-- **The functions of a link with a Hopf link** in a small ball off it. -/
theorem exists_isHopfMap_link {L : Set ThreeSphere} (hw : IsWeb L ∅) :
    ∃ (φ : OpenPartialHomeomorph ThreeSphere Space) (ψ : ThreeSphere → ℂ × ℂ),
      IsHopfBall (Manifold.sphereOrientation 3) L φ ∧ IsHopfMap (𝓡 3) ψ ∧
      IsNearHopf φ (fun x => ψ x) ∧
      (∀ x, (ψ x).1 = 0 ↔ x ∈ L ∪ φ.symm '' {v | (hopfFunctions v).1 = 0}) ∧
      ∀ x, (ψ x).2 = 0 ↔ x ∈ φ.symm '' {v | (hopfFunctions v).2 = 0} := by
  have : ConnectedSpace ThreeSphere := Manifold.connectedSpace_sphere 3
  obtain ⟨K, hK⟩ := hw.exists_link
  obtain ⟨f, hf⟩ := hK ▸ K.exists_isEquation
  obtain ⟨φ₀, hφ₀, ht, hn, hl⟩ := exists_isHopfBall_sphere (one_pow 2)
  have hb {v : Space} (hv : v ∈ InstantonWeb.hopfLink 1) : v ∈ closedBall (0 : Space) 1 :=
    mem_closedBall_zero_iff.2 ((norm_lt_of_mem_hopfLink hv).trans one_half_lt_one).le
  have hc : Continuous φ₀.symm := by
    rw [← continuousOn_univ, ← ht]
    exact φ₀.continuousOn_symm
  -- a small ball off the link
  obtain ⟨a, ha⟩ : ∃ a, f (φ₀.symm a) ≠ 0 := by
    by_contra! h0
    have h1 : f =ᶠ[𝓝 (φ₀.symm 0)] fun _ => 0 := by
      filter_upwards [φ₀.open_source.mem_nhds (φ₀.map_target (ht.ge (mem_univ 0)))] with x hx
      rw [← φ₀.left_inv hx, h0]
    obtain ⟨v, hv⟩ := hf.surjective _ ((hf.eq_zero_iff _).1 (h0 0)) (1 : ℂ)
    rw [h1.mfderiv_eq, mfderiv_const] at hv
    exact zero_ne_one (α := ℂ) hv
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k * f (φ₀.symm a) = 1 := ⟨_, inv_mul_cancel₀ ha⟩
  obtain ⟨ε, hε, hO⟩ := nhds_basis_closedBall.eventually_iff.1 (ContinuousAt.eventually_lt
    (f := fun _ => (0 : ℝ)) (g := fun v => (k * f (φ₀.symm v)).re) (x₀ := a) continuousAt_const
    (Complex.continuous_re.comp (continuous_const.mul
      (hf.contMDiff.continuous.comp hc))).continuousAt (by rw [hk]; exact one_pos))
  obtain ⟨φ, hφ, -, hφε⟩ := exists_isHopfBall_closedBall hφ₀ ht (.refl (𝓡 3) ThreeSphere ∞) a hε
    (K := L) fun v hv h => by
      have h1 : 0 < (k * f (φ₀.symm v)).re := hO hv
      have h2 : f (φ₀.symm v) = 0 := (hf.eq_zero_iff _).2 h
      rw [h2, mul_zero] at h1
      exact lt_irrefl _ h1
  have hre {v : Space} (hv : v ∈ closedBall (0 : Space) 1) : 0 < (k * f (φ.symm v)).re := by
    obtain ⟨w, hw, h⟩ := hφε.le (mem_image_of_mem _ hv)
    rw [← h]
    exact hO hw
  have h0 {v : Space} (hv : v ∈ closedBall (0 : Space) 1) : f (φ.symm v) ≠ 0 := fun h => by
    have h1 := hre hv
    rw [h, mul_zero] at h1
    exact lt_irrefl _ h1
  -- the functions of the Hopf link
  obtain ⟨g, -, -, hg⟩ := IsHopfBall.exists_diffeomorph (K := ∅) isClosed_empty
    (compl_empty ▸ isPreconnected_univ) (φ := φ) { hφ with disjoint := disjoint_empty _ } hφ₀
  have hψ : IsHopfMap (𝓡 3) fun x => sphereMap (g x) :=
    isHopfMap_sphereMap.comp g.isLocalDiffeomorph
  have hgr {v : Space} (hv : v ∈ closedBall (0 : Space) 1) : ∃ r : ℝ, 0 < r ∧
      sphereMap (g (φ.symm v)) = r • ((hopfFunctions v).1, conj (hopfFunctions v).2) := by
    obtain ⟨r, hr, h⟩ := hn v
    rw [one_smul, ← hg v hv] at h
    exact ⟨r, hr, h⟩
  have hgx {x : ThreeSphere} (hx : (sphereMap (g x)).1 = 0 ∨ (sphereMap (g x)).2 = 0) :
      ∃ v ∈ InstantonWeb.hopfLink 1, φ.symm v = x := by
    obtain ⟨v, hv, h⟩ := hl.ge hx
    exact ⟨v, hv, g.injective ((hg v (hb hv)).trans h)⟩
  have hz1 (x) : (sphereMap (g x)).1 = 0 ↔ x ∈ φ.symm '' {v | (hopfFunctions v).1 = 0} := by
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := hgx (.inl hx)
      obtain ⟨r, hr, h⟩ := hgr (hb hv)
      rw [h] at hx
      exact ⟨v, (smul_eq_zero.1 hx).resolve_left hr.ne', rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, -, h⟩ := hgr (hb (mem_hopfLink_iff.2 (.inl hv)))
      rw [h]
      exact (congrArg (r • ·) hv).trans (smul_zero r)
  have hz2 (x) : (sphereMap (g x)).2 = 0 ↔ x ∈ φ.symm '' {v | (hopfFunctions v).2 = 0} := by
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := hgx (.inr hx)
      obtain ⟨r, hr, h⟩ := hgr (hb hv)
      rw [h] at hx
      exact ⟨v, (map_eq_zero _).1 ((smul_eq_zero.1 hx).resolve_left hr.ne'), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, -, h⟩ := hgr (hb (mem_hopfLink_iff.2 (.inr hv)))
      rw [h]
      exact (congrArg (fun z => r • conj z) hv).trans (by simp)
  have hd {x : ThreeSphere} (hx : (sphereMap (g x)).1 = 0 ∨ (sphereMap (g x)).2 = 0) :
      f x ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := hgx hx
    exact h0 (hb hv)
  -- the functions of the larger link
  have hs1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (sphereMap (g x)).1 :=
    contDiff_fst.contMDiff.comp hψ.contMDiff
  have hs2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (sphereMap (g x)).2 :=
    contDiff_snd.contMDiff.comp hψ.contMDiff
  have hkf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => k * f x := fun x =>
    contMDiffAt_complex_mul contMDiffAt_const (hf.contMDiff x)
  have hk0 : k ≠ 0 := fun h => by
    rw [h, zero_mul] at hk
    exact zero_ne_one hk
  refine ⟨φ, fun x => (k * f x * (sphereMap (g x)).1, conj (sphereMap (g x)).2), hφ, {
    contMDiff := fun x => (contMDiffAt_complex_mul (hkf x) (hs1 x)).prodMk_space
      (contMDiffAt_complex_conj (hs2 x))
    ne_zero := fun x h => ?_
    surjective_fst := fun {x} hx => ?_
    surjective_snd := fun {x} hx => ?_ }, ⟨fun x => ?_, fun x => ?_⟩, fun x => ?_, fun x => ?_⟩
  · have h2 : (sphereMap (g x)).2 = 0 := (map_eq_zero _).1 (congrArg Prod.snd h)
    have h1 : k * f x * (sphereMap (g x)).1 = 0 := congrArg Prod.fst h
    exact hψ.ne_zero x (Prod.ext
      ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero hk0 (hd (.inr h2)))) h2)
  · obtain hx | hx := mul_eq_zero.1 hx
    · have h1 : f x = 0 := (mul_eq_zero.1 hx).resolve_left hk0
      have h2 : (sphereMap (g x)).1 ≠ 0 := fun h2 => hd (.inl h2) h1
      exact IsConformalAt.surjective_mfderiv ⟨fun x => k * (sphereMap (g x)).1,
        .of_forall fun x => contMDiffAt_complex_mul contMDiffAt_const (hs1 x), mul_ne_zero hk0 h2,
        .inl (.of_forall fun y => mul_right_comm _ _ _)⟩ (hf.contMDiff x) h1
          (hf.surjective x ((hf.eq_zero_iff x).1 h1))
    · exact IsConformalAt.surjective_mfderiv ⟨fun x => k * f x, .of_forall hkf,
        mul_ne_zero hk0 (hd (.inl hx)), .inl (.of_forall fun _ => rfl)⟩ (hs1 x) hx
          (hψ.surjective_fst hx)
  · have h1 : (sphereMap (g x)).2 = 0 := (map_eq_zero _).1 hx
    exact IsConformalAt.surjective_mfderiv ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const,
      one_ne_zero, .inr (.of_forall fun _ => (one_mul _).symm)⟩ (hs2 x) h1 (hψ.surjective_snd h1)
  · have hx := x.2
    have hv : φ x ∈ closedBall (0 : Space) 1 := ball_subset_closedBall hx.2
    obtain ⟨r, hr, h⟩ := hgr hv
    have h1 := hre hv
    rw [φ.left_inv hx.1] at h h1
    refine or_iff_not_imp_left.2 fun h2 => ?_
    show 0 < ⟪k * f x * (sphereMap (g x)).1, _⟫
    rw [h]
    exact inner_mul_smul_pos hr h1 fun (h3 : (hopfFunctions (φ x)).1 = 0) =>
      h2 ⟨by simp [h, h3], h3⟩
  · have hx := x.2
    have hv : φ x ∈ closedBall (0 : Space) 1 := ball_subset_closedBall hx.2
    obtain ⟨r, hr, h⟩ := hgr hv
    rw [φ.left_inv hx.1] at h
    refine or_iff_not_imp_left.2 fun h2 => ?_
    have h1 : conj (sphereMap (g x)).2 = 1 * (r • (hopfFunctions (φ x)).2) := by simp [h]
    show 0 < ⟪conj (sphereMap (g x)).2, _⟫
    rw [h1]
    exact inner_mul_smul_pos hr one_pos fun h3 => h2 ⟨by simp [h, h3], h3⟩
  · rw [mul_eq_zero, mul_eq_zero, or_iff_right hk0, hf.eq_zero_iff, hz1]
    rfl
  · rw [map_eq_zero, hz2]

end FurtherProofs.WebHomology
