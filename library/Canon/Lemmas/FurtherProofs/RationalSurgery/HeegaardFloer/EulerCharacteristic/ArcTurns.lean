/-
Turns of maps to the circle along the arcs of two families of curves between generators.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.SplittingHomology
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.GeneratorsJoined

/-!
# Turns along boundary arcs

A map to the circle turns along an arc of a curve by the change of an angle; along arcs in the two
tori closing up to a cycle of the surface the sum of the turns is the change of the integer parts,
and equals the value on one class of the first homology.  Along the boundary arcs of a Whitney
disk it is zero.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.4.

## Main results

* `FloerAnalysis.CrossingRing.exists_arcs_of_class`: the arcs of a class.
* `FloerAnalysis.CrossingRing.exists_loop_sum`: arcs as a homology class.
* `FloerAnalysis.CrossingRing.sum_displacement_eq_floor`: the turns as integer parts.
-/

noncomputable section

open Set Metric Topology HeegaardFloer HeegaardFloer.CurveFamily Bruschlinsky
open scoped unitInterval Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

open _root_.FloerAnalysis

section

variable {S : Type*} [TopologicalSpace S]

/-- The turns along an arc of a curve, from an angle of the map along the curve. -/
theorem displacement_curvePath_eq (u : C(S, Circle)) {c : Circle → S} (hc : Continuous c)
    {H : ℝ → ℝ} (hH : Continuous H) (hHu : ∀ θ, Circle.exp (H θ) = u (c (Circle.exp θ)))
    (s t : ℝ) : Circle.displacement u (curvePath c hc s t) = (H t - H s) / (2 * π) := by
  rw [Circle.displacement_eq u _ ⟨fun r : I => H ((1 - (r : ℝ)) * s + r * t), by fun_prop⟩
    fun r => hHu _]
  simp

/-- The position on the circle, in turns from `-1`, of the value of a map. -/
def offset (u : C(S, Circle)) (x : S) : ℝ :=
  Int.fract (((Complex.arg (u x : ℂ)) - π) / (2 * π))

/-- The turns along an arc are the change of the integer part of an angle, counted from `-1`,
and of the position. -/
theorem displacement_curvePath_eq_floor (u : C(S, Circle)) {c : Circle → S} (hc : Continuous c)
    {H : ℝ → ℝ} (hH : Continuous H) (hHu : ∀ θ, Circle.exp (H θ) = u (c (Circle.exp θ)))
    (s t : ℝ) : Circle.displacement u (curvePath c hc s t) =
      ((⌊(H t - π) / (2 * π)⌋ : ℝ) + offset u (c (Circle.exp t))) -
        ((⌊(H s - π) / (2 * π)⌋ : ℝ) + offset u (c (Circle.exp s))) := by
  have key : ∀ θ, (⌊(H θ - π) / (2 * π)⌋ : ℝ) + offset u (c (Circle.exp θ)) =
      (H θ - π) / (2 * π) := fun θ => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hHu θ).trans (Circle.exp_arg _).symm)
    rw [offset, show (Complex.arg (u (c (Circle.exp θ)) : ℂ) - π) / (2 * π) =
      (H θ - π) / (2 * π) - n by rw [hn]; field_simp; ring, Int.fract_sub_intCast,
      Int.floor_add_fract]
  rw [key, key, displacement_curvePath_eq u hc hH hHu]
  ring

variable {d : ℕ} {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- **The turns along a cycle of arcs** are the changes of the integer parts. -/
theorem sum_displacement_eq_floor (u : C(S, Circle)) (ha : ∀ k, Continuous (a k))
    (hb : ∀ k, Continuous (b k)) {A B : Fin d → ℝ → ℝ} (hA : ∀ k, Continuous (A k))
    (hAu : ∀ k θ, Circle.exp (A k θ) = u (a k (Circle.exp θ))) (hB : ∀ k, Continuous (B k))
    (hBu : ∀ k θ, Circle.exp (B k θ) = u (b k (Circle.exp θ))) {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x) :
    ∑ k, Circle.displacement u (curvePath (a k) (ha k) (s k) (t k)) +
        ∑ k, Circle.displacement u (curvePath (b k) (hb k) (s' k) (t' k)) =
      (∑ k, (⌊(A k (t k) - π) / (2 * π)⌋ - ⌊(A k (s k) - π) / (2 * π)⌋) +
        ∑ k, (⌊(B k (t' k) - π) / (2 * π)⌋ - ⌊(B k (s' k) - π) / (2 * π)⌋) : ℤ) := by
  simp only [displacement_curvePath_eq_floor u (ha _) (hA _) (hAu _),
    displacement_curvePath_eq_floor u (hb _) (hB _) (hBu _), Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [Joined.sum_eq_of_mk_eq (offset u) (ht.trans hs'.symm),
    Joined.sum_eq_of_mk_eq (offset u) (hs.trans ht'.symm)]
  push_cast
  ring

/-- **Arcs as a homology class**: the turns of every map to the circle along arcs in the two tori
that close up are the values of its class on one class of loops. -/
theorem exists_loop_sum [PathConnectedSpace S] (o : S) (ha : ∀ k, Continuous (a k))
    (hb : ∀ k, Continuous (b k)) {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x) :
    ∃ z : Additive (Abelianization (FundamentalGroup S o)), ∀ u : C(S, Circle),
      (loopPairing o (cls u) z : ℝ) =
        ∑ k, Circle.displacement u (curvePath (a k) (ha k) (s k) (t k)) +
          ∑ k, Circle.displacement u (curvePath (b k) (hb k) (s' k) (t' k)) := by
  set τ : ∀ z, Path o z := fun z => PathConnectedSpace.somePath o z
  choose cA hA using fun k => Joined.exists_circle_degree
    (((τ _).trans (curvePath (a k) (ha k) (s k) (t k))).trans (τ _).symm)
  choose cB hB using fun k => Joined.exists_circle_degree
    (((τ _).trans (curvePath (b k) (hb k) (s' k) (t' k))).trans (τ _).symm)
  refine ⟨∑ k, BDC.loopCls o (cA k) + ∑ k, BDC.loopCls o (cB k), fun u => ?_⟩
  have hl : ∀ c : C(Circle, S),
      loopPairing o (cls u) (BDC.loopCls o c) = Circle.degree (u.comp c) := fun c =>
    congrFun (BDC.degreeHom_loopCls o (fun _ : Unit => u) c) ()
  simp only [map_add, map_sum, hl]
  push_cast
  simp only [← hA, ← hB, Circle.displacement_trans, Circle.displacement_symm,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  set φ : S → ℝ := fun z => Circle.displacement u (τ z)
  linarith [Joined.sum_eq_of_mk_eq φ (ht.trans hs'.symm),
    Joined.sum_eq_of_mk_eq φ (hs.trans ht'.symm)]

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ}
  {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- **The boundary arcs of a class**: no map to the circle turns along them in total. -/
theorem exists_arcs_of_class (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) :
    ∃ s t s' t' : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x ∧
      ∀ u : C(S, Circle),
        ∑ k, Circle.displacement u (curvePath (a k) (ha.continuous k) (s k) (t k)) +
          ∑ k, Circle.displacement u (curvePath (b k) (hb.continuous k) (s' k) (t' k)) = 0 := by
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep φ
  have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => by
    simp [diskExtension, z.2]
  have hmem : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun θ => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hre : ∀ θ : ℝ, (Complex.exp (θ * Complex.I)).re = Real.cos θ :=
    fun θ => Complex.exp_ofReal_mul_I_re θ
  have hπ := Real.pi_pos
  obtain ⟨va, hva, hvau⟩ := exists_isBoundaryLift ha (u := u) (t₀ := -(π / 2)) (t₁ := π / 2)
    fun θ hθ => by
      rw [hext ⟨_, hmem θ⟩]
      exact hu.2.2.1 _ (Complex.norm_exp_ofReal_mul_I θ)
        (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc hθ)
  obtain ⟨vb, hvb, hvbu⟩ := exists_isBoundaryLift hb (u := u) (t₀ := π / 2) (t₁ := π + π / 2)
    fun θ hθ => by
      rw [hext ⟨_, hmem θ⟩]
      exact hu.2.2.2 _ (Complex.norm_exp_ofReal_mul_I θ)
        (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 hθ.2)
  have hnI : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
  have hI : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
  have hnI' : Complex.exp (((π + π / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      add_comm π, Real.cos_add_pi, Real.sin_add_pi]
    simp
  refine ⟨fun k => va k (-(π / 2)), fun k => va k (π / 2), fun k => vb k (π / 2),
    fun k => vb k (π + π / 2), ?_, ?_, ?_, ?_, fun w => ?_⟩
  · exact (hvau _ ⟨le_rfl, by linarith⟩).trans ((hext ⟨_, hmem _⟩).trans (hu.1 _ hnI))
  · exact (hvau _ ⟨by linarith, le_rfl⟩).trans ((hext ⟨_, hmem _⟩).trans (hu.2.1 _ hI))
  · exact (hvbu _ ⟨le_rfl, by linarith⟩).trans ((hext ⟨_, hmem _⟩).trans (hu.2.1 _ hI))
  · exact (hvbu _ ⟨by linarith, le_rfl⟩).trans ((hext ⟨_, hmem _⟩).trans (hu.1 _ hnI'))
  -- an angle of the product map on the disk
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  obtain ⟨L, hL⟩ := isNull_of_contractibleSpace ((ClassExistence.productMap w).comp u)
  let M : ℝ → ℝ := fun θ => L ⟨_, hmem θ⟩
  have hMc : Continuous M := L.continuous.comp (by fun_prop)
  have side : ∀ {c : Fin d → Circle → S} (hc : ∀ k, Continuous (c k)) {v : Fin d → ℝ → ℝ}
      {t₀ t₁ : ℝ} (_ : t₀ ≤ t₁), IsBoundaryLift c u t₀ t₁ v →
      ∑ k, Circle.displacement w (curvePath (c k) (hc k) (v k t₀) (v k t₁)) =
        (M t₁ - M t₀) / (2 * π) := by
    intro c hc v t₀ t₁ hle hv
    choose H hH using fun k => Circle.exists_lift (w.comp ⟨c k, hc k⟩)
    simp only [displacement_curvePath_eq w (hc _) (H _).continuous (hH _), ← Finset.sum_div,
      Finset.sum_sub_distrib]
    have hconst : ∑ k, H k (v k t₁) - M t₁ = ∑ k, H k (v k t₀) - M t₀ := by
      let F : ℝ → ℝ := fun θ => (∑ k, H k (v k θ) - M θ) / (2 * π)
      have hF : ContinuousOn F (Icc t₀ t₁) := ((continuousOn_finsetSum _ fun k _ =>
        (H k).continuous.comp_continuousOn (hv.1 k)).sub hMc.continuousOn).div_const _
      have hint : MapsTo F (Icc t₀ t₁) (range ((↑) : ℤ → ℝ)) := fun θ hθ => by
        have h1 : Circle.exp (∑ k, H k (v k θ)) = Circle.exp (M θ) := by
          rw [show M θ = L ⟨_, hmem θ⟩ from rfl, ← hL, ContinuousMap.comp_apply,
            ← hext ⟨_, hmem θ⟩, ← hv.2 θ hθ, ClassExistence.productMap_mk]
          exact (map_sum Circle.expHom _ _).trans (Finset.prod_congr rfl fun k _ => hH k _)
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
        exact ⟨n, by simp only [F, hn]; field_simp; ring⟩
      have hpc := (Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.2
        inferInstance) _ hint.image_subset (isPreconnected_Icc.image F hF)
      have := hpc (mem_image_of_mem F ⟨hle, le_rfl⟩) (mem_image_of_mem F ⟨le_rfl, hle⟩)
      simp only [F] at this
      field_simp at this
      linarith
    congr 1
    linarith
  rw [side ha.continuous (by linarith) ⟨hva, hvau⟩, side hb.continuous (by linarith) ⟨hvb, hvbu⟩]
  have : M (π + π / 2) = M (-(π / 2)) := congrArg L (Subtype.ext (hnI'.trans hnI.symm))
  rw [this]
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

end
