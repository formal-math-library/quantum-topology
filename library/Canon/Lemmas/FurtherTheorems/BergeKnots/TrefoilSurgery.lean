/-
The surgery on the trefoil with the framing of a surface of genus two.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherTheorems.BergeKnots.CoreLoop
import Canon.Lemmas.FurtherTheorems.BergeKnots.DualKnot
import Canon.Lemmas.FurtherTheorems.BergeKnots.TorusKnotSlope
import Canon.Lemmas.FurtherTheorems.BergeKnots.TrefoilFraming
import Canon.FurtherTheorems.BergePair

/-!
# The trefoil on a surface of genus two

The surgery on the trefoil with the framing of the surface of genus two that carries it has slope
`5`, so it is a lens space of order `5`.  The class `c` of the dual knot is prime to `5`, and
`-c² = 1` or `-c² = 4` modulo `5`; as `L(5, 1)` and `L(5, 4)` are homeomorphic, the lens space is
`L(5, -c²)` for a suitable choice of `c`.

## Main results

* `exists_lensSpace_surgery_trefoil`: the trefoil, the surface, the surgery and the dual knot.
* `isBergePair_five`: the classes prime to `5` are on Berge's list.
-/

open Metric Set Manifold3 Manifold3.TunnelOne FloerLinks.Greene
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- The surgery on the trefoil with the framing of the surface is a lens space of order `5`. -/
theorem nonempty_homeomorph_lensSpace {U : Knot.Tube bridgeKnot}
    (hUs : IsSurfaceTube sideOne sideTwo U) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 0) (fun _ => 1) oM) :
    Nonempty (M ≃ₜ LensSpace 5 4) :=
  nonempty_homeomorph_lensSpace_of_isotopic bridgeKnot_isotopicB
    (hasLinking_bridgeKnot hM.2.1 hUs) (by norm_num) (by norm_num) hM

/-- A loop of `L(5, 4)` has the same exponent in `L(5, 1)`. -/
theorem exists_homeomorph_hasExponent : ∃ φ : LensSpace 5 4 ≃ₜ LensSpace 5 1,
    ∀ {γ : ℝ → LensSpace 5 4} {a : ℤ}, HasExponent (LensSpace.mk 5 4) 5 4 γ a →
      HasExponent (LensSpace.mk 5 1) 5 1 (fun t => φ (γ t)) a := by
  have h5 := Circle.exp_two_pi_div_pow_self 5
  have h4 : Topology.IsQuotientMap (LensSpace.mk 5 4) := isQuotientMap_quotient_mk'
  have h1 : Topology.IsQuotientMap (LensSpace.mk 5 1) := isQuotientMap_quotient_mk'
  obtain ⟨φ, hφ⟩ := ComplexSphere.exists_homeomorph_of_modEq_neg h4 h1 h5
    (LensSpace.mk_eq_mk_iff 5 4) (LensSpace.mk_eq_mk_iff 5 1) (by decide)
  refine ⟨φ, fun {γ a} ⟨Γ, hΓ, h2⟩ => ⟨⟨fun t => ComplexSphere.conjSnd (Γ t), by fun_prop⟩,
    fun t ht => (hφ _).symm.trans (congrArg φ (hΓ t ht)), ?_⟩⟩
  refine (ComplexSphere.rot_eq_iff.2 ⟨by simp [h2], ?_⟩).symm
  have e : Circle.exp (2 * π / (5 : ℕ)) ^ (1 * a) =
      (Circle.exp (2 * π / (5 : ℕ)) ^ (4 * a))⁻¹ := by
    rw [← zpow_neg]
    exact ComplexSphere.zpow_eq_zpow_of_modEq h5 (Int.modEq_iff_dvd.2 ⟨-a, by push_cast; ring⟩)
  show (ComplexSphere.conjSnd (Γ (2 * π)) : EuclideanSpace ℂ (Fin 2)) 1 = _
  rw [h2, ComplexSphere.conjSnd_one, ComplexSphere.rot_one, map_mul, e, Circle.coe_inv_eq_conj]
  rfl

/-- The classes prime to `5` are on Berge's list. -/
theorem isBergePair_five {c : ℤ} (hc : c ∈ ({1, 2, 3, 4} : Finset ℤ)) : IsBergePair 5 c := by
  fin_cases hc
  · exact .typeI 4 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact .typeI 3 (-1) (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact .typeI 2 (-1) (by norm_num) (by norm_num) (by decide) (by norm_num)
  · exact .typeI 1 1 (by norm_num) (by norm_num) (by decide) (by norm_num)

/-- **The trefoil lies on a Heegaard surface of genus two** of the 3-sphere, is primitive on both
sides, and the surgery with the framing of the surface is the lens space `L(5, -c²)`, in which the
dual knot is freely homotopic to `c` times the core `b`. -/
theorem exists_lensSpace_surgery_trefoil {b : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hb : ∀ t, (b t : EuclideanSpace ℂ (Fin 2)) = !₂[0, Complex.exp (t * Complex.I)]) :
    ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube k),
      IsSmoothHeegaardSplitting 2 H₁ H₂ ∧
      (Knot.torusKnot 2 3 (by decide)).UnorientedEquivalent k ∧
      IsPrimitiveCurve H₁ k ∧ IsPrimitiveCurve H₂ k ∧ (∀ t s : ℝ, T 0 (t, s) ∈ H₁ ∩ H₂) ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M)
        (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (K' : Knot.Link (𝓡 3) M 1) (q c : ℤ)
        (h : M ≃ₜ LensSpace 5 q),
        IsSurgeryMap (Manifold.sphereOrientation 3) T ![0] ![1] oM g ∧
        K'.carrier = (g '' k.carrierᶜ)ᶜ ∧
        (∃ F : C(I × ℝ, LensSpace 5 q), (∀ t, F (0, t) = h (K' 0 t)) ∧
          (∀ t, F (1, t) = LensSpace.mk 5 q (b (c * t / (5 : ℕ)))) ∧
          ∀ s t, F (s, t + 2 * π) = F (s, t)) ∧
        c ∈ ({1, 2, 3, 4} : Finset ℤ) ∧ 5 ∣ q + c ^ 2 := by
  obtain ⟨U, hUs, hU, -⟩ := exists_isSurfaceTube
    (M := ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩)
    isSmoothHeegaardSplitting_sides bridgeKnot (fun t => (bridgeKnot_mem t).1)
    (fun t => (bridgeKnot_mem t).2) isOpen_univ fun t => mem_univ _
  obtain ⟨M, i₁, -, -, i₂, i₃, oM, hM⟩ := FloerAnalysis.Surgery.exists_isOrientedDehnSurgery_int
    (T := U) hU 0
  obtain ⟨h⟩ := nonempty_homeomorph_lensSpace hUs hM
  have e : ∀ x : ℤ, (fun _ : Fin 1 => x) = ![x] := fun x => funext fun k => by fin_cases k; rfl
  rw [e, e] at hM
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hM
  obtain ⟨K', hK', hexp⟩ := exists_dual_knot_hasExponent hg
  obtain ⟨a, ha, hexp⟩ := hexp (by norm_num) (by norm_num) h
  refine ⟨sideOne, sideTwo, bridgeKnot, U, isSmoothHeegaardSplitting_sides,
    bridgeKnot_isotopicB.equivalent.unorientedEquivalent.symm, isPrimitiveCurve_bridgeKnot_one,
    isPrimitiveCurve_bridgeKnot_two, fun t s => ⟨(hUs t s).1.2 (by simp), (hUs t s).2.2 (by simp)⟩,
    M, i₁, i₂, i₃, oM, g, K', ?_⟩
  have hper : ∀ t, h (K' 0 (t + 2 * π)) = h (K' 0 t) := fun t => congrArg h (K'.periodic 0 t)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_hasExponent
  -- the exponent is prime to `5`
  have ha5 : ¬ (5 : ℤ) ∣ a := fun hd => by
    have := ha.isUnit_of_dvd' (dvd_refl _) hd
    norm_num [Int.isUnit_iff] at this
  obtain ⟨c, hc, hca, hdvd⟩ | ⟨c, hc, hca, hdvd⟩ :
      (∃ c ∈ ({1, 2, 3, 4} : Finset ℤ), c ≡ 4 * a [ZMOD (5 : ℕ)] ∧ (5 : ℤ) ∣ 4 + c ^ 2) ∨
        ∃ c ∈ ({1, 2, 3, 4} : Finset ℤ), c ≡ 1 * a [ZMOD (5 : ℕ)] ∧ (5 : ℤ) ∣ 1 + c ^ 2 := by
    simp only [Int.ModEq, Nat.cast_ofNat]
    obtain h1 | h1 | h1 | h1 : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    · exact .inl ⟨4, by decide, by omega, by decide⟩
    · exact .inr ⟨2, by decide, by omega, by decide⟩
    · exact .inr ⟨3, by decide, by omega, by decide⟩
    · exact .inl ⟨1, by decide, by omega, by decide⟩
  · exact ⟨4, c, h, hg, hK', exists_homotopy_core hb (by norm_num) hper hexp hca, hc, hdvd⟩
  · exact ⟨1, c, h.trans φ, hg, hK', exists_homotopy_core hb (by norm_num)
      (fun t => congrArg φ (hper t)) (hφ hexp) hca, hc, hdvd⟩

end FurtherTheorems.BergeKnots
