/-
Products of odd tori and the circle as the middles of joins.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartCounts
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.AnnulusCount

/-!
# Rings over odd tori

The product of an odd torus and the circle has one generator of degree zero up to the automorphisms
which are gauge transformations over both halves of the circle.  There is one solution on annuli.

## Main results

* `FurtherProofs.Orbifold.TorusRing.IsOddFrame.isRingSymmetry`: **the middle of joins**.
* `FurtherProofs.Orbifold.TorusRing.exists_isRingSymmetry`: all odd bundles over the torus.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Function
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

open Join

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {N : Type*} [TopologicalSpace N] [ChartedSpace H₀ N]
  [IsManifold I₀ ∞ N] {T₀ : InstantonKnot.MetricFrame I₀ N 2} {φ : ℝ × ℝ → N}
  {G₀ : InstantonKnot.QuaternionBundle T₀} {V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [OrbifoldSpace J S]
  {T : MetricFrame J S 2} {G : QuaternionBundle T} {e : N → S}

/-- The differentials of the annulus are zero. -/
private theorem boundary_eq_zero {r : Empty ⊕ (Unit ⊕ Unit) → ℕ} {r' : Empty ⊕ Empty → ℕ}
    (d : OrbitEntries ringSymmetries noSymmetries) : OrbitEntries.boundary r r' d = 0 := by
  have h1 (i) : (ringSymmetries i).differential = 0 := by
    rcases i with ⟨⟨⟩⟩ | _ | _ <;> exact differential_symmetry
  funext s t
  show d.differentialRight r s t + d.differentialLeft r' s t = 0
  simp [OrbitEntries.differentialRight, OrbitEntries.differentialLeft, signedSum, h1]

/-- **The product of an odd torus and the circle** is the middle of joins. -/
theorem IsOddFrame.isRingSymmetry (h : IsOddFrame G₀ φ V)
    (hW : G.toMetricBundle.IsWindow G₀.toMetricBundle e) (he : Surjective e)
    (hS : (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover J S)) = univ) :
    IsRingSymmetry G (fun _ : Unit => symmetry) (fun _ => ringMap (e ∘ φ)) fun _ => fibreMap V where
  isRing := h.isRing hW he hS
  group_eq _ := group_symmetry
  nonempty _ := inferInstanceAs (Nonempty symmetry.Orbit)
  subsingleton _ := inferInstanceAs (Subsingleton symmetry.Orbit)
  degree_eq _ := degree_symmetry
  isFormNear _ p := h.isFormNear hW hS p
  annulus {A a R} hA {w} hw {r r' c} hc κ := by
    obtain ⟨b, R', h1, h2⟩ := h.exists_isPart_annulus hW he hS
    obtain ⟨w', hw'⟩ := h1.exists_orientingForm (S := ringSymmetries) (S' := noSymmetries)
      isOrientingForm_areaForm (hw.isFormNear_incoming hA) (hw.isFormNear_outgoing hA)
    obtain ⟨c', hc', h3⟩ := exists_isOrbitCount_annulus h1.isPositive h1.source_eq h2 hw' hc.1
      (r' := r')
    obtain ⟨d, hd⟩ := hA.sub_mem_range_boundary h1 isOrientingForm_areaForm hw hw' hc hc'
    rw [boundary_eq_zero] at hd
    rw [← sub_eq_zero.1 hd.symm]
    exact h3 _ _

private theorem exp_two_pi_eq_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ m : ℤ, t = s + m := by
  rw [eq_comm, Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => mul_left_cancel₀ Real.two_pi_pos.ne' ?_, fun h => ?_⟩
  · rw [h]
    ring
  · rw [h]
    ring

/-- The covering of the torus by the plane. -/
private theorem isTorusMap_exp : IsTorusMap ((𝓡 1).prod (𝓡 1))
    fun z : ℝ × ℝ => (Circle.exp (2 * π * z.1), Circle.exp (2 * π * z.2)) where
  surjective := by
    have h : Surjective fun t : ℝ => Circle.exp (2 * π * t) :=
      Circle.exp_surjective.comp (mul_left_surjective₀ Real.two_pi_pos.ne')
    exact h.prodMap h
  isLocalDiffeomorph := by
    have h := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne'
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h.prodMap h
  eq_iff {z w} := by
    rw [Prod.ext_iff, exp_two_pi_eq_iff, exp_two_pi_eq_iff]
    exact ⟨fun ⟨⟨m, hm⟩, n, hn⟩ => ⟨m, n, Prod.ext hm hn⟩,
      fun ⟨m, n, h⟩ => ⟨⟨m, congrArg Prod.fst h⟩, n, congrArg Prod.snd h⟩⟩

attribute [local instance] plainSpace in
/-- **The product of the torus and the circle** with any odd bundle is the middle of joins. -/
theorem exists_isRingSymmetry
    {T : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
    {G : InstantonKnot.QuaternionBundle T}
    (hG : G.IsOddTorus fun z => (Circle.exp (2 * π * z.1), Circle.exp (2 * π * z.2))) :
    ∃ k n, IsRingSymmetry (plainQuaternions G) (fun _ : Unit => symmetry) k n := by
  obtain ⟨ψ, V, h⟩ := isTorusMap_exp.exists_isOddFrame hG
  have h1 := isPlain_plainBundle G.toMetricBundle
  exact ⟨_, _, h.isRingSymmetry (h1.isWindow (F := (plainQuaternions G).toMetricBundle)
    (plainQuaternions G).toMetricBundle.isIdentification_refl rfl)
      surjective_id h1.regular_eq⟩

end FurtherProofs.Orbifold.TorusRing
