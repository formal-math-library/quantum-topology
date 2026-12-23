/-
Odd closed curves on maps to the circle.
-/
import Canon.Clasper.FramedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces

/-!
# The parity of a closed curve

A closed curve is odd on a map to the circle if the sum of the degrees on its components is odd.
This is kept by local diffeomorphisms and when an even curve is added.

## Main results

* `InstantonKnot.isOdd_of_isTransverseCurve`: curves that cross a fibre an odd number of times.
* `InstantonKnot.exists_isCircles_newCore`: the new core of a surgery is a smooth circle.
-/

open scoped Manifold ContDiff
open Set Function Topology Clasper InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {w : Set M} {v v' : Set N}
  {θ : M → ℂ} {E : N → ℂ} {f : M → N} {n : ℕ}

/-- A closed curve which is odd on a map to the circle stays so when an even one is added. -/
theorem IsOdd.union (h : IsOdd v E) {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {m : Fin n → ℤ}
    (hc : IsCircles v' c)
    (hm : ∀ k, HasDegree E (fun t => c k (Circle.exp (2 * Real.pi * t))) (m k))
    (he : Even (∑ k, m k)) (hd : Disjoint v v') : IsOdd (v ∪ v') E := by
  obtain ⟨n₁, c₁, m₁, h1, h2, h3⟩ := h
  refine ⟨n₁ + n, Fin.append c₁ c, Fin.append m₁ m, h1.union hc hd, fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa only [Fin.append_left] using h2 k
    | right k => simpa only [Fin.append_right] using hm k
  · simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using h3.add_even he

variable [T2Space N]

/-- A closed curve which crosses a fibre transversely, an odd number of times, is odd on the map. -/
theorem isOdd_of_isTransverseCurve (hE : IsCircleMap E) (h : IsTransverseCurve (𝓡 3) E v)
    (ho : Odd (v ∩ {y | E y = 1}).ncard) : IsOdd v E := by
  obtain ⟨n, c, h1, h2, h3, h4⟩ := id h
  have hc : IsCircles v c := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
  choose m hm using fun k => exists_hasDegree_circle hE (c k)
  exact ⟨n, c, m, hc, hm, (hc.odd_ncard_iff hE h hm).1 ho⟩

/-- An odd closed curve stays odd under a local diffeomorphism that keeps the map to the circle, up
to a turn. -/
theorem IsOdd.image (h : IsOdd w θ) (hf : ∀ y ∈ w, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y)
    (hi : InjOn f w) {z : Circle} (hE : ∀ y ∈ w, E (f y) = z * θ y) : IsOdd (f '' w) E := by
  obtain ⟨n, c, m, hc, hm, ho⟩ := h
  obtain ⟨c', hc', h1⟩ := hc.exists_image hf hi
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  refine ⟨n, c', m, h1, fun k => ?_, ho⟩
  obtain ⟨φ, hφ, h2, h3⟩ := hm k
  refine ⟨fun t => φ t + (2 * Real.pi)⁻¹ * a, by fun_prop, fun t => by simp only [h2]; ring,
    fun t => ?_⟩
  simp only [hc', hE _ (hc.mem k _), h3, Circle.coe_exp, ← Complex.exp_add]
  push_cast
  congr 1
  field_simp
  ring

/-- The new core of a surgery is a smooth circle. -/
theorem exists_isCircles_newCore [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {κ : ℝ × ℂ → M}
    {ν : ℝ × ℂ → N} (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν) :
    ∃ c : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯, (∀ s, c (Circle.exp s) = ν (s, 0)) ∧
      IsCircles (range fun s : ℝ => ν (s, 0)) fun _ : Fin 1 => c := by
  have hq : ∀ s : ℝ, (s, (0 : ℂ)) ∈ univ ×ˢ Metric.ball (0 : ℂ) 1 := fun s => by simp
  have hν : ∀ s t : ℝ, ν (s, 0) = ν (t, 0) ↔ Circle.exp s = Circle.exp t := fun s t => by
    rw [h.2.2.2.2.2.2.1 () () _ (hq s) _ (hq t), Circle.ext_iff]
    simp
  have hc : ∀ s, ν (Complex.arg (Circle.exp s), 0) = ν (s, 0) := fun s =>
    (hν _ _).2 (Circle.exp_arg _)
  have hcf : (fun z : Circle => ν (Complex.arg z, 0)) ∘ Circle.exp = fun s => ν (s, 0) := funext hc
  have hνs : ∀ s : ℝ, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ ν (s, 0) := fun s =>
    (h.2.2.2.2.1 ()).contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds (hq s))
  have hcs : ContMDiff (𝓡 1) (𝓡 3) ∞ fun z : Circle => ν (Complex.arg z, 0) := by
    rw [← Manifold.isLocalDiffeomorph_circleExp.contMDiff_comp_iff Circle.exp_surjective, hcf]
    exact fun s => (hνs s).comp s (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  refine ⟨⟨_, hcs⟩, hc, fun _ => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_,
    fun _ t => ?_⟩
  · refine (hcs.continuous.isClosedEmbedding fun z z' e => ?_).isEmbedding
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact (hν _ _).1 e
  · rw [iUnion_const, ← hcf]
    exact Circle.exp_surjective.range_comp _
  · have h0 : HasFDerivAt (fun s : ℝ => (s, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℝ ℂ) t :=
      hasFDerivAt_prodMk_left t 0
    have h1 := ((hνs t).mdifferentiableAt (by simp)).hasMFDerivAt.comp t h0.hasMFDerivAt
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((fun z : Circle => ν (Complex.arg z, 0)) ∘ Circle.exp) t
      (1 : ℝ) ≠ 0
    rw [hcf]
    intro h3
    have h4 := (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (h.2.2.2.2.2.1 () _ (hq t))).injective
      ((congrArg (fun A => A (1 : ℝ)) h1.mfderiv).symm.trans (h3.trans (map_zero _).symm))
    exact one_ne_zero (congrArg Prod.fst h4)

end FurtherProofs.InstantonKnot
