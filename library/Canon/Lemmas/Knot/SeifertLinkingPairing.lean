/-
The linking number of a curve of a surface with a fixed loop off the surface is additive.
-/
import Canon.Lemmas.Knot.SeifertPushOffHoms
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# The linking pairing of a surface with the loops off it

Let `F` be a compact subset of `ℝ³`, thought of as a surface, and let `C` be a subset of `F`.
An element `γ` of the fundamental group of the complement `Knot.cutOpen F C` of `F` pairs with
the closed curves of `F` by the linking number.  This file shows that the pairing is additive in
the class of the curve in the first homology of `F`.

## Main results

* `Knot.exists_smooth_representsLoop`: every element of the fundamental group of the complement
  of `F` represents a smooth closed curve off `F`.
* `Knot.exists_addMonoidHom_toAdd_linkingHom`: for an element `γ` of the fundamental group of
  the complement there is an additive map on the abelianised fundamental group of `F` whose value
  on the class of every continuously differentiable closed curve `a` of `F` is the linking number
  of `a` with `γ`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- Every element of the fundamental group of the complement of a compact set `F` of `ℝ³`
represents a smooth closed curve off `F`: a loop off `F` stays at a positive distance from `F`,
its mollification by a narrow bump is a smooth closed curve within that distance of it, and the
straight homotopy between the two misses `F`. -/
theorem exists_smooth_representsLoop (hF : IsCompact F) (hCF : C ⊆ F) {u₀ : ↥(cutOpen F C)}
    (γ : FundamentalGroup ↥(cutOpen F C) u₀) :
    ∃ c : C(Circle, ↥(cutOpen F C)), FundamentalGroup.RepresentsLoop γ c ∧
      ContDiff ℝ ∞ fun t : ℝ => ((c (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨c₀, hc₀⟩ := FundamentalGroup.exists_representsLoop_self γ
  -- the loop as a closed curve of `ℝ³`
  set q₀ : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => ((c₀ z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)),
      continuous_subtype_val.comp (continuous_subtype_val.comp c₀.continuous)⟩ with hq₀
  set q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => q₀ (Circle.exp t) with hq
  have hqc : Continuous q := q₀.continuous.comp Circle.exp.continuous
  have hqp : Function.Periodic q (2 * Real.pi) := fun t => by
    simp only [hq, Circle.periodic_exp t]
  -- a neighbourhood of the loop that misses `F`
  have hsub : range q₀ ⊆ Fᶜ := by
    rintro _ ⟨z, rfl⟩
    exact (c₀ z).2
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_range q₀.continuous).exists_thickening_subset_open
    hF.isClosed.isOpen_compl hsub
  have hoff : ∀ (z : Circle) (y : EuclideanSpace ℝ (Fin 3)), ‖y - q₀ z‖ < δ → y ∉ F := by
    intro z y hy
    refine hthick (mem_thickening_iff.2 ⟨q₀ z, mem_range_self z, ?_⟩)
    rwa [dist_eq_norm]
  -- the mollified curve
  obtain ⟨η, hη, hunif⟩ := exists_forall_norm_sub_le_of_periodic hqc hqp (half_pos hδ)
  let φ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  have hnear : ∀ t, ‖mollify φ q t - q t‖ ≤ δ / 2 := fun t =>
    norm_mollify_sub_le φ hqc fun y hy => hunif t y hy
  obtain ⟨κ, hκ⟩ := exists_circleMap_of_periodic (contDiff_mollify φ hqc).continuous
    (periodic_mollify φ hqp)
  have hκnear : ∀ z : Circle, ‖κ z - q₀ z‖ ≤ δ / 2 := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hκ t]
    exact hnear t
  have hκF : ∀ z, κ z ∉ F := fun z => hoff z _ (lt_of_le_of_lt (hκnear z) (half_lt_self hδ))
  -- the straight homotopy
  have hH : ∀ x : unitInterval × Circle,
      (1 - (x.1 : ℝ)) • q₀ x.2 + (x.1 : ℝ) • κ x.2 ∉ F := by
    rintro ⟨s, z⟩
    refine hoff z _ ?_
    have e : (1 - (s : ℝ)) • q₀ z + (s : ℝ) • κ z - q₀ z = (s : ℝ) • (κ z - q₀ z) := by
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    calc (s : ℝ) * ‖κ z - q₀ z‖ ≤ 1 * (δ / 2) :=
          mul_le_mul s.2.2 (hκnear z) (norm_nonneg _) zero_le_one
      _ < δ := by linarith
  have hhom : c₀.Homotopic (toCutOpen hCF κ hκF) := by
    refine ⟨⟨toCutOpen hCF ⟨fun x : unitInterval × Circle =>
      (1 - (x.1 : ℝ)) • q₀ x.2 + (x.1 : ℝ) • κ x.2, by fun_prop⟩ hH, fun z => ?_, fun z => ?_⟩⟩
    · refine Subtype.ext (Subtype.ext ?_)
      simp [hq₀]
    · refine Subtype.ext (Subtype.ext ?_)
      simp
  refine ⟨toCutOpen hCF κ hκF, hc₀.of_homotopic hhom, ?_⟩
  have e : (fun t : ℝ => ((toCutOpen hCF κ hκF (Circle.exp t) : ↥(Cᶜ)) :
      EuclideanSpace ℝ (Fin 3))) = mollify φ q := funext fun t => hκ t
  rw [e]
  exact contDiff_mollify φ hqc

/-- **The linking pairing is additive in the curve of the surface.**  Let `F` be a compact subset
of `ℝ³`, `C` a subset of `F`, and `γ` an element of the fundamental group of the complement of
`F`.  There is an additive map `Ψ` from the abelianised fundamental group of `F` to the integers
such that, for every continuously differentiable closed curve `a` of `F` and every element `h`
of the fundamental group of `F` representing `a`, the value of `Ψ` on the class of `h` is the
linking number of `a` with `γ`: the value on `γ` of the linking homomorphism of `a`. -/
theorem exists_addMonoidHom_toAdd_linkingHom (hF : IsCompact F) (hCF : C ⊆ F) (x₀ : F)
    (u₀ : ↥(cutOpen F C)) (γ : FundamentalGroup ↥(cutOpen F C) u₀) :
    ∃ Ψ : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ,
      ∀ (a : C(Circle, F))
        (hK1 : ContDiff ℝ 1 fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (hKp : Function.Periodic
          (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi))
        (hKF : ∀ t : ℝ, (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) ∈ F)
        (h : FundamentalGroup F x₀), FundamentalGroup.RepresentsLoop h a →
        Ψ (Additive.ofMul (Abelianization.of h)) =
          Multiplicative.toAdd (linkingHom hK1 hKp (cutOpenToCompl C hKF u₀)
            (FundamentalGroup.map (cutOpenToCompl C hKF) u₀ γ)) := by
  obtain ⟨c, hc, hcsm⟩ := exists_smooth_representsLoop hF hCF γ
  -- the smooth loop as a closed curve missing `F`
  set K' : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => ((c (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) with hK'
  have hK'1 : ContDiff ℝ 1 K' := hcsm.of_le (by simp)
  have hK'p : Function.Periodic K' (2 * Real.pi) := fun t => by
    simp only [hK', Circle.periodic_exp t]
  have hK'F : ∀ t, K' t ∉ F := fun t => (c (Circle.exp t)).2
  -- the inclusion of `F` in the complement of the loop
  let ι : C(↥F, ↥(Set.range K')ᶜ) :=
    ⟨fun p => ⟨(p : EuclideanSpace ℝ (Fin 3)), fun ⟨t, ht⟩ => hK'F t (ht ▸ p.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
  refine ⟨MonoidHom.toAdditiveLeft (Abelianization.lift
    ((linkingHom hK'1 hK'p (ι x₀)).comp (FundamentalGroup.map ι x₀))), ?_⟩
  intro a hK1 hKp hKF h hh
  have h1 := toAdd_linkingHom_mul_of_representsLoop hK'1 hK'p (hh.map ι) hK1
  have h2 := toAdd_linkingHom_mul_of_representsLoop hK1 hKp (hc.map (cutOpenToCompl C hKF)) hK'1
  have hsymm := linkingIntegral_symm hK'1 hK1 fun s t he => hK'F s (he ▸ hKF t)
  have h4 : (4 * Real.pi) ≠ 0 := by positivity
  have hval : ((Multiplicative.toAdd (linkingHom hK'1 hK'p (ι x₀)
      (FundamentalGroup.map ι x₀ h)) : ℤ) : ℝ) =
      ((Multiplicative.toAdd (linkingHom hK1 hKp (cutOpenToCompl C hKF u₀)
        (FundamentalGroup.map (cutOpenToCompl C hKF) u₀ γ)) : ℤ) : ℝ) :=
    mul_right_cancel₀ h4 (h1.trans (hsymm.trans h2.symm))
  exact_mod_cast hval

end Knot
