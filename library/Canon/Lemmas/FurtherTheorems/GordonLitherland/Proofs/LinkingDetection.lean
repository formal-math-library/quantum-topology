/-
Linking numbers detect the first homology of a spanning surface that need not be connected.
-/
import Canon.Bridge.Proofs.GordonLitherland.LinkingNondegenerate
import Canon.Lemmas.FurtherTheorems.GordonLitherland.CircleLifts
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.Form

/-!
# Linking detects the first homology of a spanning surface

The linking number with a closed curve off a spanning surface is a homomorphism of the first
homology of the surface, connected or not, to `ℤ`, and a class on which all of them vanish is zero.
For a connected surface this is duality.  In general the sum of the solid angles of the loops
carrying such a class has a real lift off the surface; over a union of two pieces the solid angles
of the loops of either piece have one too.

## Main results

* `FurtherTheorems.GordonLitherland.exists_linkingHom`: the homomorphisms and the detection.
-/

open scoped Manifold ContDiff
open Set AddCircle Knot Knot.GordonLitherland AlgebraicTopology SingularHomology
open Knot.IsGordonLitherlandForm (curveClass)

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {ι : Type} [Fintype ι]

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

/-- The increase of the sum of the solid angles of loops of `F` round a closed curve off `F` is
given by their linking numbers with the curve. -/
theorem liftIncrease_sum_solidAngleAt {a : ι → ℝ → E3} (ha : ∀ i, IsLoopIn F (a i)) (k : ι → ℤ)
    {z : ℝ → E3} (hz : IsLoopIn Fᶜ z) :
    liftIncrease (fun t => ∑ i, k i • solidAngleAt (a i) (z t)) 0 (2 * Real.pi) =
      4 * Real.pi * (∑ i, k i * curveLinkingNumber (a i) z : ℤ) := by
  have hc : ∀ i, ContinuousOn (fun t => solidAngleAt (a i) (z t)) (uIcc 0 (2 * Real.pi)) :=
    fun i => (continuousOn_solidAngleAt ((ha i).contDiff.of_le (by simp)) (ha i).periodic).comp
      hz.contDiff.continuous.continuousOn fun t _ ⟨s, hs⟩ => hz.mem t (hs ▸ (ha i).mem s)
  rw [liftIncrease_finsetSum (Φ := fun i t => k i • solidAngleAt (a i) (z t)) _
    fun i _ => (hc i).const_smul (k i)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [liftIncrease_zsmul _ (hc i), ← mul_curveLinkingNumber_eq_liftIncrease (F := Fᶜ)
    ((ha i).contDiff.of_le (by simp)) (ha i).periodic (fun t h => h ((ha i).mem t))
    (hz.contDiff.of_le (by simp)) hz.periodic hz.mem, curveLinkingNumber_symm
    ((ha i).contDiff.of_le (by simp)) (hz.contDiff.of_le (by simp))
    fun s t h => hz.mem t (h ▸ (ha i).mem s)]
  ring

/-- Loops of a connected spanning surface whose solid angles have a sum with a real lift off the
surface have homology class zero in total. -/
theorem sum_smul_curveClass_eq_zero_of_isConnected (hn : 0 < n) (hF : L.IsSpanningSurface F)
    (hC : IsConnected F) {a : ι → C(Circle, F)} (k : ι → ℤ)
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3)) {f : E3 → ℝ}
    (hf : ContinuousOn f Fᶜ) (h : ∀ x ∈ Fᶜ, (f x : AddCircle (4 * Real.pi)) =
      ∑ i, k i • solidAngleAt (fun t => (a i (Circle.exp t) : E3)) x) :
    ∑ i, k i • curveClass (a i) = 0 := by
  have := hF.pathConnectedSpace hC
  let x₀ : F := ⟨_, hC.nonempty.some_mem⟩
  choose g hg using fun i => FundamentalGroup.exists_representsLoop x₀ (a i)
  suffices hv : ∑ i, k i • Additive.ofMul (Abelianization.of (g i)) = 0 by
    have h0 := congrArg (baseEquiv x₀) hv
    simpa only [map_sum, map_zsmul, map_zero, baseEquiv_apply (hg _)] using h0
  refine hF.eq_zero_of_windingHom_solidAngleAt hC hn _ fun z hz hzp hzF u hu => ?_
  have hzl : IsLoopIn Fᶜ z := ⟨hz, hzp, hzF⟩
  have h1 := liftIncrease_sum_solidAngleAt (fun i => isLoopIn_circleMap (ha i)) k hzl
  rw [liftIncrease_comp_eq (c := 0) (B := Fᶜ) (γ := z)
    (Ω := fun x => ∑ i, k i • solidAngleAt (fun t => (a i (Circle.exp t) : E3)) x) hf
    (fun x hx => by rw [h x hx, add_zero]) hz.continuous.continuousOn fun t _ => hzF t,
    ← zero_add (2 * Real.pi), hzp, sub_self, eq_comm, mul_eq_zero_iff_left (by positivity)] at h1
  rw [map_sum, ← Int.cast_eq_zero (α := ℝ), ← h1]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [curveLinkingNumber_eq_windingHom (hz.of_le (by simp)) hzp hzF (hg i)
    ((ha i).of_le (by simp)), map_zsmul, smul_eq_mul]
  exact congrArg (fun w => k i * FundamentalGroup.addCircleWindingHom x₀ w _)
    (ContinuousMap.ext hu)

/-- The sum of the solid angles of loops of a set is continuous off the set. -/
theorem continuousOn_sum_solidAngleAt {a : ι → ℝ → E3} (ha : ∀ i, IsLoopIn F (a i)) (k : ι → ℤ) :
    ContinuousOn (fun x => ∑ i, k i • solidAngleAt (a i) x) Fᶜ :=
  continuousOn_finsetSum _ fun i _ => ((continuousOn_solidAngleAt ((ha i).contDiff.of_le (by simp))
    (ha i).periodic).mono fun x (hx : x ∉ F) ⟨t, ht⟩ => hx (ht ▸ (ha i).mem t)).const_smul (k i)

/-- **Solid angles with a real lift.**  Loops of a spanning surface whose solid angles have a sum
with a real lift off the surface have homology class zero in total. -/
theorem sum_smul_curveClass_eq_zero (hF : L.IsSpanningSurface F) (a : ι → C(Circle, F)) (k : ι → ℤ)
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3)) (f : E3 → ℝ)
    (hf : ContinuousOn f Fᶜ) (h : ∀ x ∈ Fᶜ, (f x : AddCircle (4 * Real.pi)) =
      ∑ i, k i • solidAngleAt (fun t => (a i (Circle.exp t) : E3)) x) :
    ∑ i, k i • curveClass (a i) = 0 := by
  classical
  refine induction_pieces (P := fun F _ => ∀ (ι : Type) [Fintype ι] (a : ι → C(Circle, F))
    (k : ι → ℤ), (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3)) → ∀ f : E3 → ℝ,
      ContinuousOn f Fᶜ → (∀ x ∈ Fᶜ, (f x : AddCircle (4 * Real.pi)) =
        ∑ i, k i • solidAngleAt (fun t => (a i (Circle.exp t) : E3)) x) →
          ∑ i, k i • curveClass (a i) = 0) ?_ ?_ ?_ hF ι a k ha f hf h
  · exact fun ι _ a k _ _ _ _ => Finset.sum_eq_zero fun i _ => (a i 1).2.elim
  · exact fun hn hF hC ι _ a k ha f hf h =>
      sum_smul_curveClass_eq_zero_of_isConnected hn hF hC k ha hf h
  · intro n L A B hA hB hAB hF PA PB ι _ a k ha f hf h
    have hside : ∀ i, (∀ z, (a i z : E3) ∈ A) ∨ ∀ z, (a i z : E3) ∈ B := fun i => by
      have hc : Continuous fun z => (a i z : E3) := continuous_subtype_val.comp (a i).continuous
      exact (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hc) A B hA hB
        (range_subset_iff.2 fun z => (a i z).2) (by rw [hAB.inter_eq, inter_empty])).imp
          range_subset_iff.1 range_subset_iff.1
    let p : ι → Prop := fun i => ∀ z, (a i z : E3) ∈ A
    let aA : Subtype p → C(Circle, A) := fun i => ⟨fun z => ⟨a i z, i.2 z⟩,
      (continuous_subtype_val.comp (a i).continuous).subtype_mk _⟩
    let aB : {i // ¬p i} → C(Circle, B) := fun i =>
      ⟨fun z => ⟨a i z, (hside i).resolve_left i.2 z⟩,
        (continuous_subtype_val.comp (a i).continuous).subtype_mk _⟩
    have hsum : ∀ x ∈ (A ∪ B)ᶜ, (f x : AddCircle (4 * Real.pi)) =
        ∑ i : Subtype p, k i • solidAngleAt (fun t => (aA i (Circle.exp t) : E3)) x +
          ∑ i : {i // ¬p i}, k i • solidAngleAt (fun t => (aB i (Circle.exp t) : E3)) x :=
      fun x hx => (h x hx).trans (Fintype.sum_subtype_add_sum_subtype p fun i =>
        k i • solidAngleAt (fun t => (a i (Circle.exp t) : E3)) x).symm
    have hcA := continuousOn_sum_solidAngleAt (fun i => isLoopIn_circleMap (a := aA i) (ha i))
      fun i => k i
    have hcB := continuousOn_sum_solidAngleAt (fun i => isLoopIn_circleMap (a := aB i) (ha i))
      fun i => k i
    obtain ⟨g, hg, hgA⟩ := exists_continuousOn_lift_of_add hA hB hAB hcA hcB hf hsum
    obtain ⟨g', hg', hgB⟩ := exists_continuousOn_lift_of_add hB hA hAB.symm hcB hcA
      (union_comm A B ▸ hf) fun x hx => (hsum x (union_comm A B ▸ hx)).trans (add_comm _ _)
    let jA : C(A, ↥(A ∪ B)) := ⟨_, continuous_inclusion subset_union_left⟩
    let jB : C(B, ↥(A ∪ B)) := ⟨_, continuous_inclusion subset_union_right⟩
    have h1 := congrArg (integralH1.map jA) (PA _ aA (fun i => k i) (fun i => ha i) g hg hgA)
    have h2 := congrArg (integralH1.map jB) (PB _ aB (fun i => k i) (fun i => ha i) g' hg' hgB)
    simp only [map_sum, map_zsmul, map_curveClass, map_zero] at h1 h2
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)

/-- **Linking detects homology.**  The linking numbers of the loops of a spanning surface with a
closed curve off the surface are the values of a homomorphism of the first homology, and a class
that is killed by all these homomorphisms is zero. -/
theorem exists_linkingHom (hF : L.IsSpanningSurface F) :
    ∃ lk : (ℝ → E3) → integralH1 F →ₗ[ℤ] ℤ,
      (∀ z, IsLoopIn Fᶜ z → ∀ a : C(Circle, F),
        ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : E3)) →
          lk z (curveClass a) = curveLinkingNumber (fun t => (a (Circle.exp t) : E3)) z) ∧
      ∀ x, (∀ z, IsLoopIn Fᶜ z → lk z x = 0) → x = 0 := by
  have hlk : ∀ z, IsLoopIn Fᶜ z → ∃ W : integralH1 F →ₗ[ℤ] ℤ, ∀ a : C(Circle, F),
      ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : E3)) →
        W (curveClass a) = curveLinkingNumber (fun t => (a (Circle.exp t) : E3)) z := fun z hz => by
    obtain ⟨W, hW⟩ := exists_windingHom (⟨fun q : F => solidAngleAt z q, (continuousOn_solidAngleAt
      (hz.contDiff.of_le (by simp)) hz.periodic).comp_continuous continuous_subtype_val
        fun q ⟨t, ht⟩ => hz.mem t (ht ▸ q.2)⟩ : C(F, AddCircle (4 * Real.pi)))
    refine ⟨W, fun a ha => ?_⟩
    have h := (mul_curveLinkingNumber_eq_liftIncrease (hz.contDiff.of_le (by simp)) hz.periodic
      hz.mem (ha.of_le (by simp)) (isLoopIn_circleMap ha).periodic fun _ => (a _).2).trans (hW a)
    rw [mul_comm] at h
    exact_mod_cast (mul_right_cancel₀ (by positivity) h).symm
  choose! lk hlk using hlk
  refine ⟨lk, hlk, fun x hx => ?_⟩
  obtain ⟨r, v, a, ha, -, hv⟩ := exists_loop_basis hF
  rw [← v.sum_repr x]
  simp only [hv]
  have hl := fun i => isLoopIn_circleMap (ha i)
  obtain ⟨f, hf, hfa⟩ := exists_continuousOn_lift_of_isOpen hF.1.isClosed.isOpen_compl
    (continuousOn_sum_solidAngleAt hl fun i => v.repr x i) fun z hz hzp hzF => by
      have hx0 := hx z ⟨hz, hzp, hzF⟩
      rw [← v.sum_repr x] at hx0
      simp only [map_sum, map_smul, hv, hlk z ⟨hz, hzp, hzF⟩ _ (ha _), smul_eq_mul] at hx0
      rw [liftIncrease_sum_solidAngleAt hl _ ⟨hz, hzp, hzF⟩, hx0, Int.cast_zero, mul_zero]
  exact (Finset.sum_congr rfl fun i _ => int_smul_eq_zsmul _ _ _).trans
    (sum_smul_curveClass_eq_zero hF a _ ha f hf hfa)

end FurtherTheorems.GordonLitherland
