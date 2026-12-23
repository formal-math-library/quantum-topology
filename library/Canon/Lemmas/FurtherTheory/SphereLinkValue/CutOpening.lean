import Canon.Lemmas.FurtherTheory.SphereLinkValue.OpenedWord
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Knot.FramingRealisation
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardCap.Ambient
import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedTangles
import Canon.Lyubashenko.SphereLink
import Canon.Lemmas.Tangle.SkeletonLink

/-!
# Every framed link of the sphere has a cut

A closed tangle is a composite of elementary ones, each of which is opened; pairs of ends are then
closed again until the strings join the two ends of each pair that is left.

## Main results

* `FurtherTheory.exists_isCut_cutCups_comp`: every closed tangle is cut open.
* `FurtherTheory.exists_presentsSphereLink_isCutTangle`: every framed link of the sphere is
  presented by a framed link of space that has a cut.
-/

open Lyubashenko CategoryTheory MonoidalCategory TangleB Metric
open scoped Manifold

namespace FurtherTheory

/-- The little arcs under all pairs but one, and the arc under that pair. -/
theorem comp_closeAt_eq_cutCups : ∀ {i m : ℕ}, i ≤ m → ∀ {D : FramedHom [] (cutWord m)},
    D = cutCups m → FramedHom.stacking.comp D (closeAt i m) = cutCups (m + 1)
  | 0, _, _, _, hD => comp_closeAt_of_eq_cutCups hD
  | i + 1, m + 1, hi, D, hD => by
    obtain ⟨D', hD'⟩ : ∃ D' : FramedHom [] (cutWord m), D' = cutCups m := ⟨_, rfl⟩
    have e : D = FramedHom.stacking.tensor (u := []) (FramedHom.cup false) D' := by
      rw [hD, hD']
      exact (Category.id_comp _)
    have e' : cutCups (m + 2) = FramedHom.stacking.tensor (FramedHom.cup false) (cutCups (m + 1)) :=
      Category.id_comp _
    rw [e, e']
    exact (FramedHom.stacking.tensor_comp (u := []) (v := [false, true]) (x := [])
      _ _ _ _).symm.trans (congrArg₂ _ (FramedHom.stacking.comp_strands (v := [false, true]) _)
        (comp_closeAt_eq_cutCups (Nat.le_of_succ_le_succ hi) hD'))

/-- Closing pairs of ends does not change the tangle that is closed at all pairs. -/
theorem Closes.comp_eq {v : List Bool} {S T : Opened v} (h : Closes S T) :
    FramedHom.stacking.comp (v := cutWord S.1) (cutCups S.1) S.2 =
      FramedHom.stacking.comp (v := cutWord T.1) (cutCups T.1) T.2 := by
  induction h with
  | refl => rfl
  | @step m i S T hi h ih =>
    rw [← ih]
    obtain ⟨D, hD⟩ : ∃ D : FramedHom [] (cutWord m), D = cutCups m := ⟨_, rfl⟩
    have e := comp_closeAt_eq_cutCups hi hD
    refine (congrArg (FramedHom.stacking.comp (v := cutWord (m + 1)) · S) e.symm).trans ?_
    rw [FramedHom.stacking.comp_assoc]
    exact congrArg (FramedHom.stacking.comp (v := cutWord m) · _) hD

/-- A tangle without closed components is closed at some of its pairs, without making closed
components, until its strings join the two ends of each pair that is left. -/
theorem exists_isCut_comp_eq : ∀ {n : ℕ} {T : FramedHom (cutWord n) []}, T.NoCircles →
    ∃ (m : ℕ) (f : FramedHom (cutWord m) []), IsCut f ∧
      FramedHom.stacking.comp (v := cutWord m) (cutCups m) f =
        FramedHom.stacking.comp (v := cutWord n) (cutCups n) T
  | 0, T, h => ⟨0, T, isCut_iff.2 ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl⟩
  | n + 1, T, h => by
    by_cases hT : ∀ i < n + 1, IsLoop T i
    · exact ⟨_, T, isCut_iff.2 ⟨h, hT⟩, rfl⟩
    · push Not at hT
      obtain ⟨i, hi, h'⟩ := hT
      have hi' := Nat.le_of_lt_succ hi
      obtain ⟨m, f, hf, e⟩ := exists_isCut_comp_eq ((noCircles_closeAt_comp_iff h hi').2 h')
      exact ⟨m, f, hf, e.trans (Closes.comp_eq (.step (S := T) hi' (.refl _))).symm⟩

/-- **Every closed tangle is cut open** to a tangle whose strings join the two ends of each pair. -/
theorem exists_isCut_cutCups_comp (g : FramedHom [] []) :
    ∃ (m : ℕ) (f : FramedHom (cutWord m) []), IsCut f ∧
      FramedHom.stacking.comp (v := cutWord m) (cutCups m) f = g := by
  obtain ⟨W, hW, rfl⟩ := FramedHom.stacking.exists_wordClass_eq g
  obtain ⟨m, f, hf, e⟩ := exists_isCut_comp_eq (noCircles_feed W hW (S := ⟨0, FramedHom.strands []⟩)
    (noCircles_strands []))
  refine ⟨m, f, hf, e.trans ((closes_feed W hW ⟨0, FramedHom.strands []⟩).comp_eq.trans ?_)⟩
  exact (FramedHom.stacking.strands_comp _).trans (FramedHom.stacking.strands_comp _)

/-- **The closed curves of every framed tangle without arcs have a cut**, in some numbering. -/
theorem exists_isCutTangle_reindex {n : ℕ} (P : FramedTangleB 0 n) :
    ∃ (σ : Equiv.Perm (Fin n)) (f : FT.of (cutWord n) ⟶ FT.of []),
      IsCutTangle f (P.circleFramedLink.reindex σ) := by
  have hl := length_topWord_add_length_botWord P.toTangleB
  have hP : P.HasEnds [] [] := ⟨List.eq_nil_of_length_eq_zero (by omega),
    List.eq_nil_of_length_eq_zero (by omega)⟩
  obtain ⟨m, f, hf, e⟩ := exists_isCut_cutCups_comp (FramedHom.mk P hP)
  obtain ⟨L, hn, hA, a, b, c, d, S, T, P', hS, hT, hP', hE, -⟩ :=
    exists_isCutTangle_of_admits (f := f) hf.1 hf.2
  have h := FramedHom.stacking.isClassOf_comp hS hT hP'
  rw [e] at h
  obtain ⟨-, rfl⟩ := h.components (FramedHom.isClassOf_mk P hP)
  obtain ⟨σ, hσ⟩ := Knot.FramedLink.equivalent_iff.1
    (h.freeEndIsotopic (FramedHom.isClassOf_mk P hP)).equivalent_circleFramedLink
  have h' := hσ.reindex σ⁻¹
  rw [Knot.FramedLink.reindex_reindex, mul_inv_cancel, Knot.FramedLink.reindex_one] at h'
  exact ⟨σ⁻¹, f, hn, hA, a, b, c, d, S, T, P', hS, hT, hP', hE, h'⟩

/-- **Every framed link of the sphere is presented by a framed link of space that has a cut.** -/
theorem exists_presentsSphereLink_isCutTangle {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) n) (f : FT.of (cutWord n) ⟶ FT.of []),
      K.PresentsSphereLink L ∧ IsCutTangle f K := by
  obtain ⟨k₀, h₀⟩ := Knot.Link.exists_isotopic_toSphere L.toLink
  obtain ⟨R, hR, hb⟩ := k₀.exists_forall_norm_le
  have hc : 0 < (4 * R)⁻¹ := by positivity
  obtain ⟨k₁, h₁, e₁⟩ := Knot.Link.exists_isotopic_smul k₀ hc
  obtain ⟨k₂, h₂, e₂⟩ := Knot.Link.exists_isotopic_translate k₁ !₂[-(1 / 2), 0, -(1 / 2)]
  obtain ⟨K', rfl, -, hK'⟩ := Knot.FramedLink.exists_toLink_eq_isSelfLinkingNumber k₂ L.framing
  have hbox : ∀ j t, (affineImage K' tripleOfEuclid 0).toFun j t ∈ TangleB.openBox 1 1 := by
    intro j t
    have h : ∀ i : Fin 3, |(4 * R)⁻¹ * k₀ j t i| ≤ 1 / 4 := fun i => by
      rw [abs_mul, abs_of_pos hc, inv_mul_le_iff₀ (by positivity)]
      exact ((PiLp.norm_apply_le (k₀ j t) i).trans (hb j t)).trans_eq (by ring)
    have e : (affineImage K' tripleOfEuclid 0).toFun j t =
        ((4 * R)⁻¹ * k₀ j t 0 + 1 / 2, (4 * R)⁻¹ * k₀ j t 1, (4 * R)⁻¹ * k₀ j t 2 + 1 / 2) := by
      refine (add_zero _).trans ((congrArg tripleOfEuclid ((e₂ j t).trans
        (congrArg (· - _) (e₁ j t)))).trans ?_)
      simp [tripleOfEuclid_apply]
    have h0 := abs_le.1 (h 0)
    have h1 := abs_le.1 (h 1)
    have h2 := abs_le.1 (h 2)
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  obtain ⟨σ, f, hf⟩ := exists_isCutTangle_reindex
    (FramedTangleB.ofFramedLink 1 1 one_pos one_pos _ hbox)
  have e : (FramedTangleB.ofFramedLink 1 1 one_pos one_pos _ hbox).circleFramedLink =
      affineImage K' tripleOfEuclid 0 := by
    have h : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t =>
      mul_div_cancel₀ t (by positivity)
    exact Knot.FramedLink.ext'
      (fun j t => congrArg ((affineImage K' tripleOfEuclid 0).toFun j) (h t))
      fun j t => congrArg ((affineImage K' tripleOfEuclid 0).framing j) (h t)
  rw [e] at hf
  have hv : ∀ q : EuclideanSpace ℝ (Fin 3), q = !₂[(tripleOfEuclid q).1, (tripleOfEuclid q).2.1,
      (tripleOfEuclid q).2.2] := fun q => (tripleOfEuclid.symm_apply_apply q).symm
  refine ⟨_, f, ⟨K'.reindex σ, fun i => L.framing (σ i), fun i t => ?_, fun i t => ?_,
    fun i => hK' (σ i), σ.symm, fun _ => false, ?_, fun i => ?_⟩, hf⟩
  · refine (hv _).trans ?_
    rw [← add_zero (tripleOfEuclid _)]
    rfl
  · exact hv _
  · refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)).trans
      (h₀.trans (Knot.Link.isotopic_toSphere_iff.2 (h₁.trans h₂))).symm
    show Knot.stereoInv (K'.toFun (σ (σ.symm i)) t) = Knot.stereoInv (K'.toFun i t)
    rw [σ.apply_symm_apply]
  · show L.framing i = L.framing (σ (σ.symm i))
    rw [σ.apply_symm_apply]

end FurtherTheory
