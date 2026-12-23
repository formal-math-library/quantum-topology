/-
Points of the group that carry the slice to the translates of a torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Fibre
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.TorusPart
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PointFamily

/-!
# From the slice to the translates of a torus

Let `(h, e, f)` be a principal triple with `h` in the Lie algebra of a torus `T`.  There are points
`n x` of the lower unipotent group, polynomial in `x`, that carry the point of the Kostant slice
with the invariants of `x` to `e + x`, for all `x` in the Lie algebra of `T`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_torusFamily`: the points `n x`.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module Polynomial SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The exponential of an element that kills a vector fixes the vector. -/
theorem pointAct_expPoint_eq_self [CharZero k] {ξ : PointDerivation k H}
    (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) {M : FDComod k H} {v : M}
    (hv : M.lieAction ξ v = 0) (s : k) : pointAct M (toConv (expPoint ξ hξ s)) v = v := by
  refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff k _).1 fun η ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have hc : expCurve ξ hξ (FDComod.coeffMap M η v) = C (η v) := by
    ext n
    have hn : FDComod.act (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv M =
        M.lieAction ξ ^ n := map_pow M.toRightComodule.convAction _ n
    rw [coeff_expCurve, coeff_C, ← FDComod.apply_act, hn]
    rcases n with - | n
    · simp
    · rw [pow_succ, Module.End.mul_apply, hv, map_zero, map_zero, mul_zero, if_neg n.succ_ne_zero]
  refine (FDComod.apply_act M η _ v).trans ?_
  change expPoint ξ hξ s _ = _
  rw [expPoint_apply, hc, eval_C]

/-- **Polynomial families of points that carry the slice to its translates.**  They are products of
exponentials of elements of negative degree, so that they fix the vectors which these elements
kill. -/
theorem exists_pointFamily [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    {h e f : PointDerivation k H} (htop : ⨆ n, weightPiece (k := k) (halfNeutral k h) n = ⊤)
    (t : IsSl2Triple h e f) : ∃ g : PointDerivation k H → WithConv (H →ₐ[k] k),
      IsPolynomialFamily g ∧ (∀ (M : FDComod k H) (v : M),
        (∀ u ∈ lowerPart (k := k) (halfNeutral k h) (-1), M.lieAction u v = 0) →
          ∀ x, pointAct M (g x) v = v) ∧
      ∀ v ∈ lowerPart (k := k) (halfNeutral k h) 0, ∃ s, ⁅f, s⁆ = 0 ∧
        lieAdjointRepresentation k H (g v) (e + s) = e + v := by
  obtain ⟨Y, hY⟩ := exists_partial_inverse htop t
  obtain ⟨σ, g, -, hg, h1⟩ := exists_elimination_family _ htop (ρ := lieAdjointRepresentation k H)
    (P := fun g ↦ IsPolynomialFamily g ∧ ∀ (M : FDComod k H) (v : M),
      (∀ u ∈ lowerPart (k := k) (halfNeutral k h) (-1), M.lieAction u v = 0) →
        ∀ x, pointAct M (g x) v = v)
    ⟨isPolynomialFamily_one, fun M v _ x ↦ by rw [map_one, Module.End.one_apply]⟩
    (fun g g' hg hg' ↦ ⟨hg.1.mul hg'.1, fun M v hv x ↦ by
      rw [map_mul, Module.End.mul_apply, hg'.2 M v hv, hg.2 M v hv]⟩)
    (fun n hn y hy hyn ↦ by
      have hn0 : (n : k) ≠ 0 := Int.cast_ne_zero.2 hn.ne
      have hyd (v) : ⁅halfNeutral k h, y v⁆ = (n : k) • y v := (mem_weightPiece _).1 (hyn v)
      refine ⟨_, ⟨isPolynomialFamily_expPoint hn0 hy hyd, fun M v hv x ↦
        pointAct_expPoint_eq_self _ (hv _ (weightPiece_le_lowerPart _ (by omega) (hyn x))) 1⟩,
          fun v ↦ isNilpotent_ad_and_adjoint_expPoint hn0 (hyd v)⟩)
    (e_mem_weightPiece t) Y hY
  refine ⟨fun v ↦ (g v)⁻¹, hg.1.inv, fun M v hv x ↦ ?_, fun v hv ↦ ?_⟩
  · nth_rw 1 [← hg.2 M v hv x]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · obtain ⟨h2, -, -, h3⟩ := h1 v (by simpa using hv)
    refine ⟨σ v, h2, ?_⟩
    rw [← h3, Representation.inv_self_apply]

end

section Slice

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg}

/-- The point of the slice with the invariants of a vector of the torus. -/
theorem killingVector_slicePoint_map (hF : IsPrincipalFrame F b y e)
    (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
    {x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {g : WithConv (G.functions →ₐ[ℂ] ℂ)}
    {s : G.LieAlg} (hs : ⁅f, s⁆ = 0)
    (hg : lieAdjointRepresentation ℂ _ g (e + s) = e + PointDerivation.map φ x) :
    killingVector (slicePoint hehf (PointDerivation.map φ x)).1 = e + s := by
  obtain ⟨s', hs', h1⟩ := exists_killingVector_eq hehf (slicePoint hehf (PointDerivation.map φ x)).2
  rw [h1]
  congr 1
  refine (existsUnique_slice hehf.1 hehf.2 (PointDerivation.map φ x)).unique
    ⟨hs', fun P hP ↦ ?_⟩ ⟨hs, fun P hP ↦ ?_⟩
  · rw [← h1]
    exact apply_killingVector_slicePoint hehf _ ⟨P, hP⟩
  · rw [← hP.2 g, hg, hF.apply_e_add_map hehf.1 hasExponentials_adjointRepresentation hP]

/-- **The family of points that carries the slice to the translate of the torus.** -/
theorem exists_torusFamily (hF : IsPrincipalFrame F b y e)
    (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f) :
    ∃ n : PointDerivation ℂ (AddMonoidAlgebra ℂ X) → WithConv (G.functions →ₐ[ℂ] ℂ),
      IsPolynomialFamily n ∧ (∀ (M : FDComod ℂ G.functions) (v : M),
        (∀ u ∈ lowerPart (k := ℂ) (halfNeutral ℂ (PointDerivation.map φ y)) (-1),
          M.lieAction u v = 0) → ∀ x, pointAct M (n x) v = v) ∧
      ∀ x, lieAdjointRepresentation ℂ _ (n x) (killingVector
        (slicePoint hehf (PointDerivation.map φ x)).1) = e + PointDerivation.map φ x := by
  obtain ⟨g, hg, h1, h2⟩ := exists_pointFamily hF.iSup_weightPiece_eq_top hehf.1
  refine ⟨fun x ↦ g (PointDerivation.map φ x), fun a ↦
    (isPolynomialMap_linear (PointDerivation.map φ).toLinearMap).comp_mem (hg a),
    fun M v hv x ↦ h1 M v hv _, fun x ↦ ?_⟩
  obtain ⟨s, hs, h3⟩ := h2 _ (weightPiece_le_lowerPart _ le_rfl
    (IsPrincipalFrame.map_mem_weightPiece_zero x))
  rw [killingVector_slicePoint_map hF hehf hs h3, h3]

end Slice

end FurtherTheory.GinzburgKazhdan
