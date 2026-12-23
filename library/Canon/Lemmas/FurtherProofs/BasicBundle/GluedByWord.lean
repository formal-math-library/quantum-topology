/-
Bundles on a curve under a simply connected group are glued by words in the root elements.
-/
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.FurtherProofs.CurveTorsor.AffineCurve

/-!
# Bundles are glued by words

A bundle under a simply connected semisimple group is trivial on both charts of a curve, so it is
glued by a point of the group over the overlap. If the complement of the first chart is a point, the
expansion of this point is approximated by a product of root elements up to a factor without pole,
which changes only the trivialisation over the second chart.

## Main results

* `HopfAlgebra.CellDatum.exists_isGluedBy_word`
-/

noncomputable section

open HopfAlgebra TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.Picard
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

/-- A ring isomorphic to a Dedekind domain is one. -/
theorem IsDedekindDomain.of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A]
    (e : A ≃+* B) : IsDedekindDomain B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid A) B :=
    IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  have := e.symm.toMulEquiv.isDomain A
  exact IsLocalization.isDedekindDomain A (M := ⊥) bot_le B

namespace HopfAlgebra.CellDatum

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) {R : Type*} [CommRing R] [Algebra k R]

/-- The products of root elements are the values of words. -/
theorem exists_word_eq {γ : Points k H R} (h : γ ∈ D.elementary R) : ∃ w, D.word w = γ := by
  induction h using Subgroup.closure_induction with
  | mem γ hγ =>
    obtain ⟨i, r, rfl⟩ := hγ
    exact ⟨[(i, r)], by simp [word]⟩
  | one => exact ⟨[], by simp [word]⟩
  | mul γ γ' _ _ h h' =>
    obtain ⟨w, rfl⟩ := h
    obtain ⟨w', rfl⟩ := h'
    exact ⟨w ++ w', by simp [word]⟩
  | inv γ _ h =>
    obtain ⟨w, rfl⟩ := h
    refine ⟨(w.map fun p => (p.1, -p.2)).reverse, ?_⟩
    rw [word, word, List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
    simp only [Function.comp_def, x_inv]

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  {C : TwoChartCurve k}

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- **Every bundle under a simply connected group on a curve is glued by a word.** -/
theorem exists_isGluedBy_word (E : C.Disc) [Algebra.FiniteType k H] [Module.Finite ℤ X]
    [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (T : TwoChartTorsor H C k) :
    ∃ w, T.IsGluedBy (D.word w) := by
  have triv {A : Type u} [CommRing A] [Algebra k A] [IsDedekindDomain A] [Algebra.FiniteType k A]
      (U : AffineTorsor k H (k ⊗[k] A)) :
      Nonempty (AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H) U) := by
    have e := Algebra.TensorProduct.lid k A
    have := IsDedekindDomain.of_ringEquiv e.symm.toRingEquiv
    have : Algebra.FiniteType k (k ⊗[k] A) := .equiv inferInstance e.symm
    obtain ⟨s⟩ := CurveTorsor.exists_section U D hD
    obtain ⟨φ, -⟩ := U.exists_hom_unit_of_section s
    exact ⟨φ⟩
  have := C.finiteType₀
  have := C.finiteType₁
  obtain ⟨τ₀⟩ := triv T.P₀
  obtain ⟨τ₁⟩ := triv T.P₁
  let R₁ := (C.res₁ k).restrictScalars k
  let e : k ⊗[k] C.A →ₐ[k] LaurentSeries k := E.exp.comp (Algebra.TensorProduct.lid k C.A).toAlgHom
  obtain ⟨γ, hγ, -⟩ := AffineTorsor.existsUnique_translateLeft_eq
    (T.ι₁.comp τ₁ (χ := Algebra.ofId k _) fun _ => (AlgHom.commutes _ _).symm)
    (T.ι₀.comp τ₀ fun _ => (AlgHom.commutes _ _).symm)
  obtain ⟨w, hw, h⟩ := D.exists_approximation hD (S := PUnit) (fun _ => e) (fun f n => by
      obtain ⟨a, ha⟩ := E.exists_sub_mem (f ⟨⟩) n
      exact ⟨1 ⊗ₜ a, fun _ => by simpa [e] using ha⟩) fun _ => (pointsMap k H e γ)⁻¹
  obtain ⟨w, rfl⟩ := D.exists_word_eq hw
  obtain ⟨δ, hδ⟩ : ∃ δ : Points k H (k ⊗[k] C.A₁), pointsMap k H R₁ δ = γ⁻¹ * D.word w := by
    have h1 := h ⟨⟩
    rw [← map_inv, ← map_mul] at h1
    have hr (a : H) : (γ⁻¹ * D.word w).toAlgHom a ∈ R₁.range := by
      obtain ⟨b, hb⟩ := (E.mem_range_iff _).2 (toAlgHom_mem_degreeGE h1 a)
      exact ⟨1 ⊗ₜ b, (Algebra.TensorProduct.lid k C.A).injective
        (((Algebra.TensorProduct.lid_tmul ..).trans (one_smul _ _)).trans hb)⟩
    let j := AlgEquiv.ofInjective R₁ (C.res₁_injective k)
    refine ⟨Points.ofAlgHom k H (j.symm.toAlgHom.comp ((γ⁻¹ * D.word w).toAlgHom.codRestrict _ hr)),
      Points.toAlgHom_injective (AlgHom.ext fun a => ?_)⟩
    exact congrArg Subtype.val (j.apply_symm_apply _)
  refine ⟨w, τ₀, AffineTorsor.translateLeft δ⁻¹ τ₁, ?_⟩
  have h3 : T.ι₁.comp (AffineTorsor.translateLeft δ⁻¹ τ₁) (χ := Algebra.ofId k _)
      (fun _ => (AlgHom.commutes _ _).symm) = AffineTorsor.translateLeft (pointsMap k H R₁ δ⁻¹)
        (T.ι₁.comp τ₁ fun _ => (AlgHom.commutes _ _).symm) := by
    refine AffineTorsor.homPoint_injective _ ?_
    rw [AffineTorsor.homPoint_translateLeft]
    refine (congrArg (pointsMap k H T.ι₁.toAlgHom)
      (AffineTorsor.homPoint_translateLeft δ⁻¹ τ₁)).trans ?_
    rw [map_mul, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply]
    exact congrArg (· * _) (congrArg (fun f => pointsMap k H f δ⁻¹)
      (AlgHom.ext fun b => T.ι₁.map_algebraMap b))
  rw [h3, AffineTorsor.translateLeft_translateLeft, ← hγ, map_inv, hδ, mul_inv_rev, inv_inv,
    mul_inv_cancel_left]

end HopfAlgebra.CellDatum

end
