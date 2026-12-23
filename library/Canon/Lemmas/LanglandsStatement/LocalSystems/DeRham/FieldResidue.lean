import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Extension
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.TwoChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ChartPairing
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# The residue of a curve over any base

The residue of the forms on the overlap of a two-chart curve over an algebraically closed field
extends to every algebra over the field: on the base changes of the overlap and of the charts it
is a residue for the functions, the relative forms and the coordinate, it restricts to the residue
of the curve, and the forms of the charts are forms on the overlap.

## Main results

* `DeRhamPairing.exists_isResidue`.
-/

universe u

namespace DeRhamPairing

open KaehlerDifferential ClassicalLanglands.DetCohomology.Lattice
open ClassicalLanglands.DetCohomology.Trace ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
/-- The forms of a chart map to those of the overlap compatibly with the base change. -/
theorem map_baseChange {A₀ A : Type u} [CommRing A₀] [CommRing A] [Algebra k A₀] [Algebra k A]
    (i : A₀ →ₐ[k] A) (R : Type u) [CommRing R] [Algebra k R] {B₀ B : Type u} [CommRing B₀]
    [CommRing B] [Algebra R B₀] [Algebra R B] [Algebra k B₀] [Algebra k B] [IsScalarTower k R B₀]
    [IsScalarTower k R B] [Algebra A₀ B₀] [Algebra A B] [IsScalarTower k A₀ B₀]
    [IsScalarTower k A B] [Algebra B₀ B] [IsScalarTower R B₀ B]
    (h : ∀ a, algebraMap B₀ B (algebraMap A₀ B₀ a) = algebraMap A B (i a)) (η : Ω[A₀⁄k]) :
    KaehlerDifferential.map k R A B (kaehlerMap i η) =
      KaehlerDifferential.map R R B₀ B (KaehlerDifferential.map k R A₀ B₀ η) := by
  induction (KaehlerDifferential.span_range_derivation k A₀ ▸ Submodule.mem_top :
    η ∈ Submodule.span A₀ (Set.range (D k A₀))) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [kaehlerMap_D, map_D, map_D, map_D, h]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [kaehlerMap_smul, map_smul, hx, map_smul, ← algebraMap_smul B₀ a, map_smul,
      ← algebraMap_smul B (i a), ← h, algebraMap_smul]

omit [IsAlgClosed k] [CharZero k] in
/-- **The residue over any algebra over the field.** A duality of functions and forms of the curve
in which exact forms are orthogonal to `1` extends to a residue over every algebra `R`. -/
theorem exists_isResidue {C : TwoChartCurve k}
    (P : ChartDuality (mulUnit k (coordUnit C)) C.i₀.toLinearMap C.i₁.toLinearMap
      (kaehlerMap C.i₀) (kaehlerMap C.i₁))
    (hP : ∀ a w, P.B a w = P.B 1 (a • w)) (hexact : ∀ a, P.B 1 (D k C.A a) = 0) (R : Type u) [CommRing R] [Algebra k R]
    {B₀ B₁ B : Type u} [CommRing B₀] [CommRing B₁] [CommRing B] [Algebra R B₀] [Algebra R B₁]
    [Algebra R B] [Algebra k B₀] [Algebra k B₁] [Algebra k B] [IsScalarTower k R B₀]
    [IsScalarTower k R B₁] [IsScalarTower k R B] [Algebra C.A₀ B₀] [Algebra C.A₁ B₁]
    [Algebra C.A B] [IsScalarTower k C.A₀ B₀] [IsScalarTower k C.A₁ B₁] [IsScalarTower k C.A B]
    [Algebra.IsPushout k R C.A₀ B₀] [Algebra.IsPushout k R C.A₁ B₁] [Algebra.IsPushout k R C.A B]
    [Algebra B₀ B] [Algebra B₁ B] [IsScalarTower R B₀ B] [IsScalarTower R B₁ B]
    (h₀ : ∀ a, algebraMap B₀ B (algebraMap C.A₀ B₀ a) = algebraMap C.A B (C.i₀ a))
    (h₁ : ∀ a, algebraMap B₁ B (algebraMap C.A₁ B₁ a) = algebraMap C.A B (C.i₁ a)) :
    ∃ ρ : Ω[B⁄R] →ₗ[R] R, IsResidue (IsScalarTower.toAlgHom R B₀ B).range
      (IsScalarTower.toAlgHom R B₁ B).range
      (LinearMap.range ((KaehlerDifferential.map R R B₀ B).restrictScalars R))
      (LinearMap.range ((KaehlerDifferential.map R R B₁ B).restrictScalars R))
      (Units.map (algebraMap C.A B : C.A →* B) (coordUnit C)) (D R B) ρ ∧
      (∀ η, ρ (KaehlerDifferential.map k R C.A B η) = algebraMap k R (P.B 1 η)) ∧
      Function.Injective (KaehlerDifferential.map R R B₀ B) ∧
      Function.Injective (KaehlerDifferential.map R R B₁ B) := by
  obtain ⟨⟨_, F, hF⟩, ⟨_, F₁, hF₁⟩⟩ := exists_frames C
  let f := (IsScalarTower.toAlgHom k C.A B).toLinearMap
  have hf : IsBaseChange R f := Algebra.IsPushout.out
  have hg : IsBaseChange R ((KaehlerDifferential.map k R C.A B).restrictScalars k) :=
    KaehlerDifferential.isBaseChange k R C.A B
  obtain ⟨Q, hQ⟩ := P.exists_extension hF hF₁ hf hg
    (Algebra.IsPushout.out : IsBaseChange R (IsScalarTower.toAlgHom k C.A₀ B₀).toLinearMap)
    (KaehlerDifferential.isBaseChange k R C.A₀ B₀)
    (Algebra.IsPushout.out : IsBaseChange R (IsScalarTower.toAlgHom k C.A₁ B₁).toLinearMap)
    (KaehlerDifferential.isBaseChange k R C.A₁ B₁)
    (t' := mulUnit R (Units.map (algebraMap C.A B : C.A →* B) (coordUnit C)))
    (κ := (IsScalarTower.toAlgHom R B₀ B).toLinearMap)
    (κ' := (IsScalarTower.toAlgHom R B₁ B).toLinearMap)
    (i := (KaehlerDifferential.map R R B₀ B).restrictScalars R)
    (i' := (KaehlerDifferential.map R R B₁ B).restrictScalars R)
    (fun a => map_mul (algebraMap C.A B) _ a) (fun a => (h₀ a).symm) (fun a => (h₁ a).symm)
    (fun η => by exact map_baseChange (B₀ := B₀) (B := B) C.i₀ R h₀ η)
    (fun η => by exact map_baseChange (B₀ := B₁) (B := B) C.i₁ R h₁ η)
  set g := (KaehlerDifferential.map k R C.A B).restrictScalars k
  have hmul : ∀ a w, Q.B a w = Q.B 1 (a • w) := fun a w => by
    induction a using hf.inductionOn with
    | zero => simp
    | add a b ha hb => simp [ha, hb, add_smul]
    | smul c a ha => simp [ha]
    | tmul a =>
      refine LinearMap.congr_fun (hg.algHom_ext (Q.B (f a))
        (Q.B 1 ∘ₗ (LinearMap.lsmul B Ω[B⁄R] (f a)).restrictScalars R) fun η => ?_) w
      rw [LinearMap.comp_apply, hQ, hP, ← hQ, show (f 1 : B) = 1 from map_one (algebraMap C.A B)]
      refine congrArg (Q.B 1) ?_
      show KaehlerDifferential.map k R C.A B (a • η) = _
      rw [map_smul, ← algebraMap_smul B a]
      rfl
  have hone : ∀ η, Q.B 1 (g η) = algebraMap k R (P.B 1 η) := fun η => by
    rw [← map_one (algebraMap C.A B)]
    exact hQ 1 η
  refine ⟨Q.B 1, ⟨fun w hw => Q.nondegenerate _ fun a => (hmul a w).trans (hw a), fun φ hφ => ?_,
    fun w => Iff.trans ?_ (Q.perp₀ w), fun w => Iff.trans ?_ (Q.perp₁ w), fun a => ?_⟩, hone,
    Q.injective₀, Q.injective₁⟩
  · obtain ⟨w, hw⟩ := Q.exists_rep φ fun a => by
      obtain ⟨N, hN⟩ := hφ a
      exact ⟨N, fun z hz => by rw [mulUnit_zpow]; exact hN z hz⟩
    exact ⟨w, fun a => (hw a).trans (hmul a w)⟩
  · refine ⟨fun h p => (hmul _ w).trans (h _ ⟨p, rfl⟩), ?_⟩
    rintro h _ ⟨p, rfl⟩
    exact (hmul _ w).symm.trans (h p)
  · refine ⟨fun h p => (hmul _ w).trans (h _ ⟨p, rfl⟩), ?_⟩
    rintro h _ ⟨p, rfl⟩
    exact (hmul _ w).symm.trans (h p)
  · induction a using hf.inductionOn with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => simp [ha]
    | tmul a =>
      show Q.B 1 (D R B (algebraMap C.A B a)) = 0
      rw [← KaehlerDifferential.map_D k R C.A B]
      exact (hone _).trans (by rw [hexact, map_zero])

end DeRhamPairing
