import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverRank
import Canon.Lemmas.FurtherNotions.StableMap.FiniteAutomorphisms
import Canon.Lemmas.StatementNotions.GromovWitten.EtaleCharts
import Mathlib.Analysis.Complex.Basic

/-!
# The automorphisms of a double cover

## Main results

* `FurtherNotions.StableMap.finite_automorphisms_doubleCover`: a double cover of the projective line has
  finitely many automorphisms.
-/

open CategoryTheory AlgebraicGeometry Polynomial
open scoped QuadraticAlgebra

universe u

namespace FurtherNotions.StableMap

/-- The algebra with a square root of a non-zero element is reduced. -/
theorem isReduced_sqrt {P : Type u} [CommRing P] [IsDomain P] (h2 : (2 : P) ≠ 0) {b : P}
    (hb : b ≠ 0) : IsReduced (SqrtAlgebra P b) := by
  refine isReduced_iff_pow_one_lt 2 one_lt_two |>.2 fun z hz => ?_
  rw [pow_two] at hz
  have h0 : z.re * z.re + b * z.im * z.im = 0 := by simpa using congrArg QuadraticAlgebra.re hz
  have h1 : 2 * (z.re * z.im) = 0 := by
    rw [two_mul]
    simpa [mul_comm z.im] using congrArg QuadraticAlgebra.im hz
  have h3 : z.re = 0 ∧ z.im = 0 := by
    obtain h | h := mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)
    · simpa [h, hb] using h0
    · simpa [h] using h0
  exact QuadraticAlgebra.ext h3.1 h3.2

variable {m : ℕ} {b : ℂ[X]} (hb : b.natDegree ≤ 2 * m)

/-- A double cover of the projective line is reduced. -/
theorem isReduced_doubleCover (hb0 : b ≠ 0) : IsReduced (doubleCover ℂ hb).glued := by
  let D := doubleCover ℂ hb
  have h (i : Fin 2) : IsReduced (Spec (.of (D.A i))) := by
    have : IsReduced (D.A i) := isReduced_sqrt two_ne_zero (by
      fin_cases i
      exacts [hb0, by simpa using hb0])
    infer_instance
  refine StatementNotions.GromovWitten.isReduced_of_forall_flat fun x => ?_
  obtain ⟨i, y, rfl⟩ := D.exists_chart_eq x
  exact ⟨_, D.chart i, inferInstance, h i, y, rfl⟩

/-- A double cover of the projective line has finitely many automorphisms. -/
theorem finite_automorphisms_doubleCover (hb0 : b ≠ 0) :
    Finite {e : (doubleCover ℂ hb).glued ≅ (doubleCover ℂ hb).glued //
      e.hom ≫ (doubleCover ℂ hb).toLine = (doubleCover ℂ hb).toLine} := by
  let D := doubleCover ℂ hb
  have := isReduced_doubleCover hb hb0
  let p := D.toLine ≫ (projectiveLine ℂ).hom
  have : D.glued.IsSeparated := Scheme.Modules.isSeparated_of_spec p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hV : D.toLine ⁻¹ᵁ (projectiveLine.chart ℂ 0).opensRange = (D.chart 0).opensRange :=
    D.preimage_opensRange 0
  have haff : IsAffineOpen (D.toLine ⁻¹ᵁ (projectiveLine.chart ℂ 0).opensRange) :=
    hV ▸ isAffineOpen_opensRange _
  have := IsLocallyNoetherian.component_noetherian ⟨_, haff⟩
  refine finite_automorphisms D.toLine haff (D.toLine.finite_app _ (isAffineOpen_opensRange _)) ?_
  rw [hV]
  exact D.denseRange_chart (injective_res ℂ hb) 0

/-- The change of sign of the square root. -/
def signChange {P : Type} [CommRing P] [Algebra ℂ P] (b : P) :
    SqrtAlgebra P b →ₐ[ℂ] SqrtAlgebra P b :=
  SqrtAlgebra.map (u := -1) (AlgHom.id ℂ P) (by simp)

/-- Changing the sign of the square root twice changes nothing. -/
theorem signChange_signChange {P : Type} [CommRing P] [Algebra ℂ P] (b : P) (z : SqrtAlgebra P b) :
    signChange b (signChange b z) = z := by
  refine QuadraticAlgebra.ext rfl ?_
  change z.im * -1 * -1 = z.im
  ring

/-- Over a complex algebra that is not zero the change of sign does not fix the square root. -/
theorem signChange_omega_ne {P : Type} [CommRing P] [Algebra ℂ P] [Nontrivial P] (b : P) :
    signChange b ω ≠ ω := fun h => by
  have h1 : (1 : P) * -1 = 1 := congrArg QuadraticAlgebra.im h
  have := algebraRat.charZero ℂ
  have := charZero_of_injective_algebraMap (algebraMap ℂ P).injective
  norm_num at h1

/-- The change of sign commutes with the extension of a map of algebras to the algebras with a
square root. -/
theorem map_signChange {P Q : Type} [CommRing P] [Algebra ℂ P] [CommRing Q] [Algebra ℂ Q]
    (f : P →ₐ[ℂ] Q) {b : P} {c u : Q} (h : f b = c * u ^ 2) (z : SqrtAlgebra P b) :
    SqrtAlgebra.map f h (signChange b z) = signChange c (SqrtAlgebra.map f h z) := by
  refine QuadraticAlgebra.ext rfl ?_
  change f (z.im * -1) * u = f z.im * u * -1
  rw [map_mul, map_neg, map_one]
  ring

/-- The two sheets of a double cover are exchanged by an automorphism. -/
theorem not_subsingleton_automorphisms_doubleCover :
    ¬Subsingleton {e : (doubleCover ℂ hb).glued ≅ (doubleCover ℂ hb).glued //
      e.hom ≫ (doubleCover ℂ hb).toLine = (doubleCover ℂ hb).toLine} := by
  let D := doubleCover ℂ hb
  let a (i : Fin 2) : D.A i →ₐ[ℂ] D.A i := signChange _
  have h : ∀ i, (D.res i).comp (a i) = (signChange _).comp (D.res i)
    | 0 => AlgHom.ext (map_signChange _ (toLaurentAlg_eq ℂ))
    | 1 => AlgHom.ext (map_signChange _ (invert_toLaurentAlg_eq ℂ hb))
  let f := LineGluing.chartMap a (signChange _) h
  have hfi (i : Fin 2) : D.chart i ≫ f = Spec.map (CommRingCat.ofHom (a i).toRingHom) ≫ D.chart i :=
    LineGluing.chart_chartMap a _ h i
  have hf : f ≫ f = 𝟙 _ := D.hom_ext fun i => by
    have ha : CommRingCat.ofHom (a i).toRingHom ≫ CommRingCat.ofHom (a i).toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext (signChange_signChange _))
    rw [← Category.assoc, hfi, Category.assoc, hfi, ← Category.assoc, ← Spec.map_comp, ha,
      Spec.map_id, Category.id_comp, Category.comp_id]
  have hf' : f ≫ D.toLine = D.toLine := LineGluing.chartMap_toLine a _ h fun i => by
    fin_cases i
    · exact QuadraticAlgebra.ext rfl (zero_mul _)
    · exact QuadraticAlgebra.ext rfl (zero_mul _)
  intro hs
  have hid : f = 𝟙 _ := congrArg (fun e => e.1.hom) (Subsingleton.elim (⟨⟨f, f, hf, hf⟩, hf'⟩ :
    {e : D.glued ≅ D.glued // e.hom ≫ D.toLine = D.toLine}) ⟨Iso.refl _, Category.id_comp _⟩)
  have h0 := hfi 0
  rw [hid, Category.comp_id] at h0
  have h1 : Spec.map (CommRingCat.ofHom (a 0).toRingHom) = 𝟙 _ := by
    rw [← cancel_mono (D.chart 0), ← h0, Category.id_comp]
  have h2 : CommRingCat.ofHom (a 0).toRingHom = 𝟙 _ :=
    Spec.map_injective (h1.trans (Spec.map_id _).symm)
  exact signChange_omega_ne b (ConcreteCategory.congr_hom h2 (ω : SqrtAlgebra ℂ[X] b))

end FurtherNotions.StableMap
