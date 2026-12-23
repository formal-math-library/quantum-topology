/-
Ranks of reduced Khovanov homology over the rationals and over two elements.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.Homology.DegreeTotal
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Canon.Lemmas.Khovanov.TotalHomology
import Canon.Lemmas.LinearAlgebra.RankModPrime
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Module

/-!
# Ranks of reduced Khovanov homology

Over a field the total reduced homology has dimension the number of reduced states less twice the
rank of the differential.  Modulo two the Khovanov complex is two copies of the reduced complex,
so its total homology has twice the dimension; and the rank of an integer matrix can only drop on
reduction modulo two, so the reduced homology over `ℚ` is at most as large as over two elements.

## Main results

* `KhovanovB.finrank_directSum_homology_eq_two_mul`: unreduced is twice reduced modulo two.
* `KhovanovB.finrank_directSum_reducedHomology_rat_le`: the bound over the rationals.
* `KhovanovB.finrank_directSum_reducedHomology_rat_le_half`: both together.
-/

open scoped DirectSum

namespace KhovanovB

open Diagram

variable {D : PD} (p : D.Edge)

/-- The reduced differential is the differential read on the reduced states. -/
private theorem reducedDifferential_val (R : Type*) [CommRing R] (f : EnhancedState D → R) :
    reducedDifferential R D p (fun z => f z.1) = fun z => differential R D f z.1 :=
  differential_comp_val D.isPlanar p (reducedDifferential R D p) (fun _ _ => rfl) f

/-- The reduced differential squares to zero. -/
theorem range_reducedDifferential_le_ker_of_commRing (R : Type*) [CommRing R] :
    LinearMap.range (reducedDifferential R D p) ≤ LinearMap.ker (reducedDifferential R D p) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f : EnhancedState D → R, (fun z : ReducedState D p => f z.1) = g :=
    ⟨fun x => if h : x.label (D.circleOf x.state p) = false then g ⟨x, h⟩ else 0,
      funext fun z => dif_pos z.2⟩
  rw [LinearMap.mem_ker, reducedDifferential_val, reducedDifferential_val]
  exact funext fun z => congrFun
    (LinearMap.congr_fun (differential_comp_differential R D.isPlanar) f) z.1

/-- The reduced homologies of all bidegrees make up the homology of the reduced differential. -/
theorem nonempty_directSum_reducedHomology_equiv_total (R : Type*) [CommRing R]
    (o : D.Orientation) :
    Nonempty ((⨁ b : ℤ × ℤ, reducedHomology R D o p b.1 b.2) ≃ₗ[R]
      (LinearMap.ker (reducedDifferential R D p) ⧸
        (LinearMap.range (reducedDifferential R D p)).submoduleOf
          (LinearMap.ker (reducedDifferential R D p)))) := by
  let m : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card
  let n : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card
  let t : ℤ × ℤ ≃ ℤ × ℤ :=
    (Equiv.addRight m).prodCongr (Equiv.addRight (2 * m - n))
  refine ⟨(DFinsupp.mapRange.linearEquiv fun b => ?_).trans
    (DegreeTotal.piecesEquiv (deg := fun x : ReducedState D p => t.symm (x.1.height, x.1.qDegree - 1))
      (P := fun b => reducedPiece R D p (t b).1 (t b).2)
      (e := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ))
      (fun b f => forall₂_congr fun x _ => by rw [t.symm_apply_eq, Prod.ext_iff]) ?_)⟩
  · refine DegreeTotal.subquotientCongr (reducedDifferential R D p) ?_ ?_
    · (congr 1; simp [t, m, n]; ring)
    · congr 1 <;> simp [t, m, n] <;> ring
  · intro b f hf y hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x, f x * (reducedIncidence D p x y : R) ≠ 0 from hy)
    obtain ⟨h1, h2⟩ := hf x (left_ne_zero_of_mul hx)
    obtain ⟨h3, h4⟩ := incidence_ne_zero D.isPlanar (x := x.1) (y := y.1) fun h =>
      right_ne_zero_of_mul hx (by rw [show reducedIncidence D p x y = 0 from h, Int.cast_zero])
    simp [t] at h1 h2 ⊢
    exact ⟨by omega, by omega⟩

/-- Over a field the homology of a differential on functions is the number of arguments less
twice the rank. -/
private theorem finrank_totalHomology_add {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (d : (ι → F) →ₗ[F] (ι → F)) (hd : LinearMap.range d ≤ LinearMap.ker d) :
    Module.finrank F (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) +
      2 * Module.finrank F (LinearMap.range d) = Fintype.card ι := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  have h2 := (Submodule.submoduleOfEquivOfLe hd).finrank_eq
  have h3 := d.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

/-- Over a field the total reduced homology is the number of reduced states less twice the rank
of the matrix of the reduced differential. -/
theorem finrank_directSum_reducedHomology_add (F : Type*) [Field F] (o : D.Orientation) :
    Module.finrank F (⨁ b : ℤ × ℤ, reducedHomology F D o p b.1 b.2) +
      2 * ((Matrix.of (reducedIncidence D p)).map fun z => (z : F)).rank =
      Fintype.card (ReducedState D p) := by
  obtain ⟨e⟩ := nonempty_directSum_reducedHomology_equiv_total p F o
  rw [e.finrank_eq, ← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
  exact finrank_totalHomology_add _ (range_reducedDifferential_le_ker_of_commRing p F)

/-- **Reduced Khovanov homology over the rationals is at most as large as over two elements.** -/
theorem finrank_directSum_reducedHomology_rat_le (o : D.Orientation) :
    Module.finrank ℚ (⨁ b : ℤ × ℤ, reducedHomology ℚ D o p b.1 b.2) ≤
      Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) D o p b.1 b.2) := by
  have h1 := finrank_directSum_reducedHomology_add p ℚ o
  have h2 := finrank_directSum_reducedHomology_add p (ZMod 2) o
  have h3 := Matrix.rank_intCast_zmod_le_rank_intCast_rat 2 (Matrix.of (reducedIncidence D p))
  omega

/-- The product of two submodules is the product of the two as spaces. -/
private def prodSubmoduleEquiv {F V W : Type*} [Ring F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (A : Submodule F V) (B : Submodule F W) :
    ↥(A.prod B) ≃ₗ[F] A × B where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1, x.2), x.1.2, x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Modulo two Khovanov homology is two copies of reduced Khovanov homology.** -/
theorem finrank_directSum_homology_eq_two_mul (o : D.Orientation) :
    Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, homology (ZMod 2) D o b.1 b.2) =
      2 * Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) D o p b.1 b.2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  let d := differential (ZMod 2) D
  let r := reducedDifferential (ZMod 2) D p
  let res : (EnhancedState D → ZMod 2) →ₗ[ZMod 2] (ReducedState D p → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val
  let Φ := (res ∘ₗ relabelSum (ZMod 2) D).prod res
  let Ψ := (markedLift (ZMod 2) D p).coprod
    (relabelSum (ZMod 2) D ∘ₗ markedLift (ZMod 2) D p)
  have hres : ∀ g : ReducedState D p → ZMod 2, res (markedLift (ZMod 2) D p g) = 0 := fun g => funext fun z => by
    show markedLift (ZMod 2) D p g z.1 = 0
    exact (markedLift_apply (ZMod 2) D p g z.1).trans (if_neg (by simp [z.2]))
  let e : (EnhancedState D → ZMod 2) ≃ₗ[ZMod 2]
      (ReducedState D p → ZMod 2) × (ReducedState D p → ZMod 2) :=
    LinearEquiv.ofLinearMap Φ Ψ
      (LinearMap.ext fun g => by
        obtain ⟨a, b⟩ := g
        have h0 := relabelSum_markedLift_val (R := ZMod 2) (D := D) p
        have hnil := relabelSum_relabelSum h2 (markedLift (ZMod 2) D p b)
        refine Prod.ext ?_ ?_
        · show res (relabelSum (ZMod 2) D
            (markedLift (ZMod 2) D p a + relabelSum (ZMod 2) D (markedLift (ZMod 2) D p b))) = a
          rw [map_add, hnil, add_zero]
          exact h0 a
        · show res (markedLift (ZMod 2) D p a + relabelSum (ZMod 2) D (markedLift (ZMod 2) D p b)) = b
          rw [map_add]
          exact (congrArg (· + _) (hres a)).trans ((zero_add _).trans (h0 b)))
      (LinearMap.ext fun f => markedLift_relabelSum_add h2 p f)
  have hcomm : (e : _ →ₗ[ZMod 2] _) ∘ₗ d = r.prodMap r ∘ₗ (e : _ →ₗ[ZMod 2] _) := by
    refine LinearMap.ext fun f => Prod.ext ?_ ?_
    · show res (relabelSum (ZMod 2) D (d f)) = r (res (relabelSum (ZMod 2) D f))
      rw [← differential_relabelSum h2 D.isPlanar f]
      exact (reducedDifferential_val p (ZMod 2) _).symm
    · exact (reducedDifferential_val p (ZMod 2) f).symm
  have hrange : Module.finrank (ZMod 2) (LinearMap.range d) =
      2 * Module.finrank (ZMod 2) (LinearMap.range r) := by
    rw [← LinearEquiv.finrank_map_eq e (LinearMap.range d), ← LinearMap.range_comp, hcomm,
      LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.range_prodMap,
      LinearEquiv.finrank_eq (prodSubmoduleEquiv _ _), Module.finrank_prod, two_mul]
  have hcard : Fintype.card (EnhancedState D) = 2 * Fintype.card (ReducedState D p) := by
    have := e.finrank_eq
    rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, ← two_mul] at this
  have hd := finrank_totalHomology_add d (by
    rintro _ ⟨f, rfl⟩
    exact LinearMap.congr_fun (differential_comp_differential (ZMod 2) D.isPlanar) f)
  have hr := finrank_totalHomology_add r (range_reducedDifferential_le_ker_of_commRing p (ZMod 2))
  obtain ⟨e'⟩ := nonempty_directSum_reducedHomology_equiv_total p (ZMod 2) o
  rw [finrank_directSum_homology (ZMod 2) D.isPlanar o, e'.finrank_eq]
  change Module.finrank (ZMod 2) (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf _) =
    2 * Module.finrank (ZMod 2) (LinearMap.ker r ⧸ (LinearMap.range r).submoduleOf _)
  omega

/-- The reduced homology over the rationals has at most half the total dimension of Khovanov
homology over two elements. -/
theorem finrank_directSum_reducedHomology_rat_le_half (o : D.Orientation) :
    2 * Module.finrank ℚ (⨁ b : ℤ × ℤ, reducedHomology ℚ D o p b.1 b.2) ≤
      Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, homology (ZMod 2) D o b.1 b.2) := by
  rw [finrank_directSum_homology_eq_two_mul p o]
  exact Nat.mul_le_mul_left 2 (finrank_directSum_reducedHomology_rat_le p o)

end KhovanovB
