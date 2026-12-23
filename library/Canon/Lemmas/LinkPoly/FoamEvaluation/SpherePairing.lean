/-
The values of spheres in the slab with one pigment.
-/
import Canon.LinkPoly.FoamEvaluation.PolynomialValue
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackExchange
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc
import Canon.Lemmas.LinkPoly.FoamEvaluation.SphereFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam

/-!
# The value of a sphere with one pigment

With one pigment a sphere of thickness `1` in the slab, stacked between empty foams, has up to a
sign a power of its decoration as its value, so spheres with different dots have different values.

* `GlFoam.Witness.sphere_pairing`: this value.
* `GlFoam.Witness.sphere_value_ne`: a dot changes it.
-/

namespace GlFoam.Witness

set_option maxSynthPendingDepth 3

/-- With one pigment the pairing of a sphere is, up to a sign, a power of its decoration. -/
theorem sphere_pairing (p : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
    (hcl : ((emptyBetween.stack (sphereBetween 1 Nat.one_pos p)).stack
      emptyBetween).toFoam.IsClosed) :
    ∃ (n : ℕ) (u : MvPolynomial (Fin 1) ℤ), 0 < n ∧ (u = 1 ∨ u = -1) ∧
      (((emptyBetween.stack (sphereBetween 1 Nat.one_pos p)).stack
        emptyBetween).toDecoratedFoam.polynomialValue 1 ℤ).1 =
        (MvPolynomial.rename (fun _ => 0) p.1) ^ n * u := by
  set S := (emptyBetween.stack (sphereBetween 1 Nat.one_pos p)).stack emptyBetween
  have hS : ∀ f, S.thickness f = 1 := by
    intro f
    induction f using Quot.ind with
    | _ t =>
      show (emptyBetween.stack (sphereBetween 1 Nat.one_pos p)).stackLabel emptyBetween t = 1
      rw [FoamBetween.stackLabel]
      induction t using Fin.addCases with
      | right b => exact b.elim0
      | left a =>
        rw [Fin.append_left]
        show emptyBetween.stackLabel (sphereBetween 1 Nat.one_pos p) a = 1
        rw [FoamBetween.stackLabel]
        induction a using Fin.addCases with
        | left b => exact b.elim0
        | right b => rw [Fin.append_right]; rfl
  let c₀ : Colouring 1 S.toFoam :=
    ⟨fun _ => Finset.univ, fun f => by simp [hS f], fun _ _ => Finset.union_self _⟩
  have : Unique (Colouring 1 S.toFoam) :=
    { default := c₀
      uniq := fun c => Subtype.ext (funext fun f => (Finset.card_eq_iff_eq_univ _).1
        ((c.2.1 f).trans ((hS f).trans (Fintype.card_fin 1).symm))) }
  let _ : Fintype (Triangulation.Facet (sphereBetween 1 Nat.one_pos p).vertex) :=
    Fintype.ofFinite _
  have : Nonempty (Triangulation.Facet (sphereBetween 1 Nat.one_pos p).vertex) :=
    ⟨Triangulation.facetOf slabSphereVertex (0 : Fin 4)⟩
  refine ⟨Fintype.card (Triangulation.Facet (sphereBetween 1 Nat.one_pos p).vertex),
    if Even ((default : Colouring 1 S.toFoam).sign) then 1 else -1, Fintype.card_pos,
    by split_ifs <;> simp, ?_⟩
  show MvPolynomial.map (Int.castRingHom ℤ) (DecoratedFoam.integralValue _ 1).1 = _
  rw [Int.castRingHom_int, MvPolynomial.map_id]
  refine IsFractionRing.injective (MvPolynomial (Fin 1) ℤ)
    (FractionRing (MvPolynomial (Fin 1) ℤ)) ?_
  rw [DecoratedFoam.algebraMap_integralValue _ 1 hcl,
    DecoratedFoam.evaluation, Fintype.sum_unique, DecoratedFoam.colourValue_eq, map_mul]
  have hd : (default : Colouring 1 S.toFoam).denominator = 1 := by
    exact Finset.prod_eq_one fun x hx =>
      absurd (Subsingleton.elim x.1 x.2) (Finset.mem_filter.1 hx).2.ne
  congr 1
  · rw [FoamBetween.numerator_stack, FoamBetween.numerator_stack]
    have h0 : ∀ c : Colouring 1 emptyBetween.toFoam, emptyBetween.numerator c = 1 := fun c =>
      Finset.prod_eq_one fun f _ => by
        induction f using Quot.ind with
        | _ t => exact t.elim0
    rw [h0, h0, one_mul, mul_one]
    unfold DecoratedFoam.numerator
    refine congrArg _ ((Finset.prod_congr ?_ fun f _ => ?_).trans (Finset.prod_const _))
    · exact Finset.ext fun f => by simp
    · exact congrArg (fun g => MvPolynomial.rename g p.1) (Subsingleton.elim _ _)
  · unfold Colouring.colourWeight
    rw [hd, div_one]
    split_ifs with he
    · rw [he.neg_one_zpow, map_one]
    · rw [(Int.not_even_iff_odd.1 he).neg_one_zpow, map_neg, map_one]

/-- With one pigment the sphere with a dot and the plain sphere have different values. -/
theorem sphere_value_ne (h : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ∈
      MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
    (hcl : ∀ F : FoamBetween PlaneWeb.empty PlaneWeb.empty, F.toFoam.IsClosed) :
    ((emptyBetween.stack (sphereBetween 1 Nat.one_pos ⟨MvPolynomial.X 0, h⟩)).stack
        emptyBetween).toDecoratedFoam.polynomialValue 1 ℤ ≠
      ((emptyBetween.stack (sphereBetween 1 Nat.one_pos 1)).stack
        emptyBetween).toDecoratedFoam.polynomialValue 1 ℤ := by
  intro e0
  obtain ⟨n, u, hn, -, e⟩ := sphere_pairing ⟨MvPolynomial.X 0, h⟩ (hcl _)
  obtain ⟨m, v, -, hv, e'⟩ := sphere_pairing 1 (hcl _)
  have h1 := congrArg (fun q : SymPoly 1 ℤ => MvPolynomial.constantCoeff q.1) e0
  simp only [e, e'] at h1
  rcases hv with rfl | rfl <;> simp [hn.ne'] at h1

end GlFoam.Witness
