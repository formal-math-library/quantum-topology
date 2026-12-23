/-
The cabled homology of the great circle in the product algebra in even bidegrees.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.KhovanovStudies.EvenTheory.Theory
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.DottedAnnulus

/-!
# Annuli without dots kill the pairs of the great circle

In the product algebra in even bidegrees for `N = 3` every class of the cable of the great circle
with one pair of parallels is the image of an annulus without dots, so it is zero in the cabled
homology.  The relators of braids and of annuli with all dots do not do this: the total value
vanishes on them and on no generator, and annuli labelled in degree `N - 2` give nothing here.

## Main results

* `KhovanovStudies.EvenTheory.mk_pair_eq_zero`: the pair dies.
* `KhovanovStudies.EvenTheory.exists_coefficient`: the total value kills braids and dotted annuli.
* `KhovanovStudies.EvenTheory.eq_zero_of_unknot_one`: no class of the unknot in degree `N - 2`.
-/

open scoped DirectSum Manifold
open Lasagna

noncomputable section

namespace KhovanovStudies.EvenTheory

variable (R : Type) [CommRing R]

/-- The round unknot has no class in quantum degree `1 = N - 2`. -/
theorem eq_zero_of_unknot_one (x : (evenTheory R).space roundUnknot (0, 1)) : x = 0 :=
  Subtype.ext (eq_zero_of_not (fun h => absurd h.2 (by decide)) _)

/-- The classes of the great circle with one pair of parallels. -/
abbrev pairCopy : Multiplicity (0 : Fin 1 → ℤ) :=
  ⟨DottedAnnulus.onePair, fun i => by
    simp [DottedAnnulus.onePair, Lasagna.addPair]⟩

/-- **The pair dies**: every class of the great circle with one pair of parallels is zero in the
cabled homology. -/
theorem mk_pair_eq_zero (d : ℤ × ℤ)
    (v : (evenTheory R).space (cable DottedAnnulus.T DottedAnnulus.onePair) d) :
    (CabledHomology.mk DottedAnnulus.onePair pairCopy.2 d v :
      CabledHomology (evenTheory R) DottedAnnulus.T 0) = 0 := by
  by_cases hd : Even d.1 ∧ Even d.2
  swap
  · rw [show v = 0 from Subtype.ext (eq_zero_of_not hd v)]
    simp only [CabledHomology.mk, map_zero, Submodule.Quotient.mk_zero]
    rfl
  obtain ⟨E, hE, -⟩ := DottedAnnulus.exists_isDottedAnnulus
  let c : ℤ := AlgebraicTopology.eulerCharacteristic E.surface.carrier
  let k₀ : Multiplicity (0 : Fin 1 → ℤ) :=
    ⟨DottedAnnulus.noCopy, fun i => by simp⟩
  let d₀ : ℤ × ℤ := (d.1, d.2 + 2 * c)
  let v₀ : R := (v : part R d).1
  let x : (evenTheory R).space roundUnknot (0, 0) :=
    ⟨1, mem_part_of_even Even.zero Even.zero 1⟩
  let w : (evenTheory R).space (cable DottedAnnulus.T DottedAnnulus.noCopy) d₀ :=
    ⟨v₀, mem_part_of_even (p := d₀) hd.1 (hd.2.add (even_two_mul c)) v₀⟩
  refine Submodule.Quotient.mk_eq_zero _ |>.2 (Submodule.subset_span (Or.inr (Or.inr ?_)))
  refine ⟨k₀, 0, E, 0, x, d₀, w, by norm_num, hE, ?_⟩
  let := optionOrder Unit
  have he : (E.surface.degree 3 fun b : Option Unit => b.elim (0, 0) fun _ => d₀) = d := by
    simp [Surface.degree, Fintype.sum_option, d₀, c]
  have key : ∀ (q₁ q₂ : ℤ × ℤ)
      (a : (evenTheory R).space (cable DottedAnnulus.T DottedAnnulus.onePair) q₁)
      (b : (evenTheory R).space (cable DottedAnnulus.T DottedAnnulus.onePair) q₂), q₁ = q₂ →
      (a : part R q₁).1 = (b : part R q₂).1 →
      DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
          (evenTheory R).space (cable DottedAnnulus.T q.1.1) q.2) (pairCopy, q₁) a =
        DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
          (evenTheory R).space (cable DottedAnnulus.T q.1.1) q.2) (pairCopy, q₂) b := by
    rintro q₁ q₂ a b rfl hab
    exact congrArg _ (Subtype.ext hab)
  refine key _ _ _ _ he.symm ?_
  refine Eq.trans ?_ (coe_product R E.surface _).symm
  rw [Fintype.prod_option, Fintype.prod_unique]
  exact (one_mul v₀).symm

/-- **The total value** vanishes on the relators of braids and of annuli with all dots and takes
every class to its value. -/
theorem exists_coefficient :
    ∃ φ : CableSum (evenTheory R) DottedAnnulus.T (0 : Fin 1 → ℤ) →ₗ[R] R,
      (∀ r ∈ braidRelators (evenTheory R) DottedAnnulus.T 0 ∪
        annulusRelators (evenTheory R) DottedAnnulus.T 0, φ r = 0) ∧
      ∀ (k : Multiplicity (0 : Fin 1 → ℤ)) (d : ℤ × ℤ)
        (v : (evenTheory R).space (cable DottedAnnulus.T k.1) d),
        φ (DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
          (evenTheory R).space (cable DottedAnnulus.T q.1.1) q.2) (k, d) v) = (v : part R d).1 := by
  classical
  let value : ∀ q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ),
      (evenTheory R).space (cable DottedAnnulus.T q.1.1) q.2 →ₗ[R] R := fun q =>
    (part R q.2).subtype
  let φ : CableSum (evenTheory R) DottedAnnulus.T (0 : Fin 1 → ℤ) →ₗ[R] R :=
    DirectSum.toModule R _ R value
  have hφ : ∀ (k : Multiplicity (0 : Fin 1 → ℤ)) (d : ℤ × ℤ)
      (v : (evenTheory R).space (cable DottedAnnulus.T k.1) d),
      φ (DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
          (evenTheory R).space (cable DottedAnnulus.T q.1.1) q.2) (k, d) v) = (v : part R d).1 :=
    fun k d v => DirectSum.toModule_lof (φ := value) R (k, d) v
  refine ⟨φ, ?_, hφ⟩
  rintro r (⟨k, b, E, d, v, -, rfl⟩ | ⟨k, i, E, x, d, v, hx, -, rfl⟩)
  · refine (map_sub φ _ _).trans (sub_eq_zero.2 ((hφ k d v).trans ?_))
    refine Eq.trans ?_ (hφ k _ _).symm
    exact ((coe_product R E.surface (fun _ : Unit => v)).trans
      (Fintype.prod_unique fun _ : Unit => (v : part R d).1)).symm
  · refine (map_sub φ _ _).trans (sub_eq_zero.2 ((hφ k d v).trans ?_))
    refine Eq.trans ?_ (hφ _ _ _).symm
    refine Eq.trans ?_ (coe_product R E.surface _).symm
    rw [Fintype.prod_option, Fintype.prod_unique]
    obtain ⟨C, hC, -⟩ := Lasagna.CapDiagram.exists_cap
    let Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink :=
      {  ball := fun e => e.elim
         surface := Surface.empty
         disjoint' := fun e => e.elim
         inter_image' := fun e => e.elim
         crosses' := fun e => e.elim
         image_subset' := fun e => e.elim
         carrier_subset' := Set.empty_subset _
         crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
           by simp [OrientedFramedLink.empty]⟩
         boundary_eq' := by simp [Surface.empty] }
    have h1 := (coe_eq_of_of_eq (hx C hC Z rfl)).1
    rw [show (x : part R _).1 = 1 from
      ((coe_product R C.surface _).trans (Fintype.prod_unique _)).symm.trans
        (h1.trans ((coe_product R Z.surface _).trans (Fintype.prod_empty _))), one_mul]

end KhovanovStudies.EvenTheory

end
