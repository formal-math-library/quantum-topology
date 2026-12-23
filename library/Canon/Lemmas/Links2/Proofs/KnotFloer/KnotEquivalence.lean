/-
Equivalences of knot complexes and the official filtered chain homotopy equivalence.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.Lemmas.KnotFloer.SurgeryFormula.KnotEquivalence
import Mathlib.Algebra.Module.ZMod

/-!
# Equivalences of knot complexes: agreement with filtered homotopy equivalence

`KnotFloer.SurgeryFormula.KnotEquivalence C C'` holds the maps of a filtered chain homotopy
equivalence of two knot complexes, with conditions on the monomials in the images of the generators.
The official `FloerAnalysis.FilteredHomotopyEquivalent` is a relation between graded modules over a
polynomial ring with a filtration.

## Main results

* `Published2.Links.KnotEquivalence.nonempty_knotEquivalence_iff`: the maps exist exactly if the two
  knot complexes, with their Maslov gradings and Alexander filtrations, are officially equivalent.
-/

noncomputable section

open HeegaardFloer KnotFloer KnotFloer.SurgeryFormula FloerAnalysis

namespace Published2.Links.KnotEquivalence

variable {G G' : Type*} {C : KnotComplex G} {C' : KnotComplex G'} {c : ℤ}
  {f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))}

/-- A filtered map of degree `c` moves the Maslov pieces by `c`. -/
theorem mem_maslovPiece (hf : IsFilteredMap C C' c f) {e : ℤ}
    {a : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (ha : a ∈ maslovPiece C.maslov e) :
    f a ∈ maslovPiece C'.maslov (e + c) := by
  rw [MinusLaws.mem_maslovPiece_iff] at ha ⊢
  intro y m hm
  obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map f hm
  have h := ha x m₁ h₁
  have h' := (hf x y m₂ h₂).1
  simp only [Fin.sum_univ_one, Finsupp.add_apply, Nat.cast_add] at h ⊢
  linarith

/-- A filtered map does not raise the Alexander levels. -/
theorem mem_alexanderLevel (hf : IsFilteredMap C C' c f) {s : Fin 1 → ℚ}
    {a : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (ha : a ∈ alexanderLevel (id : Fin 1 → Fin 1) (fun x _ => (C.alexander x : ℚ)) s) :
    f a ∈ alexanderLevel (id : Fin 1 → Fin 1) (fun x _ => (C'.alexander x : ℚ)) s := by
  rw [MinusLaws.mem_alexanderLevel_iff] at ha ⊢
  intro y m hm j
  obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map f hm
  have h := ha x m₁ h₁ j
  have h' : (C'.alexander y : ℚ) - (m₂ 0 : ℚ) ≤ C.alexander x := by
    exact_mod_cast (hf x y m₂ h₂).2
  rw [show (Finset.univ.filter fun i : Fin 1 => id i = j) = {0} from by
    rw [Subsingleton.elim j 0]; decide, Finset.sum_singleton] at h ⊢
  simp only [Finsupp.add_apply, Nat.cast_add]
  linarith

/-- A knot complex is a filtered complex for its Maslov grading and Alexander filtration. -/
theorem isFilteredComplex (C : KnotComplex G) :
    Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece C.maslov)
      (alexanderLevel id fun x _ => (C.alexander x : ℚ)) C.differential := by
  have := C.finite_generator
  have := Fintype.ofFinite G
  refine MinusLaws.isFilteredComplex C.maslov id (fun x _ => (C.alexander x : ℚ)) C.differential
    (fun x y m hm => ?_) (fun x y m hm j => ?_) C.differential_sq
  · rw [Fin.sum_univ_one]
    exact C.maslov_differential x y m hm
  · rw [show (Finset.univ.filter fun i : Fin 1 => id i = j) = {0} from by
      rw [Subsingleton.elim j 0]; decide, Finset.sum_singleton]
    exact_mod_cast C.alexander_differential x y m hm

/-- **The equivalences of knot complexes are the official filtered homotopy equivalences.**  For any
two knot complexes the data of an equivalence exist exactly if the complexes, with their Maslov
gradings and Alexander filtrations, are filtered chain homotopy equivalent over `F₂[U]`. -/
theorem nonempty_knotEquivalence_iff :
    Nonempty (KnotFloer.SurgeryFormula.KnotEquivalence C C') ↔
      FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece C.maslov)
        (alexanderLevel id fun x _ => (C.alexander x : ℚ)) C.differential (maslovPiece C'.maslov)
        (alexanderLevel id fun x _ => (C'.alexander x : ℚ)) C'.differential := by
  constructor
  · rintro ⟨E⟩
    refine ⟨isFilteredComplex C, isFilteredComplex C', E.toMap, E.invMap, E.homotopy, E.homotopy',
      fun e a ha => ?_, fun e a ha => ?_, fun e a => mem_maslovPiece E.isFilteredMap_homotopy,
      fun e a => mem_maslovPiece E.isFilteredMap_homotopy',
      fun s a => mem_alexanderLevel E.isFilteredMap_toMap,
      fun s a => mem_alexanderLevel E.isFilteredMap_invMap,
      fun s a => mem_alexanderLevel E.isFilteredMap_homotopy,
      fun s a => mem_alexanderLevel E.isFilteredMap_homotopy', E.toMap_comm, E.invMap_comm, ?_, ?_⟩
    · simpa using mem_maslovPiece E.isFilteredMap_toMap ha
    · simpa using mem_maslovPiece E.isFilteredMap_invMap ha
    · rw [add_comm, ← E.invMap_comp_toMap]
      exact LinearMap.ext fun a => (ZModModule.sub_eq_add _ _).symm
    · rw [add_comm, ← E.toMap_comp_invMap]
      exact LinearMap.ext fun a => (ZModModule.sub_eq_add _ _).symm
  · rintro ⟨-, -, φ, ψ, H, H', f₁, f₂, f₃, f₄, g₁, g₂, g₃, g₄, hφ, hψ, e₁, e₂⟩
    refine ⟨⟨φ, ψ, H, H', isFilteredMap_of_pieces (fun e a ha => ?_) g₁,
      isFilteredMap_of_pieces (fun e a ha => ?_) g₂, isFilteredMap_of_pieces f₃ g₃,
      isFilteredMap_of_pieces f₄ g₄, hφ, hψ, ?_, ?_⟩⟩
    · simpa using f₁ e a ha
    · simpa using f₂ e a ha
    · rw [add_comm (H ∘ₗ _), e₁]
      exact LinearMap.ext fun a => (ZModModule.sub_eq_add _ _).symm
    · rw [add_comm (H' ∘ₗ _), e₂]
      exact LinearMap.ext fun a => (ZModModule.sub_eq_add _ _).symm

end Published2.Links.KnotEquivalence
