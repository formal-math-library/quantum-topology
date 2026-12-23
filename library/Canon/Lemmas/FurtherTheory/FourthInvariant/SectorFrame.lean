/-
Chosen flux sectors as simplices of the nerve of the Picard 2-group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.AutSectors
import Canon.Lemmas.FurtherTheory.FourthInvariant.CochainDescent
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorNerve

/-!
# Sections of the projection `BPic(C) → BAut^br(C)`

* `FurtherTheory.FourthInvariant.AutSectors.projection_eq`: the projection takes simplices made of
  chosen flux sectors and identifications back.
* `FurtherTheory.FourthInvariant.mk_eq_mk_of_cochain`: cocycles of `BAut^br(C)` that become
  coboundaries over `BPic(C)`, of functions that change alike with the associativity isomorphisms,
  have the same class.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory Simplicial

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

namespace AutSectors

omit [IsAlgClosed k] [CharZero k] in
/-- The flux sector of one autoequivalence. -/
def sector (S : AutSectors C) (F : BraidedAutGroupoid k C.carrier) : Sector C :=
  ⟨F, S.module F, S.alpha F⟩

variable {hC : HasTrivialMugerCenter C.carrier}

/-- **The projection takes simplices of chosen sectors** and identifications back. -/
theorem projection_eq {S : AutSectors C} (t : S.Identifications) {ι : Type} [Preorder ι]
    (x : Simplex (BraidedAutGroupoid k C.carrier) ι) (y : (sectorClass hC).Simplex ι)
    (h : y.toFrame = ⟨fun i j p => S.sector (x.edge i j p), fun p q => t.1 (x.triangle p q)⟩) :
    projection y = x := by
  obtain ⟨edge, triangle, ht, a, ha⟩ := y
  obtain ⟨rfl, h⟩ := (BimodClass.SimplexFrame.mk.injEq ..).mp h
  obtain rfl : @triangle = fun _ _ _ p q => t.1 (x.triangle p q) := eq_of_heq h
  obtain ⟨e, T, hT, hU⟩ := x
  refine (Simplex.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
  funext i j l p q
  exact (((sectors hC).existsUnique_carries (i := S.sector (e i j p)) (j := S.sector (e j l q))
    (l := S.sector (e i l (p.trans q))) (t.1 (T p q))).choose_spec.2 _ (t.2 (T p q)).2).symm

end AutSectors

/-- **Cocycles of `BAut^br(C)` that become coboundaries over `BPic(C)`** have the same class when
the functions that they are coboundaries of change alike with the associativity isomorphisms. -/
theorem mk_eq_mk_of_cochain {hC : HasTrivialMugerCenter C.carrier}
    {c c' : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker}
    {u u' : (sectorClass hC).Simplex (Fin 4) → Additive kˣ}
    (hu : ∀ x z, u (x.scale z) - u x = u' (x.scale z) - u' x)
    (hc : ∀ x : (sectorClass hC).sSet _⦋4⦌,
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u ((sectorClass hC).sSet.δ i x) = c.1 (projection x))
    (hc' : ∀ x : (sectorClass hC).sSet _⦋4⦌,
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u' ((sectorClass hC).sSet.δ i x) = c'.1 (projection x)) :
    classifyingCohomology.mk c = classifyingCohomology.mk c' := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨S, ⟨t⟩⟩ := AutSectors.exists_identifications hC
  obtain ⟨a⟩ := t.nonempty_associators
  exact BimodClass.classifyingCohomology_mk_eq_mk (S := sectorClass hC) (M := S.sector)
    (t := fun e => t.1 e) (fun e => (t.2 e).1) (fun p q p' q' h => ⟨a p q p' q' h⟩)
    (p := projection) (fun x y h => AutSectors.projection_eq t x y h)
    (fun x y z h => by
      obtain rfl : y = x.scale z := BimodClass.Simplex.toPre_injective h
      exact hu x z) hc hc'

end FurtherTheory.FourthInvariant

end
