/-
Isomorphisms of prefactorization algebras by the products of two open subsets and the unit.
-/
import Canon.FieldTheory.BV.QuantumObservables.Statements.ScalarExtension
import Canon.Lemmas.FieldTheory.FiniteProducts

/-!
# Isomorphisms respect products of two open subsets and the unit

* `FurtherNotions.PrefactorizationAlgebra.exists_iso_iff`: isomorphisms of complexes on the open subsets
  form an isomorphism of prefactorization algebras exactly when they respect the products of two
  disjoint open subsets and the unit.
-/

universe v u w

open CategoryTheory TopologicalSpace
open _root_.PrefactorizationAlgebra (isFamily_pair listProd_pair)

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F G : PrefactorizationAlgebra.{v} R X}

/-- **An isomorphism of prefactorization algebras** is a family of isomorphisms of complexes that
respects the products of two disjoint open subsets and the unit. -/
theorem exists_iso_iff (f : ∀ U, F.obj U ≅ G.obj U) :
    (∃ e : Iso F G, e.app = f) ↔
      (∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
        (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q),
        (f W).hom.f r (F.mul hU hV h hr a b) =
          G.mul hU hV h hr ((f U).hom.f p a) ((f V).hom.f q b)) ∧
      (f ⊥).hom.f 0 F.one = G.one := by
  refine ⟨?_, fun h => ⟨.ofMul f h.1 h.2, rfl⟩⟩
  rintro ⟨e, rfl⟩
  constructor
  · intro U V W hU hV h p q r hr a b
    let K : Fin 2 → Opens X := Fin.cases U fun _ => V
    let n : Fin 2 → ℤ := Fin.cases p fun _ => q
    have hK : ∀ i, K i ≤ W := Fin.cases hU fun _ => hV
    have hd : Pairwise fun i j => Disjoint (K i) (K j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, h, h.symm, (hij rfl).elim]
    have key : ∀ (H : PrefactorizationAlgebra.{v} R X) (x : ∀ i, (H.obj (K i)).X (n i)),
        H.prod K hK hd ((Fin.sum_univ_two n).trans hr) x = H.mul hU hV h hr (x 0) (x 1) :=
      fun H x =>
        have hx := isFamily_pair hU hV h hr (x 0) (x 1)
        (H.finiteProducts_prod hK hd _ x hx).symm.trans (listProd_pair hU hV h hr hx)
    let x : ∀ i, (F.obj (K i)).X (n i) := Fin.cases a fun _ => b
    exact (congrArg ((e.app W).hom.f r) (key F x)).symm.trans
      ((e.app_prod K hK hd _ x).trans (key G _))
  · have h := e.app_prod (k := 0) Fin.elim0 (W := ⊥) (fun i => i.elim0) (fun i => i.elim0)
      (p := Fin.elim0) (r := 0) (by simp) fun i => i.elim0
    simpa [PrefactorizationAlgebra.prod, F.extend_refl, G.extend_refl] using h

end FurtherNotions.PrefactorizationAlgebra
