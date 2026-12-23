/-
The arrows of Rouquier's category `B` in the quiver Hecke algebras: the proofs' map and the official
one.
-/
import Canon.Lemmas.KacMoody.HalfKLR
import Canon.Published3.KacMoody.QuiverHecke

/-!
# The arrows of Rouquier's category `B` in the quiver Hecke algebras

The proofs' comparison of the arrows of `B` with the quiver Hecke algebra `R(ν)` is the official map
between words of content `ν`.

## Main results

* `Published3.Links.HalfQuiverHecke.halfKLR_eq_toKLR`
-/

namespace Published3.Links.HalfQuiverHecke

open CategoryTheory PresentedBicategory MulOpposite
open _root_.KacMoody KLRAlgebra Published3.KacMoody

universe u w

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

/-- The two elements of a layer agree at the sequence at which the layer starts. -/
theorem layerElement_mul_idem (l : Layer I (HalfGen I)) {i : Seq ν}
    (h : List.ofFn i = l.1 ++ l.2.1.dom ++ l.2.2) :
    layerElement Q ν l * idem Q i = layerKLR Q ν l * idem Q i := by
  obtain ⟨u, ⟨s, _ | t⟩, v⟩ := l
  · have hl := (ofFn_eq_iff.1 h).1
    have hw : u ++ s :: v = List.ofFn i.1 := by simpa [HalfGen.dom] using h.symm
    let a : Fin (Multiset.card ν) := ⟨u.length, by simp [HalfGen.dom] at hl; omega⟩
    rw [layerElement_dot a rfl, layerKLR_dot i.coe_ofFn hw a rfl, Seq.ofWord_ofFn, dot_mul_idem,
      dotSum_mul_idem]
  · obtain ⟨a, ha, -, -, -⟩ := exists_position (s := s) (t := t) (v := v)
      (by simpa [HalfGen.dom] using h)
    have hw : u ++ s :: t :: v = List.ofFn i.1 := by simpa [HalfGen.dom] using h.symm
    rw [layerElement_cross a ha.symm, layerKLR_cross i.coe_ofFn hw a ha, Seq.ofWord_ofFn,
      cross_mul_idem, crossSum_mul_idem]

/-- The two elements of a diagram agree at the sequence at which it starts. -/
theorem prod_mul_idem (d : List (Layer I (HalfGen I))) {i : Seq ν} {y : List I}
    (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod ()
      (List.ofFn i) y d) :
    unop (diagramElement Q ν (d.map (FreeAlgebra.ι k)).prod) * idem Q i =
      diagKLR Q ν (d.map (FreeAlgebra.ι k)).prod * idem Q i := by
  induction d generalizing i with
  | nil => simp
  | cons l d ih =>
    obtain ⟨h1, h2, hx, hd⟩ := hd
    obtain ⟨j, hj, hl⟩ := exists_diagramElement_mul_idem (Q := Q) [l] (i := i) ⟨h1, h2, hx, rfl⟩
    simp only [List.map_cons, List.map_nil, List.prod_singleton, diagramElement_ι, unop_op] at hl
    rw [← hj] at hd
    simp only [List.map_cons, List.prod_cons, map_mul, unop_mul, diagramElement_ι, unop_op,
      diagKLR_mul, diagKLR_ι, mul_assoc]
    rw [hl, ← mul_assoc, ih hd, mul_assoc, ← hl, layerElement_mul_idem l hx]

/-- The two elements of a linear combination of diagrams agree. -/
theorem wordIdem_mul_diagKLR_eq {i j : Seq ν} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () (List.ofFn i) (List.ofFn j)) :
    wordIdem Q ν (List.ofFn j) * diagKLR Q ν m = unop (diagramElement Q ν m) * idem Q i := by
  rw [wordIdem_mul_diagKLR hm, wordIdem_ofFn]
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact (prod_mul_idem d hd).symm
  | zero => simp
  | add m m' _ _ ih ih' => rw [diagKLR_add, map_add, unop_add, add_mul, add_mul, ih, ih']
  | smul c m _ ih => rw [diagKLR_smul, map_smul, unop_smul, smul_mul_assoc, smul_mul_assoc, ih]

/-- **The element of an arrow of `B`** in the quiver Hecke algebra `R(ν)` is the official one, for
an arrow between two sequences of content `ν`. -/
theorem halfKLR_eq_toKLR {i j : Seq ν}
    (f : B.word k Q (List.ofFn i) ⟶ B.word k Q (List.ofFn j)) :
    halfKLR Q ν _ _ f = toKLR Q i j f := by
  obtain ⟨m, hm, rfl⟩ := exists_cell f
  exact wordIdem_mul_diagKLR_eq hm

end Published3.Links.HalfQuiverHecke
