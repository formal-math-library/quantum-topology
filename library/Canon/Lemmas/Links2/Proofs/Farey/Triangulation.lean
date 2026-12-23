import Canon.Lemmas.Links2.Farey.Geodesic
import Canon.Lemmas.Links2.Proofs.Farey.Triangle
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Base
import Canon.Published2.Farey.Triangulation

/-!
# The Farey triangulation of a quotient of the upper half plane

The proofs triangulate the quotients by subgroups of a free product of groups of orders two and
three by the edges of the Farey tessellation, `Canon.Farey.Triangulation.base`. Officially the
subgroups consist of matrices, and the edges of the triangulation are arcs in the quotient, the
images of the edges of the tessellation. The edges in the proofs correspond to these arcs.

## Main definition

* `Published2.Links.Farey.matrixGroup G`: the matrices that act on the cusps as the words in `G` do.

## Main statement

* `Published2.Links.Farey.exists_edgeEquiv`: the two triangulations have the same edges.
-/

namespace Published2.Links.Farey

open FareySet.Modular Published2.Farey Published2.Farey.Tessellation
open scoped MatrixGroups

/-- The matrices that act on the cusps as the words in a subgroup of the free product do. -/
def matrixGroup (G : Subgroup Canon.ModularWord) : Subgroup SL(2, ℤ) where
  carrier := {g | ∃ w ∈ G, ∀ a : Canon.FareyCusp, w • a = g • a}
  mul_mem' := by
    rintro g h ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
    exact ⟨v * w, mul_mem hv hw, fun a => by rw [mul_smul, mul_smul, hw', hv']⟩
  one_mem' := ⟨1, one_mem G, fun a => by rw [one_smul, one_smul]⟩
  inv_mem' := by
    rintro g ⟨w, hw, hw'⟩
    exact ⟨w⁻¹, inv_mem hw, fun a => by rw [inv_smul_eq_iff, hw', smul_inv_smul]⟩

/-- Two pairs of cusps are translates under a group of words exactly if they are under the group of
matrices. -/
theorem exists_matrixGroup_iff {G : Subgroup Canon.ModularWord} {a b a' b' : Canon.FareyCusp} :
    (∃ g : matrixGroup G, s(g • cuspEquiv a, g • cuspEquiv b) = s(cuspEquiv a', cuspEquiv b')) ↔
      ∃ w ∈ G, w • a = a' ∧ w • b = b' ∨ w • a = b' ∧ w • b = a' := by
  have key : ∀ {g : SL(2, ℤ)} {w : Canon.ModularWord}, (∀ a : Canon.FareyCusp, w • a = g • a) →
      (s(g • cuspEquiv a, g • cuspEquiv b) = s(cuspEquiv a', cuspEquiv b') ↔
        w • a = a' ∧ w • b = b' ∨ w • a = b' ∧ w • b = a') := fun h => by
    simp only [← cuspEquiv_smul, ← h, Sym2.eq_iff, cuspEquiv.injective.eq_iff]
  constructor
  · rintro ⟨⟨g, w, hw, h⟩, e⟩
    exact ⟨w, hw, (key h).1 e⟩
  · rintro ⟨w, hw, e⟩
    obtain ⟨g, h⟩ := Canon.ModularWord.exists_matrix w
    exact ⟨⟨g, w, hw, h⟩, (key h).2 e⟩

variable {I : Type*} [Finite I] {G : I → Subgroup Canon.ModularWord}
  (hfin : ∀ i, (G i).FiniteIndex)
  (hrot : ∀ i, ∀ w : Canon.ModularWord, w * Canon.ModularWord.rotGen * w⁻¹ ∉ G i)

/-- The edges of the triangulation in the proofs are the official edges of the quotients: the edge
below a chord is the image of the geodesic with the same ends. -/
theorem exists_edgeEquiv :
    ∃ e : (Canon.Farey.Triangulation.base hfin hrot).Edge ≃ Σ i, triangulation (matrixGroup (G i)),
      ∀ (x : (Canon.Farey.Triangulation.base hfin hrot).Dart)
        (A : triangulation (matrixGroup (G x.idx))),
        e (Canon.Farey.Triangulation.edgeOf _ (Canon.Farey.Triangulation.mkDart _ x)) =
          ⟨x.idx, A⟩ ↔ Quotient.mk _ '' geodesic (cuspEquiv x.src) (cuspEquiv x.dst) = A.1 := by
  set B := Canon.Farey.Triangulation.base hfin hrot
  -- the orbit of an oriented chord
  let f : B.Dart → Σ i, Edge (matrixGroup (G i)) := fun x =>
    ⟨x.idx, Quotient.mk (edgeSetoid _)
      ⟨(cuspEquiv x.src, cuspEquiv x.dst), (isEdge_cuspEquiv _ _).2 x.chord⟩⟩
  have key : ∀ x y : B.Dart, f x = f y ↔ B.edgeOf (B.mkDart x) = B.edgeOf (B.mkDart y) := by
    rintro ⟨i, a, b, hx⟩ ⟨j, a', b', hy⟩
    refine Iff.trans ?_ (B.edgeOf_eq_iff.trans
      (or_congr (eq_comm.trans Canon.Farey.Triangulation.mkDart_eq_iff)
        (eq_comm.trans Canon.Farey.Triangulation.mkDart_eq_iff))).symm
    constructor
    · intro h
      obtain rfl : i = j := congrArg Sigma.fst h
      obtain ⟨w, hw, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ :=
        exists_matrixGroup_iff.1 (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
      · exact Or.inl ⟨rfl, w, hw, e₁, e₂⟩
      · exact Or.inr ⟨rfl, w, hw, e₂, e₁⟩
    · have aux : ∀ (hij : i = j) (w : Canon.ModularWord), w ∈ G i →
          w • a = a' ∧ w • b = b' ∨ w • a = b' ∧ w • b = a' →
            f ⟨i, a, b, hx⟩ = f ⟨j, a', b', hy⟩ := by
        rintro rfl w hw h
        exact Sigma.ext rfl (heq_of_eq (Quotient.sound (exists_matrixGroup_iff.2 ⟨w, hw, h⟩)))
      rintro (⟨hij, w, hw, e₁, e₂⟩ | ⟨hij, w, hw, e₁, e₂⟩)
      · exact aux hij w hw (Or.inl ⟨e₁, e₂⟩)
      · exact aux hij w hw (Or.inr ⟨e₂, e₁⟩)
  have hq : Function.Surjective fun x : B.Dart => B.edgeOf (B.mkDart x) := fun e => by
    obtain ⟨o, rfl⟩ := Quotient.exists_rep e
    obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    exact ⟨x, rfl⟩
  have hF : ∀ x, f (Function.surjInv hq (B.edgeOf (B.mkDart x))) = f x := fun x =>
    (key _ _).2 (Function.surjInv_eq hq _)
  choose E hE using fun i => exists_edge_equiv (matrixGroup (G i))
  refine ⟨(Equiv.ofBijective (fun e => f (Function.surjInv hq e)) ⟨fun e e' h => ?_, ?_⟩).trans
    (Equiv.sigmaCongrRight E), fun x A => ?_⟩
  · obtain ⟨x, rfl⟩ := hq e
    obtain ⟨y, rfl⟩ := hq e'
    exact (key x y).1 ((hF x).symm.trans (h.trans (hF y)))
  · rintro ⟨i, c⟩
    obtain ⟨⟨⟨u, v⟩, h⟩, rfl⟩ := Quotient.exists_rep c
    obtain ⟨a, rfl⟩ := cuspEquiv.surjective u
    obtain ⟨b, rfl⟩ := cuspEquiv.surjective v
    exact ⟨B.edgeOf (B.mkDart ⟨i, a, b, (isEdge_cuspEquiv a b).1 h⟩), hF _⟩
  · refine (Eq.congr_left (congrArg (Equiv.sigmaCongrRight E) (hF x))).trans ?_
    refine Iff.trans ?_ (Eq.congr_left (hE x.idx _ _ ((isEdge_cuspEquiv _ _).2 x.chord)))
    refine Iff.trans ?_ Subtype.ext_iff
    exact Sigma.mk.inj_iff.trans ((and_iff_right rfl).trans heq_iff_eq)

end Published2.Links.Farey
