/-
The Conway polynomial of a closed braid diagram.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.LinkPoly.HomflyMove
import Canon.Lemmas.FurtherProofs.RationalSurgery.Braid.ClosureDiagram.Skein
import Canon.Lemmas.FurtherProofs.RationalSurgery.Burau.Conway
import Canon.Lemmas.FurtherProofs.RationalSurgery.Hecke.SkeinUnique

/-!
# The Conway polynomial of a closed braid diagram

A function on oriented link diagrams with the relations of the Conway polynomial, that is the
HOMFLY-PT relations with the parameters `a = 1` and `z`, takes on the closure diagram of a braid
word the value `Burau.conwayPolynomial` of the braid: the polynomial that the Burau
representation gives.

As a function on braids the value on the closure diagram is invariant under the Markov moves,
satisfies the skein relation of the braid group and is `1` at the braid on one strand; so is
the Conway polynomial of the Burau representation, and there is only one such function.
-/

open Braid FurtherProofs.RationalSurgery.Braid Diagram

namespace FurtherProofs.RationalSurgery.LinkPoly

open _root_.LinkPoly

/-- **The Conway polynomial of a closed braid diagram.**  A function `F` on oriented diagrams
with the relations of the Conway polynomial, the HOMFLY-PT relations with `a = 1`, takes on the
closure diagram of a word `w` on `n + 1` strands the value `Burau.conwayPolynomial` of the braid
of `w`. -/
theorem IsHomflyPT.apply_closureDiagram_eq_conwayPolynomial
    {F : (Σ D : Diagram.PD, D.Orientation) → Polynomial ℤ}
    (hF : IsHomflyPT (1 : (Polynomial ℤ)ˣ) Polynomial.X F) {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) :
    F ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ =
      Burau.conwayPolynomial (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) := by
  -- the value on the closure diagram as a function on braids
  set P : (Σ n, BraidGroup n) → Polynomial ℤ := fun x =>
    F ⟨closureDiagram (exists_mk_eq x.2).choose, closureOrientation (exists_mk_eq x.2).choose⟩
    with hP
  -- invariance and the skein relation in the form, with planarity hypotheses, that the lemmas on
  -- closures of braids take
  have hinv : ∀ X Y : Σ D : PD, D.Orientation, X.1.IsPlanar → Y.1.IsPlanar →
      (PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ X Y) →
        F X = F Y := by
    intro X Y _ _ h
    exact hF.invariant X Y Fact.out Fact.out h
  have hsk : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, Dp.1.IsPlanar →
      PD.IsSkeinTriple Dp Dm D0 → F Dp - F Dm = Polynomial.X * F D0 := by
    intro Dp Dm D0 _ ht
    have h : ((1 : (Polynomial ℤ)ˣ) : Polynomial ℤ) * F Dp -
        (((1 : (Polynomial ℤ)ˣ)⁻¹ : (Polynomial ℤ)ˣ) : Polynomial ℤ) * F Dm =
          Polynomial.X * F D0 := hF.skein Dp Dm D0 Fact.out ht
    rwa [inv_one, Units.val_one, one_mul, one_mul] at h
  have hstep : ∀ X Y : Σ D : PD, D.Orientation, X.1.IsPlanar → Y.1.IsPlanar →
      (PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨
        ∃ τ ∈ (Set.univ : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)),
          PD.IsOrientedMove τ X Y) → F X = F Y :=
    fun X Y _ _ h => hF.eq_of_step (h.imp id fun ⟨τ, _, hτ⟩ => ⟨τ, hτ⟩)
  have hPmk : ∀ {m : ℕ} (u : List (Fin (m - 1) × Bool)),
      P ⟨m, BraidGroup.mk m (FreeGroup.mk u)⟩ = F ⟨closureDiagram u, closureOrientation u⟩ :=
    fun {m} u => apply_closure_eq_of_mk_eq hstep (fun _ => Set.mem_univ _) (Set.mem_univ _)
      (exists_mk_eq (BraidGroup.mk m (FreeGroup.mk u))).choose_spec
  have hM : ∀ x y : Σ n, BraidGroup n, MarkovEquiv x y → P x = P y := fun x y h =>
    apply_closure_eq_of_markovEquiv hstep (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
      (Set.mem_univ _) h _ _ (exists_mk_eq x.2).choose_spec (exists_mk_eq y.2).choose_spec
  rw [← hPmk w]
  have : Invertible (1 : Polynomial ℤ) := invertibleOne
  -- the Conway polynomial as a function on the braids with any number of strands
  set C : (Σ n, BraidGroup n) → Polynomial ℤ :=
    extendByZero fun _ _ β => Burau.conwayPolynomial β with hC
  have hCM : ∀ x y : Σ n, BraidGroup n, MarkovEquiv x y → C x = C y :=
    extendByZero_markovEquiv Burau.conwayPolynomial_spec.1
  have h := HeckeAlgebraB.eq_of_skein_of_markov (R := Polynomial ℤ) (a := Polynomial.X)
    (P := P) (P' := C)
    (fun m h => by simpa using h)
    (fun _ α β => (hM _ _ (MarkovEquiv.of_move (MarkovMove.conj' α β))).symm)
    (fun _ α β => (hCM _ _ (MarkovEquiv.of_move (MarkovMove.conj' α β))).symm)
    (fun _ β => (hM _ _ (MarkovEquiv.of_move (MarkovMove.stab β))).symm)
    (fun _ β => (hCM _ _ (MarkovEquiv.of_move (MarkovMove.stab β))).symm)
    (fun _ β => (hM _ _ (MarkovEquiv.of_move (MarkovMove.stab_inv β))).symm)
    (fun _ β => (hCM _ _ (MarkovEquiv.of_move (MarkovMove.stab_inv β))).symm)
    (fun m x y i => ?_)
    (fun m x y i => by
      rw [smul_eq_mul]
      exact extendByZero_skein Burau.conwayPolynomial_spec.2.2 m x y i)
    ?_ n (BraidGroup.mk (n + 1) (FreeGroup.mk w))
  · rw [h, hC, extendByZero_mk]
  · obtain ⟨wx, rfl⟩ := exists_mk_eq x
    obtain ⟨wy, rfl⟩ := exists_mk_eq y
    have e1 : BraidGroup.mk m (FreeGroup.mk wx) * BraidGroup.σ i *
        BraidGroup.mk m (FreeGroup.mk wy) =
        BraidGroup.mk m (FreeGroup.mk (wx ++ (i, true) :: wy)) := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
        mul_assoc]
      rfl
    have e2 : BraidGroup.mk m (FreeGroup.mk wx) * (BraidGroup.σ i)⁻¹ *
        BraidGroup.mk m (FreeGroup.mk wy) =
        BraidGroup.mk m (FreeGroup.mk (wx ++ (i, false) :: wy)) := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
        mul_assoc]
      have f : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [f, map_inv]
      rfl
    have e3 : BraidGroup.mk m (FreeGroup.mk wx) * BraidGroup.mk m (FreeGroup.mk wy) =
        BraidGroup.mk m (FreeGroup.mk (wx ++ wy)) := by
      rw [← FreeGroup.mul_mk, map_mul]
    rw [e1, e2, e3, hPmk, hPmk, hPmk, smul_eq_mul]
    obtain ⟨Pp, Mm, Z, ht, hPp, hMm, hZ, eP, eM, eZ⟩ :=
      exists_isSkeinTriple_closureDiagram_mid wx wy i
    have h := hsk Pp Mm Z hPp ht
    rw [← hinv Pp ⟨_, closureOrientation (wx ++ (i, true) :: wy)⟩ hPp
        (isPlanar_closureDiagram _) (Or.inl eP),
      ← hinv Mm ⟨_, closureOrientation (wx ++ (i, false) :: wy)⟩ hMm
        (isPlanar_closureDiagram _) (Or.inl eM),
      ← hinv Z ⟨_, closureOrientation (wx ++ wy)⟩ hZ (isPlanar_closureDiagram _)
        (Or.inl eZ)]
    exact h
  · rw [hC, extendByZero_mk, Burau.conwayPolynomial_one_strand]
    have h1 : (1 : BraidGroup 1) = BraidGroup.mk 1 (FreeGroup.mk []) := rfl
    rw [h1, hPmk]
    exact hF.unknot _ rfl (by decide)

end FurtherProofs.RationalSurgery.LinkPoly
