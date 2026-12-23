/-
A handle crosses a seam at the cost of reconnecting seams twice.
-/
import Canon.Lemmas.ClarkMorrisonWalker.HalvedHandles
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.GenusTransfer
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.SeamReversal

/-!
# Handles cross seams

A seam and a parallel copy of it are made one by reconnecting them, on either side of the annulus
between them, and this adds a handle on the other side.  So modulo the relation that reconnects
seams a handle on one side of a seam is a multiple of one on the other side, without any dot.

## Main results

* `FurtherTheory.Fringe.exists_doubleCut`: the disc in which a doubled seam is reconnected.
* `FurtherTheory.Fringe.addHandle_across_mem`: a handle crosses a seam.
* `FurtherTheory.Fringe.insertPicture_sub_mem`: a relation between two pictures holds in any ball.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum Function ClarkMorrisonWalker LocalPicture DisorientedSurface DotReplacement
  HalvedHandles

namespace FurtherTheory.Fringe

variable {S T : DisorientedSmoothing} {R : Type} [CommRing R]

section closed

variable [IsEmpty (EndMark S T)] {Z K : Type} [Finite Z] [Finite K]

/-- A disc across a doubled seam is cut out: one picture put there gives the doubled seam, the other
one seam and a handle more on its other side. -/
theorem exists_doubleCut (piece : BoundaryPiece S T Z → K) (g : K → ℕ) (w : Z) (b : Bool) :
    ∃ f : DisorientedSurface S (T.disjointUnion fourMarks),
      (f.comp ((SeamMerge.picture b).insertPicture T)).IsHomeomorphic (ofGenus
        (fun p : BoundaryPiece S T (Option Z) =>
          piece (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p)) g) ∧
        (f.comp ((SeamMerge.picture !b).insertPicture T)).IsHomeomorphic
          (ofGenus piece (g + Pi.single (piece (inr (inr (w, !b)))) 1)) := by
  let Y : DisorientedSurface S T := ofGenus (fun p : BoundaryPiece S T (Option Z) =>
    piece (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p)) g
  let M : DisorientedSurface S T := ofGenus piece (g + Pi.single (piece (inr (inr (w, !b)))) 1)
  let _ : Fintype Y.Region := Fintype.ofFinite _
  have he : ∀ q : K, 2 - 2 * (((g + Pi.single (piece (inr (inr (w, !b)))) 1 : K → ℕ) q : ℕ) : ℤ) -
      Nat.card {p // piece p = q} =
        2 - 2 * (g q : ℤ) - Nat.card {p : BoundaryPiece S T (Option Z) //
          piece (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p) = q} +
          (if piece (inr (inr (w, b))) = q then 1 else 0) -
            if piece (inr (inr (w, !b))) = q then 1 else 0 := fun q => by
    rw [natCard_double piece w q, Pi.add_apply, Pi.single_apply]
    cases b <;> simp only [Bool.not_true, Bool.not_false, eq_comm (a := q)] <;> split_ifs <;>
      push_cast <;> ring
  refine ⟨SeamMerge.cut Y b (fun s => bif s then some w else none) (Option.some_ne_none w) rfl,
    SeamMerge.cut_comp_picture Y b _ _ rfl b (M := Y) id id id id (fun _ => rfl) (fun _ => rfl)
      (.inl rfl) rfl (fun _ => .inl rfl) (fun _ => .inl rfl)
      (fun p => by rcases p with c | c | x <;> rfl)
      (fun q => by rw [sum_ite_id]; exact (add_sub_cancel_right _ _).symm)
      fun q => (sum_ite_id _ _).symm,
    SeamMerge.cut_comp_picture Y b _ _ rfl (!b) (M := M) (·.getD w) some id id (fun _ => rfl)
      (fun _ => rfl) (.inr rfl) rfl ?_ (fun _ => .inl rfl)
      (fun p => by rcases p with c | c | z <;> rfl)
      (fun q => (he q).trans (congrArg (· + _ - _) (sum_ite_id Y.euler q)).symm)
      fun q => (sum_ite_id Y.dots q).symm⟩
  rintro (_ | w')
  exacts [.inr ⟨Bool.not_ne_self b, rfl, rfl⟩, .inl rfl]

/-- **A handle crosses a seam** at the cost of the relation that reconnects seams, used twice. -/
theorem single_across_mem {L : Set (LocalCombination R)} {a : R}
    (hL : (⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams a⟩ :
      LocalCombination R) ∈ L) (piece : BoundaryPiece S T Z → K) (g : K → ℕ) (w : Z) :
    (single (ofGenus piece (g + Pi.single (piece (inr (inr (w, true)))) 1)) :
        Free.of R S ⟶ Free.of R T) -
      a ^ 2 • single (ofGenus piece (g + Pi.single (piece (inr (inr (w, false)))) 1)) ∈
        relationSpan L _ _ := by
  obtain ⟨f, h₁, h₂⟩ := exists_doubleCut piece g w true
  obtain ⟨f', h₁', h₂'⟩ := exists_doubleCut piece g w false
  have h := comp_glue_mem (T := T) hL (single f)
  have h' := comp_glue_mem (T := T) hL (single f')
  rw [glueRelation_sub, Preadditive.comp_sub, Linear.comp_smul] at h h'
  rw [show single f ≫ single (facingSeams.insertPicture T) = _ from single_comp h₁,
    show single f ≫ single (turnedSeams.insertPicture T) = _ from single_comp h₂] at h
  rw [show single f' ≫ single (facingSeams.insertPicture T) = _ from single_comp h₂',
    show single f' ≫ single (turnedSeams.insertPicture T) = _ from single_comp h₁'] at h'
  convert add_mem h' (Submodule.smul_mem _ a h) using 1
  rw [smul_sub, smul_smul, sq]
  abel

/-- A handle on a region of a surface without dots. -/
theorem exists_isHomeomorphic_addHandle (Y : DisorientedSurface S T) (hd : ∀ r, Y.dots r = 0) :
    ∃ g : Y.Region → ℕ, ∀ r,
      (addHandle Y r).IsHomeomorphic (ofGenus Y.regionOf (g + Pi.single r 1)) := by
  choose g hg using Y.exists_genus_closedSeams
  have he : ∀ r q : Y.Region, 2 - 2 * ((g q + (Pi.single r 1 : Y.Region → ℕ) q : ℕ) : ℤ) -
      Nat.card {p // Y.regionOf p = q} = Y.euler q - if q = r then 2 else 0 := fun r q => by
    rw [hg q, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  exact ⟨g, fun r => ⟨Equiv.refl _, Equiv.refl _, fun m => isEmptyElim m,
    fun p => by rcases p with c | c | z <;> rfl, he r, fun q => (hd q).symm⟩⟩

/-- **A handle crosses a seam** of a surface without dots. -/
theorem addHandle_across_mem {L : Set (LocalCombination R)} {a : R}
    (hL : (⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams a⟩ :
      LocalCombination R) ∈ L) (Y : DisorientedSurface S T) (hd : ∀ r, Y.dots r = 0) (z : Y.Seam) :
    (single (addHandle Y (Y.regionOf (inr (inr (z, true))))) : Free.of R S ⟶ Free.of R T) -
      a ^ 2 • single (addHandle Y (Y.regionOf (inr (inr (z, false))))) ∈ relationSpan L _ _ := by
  obtain ⟨g, hg⟩ := exists_isHomeomorphic_addHandle Y hd
  rw [single_congr (hg _), single_congr (hg _)]
  exact single_across_mem hL Y.regionOf g z

end closed

/-- A picture is zero modulo relations in every ball if it is in one. -/
theorem insertPicture_sub_mem {L : Set (LocalCombination R)} {M : DisorientedSmoothing}
    {P Q : DisorientedSurface M DisorientedSmoothing.empty} {a : R}
    (h : (single P : Free.of R M ⟶ Free.of R _) - a • single Q ∈ relationSpan L _ _)
    (T : DisorientedSmoothing) :
    (single (P.insertPicture T) : Free.of R _ ⟶ Free.of R T) - a • single (Q.insertPicture T) ∈
      relationSpan L _ _ := by
  have key : ∀ X : DisorientedSurface M DisorientedSmoothing.empty,
      (single (X.insertPicture T) : Free.of R _ ⟶ Free.of R T) =
        (single ((product _).carry (unionComm M T) (.refl _)) ≫ besideMap T (single X)) ≫
          single ((product _).carry (.refl _) (besideEmpty T)) := fun X => by
    rw [show besideMap T (single X : Free.of R M ⟶ Free.of R _) = single (X.beside T) from
        Finsupp.mapDomain_single, ← single_congr (isHomeomorphic_carry_beside X T),
      ← single_comp ((carry_comp_carry (X.beside T) (product _) (unionComm M T) (.refl _)
        (besideEmpty T)).trans ((isHomeomorphic_comp_product _).carry _ _)),
      ← single_comp ((carry_comp_carry (product _) (X.beside T) (unionComm M T) (.refl _)
        (.refl _)).trans ((isHomeomorphic_product_comp _).carry _ _)), single_congr (carry_refl _)]
  rw [key, key, ← Linear.smul_comp, ← Linear.comp_smul, ← map_smul, ← Preadditive.sub_comp,
    ← Preadditive.comp_sub, ← map_sub]
  exact mem_relationSpan_comp (comp_mem_relationSpan _ (besideMap_mem_relationSpan T h)) _

end FurtherTheory.Fringe

end
