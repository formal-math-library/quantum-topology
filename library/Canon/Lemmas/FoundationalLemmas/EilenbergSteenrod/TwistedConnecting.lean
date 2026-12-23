import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.SingularTheory
import Mathlib.Topology.Order.IntermediateValue

/-!
# A connecting homomorphism that is not natural

Relative singular cohomology keeps all its long exact sequences when its connecting homomorphism
changes sign on the pairs whose space is compact.  The result is not natural: along the inclusion
of `([0, 1], {0, 1})` in `(ℝ, {0, 1})` it fails over `ℚ`.  So exactness, homotopy invariance,
excision and dimension do not imply naturality of the connecting homomorphism.

## Main results

* `FoundationalLemmas.EilenbergSteenrod.Singular.twistedδ`: the twisted connecting homomorphism.
* `exact_mid_twisted`, `exact_right_twisted`: the sequences stay exact.
* `exists_twisted_not_natural`: a class on which naturality fails.
-/

open CategoryTheory Opposite Topology

noncomputable section

namespace FoundationalLemmas.EilenbergSteenrod.Singular

open TopPair (incl)

variable (R : Type) [CommRing R]

open Classical in
/-- The sign of a pair: `-1` if its space is compact and `1` otherwise. -/
def sign (P : TopPair.{0}) : Rˣ :=
  if CompactSpace P.fst then -1 else 1

/-- The connecting homomorphism multiplied by the sign of the pair. -/
def twistedδ (q : ℕ) (P : TopPair.{0}) :
    (H R q).obj (op (incl.obj P.snd)) ⟶ (H R (q + 1)).obj (op P) :=
  ModuleCat.ofHom ((sign R P : R) • connectingHom R q P)

/-- The twisted sequence is exact at `H^q(A)`. -/
theorem exact_mid_twisted (q : ℕ) (P : TopPair.{0}) :
    Function.Exact ((H R q).map (incl.map P.map).op).hom (twistedδ R q P).hom := fun c =>
  Iff.trans (((sign R P).isUnit.smul_eq_zero).trans Iff.rfl) (exact_mid R q P c)

/-- The twisted sequence is exact at `H^{q+1}(X, A)`. -/
theorem exact_right_twisted (q : ℕ) (P : TopPair.{0}) :
    Function.Exact (twistedδ R q P).hom ((H R (q + 1)).map (TopPair.j P).op).hom := fun c => by
  refine (exact_right R q P c).trans ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(↑(sign R P)⁻¹ : R) • a, ?_⟩
    change (sign R P : R) • connectingHom R q P ((↑(sign R P)⁻¹ : R) • a) = connectingHom R q P a
    exact (congrArg ((sign R P : R) • ·) ((connectingHom R q P).map_smul _ a)).trans
      ((smul_smul _ _ _).trans (by rw [Units.mul_inv, one_smul]))
  · rintro ⟨a, rfl⟩
    exact ⟨(sign R P : R) • a, (connectingHom R q P).map_smul _ a⟩

/-- The inclusion of the segment in the line. -/
def segmentInLine : TopCat.of unitInterval ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The line relative to the two ends of the segment. -/
abbrev lineEnds : TopPair.{0} :=
  TopPair.of (segmentEnds.map ≫ segmentInLine)
    (IsEmbedding.subtypeVal.comp segmentEnds.isEmbedding_map)

/-- The inclusion of `([0, 1], {0, 1})` in `(ℝ, {0, 1})`. -/
def segmentEndsInLine : segmentEnds ⟶ lineEnds :=
  TopPair.ofHom segmentInLine (𝟙 segmentEnds.snd) (by ext; rfl)

/-- Along the inclusion of the segment in the line, the twisted connecting homomorphism does not
commute with the induced maps. -/
theorem exists_twisted_not_natural :
    ∃ a : (H ℚ 0).obj (op (incl.obj lineEnds.snd)),
      ((H ℚ 1).map segmentEndsInLine.op).hom ((twistedδ ℚ 0 lineEnds).hom a) ≠
        (twistedδ ℚ 0 segmentEnds).hom
          (((H ℚ 0).map (incl.map (TopPair.Hom.snd segmentEndsInLine)).op).hom a) := by
  classical
  obtain ⟨z, hz⟩ := @exists_ne _ (nontrivial_segment_ends ℚ) (0 : (H ℚ 1).obj (op segmentEnds))
  have hj : ((H ℚ 1).map (TopPair.j segmentEnds).op).hom z = 0 :=
    (ModuleCat.subsingleton_of_isZero (isZero_segment ℚ 1 one_ne_zero)).elim _ _
  obtain ⟨b, hb⟩ := (exact_right ℚ 0 segmentEnds z).1 hj
  refine ⟨b, fun h => hz ?_⟩
  have hid : ((H ℚ 0).map (incl.map (TopPair.Hom.snd segmentEndsInLine)).op).hom b = b :=
    congrArg (fun φ => ModuleCat.Hom.hom φ b) (show (H ℚ 0).map
      (incl.map (𝟙 segmentEnds.snd)).op = 𝟙 _ by rw [incl.map_id, op_id, (H ℚ 0).map_id])
  have hnat := congrArg (fun φ => ModuleCat.Hom.hom φ b)
    ((δ ℚ 0).naturality segmentEndsInLine.op)
  change connectingHom ℚ 0 segmentEnds
      (((H ℚ 0).map (incl.map (TopPair.Hom.snd segmentEndsInLine)).op).hom b) =
    ((H ℚ 1).map segmentEndsInLine.op).hom (connectingHom ℚ 0 lineEnds b) at hnat
  change ((H ℚ 1).map segmentEndsInLine.op).hom
      ((sign ℚ lineEnds : ℚ) • connectingHom ℚ 0 lineEnds b) =
    (sign ℚ segmentEnds : ℚ) • connectingHom ℚ 0 segmentEnds
      (((H ℚ 0).map (incl.map (TopPair.Hom.snd segmentEndsInLine)).op).hom b) at h
  change connectingHom ℚ 0 segmentEnds b = z at hb
  have hl : sign ℚ lineEnds = 1 :=
    if_neg fun hc : CompactSpace ℝ => not_compactSpace_iff.2 inferInstance hc
  have hs : sign ℚ segmentEnds = -1 := if_pos (inferInstanceAs (CompactSpace unitInterval))
  have h' := ((((H ℚ 1).map segmentEndsInLine.op).hom.map_smul _ _).symm.trans h)
  replace h' : (sign ℚ lineEnds : ℚ) • z = (sign ℚ segmentEnds : ℚ) • z :=
    (congrArg ((sign ℚ lineEnds : ℚ) • ·)
      (hnat.symm.trans ((congrArg (connectingHom ℚ 0 segmentEnds) hid).trans hb))).symm.trans
      (h'.trans (congrArg ((sign ℚ segmentEnds : ℚ) • ·)
        ((congrArg (connectingHom ℚ 0 segmentEnds) hid).trans hb)))
  rw [hl, hs, Units.val_one, one_smul, Units.val_neg, Units.val_one, neg_one_smul] at h'
  have h2 : (2 : ℚ) • z = 0 := (two_smul ℚ z).trans (eq_neg_iff_add_eq_zero.1 h')
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end FoundationalLemmas.EilenbergSteenrod.Singular
