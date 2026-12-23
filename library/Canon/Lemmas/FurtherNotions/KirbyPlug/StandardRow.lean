/-
The contraction of the rows of coupons of a relative handlebody in standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.PlugPair
import Canon.Lemmas.FurtherNotions.KirbyPlug.Plugs
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row

/-!
# The contraction of the standard form

The picture of a relative 2-handlebody in standard form consists of a row of coupons, an undotted
tangle and another row of coupons.  The two coupons of every handle stand side by side, so that the
handles can be put in one after the other (`FurtherNotions.KirbyPlug.contract`).  The result is the
Kirby tangle of a normal form, between identity diagrams.

## Main definitions

* `FurtherNotions.KirbyPlug.plugRow`: a row of coupons.

## Main results

* `FurtherNotions.KirbyPlug.contract_standardForm`.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat

noncomputable section

namespace FurtherNotions.KirbyPlug

open Enlargement KirbyHandles

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {N : ℕ}

/-- The coupons of some handles: for every handle, given with its number and the numbers of strands
below and above its feet, the coupons of the two feet side by side. -/
def plugRow (L : List (Fin N × ℕ × ℕ)) : Arrow (KirbyFeet N) :=
  (L.map fun p => Arrow.mk (plug p.1 false p.2.1 p.2.2) *
    Arrow.mk (plug p.1 true p.2.1 p.2.2)).prod

/-- A row of coupons, with the handles put in. -/
theorem plugRow_eq (L : List (Fin N × ℕ × ℕ)) (hL : (L.map Prod.fst).Nodup) :
    plugRow L = usedArrow {j | j ∈ L.map Prod.fst} (L.map fun p =>
      Arrow.mk (clasp (KirbyTangleCat.mk p.2.1) (KirbyTangleCat.mk p.2.2))).prod := by
  have h (p : Fin N × ℕ × ℕ) : Arrow.mk (plug p.1 false p.2.1 p.2.2) *
      Arrow.mk (plug p.1 true p.2.1 p.2.2) = usedArrow {p.1}
        (Arrow.mk (clasp (KirbyTangleCat.mk p.2.1) (KirbyTangleCat.mk p.2.2))) :=
    congrArg Arrow.mk (plug_tensorHom_plug p.1 p.2.1 p.2.2)
  rw [plugRow, List.map_congr_left fun p _ => h p, prod_map_usedArrow]
  · congr 1
    ext j
    simp [eq_comm]
  · rw [List.Nodup, List.pairwise_map] at hL
    exact hL.imp fun h => Set.disjoint_singleton.2 h

/-- The identity diagram on `s` pairs of ends is a row of handles with one strand from below and one
from above. -/
theorem prod_replicate_clasp (s : ℕ) :
    (List.replicate s (Arrow.mk (clasp strand strand))).prod = Arrow.mk (idClass s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ', List.prod_append, ih, List.prod_singleton, clasp_strand_strand,
      idClass_succ s]
    rfl

/-- A standing handle is a clasp without strands from below. -/
theorem arrow_mk_standing (A : KirbyTangleCat) :
    Arrow.mk (NormalForm.standing A) = Arrow.mk (clasp (𝟙_ _) A) := by
  rw [← clasp_unit, leftUnitor_eq, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp]

/-- A row of standing handles beside a morphism. -/
theorem arrow_mk_comp_rowHom {A : KirbyTangleCat} {B : Undotted}
    (f : A ⟶ Undotted.toKirby.obj B) (l : List ℕ) : Arrow.mk (f ≫ NormalForm.rowHom B l) =
      Arrow.mk f * (l.reverse.map fun n => Arrow.mk (clasp (𝟙_ _) (KirbyTangleCat.mk n))).prod := by
  induction l with
  | nil =>
    change Arrow.mk (f ≫ 𝟙 _) = Arrow.mk f * 1
    rw [Category.comp_id, mul_one]
  | cons n l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ← mul_assoc, ← ih, List.map_singleton,
      List.prod_singleton, ← arrow_mk_standing]
    exact (congrArg Arrow.mk (Category.assoc _ _ _)).symm.trans (arrow_mk_comp_whiskerLeft _ _)

/-- The coupons of handles with one strand below and one above each foot. -/
theorem plugRow_one_one (a : List (Fin N)) (ha : a.Nodup) :
    plugRow (a.map fun j => (j, 1, 1)) =
      usedArrow {j | j ∈ a} (Arrow.mk (idClass a.length)) := by
  have e : (a.map fun j => (j, 1, 1)).map Prod.fst = a := by
    rw [List.map_map]
    exact List.map_id a
  rw [plugRow_eq _ (by rwa [e]), e, List.map_map, ← prod_replicate_clasp, ← List.map_const']
  rfl

/-- The coupons of standing handles. -/
theorem plugRow_zero (b : List (Fin N)) (l : List ℕ) (hb : b.Nodup) (hl : b.length = l.length) :
    plugRow ((b.zip l).map fun p => (p.1, 0, p.2)) =
      usedArrow {j | j ∈ b}
        (l.map fun n => Arrow.mk (clasp (𝟙_ _) (KirbyTangleCat.mk n))).prod := by
  have e : ((b.zip l).map fun p => (p.1, 0, p.2)).map Prod.fst = b := by
    rw [List.map_map]
    exact List.map_fst_zip hl.le
  have e' : (b.zip l).map Prod.snd = l := List.map_snd_zip hl.ge
  rw [plugRow_eq _ (by rwa [e]), e, List.map_map]
  conv_rhs => rw [← e', List.map_map]
  rfl

/-- **The contraction of the standard form**: coupons with one strand below and one above each foot,
beside the coupons of standing handles, then an undotted tangle, then coupons with one strand below
and one above each foot. -/
theorem contract_standardForm {s t : ℕ} (x : NormalForm (2 * s) (2 * t)) {a b c : List (Fin N)}
    (ha : a.length = s) (hb : b.length = x.states.length) (hc : c.length = t)
    (hn : (a ++ b ++ c).Nodup) (hu : ∀ j, j ∈ a ++ b ++ c) {X Y Z W : KirbyFeet N}
    {g : X ⟶ Y} {h : Y ⟶ Z} {k : Z ⟶ W}
    (hg : Arrow.mk g = plugRow ((a.map fun j => (j, 1, 1)) ++
      (b.zip x.states.reverse).map fun p => (p.1, 0, p.2)))
    (hh : Arrow.mk h = Arrow.mk (incl (Undotted.toKirby.map x.hom) : (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩))
    (hk : Arrow.mk k = plugRow (c.map fun j => (j, 1, 1)))
    {F : (strands (2 * s) : KirbyFeet N) ⟶ strands (2 * t)}
    (hF : Arrow.mk F = Arrow.mk (g ≫ h ≫ k)) :
    contract F = (linear kirbyRings (ULift.{1} ℤ)).of (idClass s ≫ x.toHom ≫ idClass t) := by
  subst ha hc
  have hab : List.Disjoint a b := (List.nodup_append'.1 (List.nodup_append'.1 hn).1).2.2
  have hd : Disjoint {j | j ∈ a} {j | j ∈ b} := Set.disjoint_left.2 fun j h h' => hab h h'
  have hd' : Disjoint {j | j ∈ a ++ b} {j | j ∈ c} :=
    Set.disjoint_left.2 fun j h h' => (List.nodup_append'.1 hn).2.2 h h'
  have hg' : Arrow.mk g = Arrow.mk (used {j | j ∈ a ++ b}
      (idClass a.length ≫ NormalForm.rowHom (Undotted.bundle (2 * a.length)) x.states) :
        (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) := by
    rw [hg, plugRow, List.map_append, List.prod_append]
    refine (congrArg₂ (· * ·) (plugRow_one_one a (List.nodup_append'.1
      (List.nodup_append'.1 hn).1).1) (plugRow_zero b x.states.reverse (List.nodup_append'.1
        (List.nodup_append'.1 hn).1).2.1 (by simpa using hb))).trans ?_
    have e : {j | j ∈ a} ∪ {j | j ∈ b} = {j | j ∈ a ++ b} := by
      ext j
      simp
    rw [usedArrow_mul hd, e]
    exact congrArg (usedArrow _) (arrow_mk_comp_rowHom (B := Undotted.bundle (2 * a.length))
      (idClass a.length) x.states).symm
  have hk' : Arrow.mk k = Arrow.mk (used {j | j ∈ c} (idClass c.length) :
      (⟨_⟩ : KirbyFeet N) ⟶ ⟨_⟩) :=
    hk.trans (plugRow_one_one c (List.nodup_append'.1 hn).2.1)
  have e : {j | j ∈ a ++ b} ∪ {j | j ∈ c} = Set.univ :=
    Set.eq_univ_of_forall fun j => List.mem_append.1 (hu j)
  have key : F = used Set.univ (idClass a.length ≫ x.toHom ≫ idClass c.length) := by
    refine Arrow.mk_injective _ _ (hF.trans ((arrow_mk_comp_congr hg'
      (arrow_mk_comp_congr hh hk')).trans (congrArg Arrow.mk ?_)))
    refine (congrArg (_ ≫ ·) (incl_comp_used _ _ _)).trans ((used_comp hd' _ _).trans ?_)
    rw [e]
    exact congrArg (used Set.univ) ((Category.assoc _ _ _).trans
      (congrArg (idClass a.length ≫ ·) (Category.assoc _ _ _).symm))
  rw [key]
  exact contract_used_univ _

end FurtherNotions.KirbyPlug

end
