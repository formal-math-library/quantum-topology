/-
Double strands of G2 webs written by single ones.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.FaceRelations
import Canon.Lemmas.FurtherTheory.G2Spider.Idempotent

/-!
# Double strands written by single ones

Every double strand becomes a pair of single strands carrying the idempotent.  All relations of the
G2 spider go to relations between webs of single strands.  A web of single strands goes to itself.
So two combinations of webs of single strands that agree in the G2 spider agree among webs of single
strands.

* `FurtherTheory.G2Spider.retract`: the substitution.
* `FurtherTheory.G2Spider.Inverses.relSpan_of_embedSingle`: its consequence.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory Skein.G2Layers

variable {K : Type u} [CommRing K]

/-- The single strands that stand for a strand. -/
abbrev expandStrand : Strand → List singleSignature.Colour
  | Strand.single => strands 1
  | Strand.double => strands 2

/-- The single strands that stand for a word. -/
def expandWord (w : List Strand) : List singleSignature.Colour :=
  w.flatMap expandStrand

/-- The strands of a concatenation. -/
theorem expandWord_append (x y : List Strand) :
    expandWord (x ++ y) = expandWord x ++ expandWord y :=
  List.flatMap_append

/-- A word of single strands stands for itself. -/
theorem expandWord_singleWord : ∀ s : List singleSignature.Colour, expandWord (singleWord s) = s
  | [] => rfl
  | () :: s => congrArg (() :: ·) (expandWord_singleWord s)

/-- Two nested arcs that open four strands. -/
abbrev nestedAbove : List G2Layers.Layer := [(0, .cup ()), (1, .cup ())]

/-- Two nested arcs that close four strands. -/
abbrev nestedBelow : List G2Layers.Layer := [(1, .cap ()), (0, .cap ())]

/-- Two arcs side by side that open four strands. -/
abbrev besideAbove : List G2Layers.Layer := [(0, .cup ()), (2, .cup ())]

variable (v : Kˣ) (a b k : K)

/-- The single strands that stand for a piece. -/
def retractPiece : signature.Piece → singleSignature.Diagram K
  | .cup Strand.single => layer K [] (.cup ()) []
  | .cup Strand.double => k • (sliceDiagram 0 nestedAbove * idem a b k 0 2)
  | .cap Strand.single => layer K [] (.cap ()) []
  | .cap Strand.double => (power v 2 + 2 + power v (-2)) •
      (idem a b k 0 2 * sliceDiagram 4 nestedBelow)
  | .vertex none => layer K [] (.vertex ()) []
  | .vertex (some i) =>
      ![sliceDiagram 0 nestedAbove * idem a b k 2 0, sliceDiagram 0 besideAbove * idem a b k 1 1,
        sliceDiagram 0 nestedAbove * idem a b k 0 2] i

/-- Double strands written by single ones. -/
def retract : signature.Diagram K →ₐ[K] singleSignature.Diagram K :=
  FreeAlgebra.lift K fun x =>
    whisk K (expandWord x.1) (expandWord x.2.2) (retractPiece v a b k x.2.1)

/-- The idempotent on every double strand of a word. -/
def proj : List Strand → singleSignature.Diagram K
  | [] => 1
  | c :: w => whisk K [] (expandWord w) (bif c then idem a b k 0 0 else 1) *
      whisk K (expandStrand c) [] (proj w)

/-- The idempotents of a concatenation. -/
theorem proj_append : ∀ x y : List Strand, proj a b k (x ++ y) =
    whisk K [] (expandWord y) (proj a b k x) * whisk K (expandWord x) [] (proj a b k y)
  | [], y => by simp [proj, expandWord]
  | c :: x, y => by
    have h := proj_append x y
    simp [proj, h, expandWord, map_mul, whisk_whisk, mul_assoc]

/-- The idempotents are combinations of webs. -/
theorem proj_mem : ∀ w : List Strand,
    proj a b k w ∈ webSpan K (expandWord w) (expandWord w)
  | [] => one_mem_cells () _
  | c :: w => by
    refine mul_mem_cells (y := expandStrand c ++ expandWord w) ?_ ?_
    · refine whisk_right_mem_cells (a := ()) (expandWord w) rfl ?_
      cases c
      · exact one_mem_cells () _
      · exact idem_mem a b k 0 0
    · exact whisk_left_mem_cells (expandStrand c) (proj_mem w)

/-- The idempotents of a word of single strands are straight strands. -/
theorem proj_singleWord : ∀ s : List singleSignature.Colour, proj a b k (singleWord s) = 1
  | [] => rfl
  | () :: s => by
    show whisk K [] _ 1 * whisk K _ [] (proj a b k (singleWord s)) = 1
    rw [proj_singleWord s, map_one, map_one, one_mul]

/-- The single strands that stand for a piece are combinations of webs. -/
theorem retractPiece_mem (p : signature.Piece) :
    retractPiece v a b k p ∈ webSpan K (expandWord p.dom) (expandWord p.cod) := by
  rcases p with c | c | _ | i
  · cases c
    · exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
    · show k • (sliceDiagram 0 nestedAbove * idem a b k 0 2) ∈ webSpan K (strands 0) (strands 4)
      exact Submodule.smul_mem _ _
        (mul_mem_cells (sliceDiagram_mem (m := 4) rfl) (idem_mem a b k 0 2))
  · cases c
    · exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
    · show (power v 2 + 2 + power v (-2)) • (idem a b k 0 2 * sliceDiagram 4 nestedBelow) ∈
        webSpan K (strands 4) (strands 0)
      exact Submodule.smul_mem _ _ (mul_mem_cells (idem_mem a b k 0 2) (sliceDiagram_mem rfl))
  · exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  · fin_cases i
    · exact mul_mem_cells (sliceDiagram_mem (n := 0) (m := 4) rfl) (idem_mem a b k 2 0)
    · exact mul_mem_cells (sliceDiagram_mem (n := 0) (m := 4) rfl) (idem_mem a b k 1 1)
    · exact mul_mem_cells (sliceDiagram_mem (n := 0) (m := 4) rfl) (idem_mem a b k 0 2)

/-- The substitution respects strands beside. -/
theorem retract_whisk (x y : List Strand) (m : signature.Diagram K) :
    retract v a b k (whisk K x y m) =
      whisk K (expandWord x) (expandWord y) (retract v a b k m) := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (retract v a b k).comp (whisk K x y) =
      (whisk K (expandWord x) (expandWord y)).comp (retract v a b k)) m
  simp [retract, whisk_whisk, expandWord_append]

/-- A web of single strands stands for itself. -/
theorem retract_embedSingle (m : singleSignature.Diagram K) :
    retract v a b k (embedSingle m) = m := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun x => ?_) :
    (retract v a b k).comp embedSingle = AlgHom.id K (singleSignature.Diagram K)) m
  obtain ⟨l, p, r⟩ := x
  rcases p with c | c | c <;>
    simp [embedSingle, layer, retract, retractPiece, singlePiece, expandWord_singleWord,
      -List.map_const, -List.map_const']

/-- The substitution takes webs to combinations of webs. -/
theorem retract_mem {x y : List Strand} {m : signature.Diagram K} (hm : m ∈ webSpan K x y) :
    retract v a b k m ∈ webSpan K (expandWord x) (expandWord y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      obtain rfl := isDiag_nil_iff.1 hd
      simpa using one_mem_cells (k := K) () (expandWord x)
    | cons l d ih =>
      obtain ⟨-, -, rfl, hd⟩ := hd
      rw [List.map_cons, List.prod_cons, map_mul]
      refine mul_mem_cells (y := expandWord (l.1 ++ l.2.1.cod ++ l.2.2)) ?_ (ih hd)
      simpa [retract, expandWord_append] using
        whisk_mem_cells (a := ()) (expandWord l.1) (expandWord l.2.2)
          (retractPiece_mem v a b k l.2.1)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hm hn => rw [map_add]; exact add_mem hm hn
  | smul c _ _ hm => rw [map_smul]; exact Submodule.smul_mem _ c hm

variable {v a b k}

/-- The idempotents of the words that pieces carry. -/
theorem proj_small (a b k : K) :
    proj a b k [Strand.double] = idem a b k 0 0 ∧
      proj a b k [Strand.double, Strand.double] = idem a b k 0 2 * idem a b k 2 0 ∧
      proj a b k [Strand.single, Strand.single, Strand.double] = idem a b k 2 0 ∧
      proj a b k [Strand.single, Strand.double, Strand.single] = idem a b k 1 1 ∧
      proj a b k [Strand.double, Strand.single, Strand.single] = idem a b k 0 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [proj, idem, expandWord, expandStrand, whisk_whisk, List.replicate]

/-- An arc pair with the idempotent on it takes the idempotents of both its ends. -/
theorem absorb_above {n m : ℕ} {A X Y : singleSignature.Diagram K}
    (hA : A ∈ webSpan K (strands n) (strands m))
    (hY : Y ∈ webSpan K (strands m) (strands m))
    (hXX : DiagEq (singleRelations v) (strands m) (strands m) (X * X) X)
    (hYY : DiagEq (singleRelations v) (strands m) (strands m) (Y * Y) Y)
    (hXY : DiagEq (singleRelations v) (strands n) (strands m) (A * X) (A * Y)) :
    DiagEq (singleRelations v) (strands n) (strands m) (A * X * (X * Y)) (A * X) := by
  have t₁ := ((DiagEq.refl hA).mul hXX).mul (DiagEq.refl (rel := singleRelations v) hY)
  have t₂ := hXY.mul (DiagEq.refl (rel := singleRelations v) hY)
  have t₃ := (DiagEq.refl (rel := singleRelations v) hA).mul hYY
  simp only [mul_assoc] at t₁ t₂ t₃ hXY ⊢
  exact t₁.trans (t₂.trans (t₃.trans hXY.symm))

/-- An arc pair with the idempotent under it takes the idempotents of both its ends. -/
theorem absorb_below {n m : ℕ} {B X Y : singleSignature.Diagram K}
    (hB : B ∈ webSpan K (strands n) (strands m)) (hX : X ∈ webSpan K (strands n) (strands n))
    (hY : Y ∈ webSpan K (strands n) (strands n))
    (hXX : DiagEq (singleRelations v) (strands n) (strands n) (X * X) X)
    (hYY : DiagEq (singleRelations v) (strands n) (strands n) (Y * Y) Y)
    (hXY : DiagEq (singleRelations v) (strands n) (strands m) (X * B) (Y * B)) :
    DiagEq (singleRelations v) (strands n) (strands m) (X * Y * (X * B)) (X * B) := by
  have rX := DiagEq.refl (rel := singleRelations v) hX
  have t₁ := (rX.mul (DiagEq.refl hY)).mul hXY
  have t₂ := rX.mul (hYY.mul (DiagEq.refl hB))
  have t₃ := rX.mul hXY.symm
  have t₄ := hXX.mul (DiagEq.refl hB)
  simp only [mul_assoc] at t₁ t₂ t₃ t₄ ⊢
  exact t₁.trans (t₂.trans (t₃.trans t₄))

/-- The idempotents pass through every piece. -/
theorem Inverses.piece_natural (h : Inverses v a b k) (p : signature.Piece) :
    DiagEq (singleRelations v) (expandWord p.dom) (expandWord p.cod)
      (proj a b k p.dom * retractPiece v a b k p) (retractPiece v a b k p * proj a b k p.cod) := by
  obtain ⟨-, hdd, hssd, hsds, hdss⟩ := proj_small a b k
  have hN := sliceDiagram_mem (K := K) (n := 4) (m := 0) (l := nestedBelow) rfl
  have hA := sliceDiagram_mem (K := K) (n := 0) (m := 4) (l := nestedAbove) rfl
  have hS := sliceDiagram_mem (K := K) (n := 0) (m := 4) (l := besideAbove) rfl
  have hnil : proj a b k [] = 1 := rfl
  rcases p with c | c | _ | i
  · cases c
    · exact DiagEq.of_eq (mul_mem_cells (proj_mem a b k _) (retractPiece_mem v a b k _))
        ((congrArg (· * _) hnil).trans ((one_mul _).trans ((mul_one _).symm.trans
          (congrArg (_ * ·) (proj_singleWord a b k [(), ()]).symm))))
    · show DiagEq (singleRelations v) (strands 0) (strands 4)
        (proj a b k [] * (k • (sliceDiagram 0 nestedAbove * idem a b k 0 2)))
        (k • (sliceDiagram 0 nestedAbove * idem a b k 0 2) *
          proj a b k [Strand.double, Strand.double])
      rw [hdd, hnil, one_mul, smul_mul_assoc]
      exact ((absorb_above hA (idem_mem a b k 2 0) (h.idem_idem 0 2)
        (h.idem_idem 2 0) (arcsAbove_idem a b k)).symm).smul k
  · cases c
    · exact DiagEq.of_eq (mul_mem_cells (proj_mem a b k _) (retractPiece_mem v a b k _))
        ((congrArg (· * _) (proj_singleWord a b k [(), ()])).trans ((one_mul _).trans
          ((mul_one _).symm.trans (congrArg (_ * ·) hnil.symm))))
    · show DiagEq (singleRelations v) (strands 4) (strands 0)
        (proj a b k [Strand.double, Strand.double] * ((power v 2 + 2 + power v (-2)) •
          (idem a b k 0 2 * sliceDiagram 4 nestedBelow)))
        ((power v 2 + 2 + power v (-2)) • (idem a b k 0 2 * sliceDiagram 4 nestedBelow) *
          proj a b k [])
      rw [hdd, hnil, mul_one, mul_smul_comm]
      exact (absorb_below hN (idem_mem a b k 0 2) (idem_mem a b k 2 0) (h.idem_idem 0 2)
        (h.idem_idem 2 0) (idem_arcsBelow a b k)).smul _
  · exact DiagEq.of_eq (mul_mem_cells (proj_mem a b k _) (retractPiece_mem v a b k _))
      ((congrArg (· * _) hnil).trans ((one_mul _).trans ((mul_one _).symm.trans
        (congrArg (_ * ·) (proj_singleWord a b k [(), (), ()]).symm))))
  · fin_cases i
    · show DiagEq (singleRelations v) (strands 0) (strands 4)
        (proj a b k [] * (sliceDiagram 0 nestedAbove * idem a b k 2 0))
        (sliceDiagram 0 nestedAbove * idem a b k 2 0 *
          proj a b k [Strand.single, Strand.single, Strand.double])
      rw [hssd, hnil, one_mul, mul_assoc]
      exact ((DiagEq.refl hA).mul (h.idem_idem 2 0)).symm
    · show DiagEq (singleRelations v) (strands 0) (strands 4)
        (proj a b k [] * (sliceDiagram 0 besideAbove * idem a b k 1 1))
        (sliceDiagram 0 besideAbove * idem a b k 1 1 *
          proj a b k [Strand.single, Strand.double, Strand.single])
      rw [hsds, hnil, one_mul, mul_assoc]
      exact ((DiagEq.refl hS).mul (h.idem_idem 1 1)).symm
    · show DiagEq (singleRelations v) (strands 0) (strands 4)
        (proj a b k [] * (sliceDiagram 0 nestedAbove * idem a b k 0 2))
        (sliceDiagram 0 nestedAbove * idem a b k 0 2 *
          proj a b k [Strand.double, Strand.single, Strand.single])
      rw [hdss, hnil, one_mul, mul_assoc]
      exact ((DiagEq.refl hA).mul (h.idem_idem 0 2)).symm

/-- The idempotents pass through every layer. -/
theorem Inverses.layer_natural (h : Inverses v a b k) (l r : List Strand) (p : signature.Piece) :
    DiagEq (singleRelations v) (expandWord (l ++ p.dom ++ r)) (expandWord (l ++ p.cod ++ r))
      (proj a b k (l ++ p.dom ++ r) *
        whisk K (expandWord l) (expandWord r) (retractPiece v a b k p))
      (whisk K (expandWord l) (expandWord r) (retractPiece v a b k p) *
        proj a b k (l ++ p.cod ++ r)) := by
  have hp := retractPiece_mem v a b k p
  have hl := proj_mem a b k l
  have hr := proj_mem a b k r
  have d := proj_mem a b k p.dom
  have c := proj_mem a b k p.cod
  let L := expandWord l
  let R := expandWord r
  let P := retractPiece v a b k p
  have hl' : ∀ w, whisk K [] w (proj a b k l) ∈ webSpan K (L ++ w) (L ++ w) := fun w =>
    whisk_right_mem_cells (a := ()) w rfl hl
  have hr' : ∀ w, whisk K w [] (proj a b k r) ∈ webSpan K (w ++ R) (w ++ R) := fun w =>
    whisk_left_mem_cells w hr
  have hm : ∀ {x y : List singleSignature.Colour} {m : singleSignature.Diagram K},
      m ∈ webSpan K x y → whisk K L R m ∈ webSpan K (L ++ x ++ R) (L ++ y ++ R) :=
    fun hm => whisk_mem_cells (a := ()) L R hm
  have e₁ : DiagEq (singleRelations v) (L ++ expandWord p.dom ++ R) (L ++ expandWord p.cod ++ R)
      (whisk K [] (expandWord p.dom ++ R) (proj a b k l) * whisk K L R P)
      (whisk K L R P * whisk K [] (expandWord p.cod ++ R) (proj a b k l)) := by
    simpa [L, R, P, List.append_assoc] using
      exchange_between (rel := singleRelations v) ([] : List singleSignature.Colour) [] R hl hp
  have e₂ : DiagEq (singleRelations v) (L ++ expandWord p.dom ++ R) (L ++ expandWord p.cod ++ R)
      (whisk K (L ++ expandWord p.dom) [] (proj a b k r) * whisk K L R P)
      (whisk K L R P * whisk K (L ++ expandWord p.cod) [] (proj a b k r)) := by
    simpa [L, R, P, List.append_assoc] using
      (exchange_between (rel := singleRelations v) L [] ([] : List singleSignature.Colour) hp
        hr).symm
  have e₀ := (h.piece_natural p).whisk L R
  simp only [map_mul] at e₀
  have a₁ := DiagEq.refl (rel := singleRelations v)
    (show whisk K [] (expandWord p.dom ++ R) (proj a b k l) ∈
      webSpan K (L ++ expandWord p.dom ++ R) (L ++ expandWord p.dom ++ R) by
        simpa [List.append_assoc] using hl' (expandWord p.dom ++ R))
  have a₂ := DiagEq.refl (rel := singleRelations v)
    (show whisk K (L ++ expandWord p.cod) [] (proj a b k r) ∈
      webSpan K (L ++ expandWord p.cod ++ R) (L ++ expandWord p.cod ++ R) from hr' _)
  have a₃ := DiagEq.refl (rel := singleRelations v) (hm c)
  have a₄ := DiagEq.refl (rel := singleRelations v) (hm d)
  have t₁ := (a₁.mul a₄).mul e₂
  have t₂ := (a₁.mul e₀).mul a₂
  have t₃ := (e₁.mul a₃).mul a₂
  simp only [mul_assoc] at t₁ t₂ t₃
  have t := t₁.trans (t₂.trans t₃)
  simpa [proj_append, expandWord_append, map_mul, whisk_whisk, List.append_assoc, mul_assoc,
    L, R, P] using t

/-- The idempotents pass through every combination of webs. -/
theorem Inverses.natural (h : Inverses v a b k) {x y : List Strand} {m : signature.Diagram K}
    (hm : m ∈ webSpan K x y) :
    DiagEq (singleRelations v) (expandWord x) (expandWord y)
      (proj a b k x * retract v a b k m) (retract v a b k m * proj a b k y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      obtain rfl := isDiag_nil_iff.1 hd
      simpa using DiagEq.refl (rel := singleRelations v) (proj_mem a b k x)
    | cons l d ih =>
      obtain ⟨-, -, rfl, hd⟩ := hd
      have hd' : retract v a b k (d.map (FreeAlgebra.ι K)).prod ∈
          webSpan K (expandWord (l.1 ++ l.2.1.cod ++ l.2.2)) (expandWord y) :=
        retract_mem v a b k (prod_mem_cells hd)
      have h₁ := (h.layer_natural l.1 l.2.2 l.2.1).mul (DiagEq.refl hd')
      have h₂ := (DiagEq.refl (rel := singleRelations v) (show
          whisk K (expandWord l.1) (expandWord l.2.2) (retractPiece v a b k l.2.1) ∈
            webSpan K (expandWord (l.1 ++ l.2.1.dom ++ l.2.2))
              (expandWord (l.1 ++ l.2.1.cod ++ l.2.2)) by
          simpa [expandWord_append] using
            whisk_mem_cells (a := ()) (expandWord l.1) (expandWord l.2.2)
              (retractPiece_mem v a b k l.2.1))).mul (ih hd)
      simp only [mul_assoc] at h₁ h₂
      simpa [retract, mul_assoc] using h₁.trans h₂
  | zero =>
    rw [map_zero, mul_zero, zero_mul]
    exact DiagEq.refl (zero_mem _)
  | add m n _ _ hm hn =>
    rw [map_add, mul_add, add_mul]
    exact hm.add hn
  | smul c m _ hm =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
    exact hm.smul c

/-- The idempotent on two strands through the bend that makes a straight pair. -/
theorem bend_idem (a b k : K) :
    DiagEq (singleRelations v) (strands 2) (strands 2)
      (sliceDiagram 2 nestedAbove * idem a b k 2 2 *
        sliceDiagram 6 [(3, .cap ()), (2, .cap ())])
      (idem a b k 0 0) := by
  have hB := sliceDiagram_mem (K := K) (n := 6) (m := 2) (l := [(3, .cap ()), (2, .cap ())]) rfl
  have hA := sliceDiagram_mem (K := K) (n := 2) (m := 6) (l := nestedAbove) rfl
  have e₁ : DiagEq (singleRelations v) (strands 6) (strands 2)
      (idem a b k 2 2 * sliceDiagram 6 [(3, .cap ()), (2, .cap ())])
      (idem a b k 4 0 * sliceDiagram 6 [(3, .cap ()), (2, .cap ())]) := by
    have e := (idem_arcsBelow (v := v) a b k).whisk (strands 2) []
    rw [map_mul, map_mul,
      show ([] : List singleSignature.Colour) = strands 0 from rfl,
      whisk_sliceDiagram (n := 4) (m := 0) (l := nestedBelow) rfl] at e
    simpa [idem, whisk_whisk, PlanarWebSignature.shift, List.replicate] using e
  have e₂ : DiagEq (singleRelations v) (strands 2) (strands 6)
      (sliceDiagram 2 nestedAbove * idem a b k 4 0)
      (idem a b k 0 0 * sliceDiagram 2 nestedAbove) := by
    simpa using idem_exchange_right (v := v) a b k (n := 0) (m := 4) (l := nestedAbove) rfl 0 0 0
  have e₃ : DiagEq (singleRelations v) (strands 2) (strands 2)
      (sliceDiagram 2 nestedAbove * sliceDiagram 6 [(3, .cap ()), (2, .cap ())]) 1 := by
    rw [← sliceDiagram_append (m := 6) rfl]
    exact sliceDiagram_eq (y := []) (m := 2)
      [(1, .fromLeft), (2, .straightLeft), (0, .straightLeft)]
      (by decide +kernel) rfl
  have t₁ := (DiagEq.refl hA).mul e₁
  have t₂ := e₂.mul (DiagEq.refl hB)
  have t₃ := (DiagEq.refl (idem_mem a b k 0 0)).mul e₃
  simp only [mul_assoc, mul_one] at t₁ t₂ t₃ ⊢
  exact t₁.trans (t₂.trans t₃)

/-- The idempotent on two strands through the bend, the idempotent beside it. -/
theorem bend_idem' (a b k : K) :
    DiagEq (singleRelations v) (strands 2) (strands 2)
      (sliceDiagram 2 nestedAbove * idem a b k 0 4 *
        sliceDiagram 6 [(3, .cap ()), (2, .cap ())])
      (idem a b k 0 0) := by
  have hA := sliceDiagram_mem (K := K) (n := 2) (m := 6) (l := nestedAbove) rfl
  have e₁ : DiagEq (singleRelations v) (strands 6) (strands 2)
      (idem a b k 0 4 * sliceDiagram 6 [(3, .cap ()), (2, .cap ())])
      (sliceDiagram 6 [(3, .cap ()), (2, .cap ())] * idem a b k 0 0) :=
    idem_exchange_left (v := v) a b k (n := 4) (m := 0) (l := nestedBelow) rfl 0 0 0
  have e₃ : DiagEq (singleRelations v) (strands 2) (strands 2)
      (sliceDiagram 2 nestedAbove * sliceDiagram 6 [(3, .cap ()), (2, .cap ())]) 1 := by
    rw [← sliceDiagram_append (m := 6) rfl]
    exact sliceDiagram_eq (y := []) (m := 2)
      [(1, .fromLeft), (2, .straightLeft), (0, .straightLeft)]
      (by decide +kernel) rfl
  have t₁ := (DiagEq.refl hA).mul e₁
  have t₂ := e₃.mul (DiagEq.refl (rel := singleRelations v) (idem_mem a b k 0 0))
  simp only [mul_assoc, one_mul] at t₁ t₂ ⊢
  exact t₁.trans t₂

/-- A bend of a double strand with the cup on its left is straight. -/
theorem Inverses.zigzag_left (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 2) (strands 2)
      (whisk K [] (strands 2) (sliceDiagram 0 nestedAbove * idem a b k 0 2) *
        whisk K (strands 2) [] (idem a b k 0 2 * sliceDiagram 4 nestedBelow))
      (idem a b k 0 0) := by
  have hA := sliceDiagram_mem (K := K) (n := 2) (m := 6) (l := nestedAbove) rfl
  have hB := sliceDiagram_mem (K := K) (n := 6) (m := 2) (l := [(3, .cap ()), (2, .cap ())]) rfl
  have e₁ := (arcsAbove_idem (v := v) a b k).whisk [] (strands 2)
  rw [map_mul, map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl,
    whisk_sliceDiagram (n := 0) (m := 4) rfl, shift_zero, whisk_idem, whisk_idem] at e₁
  have e₂ : whisk K (strands 2) [] (idem a b k 0 2 * sliceDiagram 4 nestedBelow) =
      idem a b k 2 2 * sliceDiagram 6 [(3, .cap ()), (2, .cap ())] := by
    rw [map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem,
      whisk_sliceDiagram (n := 4) (m := 0) rfl]
    rfl
  rw [e₂, map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem,
    whisk_sliceDiagram (n := 0) (m := 4) rfl, shift_zero]
  have t₁ := e₁.mul (DiagEq.refl (rel := singleRelations v)
    (mul_mem_cells (idem_mem a b k 2 2) hB))
  have t₂ := ((DiagEq.refl hA).mul (h.idem_idem 2 2)).mul
    (DiagEq.refl (rel := singleRelations v) hB)
  have t₃ := bend_idem (v := v) a b k
  simp only [mul_assoc] at t₁ t₂ t₃ ⊢
  exact t₁.trans (t₂.trans t₃)

/-- A bend of a double strand with the cup on its right is straight. -/
theorem Inverses.zigzag_right (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 2) (strands 2)
      (whisk K (strands 2) [] (sliceDiagram 0 nestedAbove * idem a b k 0 2) *
        whisk K [] (strands 2) (idem a b k 0 2 * sliceDiagram 4 nestedBelow))
      (idem a b k 0 0) := by
  have hA := sliceDiagram_mem (K := K) (n := 2) (m := 6) (l := [(2, .cup ()), (3, .cup ())]) rfl
  have hB := sliceDiagram_mem (K := K) (n := 6) (m := 2) (l := nestedBelow) rfl
  have e₁ := (idem_arcsBelow (v := v) a b k).whisk [] (strands 2)
  rw [map_mul, map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl,
    whisk_sliceDiagram (n := 4) (m := 0) rfl, shift_zero, whisk_idem, whisk_idem] at e₁
  have e₂ : whisk K (strands 2) [] (sliceDiagram 0 nestedAbove * idem a b k 0 2) =
      sliceDiagram 2 [(2, .cup ()), (3, .cup ())] * idem a b k 2 2 := by
    rw [map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem,
      whisk_sliceDiagram (n := 0) (m := 4) rfl]
    rfl
  rw [e₂, map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem,
    whisk_sliceDiagram (n := 4) (m := 0) rfl, shift_zero]
  have e₃ : DiagEq (singleRelations v) (strands 2) (strands 6)
      (idem a b k 0 0 * sliceDiagram 2 [(2, .cup ()), (3, .cup ())])
      (sliceDiagram 2 [(2, .cup ()), (3, .cup ())] * idem a b k 0 4) :=
    idem_exchange_left (v := v) a b k (n := 0) (m := 4) (l := nestedAbove) rfl 0 0 0
  have e₄ : DiagEq (singleRelations v) (strands 2) (strands 2)
      (sliceDiagram 2 [(2, .cup ()), (3, .cup ())] * sliceDiagram 6 nestedBelow) 1 := by
    rw [← sliceDiagram_append (m := 6) rfl]
    exact sliceDiagram_eq (y := []) (m := 2)
      [(1, .fromRight), (0, .straightRight), (0, .straightRight)] (by decide +kernel) rfl
  have rA := DiagEq.refl (rel := singleRelations v) hA
  have t₁ := rA.mul ((DiagEq.refl (idem_mem a b k 2 2)).mul e₁)
  have t₂ := (rA.mul (h.idem_idem 2 2)).mul (DiagEq.refl hB)
  have t₃ := rA.mul e₁.symm
  have t₄ := e₃.symm.mul (DiagEq.refl hB)
  have t₅ := (DiagEq.refl (idem_mem a b k 0 0)).mul e₄
  simp only [mul_assoc, mul_one] at t₁ t₂ t₃ t₄ t₅ ⊢
  exact t₁.trans (t₂.trans (t₃.trans (t₄.trans t₅)))

/-- Turning the vertex whose double leg is last. -/
theorem turn_last (a b k : K) :
    DiagEq (singleRelations v) (strands 0) (strands 4)
      (sliceDiagram 0 [(0, .cup ())] *
        whisk K (strands 1) (strands 1) (sliceDiagram 0 nestedAbove * idem a b k 2 0) *
        sliceDiagram 6 [(0, .cap ())])
      (sliceDiagram 0 besideAbove * idem a b k 1 1) := by
  rw [map_mul, whisk_idem, whisk_sliceDiagram (n := 0) (m := 4) rfl]
  have e₁ : DiagEq (singleRelations v) (strands 6) (strands 4)
      (idem a b k 3 1 * sliceDiagram 6 [(0, .cap ())])
      (sliceDiagram 6 [(0, .cap ())] * idem a b k 1 1) :=
    (idem_exchange_right (v := v) a b k (n := 2) (m := 0) (l := [(0, .cap ())]) rfl 0 1 1).symm
  have e₂ : DiagEq (singleRelations v) (strands 0) (strands 4)
      (sliceDiagram 0 [(0, .cup ())] * sliceDiagram 2 (PlanarWebSignature.shift 1 nestedAbove) *
        sliceDiagram 6 [(0, .cap ())]) (sliceDiagram 0 besideAbove) := by
    rw [← sliceDiagram_append (m := 2) rfl, ← sliceDiagram_append (m := 6) rfl]
    exact sliceDiagram_eq [(2, .fromRight), (1, .straightRight), (0, .fromRight)]
      (by decide +kernel) rfl
  have t₁ := (DiagEq.refl (rel := singleRelations v) (mul_mem_cells
    (sliceDiagram_mem (K := K) (n := 0) (m := 2) (l := [(0, .cup ())]) rfl)
    (sliceDiagram_mem (m := 6) (l := PlanarWebSignature.shift 1 nestedAbove) rfl))).mul e₁
  have t₂ := e₂.mul (DiagEq.refl (rel := singleRelations v) (idem_mem a b k 1 1))
  simp only [mul_assoc] at t₁ t₂ ⊢
  exact t₁.trans t₂

/-- Turning the vertex whose double leg is in the middle. -/
theorem turn_middle (a b k : K) :
    DiagEq (singleRelations v) (strands 0) (strands 4)
      (sliceDiagram 0 [(0, .cup ())] *
        whisk K (strands 1) (strands 1) (sliceDiagram 0 besideAbove * idem a b k 1 1) *
        sliceDiagram 6 [(0, .cap ())])
      (sliceDiagram 0 nestedAbove * idem a b k 0 2) := by
  rw [map_mul, whisk_idem, whisk_sliceDiagram (n := 0) (m := 4) rfl]
  have e₁ : DiagEq (singleRelations v) (strands 6) (strands 4)
      (idem a b k 2 2 * sliceDiagram 6 [(0, .cap ())])
      (sliceDiagram 6 [(0, .cap ())] * idem a b k 0 2) :=
    (idem_exchange_right (v := v) a b k (n := 2) (m := 0) (l := [(0, .cap ())]) rfl 0 0 2).symm
  have e₂ : DiagEq (singleRelations v) (strands 0) (strands 4)
      (sliceDiagram 0 [(0, .cup ())] * sliceDiagram 2 (PlanarWebSignature.shift 1 besideAbove) *
        sliceDiagram 6 [(0, .cap ())]) (sliceDiagram 0 nestedAbove) := by
    rw [← sliceDiagram_append (m := 2) rfl, ← sliceDiagram_append (m := 6) rfl]
    exact sliceDiagram_eq [(2, .fromRight), (1, .straightRight)] (by decide +kernel) rfl
  have t₁ := (DiagEq.refl (rel := singleRelations v) (mul_mem_cells
    (sliceDiagram_mem (K := K) (n := 0) (m := 2) (l := [(0, .cup ())]) rfl)
    (sliceDiagram_mem (m := 6) (l := PlanarWebSignature.shift 1 besideAbove) rfl))).mul e₁
  have t₂ := e₂.mul (DiagEq.refl (rel := singleRelations v) (idem_mem a b k 0 2))
  simp only [mul_assoc] at t₁ t₂ ⊢
  exact t₁.trans t₂

/-- Turning the vertex whose double leg is first. -/
theorem Inverses.turn_first (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 0) (strands 4)
      (sliceDiagram 0 nestedAbove * idem a b k 0 2 *
        whisk K (strands 2) (strands 2) (sliceDiagram 0 nestedAbove * idem a b k 0 2) *
        whisk K [] (strands 4) (idem a b k 0 2 * sliceDiagram 4 nestedBelow))
      (sliceDiagram 0 nestedAbove * idem a b k 2 0) := by
  have hA := sliceDiagram_mem (K := K) (n := 0) (m := 4) (l := nestedAbove) rfl
  have hM := sliceDiagram_mem (K := K) (n := 4) (m := 8) (l := [(2, .cup ()), (3, .cup ())]) rfl
  have hB := sliceDiagram_mem (K := K) (n := 8) (m := 4) (l := nestedBelow) rfl
  have e₁ := (idem_arcsBelow (v := v) a b k).whisk [] (strands 4)
  rw [map_mul, map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl,
    whisk_sliceDiagram (n := 4) (m := 0) rfl, shift_zero, whisk_idem, whisk_idem] at e₁
  have e₂ : whisk K (strands 2) (strands 2) (sliceDiagram 0 nestedAbove * idem a b k 0 2) =
      sliceDiagram 4 [(2, .cup ()), (3, .cup ())] * idem a b k 2 4 := by
    rw [map_mul, whisk_idem, whisk_sliceDiagram (n := 0) (m := 4) rfl]
    rfl
  rw [e₂, map_mul, show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem,
    whisk_sliceDiagram (n := 4) (m := 0) rfl, shift_zero]
  have e₃ : DiagEq (singleRelations v) (strands 4) (strands 8)
      (sliceDiagram 4 [(2, .cup ()), (3, .cup ())] * idem a b k 0 6)
      (idem a b k 0 2 * sliceDiagram 4 [(2, .cup ()), (3, .cup ())]) :=
    (idem_exchange_left (v := v) a b k (n := 0) (m := 4) (l := nestedAbove) rfl 0 0 2).symm
  have e₄ : DiagEq (singleRelations v) (strands 4) (strands 8)
      (idem a b k 2 0 * sliceDiagram 4 [(2, .cup ()), (3, .cup ())])
      (sliceDiagram 4 [(2, .cup ()), (3, .cup ())] * idem a b k 6 0) :=
    (idem_exchange_right (v := v) a b k (n := 0) (m := 4) (l := nestedAbove) rfl 2 0 0).symm
  have e₅ : DiagEq (singleRelations v) (strands 8) (strands 4)
      (idem a b k 6 0 * sliceDiagram 8 nestedBelow)
      (sliceDiagram 8 nestedBelow * idem a b k 2 0) :=
    (idem_exchange_right (v := v) a b k (n := 4) (m := 0) (l := nestedBelow) rfl 0 2 0).symm
  have e₆ : DiagEq (singleRelations v) (strands 0) (strands 4)
      (sliceDiagram 0 nestedAbove * sliceDiagram 4 [(2, .cup ()), (3, .cup ())] *
        sliceDiagram 8 nestedBelow) (sliceDiagram 0 nestedAbove) := by
    rw [← sliceDiagram_append (m := 4) rfl, ← sliceDiagram_append (m := 8) rfl]
    exact sliceDiagram_eq [(3, .fromRight), (2, .straightRight), (2, .straightRight)]
      (by decide +kernel) rfl
  have rA := DiagEq.refl (rel := singleRelations v) hA
  have rM := DiagEq.refl (rel := singleRelations v) hM
  have rB := DiagEq.refl (rel := singleRelations v) hB
  have r02 := DiagEq.refl (rel := singleRelations v) (idem_mem a b k 0 2)
  have t₁ := ((rA.mul r02).mul rM).mul ((DiagEq.refl (idem_mem a b k 2 4)).mul e₁)
  have t₂ := (((rA.mul r02).mul rM).mul (h.idem_idem 2 4)).mul rB
  have t₃ := ((rA.mul r02).mul rM).mul e₁.symm
  have t₄ := ((rA.mul r02).mul e₃).mul rB
  have t₅ := ((rA.mul (h.idem_idem 0 2)).mul rM).mul rB
  have t₆ := ((arcsAbove_idem a b k).mul rM).mul rB
  have t₇ := (rA.mul e₄).mul rB
  have t₈ := (rA.mul rM).mul e₅
  have t₉ := e₆.mul (DiagEq.refl (rel := singleRelations v) (idem_mem a b k 2 0))
  simp only [mul_assoc] at t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ ⊢
  exact t₁.trans (t₂.trans (t₃.trans (t₄.trans (t₅.trans (t₆.trans (t₇.trans (t₈.trans t₉)))))))

/-- The image of a list of layers. -/
theorem retract_layerProd (d : List signature.Layer) :
    retract v a b k (layerProd K d) = (d.map fun x =>
      whisk K (expandWord x.1) (expandWord x.2.2) (retractPiece v a b k x.2.1)).prod := by
  simp [retract, layerProd, map_list_prod, List.map_map, Function.comp_def]

/-- Isotopic pictures go to equal combinations. -/
theorem Inverses.retract_move (h : Inverses v a b k) {s t : List Strand}
    {x y : List signature.Layer} (hm : signature.IsotopyMove s t x y) :
    DiagEq (singleRelations v) (expandWord s) (expandWord t)
      (proj a b k s * retract v a b k (layerProd K x))
      (proj a b k s * retract v a b k (layerProd K y)) := by
  rw [retract_layerProd, retract_layerProd]
  rcases hm with ⟨o, p, z, p', w⟩ | c | c | ⟨w, c, u, hw⟩
  · refine (DiagEq.refl (proj_mem a b k _)).mul ?_
    simpa [expandWord_append, List.append_assoc] using
      exchange_between (rel := singleRelations v) (expandWord o) (expandWord z) (expandWord w)
        (retractPiece_mem v a b k p) (retractPiece_mem v a b k p')
  · cases c
    · refine (DiagEq.refl (proj_mem a b k _)).mul ?_
      have e : DiagEq (singleRelations v) (strands 1) (strands 1)
          (layerProd K [between 0 (.cup ()) 1, between 1 (.cap ()) 0]) 1 :=
        diagEq_of_script (w := strands 1) (a := [(0, .cup ()), (1, .cap ())]) (b := [])
          (t := strands 1) [(0, .straightLeft)] (by decide +kernel) rfl
      simpa [layerProd, retractPiece, layer, between, expandWord, expandStrand, whisk_ι,
        List.replicate]
        using e
    · show DiagEq (singleRelations v) (strands 2) (strands 2)
        (proj a b k [Strand.double] * (whisk K [] (strands 2)
            (k • (sliceDiagram 0 nestedAbove * idem a b k 0 2)) *
          (whisk K (strands 2) [] ((power v 2 + 2 + power v (-2)) •
            (idem a b k 0 2 * sliceDiagram 4 nestedBelow)) * 1)))
        (proj a b k [Strand.double] * 1)
      rw [(proj_small a b k).1, map_smul, map_smul, mul_one, mul_one, smul_mul_smul_comm, h.norm,
        one_smul]
      exact ((DiagEq.refl (idem_mem a b k 0 0)).mul h.zigzag_left).trans (h.idem_idem 0 0)
  · cases c
    · refine (DiagEq.refl (proj_mem a b k _)).mul ?_
      have e : DiagEq (singleRelations v) (strands 1) (strands 1)
          (layerProd K [between 1 (.cup ()) 0, between 0 (.cap ()) 1]) 1 :=
        diagEq_of_script (w := strands 1) (a := [(1, .cup ()), (0, .cap ())]) (b := [])
          (t := strands 1) [(0, .straightRight)] (by decide +kernel) rfl
      simpa [layerProd, retractPiece, layer, between, expandWord, expandStrand, whisk_ι,
        List.replicate]
        using e
    · show DiagEq (singleRelations v) (strands 2) (strands 2)
        (proj a b k [Strand.double] * (whisk K (strands 2) []
            (k • (sliceDiagram 0 nestedAbove * idem a b k 0 2)) *
          (whisk K [] (strands 2) ((power v 2 + 2 + power v (-2)) •
            (idem a b k 0 2 * sliceDiagram 4 nestedBelow)) * 1)))
        (proj a b k [Strand.double] * 1)
      rw [(proj_small a b k).1, map_smul, map_smul, mul_one, mul_one, smul_mul_smul_comm, h.norm,
        one_smul]
      exact ((DiagEq.refl (idem_mem a b k 0 0)).mul h.zigzag_right).trans (h.idem_idem 0 0)
  · refine (DiagEq.refl (proj_mem a b k _)).mul ?_
    rcases w with _ | i
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hw.symm
      have e : DiagEq (singleRelations v) (strands 0) (strands 3)
          (layerProd K [between 0 (.cup ()) 0, between 1 (.vertex ()) 1, between 0 (.cap ()) 3])
          (layerProd K [between 0 (.vertex ()) 0]) :=
        diagEq_of_script (w := strands 0) (a := [(0, .cup ()), (1, .vertex ()), (0, .cap ())])
          (b := [(0, .vertex ())]) (t := strands 3) [(0, .untwist)] (by decide +kernel) rfl
      simpa [layerProd, retractPiece, layer, between, expandWord, expandStrand, whisk_ι,
        List.replicate]
        using e
    · fin_cases i <;> obtain ⟨rfl, rfl⟩ := List.cons.inj hw.symm
      · show DiagEq (singleRelations v) (strands 0) (strands 4)
          (whisk K [] [] (layer K [] (.cup ()) []) *
            (whisk K (strands 1) (strands 1) (sliceDiagram 0 nestedAbove * idem a b k 2 0) *
              (whisk K [] (strands 4) (layer K [] (.cap ()) []) * 1)))
          (whisk K [] [] (sliceDiagram 0 besideAbove * idem a b k 1 1) * 1)
        have e := turn_last (v := v) a b k
        simpa [sliceDiagram, layersOf, layerProd, layer, whisk_ι, mul_assoc, List.replicate,
          Piece.dom] using e
      · show DiagEq (singleRelations v) (strands 0) (strands 4)
          (whisk K [] [] (layer K [] (.cup ()) []) *
            (whisk K (strands 1) (strands 1) (sliceDiagram 0 besideAbove * idem a b k 1 1) *
              (whisk K [] (strands 4) (layer K [] (.cap ()) []) * 1)))
          (whisk K [] [] (sliceDiagram 0 nestedAbove * idem a b k 0 2) * 1)
        have e := turn_middle (v := v) a b k
        simpa [sliceDiagram, layersOf, layerProd, layer, whisk_ι, mul_assoc, List.replicate,
          Piece.dom] using e
      · show DiagEq (singleRelations v) (strands 0) (strands 4)
          (whisk K [] [] (k • (sliceDiagram 0 nestedAbove * idem a b k 0 2)) *
            (whisk K (strands 2) (strands 2) (sliceDiagram 0 nestedAbove * idem a b k 0 2) *
              (whisk K [] (strands 4) ((power v 2 + 2 + power v (-2)) •
                (idem a b k 0 2 * sliceDiagram 4 nestedBelow)) * 1)))
          (whisk K [] [] (sliceDiagram 0 nestedAbove * idem a b k 2 0) * 1)
        rw [map_smul, map_smul, whisk_nil, whisk_nil, mul_one, mul_one, mul_smul_comm,
          smul_mul_smul_comm, h.norm, one_smul, ← mul_assoc]
        exact h.turn_first

/-- A double edge between two vertices is its expansion. -/
theorem Inverses.retract_doubleEdge (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 2) (strands 2)
      (retract v a b k (layerProd K doubleEdgeLayers)) (doubleEdgeExpansion a b) := by
  have hA := sliceDiagram_mem (K := K) (n := 2) (m := 6) (l := nestedAbove) rfl
  have hB := sliceDiagram_mem (K := K) (n := 6) (m := 2) (l := [(3, .cap ()), (2, .cap ())]) rfl
  have e : retract v a b k (layerProd K doubleEdgeLayers) =
      (sliceDiagram 2 nestedAbove * idem a b k 0 4 *
        sliceDiagram 6 [(3, .cap ()), (2, .cap ())]) *
      ((power v 2 + 2 + power v (-2)) • ((sliceDiagram 2 nestedAbove * idem a b k 2 2) *
        (idem a b k 2 2 * sliceDiagram 6 [(3, .cap ()), (2, .cap ())]))) := by
    rw [retract_layerProd]
    simp only [doubleEdgeLayers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    show whisk K [] (strands 2) (sliceDiagram 0 nestedAbove * idem a b k 0 2) *
        (whisk K (strands 3) (strands 1) (layer K [] (.cap ()) []) *
          (whisk K (strands 2) [] (layer K [] (.cap ()) []) *
            (whisk K [] (strands 2) (sliceDiagram 0 nestedAbove * idem a b k 2 0) *
              whisk K (strands 2) [] ((power v 2 + 2 + power v (-2)) •
                (idem a b k 0 2 * sliceDiagram 4 nestedBelow))))) = _
    rw [map_smul, map_mul, map_mul, map_mul,
      show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem, whisk_idem,
      whisk_idem, whisk_sliceDiagram (n := 0) (m := 4) rfl,
      whisk_sliceDiagram (n := 4) (m := 0) rfl]
    simp [sliceDiagram, layersOf, layerProd, layer, PlanarWebSignature.shift, mul_assoc,
      List.replicate, Piece.dom, Piece.cod, whisk_ι]
  rw [e]
  have t₁ := ((DiagEq.refl hA).mul (h.idem_idem 2 2)).mul
    (DiagEq.refl (rel := singleRelations v) hB)
  have t₂ := bend_idem (v := v) a b k
  simp only [mul_assoc] at t₁ t₂
  have t₃ := (bend_idem' (v := v) a b k).mul ((t₁.trans t₂).smul (power v 2 + 2 + power v (-2)))
  simp only [mul_smul_comm, mul_assoc] at t₃ ⊢
  refine (t₃.trans ((h.idem_idem 0 0).smul _)).trans (DiagEq.of_eq
    (Submodule.smul_mem _ _ (idem_mem a b k 0 0)) ?_)
  simp [idem, smul_smul, mul_comm _ k, h.norm]

/-- The idempotent kills an arc. -/
theorem Inverses.arc_idem (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 0) (strands 2)
      (sliceDiagram 0 [(0, .cup ())] * idem a b k 0 0) 0 := by
  have hP := expansion_mem (K := K) a b
  refine ⟨mul_mem_cells (sliceDiagram_mem rfl) (idem_mem a b k 0 0), zero_mem _, ?_⟩
  have e : arcAbove v ≫ (k • homMk _ hP) = 0 := by
    rw [h.homMk_expansion_eq, Linear.comp_smul, Linear.comp_smul, cup_doubleEdge, smul_zero,
      smul_zero]
  simpa [idem, List.replicate] using Hom₂.mk_eq_mk_iff.1 (e.trans Hom₂.mk_zero.symm)

/-- A corner with a double leg, drawn on two strands that end in it, is the idempotent. -/
theorem corner_idem (a b k : K) :
    DiagEq (singleRelations v) (strands 2) (strands 2)
      (whisk K (strands 1) (strands 1) (sliceDiagram 0 besideAbove * idem a b k 1 1) *
        sliceDiagram 6 [(0, .cap ())] * sliceDiagram 4 [(2, .cap ())])
      (idem a b k 0 0) := by
  rw [map_mul, whisk_idem, whisk_sliceDiagram (n := 0) (m := 4) rfl]
  have e₁ : DiagEq (singleRelations v) (strands 6) (strands 4)
      (idem a b k 2 2 * sliceDiagram 6 [(0, .cap ())])
      (sliceDiagram 6 [(0, .cap ())] * idem a b k 0 2) :=
    (idem_exchange_right (v := v) a b k (n := 2) (m := 0) (l := [(0, .cap ())]) rfl 0 0 2).symm
  have e₂ : DiagEq (singleRelations v) (strands 4) (strands 2)
      (idem a b k 0 2 * sliceDiagram 4 [(2, .cap ())])
      (sliceDiagram 4 [(2, .cap ())] * idem a b k 0 0) :=
    idem_exchange_left (v := v) a b k (n := 2) (m := 0) (l := [(0, .cap ())]) rfl 0 0 0
  have e₃ : DiagEq (singleRelations v) (strands 2) (strands 2)
      (sliceDiagram 2 (PlanarWebSignature.shift 1 besideAbove) * sliceDiagram 6 [(0, .cap ())] *
        sliceDiagram 4 [(2, .cap ())]) 1 := by
    rw [← sliceDiagram_append (m := 6) rfl, ← sliceDiagram_append (m := 4) rfl]
    exact sliceDiagram_eq (y := []) (m := 2)
      [(1, .fromRight), (0, .straightRight), (0, .straightLeft)] (by decide +kernel) rfl
  have rA := DiagEq.refl (rel := singleRelations v)
    (sliceDiagram_mem (K := K) (n := 2) (m := 6) (l := PlanarWebSignature.shift 1 besideAbove) rfl)
  have rC := DiagEq.refl (rel := singleRelations v)
    (sliceDiagram_mem (K := K) (n := 4) (m := 2) (l := [(2, .cap ())]) rfl)
  have rB := DiagEq.refl (rel := singleRelations v)
    (sliceDiagram_mem (K := K) (n := 6) (m := 4) (l := [(0, .cap ())]) rfl)
  have t₁ := rA.mul (e₁.mul rC)
  have t₂ := (rA.mul rB).mul e₂
  have t₃ := e₃.mul (DiagEq.refl (rel := singleRelations v) (idem_mem a b k 0 0))
  simp only [mul_assoc, one_mul] at t₁ t₂ t₃ ⊢
  exact t₁.trans (t₂.trans t₃)

/-- A face with one side and a double leg goes to zero. -/
theorem Inverses.retract_doubleMonogon (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 0) (strands 2)
      (retract v a b k (layerProd K (faceLayers [Strand.double]))) 0 := by
  rw [retract_layerProd]
  show DiagEq (singleRelations v) (strands 0) (strands 2)
    (whisk K [] [] (layer K [] (.cup ()) []) *
      (whisk K (strands 1) (strands 1) (sliceDiagram 0 besideAbove * idem a b k 1 1) *
        (whisk K [] (strands 4) (layer K [] (.cap ()) []) *
          (whisk K (strands 2) [] (layer K [] (.cap ()) []) * 1)))) 0
  have t := ((DiagEq.refl (sliceDiagram_mem (K := K) (n := 0) (m := 2) (l := [(0, .cup ())])
    rfl)).mul (corner_idem (v := v) a b k)).trans h.arc_idem
  simpa [sliceDiagram, layersOf, layerProd, layer, whisk_ι, mul_assoc, List.replicate,
    Piece.dom] using t

/-- A face with two sides and two double legs goes to a multiple of a double strand. -/
theorem Inverses.retract_doubleBigon (h : Inverses v a b k) :
    DiagEq (singleRelations v) (strands 0) (strands 4)
      (retract v a b k (layerProd K (faceLayers [Strand.double, Strand.double])))
      ((power v 2 + 2 + power v (-2)) •
        retract v a b k (layerProd K [([], .cup Strand.double, [])])) := by
  rw [retract_layerProd, retract_layerProd]
  show DiagEq (singleRelations v) (strands 0) (strands 4)
    (whisk K [] [] (layer K [] (.cup ()) []) *
      (whisk K (strands 1) (strands 1) (sliceDiagram 0 besideAbove * idem a b k 1 1) *
        (whisk K [] (strands 4) (layer K [] (.cap ()) []) *
          (whisk K (strands 3) (strands 1) (sliceDiagram 0 besideAbove * idem a b k 1 1) *
            (whisk K (strands 2) (strands 4) (layer K [] (.cap ()) []) *
              (whisk K (strands 4) [] (layer K [] (.cap ()) []) * 1))))))
    ((power v 2 + 2 + power v (-2)) •
      (whisk K [] [] (k • (sliceDiagram 0 nestedAbove * idem a b k 0 2)) * 1))
  rw [whisk_nil, whisk_nil, mul_one, mul_one, smul_smul, mul_comm _ k, h.norm, one_smul]
  have t₁ := (turn_middle (v := v) a b k).mul ((corner_idem (v := v) a b k).whisk (strands 2) [])
  have r := DiagEq.refl (rel := singleRelations v) (idem_mem a b k 2 0)
  have t₂ := (arcsAbove_idem (v := v) a b k).mul r
  have t₃ := (DiagEq.refl (sliceDiagram_mem (K := K) (n := 0) (m := 4) (l := nestedAbove)
    rfl)).mul (h.idem_idem 2 0)
  rw [show ([] : List singleSignature.Colour) = strands 0 from rfl, whisk_idem] at t₁
  simp only [mul_assoc] at t₁ t₂ t₃
  have t := t₁.trans (t₂.trans (t₃.trans (arcsAbove_idem a b k).symm))
  simpa [sliceDiagram, layersOf, layerProd, layer, whisk_ι, whisk_whisk, mul_assoc, List.replicate,
    Piece.dom] using t

/-- Every relation goes to one among single strands. -/
theorem Inverses.retract_relation (h : Inverses v a b k) {s t : List Strand}
    {m : signature.Diagram K} (hR : FaceRelation v s t m) (hm : m ∈ webSpan K s t) :
    DiagEq (singleRelations v) (expandWord s) (expandWord t)
      (proj a b k s * retract v a b k m) 0 := by
  have key : ∀ {x y : List singleSignature.Colour} {n : singleSignature.Diagram K},
      embedSingle n ∈ relations v (singleWord x) (singleWord y) →
      embedSingle n ∈ webSpan K (singleWord x) (singleWord y) →
      DiagEq (singleRelations v) (expandWord (singleWord x)) (expandWord (singleWord y))
        (proj a b k (singleWord x) * retract v a b k (embedSingle n)) 0 := by
    intro x y n hR hn
    rw [proj_singleWord, one_mul, retract_embedSingle]
    have hn' := retract_mem v a b k hn
    rw [retract_embedSingle, expandWord_singleWord, expandWord_singleWord] at hn'
    rw [expandWord_singleWord, expandWord_singleWord]
    exact diagEq_of_rel (by rw [sub_zero]; exact hR) hn' (zero_mem _)
  cases hR with
  | doubleMonogon =>
    rw [show proj a b k [] = 1 from rfl, one_mul]
    exact h.retract_doubleMonogon
  | doubleBigon =>
    rw [show proj a b k [] = 1 from rfl, one_mul, map_sub, map_smul]
    have t := h.retract_doubleBigon
    have t' := t.sub (DiagEq.refl t.mem_right)
    rwa [sub_self] at t'
  | relation hR =>
    have hR' := hR
    cases hR' with
    | loop => exact key (x := []) (y := []) hR hm
    | monogon => exact key (x := []) hR hm
    | bigon => exact key hR hm
    | triangle => exact key (x := []) hR hm
    | square => exact key (x := []) hR hm
    | pentagon => exact key (x := []) hR hm
    | doubleLoop =>
      rw [show proj a b k [] = 1 from rfl, one_mul, map_sub, map_smul, map_one]
      have e : retract v a b k (layerProd K doubleLoopLayers) =
          sliceDiagram 0 nestedAbove * idem a b k 0 2 *
            (idem a b k 0 2 * sliceDiagram 4 nestedBelow) := by
        rw [retract_layerProd]
        show whisk K [] [] (k • (sliceDiagram 0 nestedAbove * idem a b k 0 2)) *
          (whisk K [] [] ((power v 2 + 2 + power v (-2)) •
            (idem a b k 0 2 * sliceDiagram 4 nestedBelow)) * 1) = _
        rw [whisk_nil, whisk_nil, mul_one, smul_mul_smul_comm, h.norm, one_smul]
      rw [e]
      have t₁ := ((DiagEq.refl (sliceDiagram_mem (K := K) (n := 0) (m := 4) (l := nestedAbove)
        rfl)).mul
        (h.idem_idem 0 2)).mul
        (DiagEq.refl (sliceDiagram_mem (n := 4) (m := 0) (l := nestedBelow) rfl))
      have t₂ := h.idem_closed
      simp only [mul_assoc] at t₁ t₂ ⊢
      have t := (t₁.trans t₂).sub (DiagEq.refl t₂.mem_right)
      rwa [sub_self] at t
    | doubleMonogon =>
      rw [show proj a b k [] = 1 from rfl, one_mul]
      exact h.retract_doubleMonogon
    | doubleBigon =>
      rw [show proj a b k [] = 1 from rfl, one_mul, map_sub, map_smul]
      have t := h.retract_doubleBigon
      have t' := t.sub (DiagEq.refl t.mem_right)
      rwa [sub_self] at t'
    | doubleEdge a' b' ha hb =>
      obtain rfl : a' = a := by
        linear_combination (-a') * h.left + a * ha
      obtain rfl : b' = b := by
        linear_combination (-b') * h.right + b * hb
      rw [proj_singleWord, one_mul, map_sub, retract_embedSingle]
      have t := h.retract_doubleEdge.sub (DiagEq.refl (expansion_mem a' b'))
      rwa [sub_self] at t

/-- What vanishes among all webs goes to what vanishes among webs of single strands. -/
theorem Inverses.retract_relSpan (h : Inverses v a b k) {x y : List Strand}
    {m : signature.Diagram K} (hm : m ∈ relSpan (faceRelations v) x y) :
    proj a b k x * retract v a b k m ∈ relSpan (singleRelations v) (expandWord x)
      (expandWord y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨o, w, s, t, ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    have key : DiagEq (singleRelations v) (expandWord s) (expandWord t)
        (proj a b k s * retract v a b k ρ) 0 := by
      rcases hR with (⟨d, d', hmove, rfl⟩ | hR) | hR
      · have e := h.retract_move hmove
        have e' := e.sub (DiagEq.refl e.mem_right)
        rw [sub_self] at e'
        rwa [map_sub, mul_sub]
      · exact h.retract_relation hR hρ
      · obtain ⟨p, g, q, g', r, h₁, -, rfl⟩ := hR
        obtain ⟨-, -, rfl, -, -, -, rfl⟩ := h₁
        have e := h.retract_move (IsotopyMove.exchange (S := signature) p g q g' r)
        have e' := e.sub (DiagEq.refl e.mem_right)
        rw [sub_self] at e'
        simpa [layerProd, map_sub, mul_sub, List.append_assoc] using e'
    have hw := proj_mem a b k w
    have hr := retract_mem v a b k hρ
    have e₁ : DiagEq (singleRelations v) (expandWord (o ++ s ++ w)) (expandWord (o ++ t ++ w))
        (proj a b k (o ++ s ++ w) * retract v a b k (whisk K o w ρ)) 0 := by
      have hx : DiagEq (singleRelations v) (expandWord o ++ expandWord s ++ expandWord w)
          (expandWord o ++ expandWord t ++ expandWord w)
          (whisk K (expandWord o ++ expandWord s) [] (proj a b k w) *
            whisk K (expandWord o) (expandWord w) (retract v a b k ρ))
          (whisk K (expandWord o) (expandWord w) (retract v a b k ρ) *
            whisk K (expandWord o ++ expandWord t) [] (proj a b k w)) := by
        simpa [List.append_assoc] using (exchange_between (rel := singleRelations v) (expandWord o)
          [] ([] : List singleSignature.Colour) hr hw).symm
      have rl := DiagEq.refl (rel := singleRelations v)
        (show whisk K [] (expandWord s ++ expandWord w) (proj a b k o) ∈
            webSpan K (expandWord o ++ expandWord s ++ expandWord w)
              (expandWord o ++ expandWord s ++ expandWord w) by
          simpa [List.append_assoc] using
            whisk_mem_cells (a := ()) [] (expandWord s ++ expandWord w) (proj_mem a b k o))
      have rs := DiagEq.refl (rel := singleRelations v)
        (whisk_mem_cells (a := ()) (expandWord o) (expandWord w) (proj_mem a b k s))
      have t₁ := rl.mul (rs.mul hx)
      have t₂ := rl.mul ((key.whisk (expandWord o) (expandWord w)).mul
        (DiagEq.refl (rel := singleRelations v)
          (show whisk K (expandWord o ++ expandWord t) [] (proj a b k w) ∈
              webSpan K (expandWord o ++ expandWord t ++ expandWord w)
                (expandWord o ++ expandWord t ++ expandWord w) from
            whisk_left_mem_cells _ hw)))
      simp only [map_mul, map_zero, zero_mul, mul_zero, mul_assoc] at t₁ t₂
      simpa [proj_append, expandWord_append, retract_whisk, map_mul, whisk_whisk, mul_assoc,
        List.append_assoc] using t₁.trans t₂
    have rα := DiagEq.refl (rel := singleRelations v) (retract_mem v a b k hα)
    have rβ := DiagEq.refl (rel := singleRelations v) (retract_mem v a b k hβ)
    have rρ := DiagEq.refl (rel := singleRelations v)
      (retract_mem v a b k (whisk_mem_cells (a := ()) o w hρ))
    have t₁ := ((h.natural hα).mul rρ).mul rβ
    have t₂ := (rα.mul e₁).mul rβ
    simp only [zero_mul, mul_zero, mul_assoc] at t₁ t₂
    simpa [map_mul, mul_assoc] using (t₁.trans t₂).sub_mem
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add m n _ _ hm hn => rw [map_add, mul_add]; exact add_mem hm hn
  | smul c m _ hm => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c hm

/-- A combination of webs of single strands that vanishes among all webs vanishes among webs of
single strands. -/
theorem Inverses.relSpan_of_embedSingle (h : Inverses v a b k)
    {s t : List singleSignature.Colour} {m : singleSignature.Diagram K}
    (hm : embedSingle m ∈ relSpan (faceRelations v) (singleWord s) (singleWord t)) :
    m ∈ relSpan (singleRelations v) s t := by
  have e := h.retract_relSpan hm
  rwa [proj_singleWord, one_mul, retract_embedSingle, expandWord_singleWord,
    expandWord_singleWord] at e

end FurtherTheory.G2Spider
