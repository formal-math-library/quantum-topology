/-
The pieces of a stage with the labels `n` between its layers cut.
-/
import Canon.Lemmas.FoamCategories.Comparison.CutMarks
import Canon.Lemmas.FoamCategories.Comparison.MarkPush
import Canon.Lemmas.FoamCategories.Comparison.SimilarFactors
import Canon.Lemmas.FoamCategories.Comparison.StageFamily
import Canon.Lemmas.FoamCategories.Comparison.StageMarks

/-!
# The pieces of a stage at marks with strands and marks of label `n`

The variables between two layers are those of the marks with strands and those of the marks of
label `n`.  Over these a straight label `n`, a birth and a death are links whose sides are such
marks or unions of two strands, and a straight strand and a crossing are the factors of the strands.

* `FoamCat.cutVar`, `FoamCat.markSide`: the variables and the sides.
* `FoamCat.IsPieceCut`: what a piece becomes.
* `FoamCat.exists_layerCut`: **the pieces of a layer and their list with the marks cut**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

variable {n : ℕ}

/-- A list of tokens read with the labels `n` first. -/
theorem perm_replicate_append {α : Type*} (w : List (Option (Strand n)))
    (T F : Fin w.length → α) (Z : α) (hnone : ∀ i, w[i] = none → T i = Z)
    (hsome : ∀ i, w[i].isSome → T i = F i) :
    ((List.finRange w.length).map T).Perm (List.replicate (w.count none) Z ++
      ((List.finRange w.length).filter fun i => w[i].isSome).map F) := by
  refine ((List.filter_append_perm (fun i => w[i].isSome) _).symm.map T).trans ?_
  rw [List.map_append]
  refine List.perm_append_comm.trans (List.Perm.of_eq (congrArg₂ (· ++ ·) ?_
    (List.map_congr_left fun i hi => hsome i (List.mem_filter.1 hi).2)))
  refine List.eq_replicate_iff.2 ⟨?_, fun a ha => ?_⟩
  · rw [List.length_map, ← List.countP_eq_length_filter, List.count]
    conv_rhs => rw [← List.map_getElem_finRange w, List.countP_map]
    exact List.countP_congr fun i _ => by simp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact hnone i (by simpa using (List.mem_filter.1 hi).2)

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}

variable (u ls) in
/-- The marks between two layers with a label `n`. -/
abbrev NoneMark : Type :=
  {x : InnerMark u ls // (tokensAt u ls (x.1 + 1))[x.2] = none}

variable (u ls) in
/-- The variables of the marks with strands. -/
abbrev MarkVar : Type :=
  Σ x : SomeMark u ls, Fin (markStrand x).label

variable (u v ls) in
/-- The colours of the ends and of the marks between two layers. -/
abbrev stageColour : StageEnd u v ⊕ InnerMark u ls → ℕ :=
  Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)

/-- The label of the token at a mark with a strand. -/
theorem tokenLabel_markToken (x : SomeMark u ls) :
    tokenLabel (markToken x.1) = (markStrand x).label := by
  rw [markToken_eq]
  rfl

variable (h : IsTokenPath u ls v)

/-- A variable between two layers as one of a strand or of a label `n`. -/
def cutVar (x : Σ s, Fin (innerColour u ls s)) : MarkVar u ls ⊕ NoneMark u ls × Fin n :=
  if hs : (tokensAt u ls (x.1.1 + 1))[x.1.2] = none then
    .inr (⟨x.1, hs⟩, Fin.cast (by rw [innerColour, hs]; rfl) x.2)
  else
    .inl ⟨⟨markPoint h (.inr x.1), Option.isSome_iff_ne_none.2 hs⟩,
      Fin.cast (tokenLabel_markToken
        ⟨markPoint h (.inr x.1), Option.isSome_iff_ne_none.2 hs⟩) x.2⟩

variable (hL : 0 < ls.length)

/-- The mark of an end or of a place between two layers, read back. -/
theorem markEquiv_markPoint (p : StageEnd u v ⊕ InnerMark u ls) :
    markEquiv h hL (markPoint h p) = p :=
  (Equiv.ofBijective _ (bijective_markPoint h hL)).symm_apply_apply p

/-- A mark with a strand among all marks has its colour. -/
theorem stageColour_markEquiv (y : SomeMark u ls) :
    stageColour u v ls (markEquiv h hL y.1) = (markStrand y).label :=
  (colour_markEquiv h hL _).trans (tokenLabel_markToken y)

section Side

variable (k : Type) [Field k]

/-- A mark as a side of a link: a mark of label `n` between two layers, else zero. -/
def markSide (x : StageMark u ls) : LinkSide k (MarkVar u ls) n (NoneMark u ls) :=
  Sum.elim (fun _ => .inl 0)
    (fun s => if hs : (tokensAt u ls (s.1 + 1))[s.2] = none then .inr ⟨s, hs⟩ else .inl 0)
    (markEquiv h hL x)

/-- The variables of all marks, the ends at zero, as those of strands and of labels `n`. -/
def cutHom : MvPolynomial (Σ p, Fin (stageColour u v ls p)) k →ₐ[k]
    MvPolynomial (MarkVar u ls ⊕ NoneMark u ls × Fin n) k :=
  (rename (cutVar h)).comp
    (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls))

variable {k}

/-- With the marks at zero a side that is a mark is zero. -/
theorem elim_markSide (x : StageMark u ls) : (markSide h hL k x).elim id 0 = 0 := by
  rw [markSide]
  rcases markEquiv h hL x with a | s
  · rfl
  · simp only [Sum.elim_inr]
    split_ifs <;> rfl

/-- A side that is a mark is homogeneous. -/
theorem isHomogeneous_markSide (x : StageMark u ls) :
    (markSide h hL k x).IsHomogeneous MarkedWeb.varDegree := by
  intro y hy i
  have e := elim_markSide h hL (k := k) x
  rw [hy] at e
  obtain rfl : y = 0 := e
  exact isWeightedHomogeneous_zero k _ _

/-- The side of a mark is a mark of label `n` only at that mark. -/
theorem getRight?_markSide_eq_some_iff (x : StageMark u ls) (e : NoneMark u ls) :
    (markSide h hL k x).getRight? = some e ↔ markPoint h (.inr e.1) = x := by
  obtain ⟨p, rfl⟩ := (bijective_markPoint h hL).2 x
  rw [(bijective_markPoint h hL).1.eq_iff, markSide, markEquiv_markPoint]
  rcases p with a | s
  · simp
  · simp only [Sum.elim_inr, Sum.inr.injEq]
    split_ifs with hs
    · simp only [Sum.getRight?_inr, Option.some.injEq, Subtype.ext_iff]
      exact eq_comm
    · simp only [Sum.getRight?_inl, reduceCtorEq, false_iff]
      exact fun q => hs (q ▸ e.2)

/-- A mark with a strand is no side of a link. -/
theorem getRight?_markSide_of_isSome {x : StageMark u ls} (hx : (markToken x).isSome) :
    (markSide h hL k x).getRight? = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun e he => ?_
  obtain rfl := (getRight?_markSide_eq_some_iff h hL x e).1 he
  exact absurd e.2 (Option.isSome_iff_ne_none.1 hx)

/-- The alphabet of a mark of label `n`. -/
theorem cutHom_none {x : StageMark u ls} (hx : markToken x = none)
    (j : Fin (stageColour u v ls (markEquiv h hL x))) (i : Fin n) (hij : (j : ℕ) = i) :
    cutHom h k (X ⟨markEquiv h hL x, j⟩) = sideAlphabet (markSide h hL k x) i := by
  obtain ⟨p, rfl⟩ := (bijective_markPoint h hL).2 x
  revert j
  rw [markSide, markEquiv_markPoint]
  rcases p with a | s
  · intro j _
    simp [cutHom, killEnds, sideAlphabet]
  · intro j hij
    have hs : (tokensAt u ls (s.1 + 1))[s.2] = none := hx
    simp only [cutHom, killEnds, AlgHom.comp_apply, aeval_X, rename_X, Sum.elim_inr, dif_pos hs,
      sideAlphabet]
    rw [cutVar, dif_pos hs]
    exact congrArg (fun z => X (Sum.inr ((⟨s, hs⟩ : NoneMark u ls), z))) (Fin.ext hij)

variable (hu : ∀ t ∈ u, t = none) (hv : ∀ t ∈ v, t = none)

include hu hv hL in
/-- With labels `n` at the two ends, a mark with a strand lies between two layers. -/
theorem exists_innerMark (y : SomeMark u ls) : ∃ s, markPoint h (.inr s) = y.1 := by
  obtain ⟨p, hp⟩ := (bijective_markPoint h hL).2 y.1
  rcases p with (a | a) | s
  · refine absurd ?_ (Option.isSome_iff_ne_none.1 y.2)
    rw [← hp]
    exact hu _ (by simp [markToken, markPoint, tokensAt])
  · refine absurd ?_ (Option.isSome_iff_ne_none.1 y.2)
    rw [← hp]
    exact hv _ (by simp [markToken, markPoint, tokensAt_length h])
  · exact ⟨s, hp⟩

include hu hv in
/-- The alphabet of a mark with a strand. -/
theorem cutHom_some (y : SomeMark u ls) (j : Fin (stageColour u v ls (markEquiv h hL y.1)))
    (i : Fin (markStrand y).label) (hij : (j : ℕ) = i) :
    cutHom h k (X ⟨markEquiv h hL y.1, j⟩) = markIncl (X ⟨y, i⟩) := by
  obtain ⟨s, hs⟩ := exists_innerMark h hL hu hv y
  obtain ⟨y, hy⟩ := y
  subst hs
  revert j
  rw [markEquiv_markPoint]
  intro j hij
  have hne : (tokensAt u ls (s.1 + 1))[s.2] ≠ none := Option.isSome_iff_ne_none.1 hy
  simp only [cutHom, killEnds, AlgHom.comp_apply, aeval_X, rename_X]
  rw [cutVar, dif_neg hne]
  exact congrArg (fun z : Fin _ => X (Sum.inl (⟨⟨_, hy⟩, z⟩ : MarkVar u ls))) (Fin.ext hij)

include hu hv in
/-- A factor at the marks with strands, carried to all marks and back. -/
theorem map_pushed (G : Factor k (MarkVar u ls)) :
    ((G.map (pushHom k (fun y => markEquiv h hL y.1)
        (stageColour_markEquiv h hL)).toRingHom).map
      (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
        (innerColour u ls)).toRingHom).map (rename (cutVar h)).toRingHom =
      G.map markIncl.toRingHom := by
  rw [Factor.map_map, Factor.map_map]
  refine congrArg G.map (RingHom.ext fun p => AlgHom.congr_fun
    (show (cutHom h k).comp (pushHom k (fun y : SomeMark u ls => markEquiv h hL y.1)
      (stageColour_markEquiv h hL)) = markIncl from algHom_ext fun x => ?_) p)
  rw [AlgHom.comp_apply, pushHom, rename_X]
  exact cutHom_some h hL hu hv x.1 _ x.2 rfl

variable {B : Type} {col : B → ℕ} (φ : B → StageMark u ls)
  (hφ : ∀ b, stageColour u v ls (markEquiv h hL (φ b)) = col b)

/-- The alphabet of a place with a label `n`. -/
theorem endAlphabet_none {b : B} (hb : markToken (φ b) = none) (i : Fin (col b)) (j : Fin n)
    (hij : (i : ℕ) = j) :
    endAlphabet (fun b => markEquiv h hL (φ b)) hφ (cutHom h k) b i =
      sideAlphabet (markSide h hL k (φ b)) j := by
  rw [endAlphabet, boundaryAt, rename_X]
  exact cutHom_none h hL hb _ _ hij

include hu hv in
/-- The union of the alphabets of two places with strands. -/
theorem unionAlphabet_endAlphabet {b c : B} (y z : SomeMark u ls) (hy : y.1 = φ b)
    (hz : z.1 = φ c) :
    unionAlphabet n (endAlphabet (fun b => markEquiv h hL (φ b)) hφ (cutHom h k) b)
        (endAlphabet (fun b => markEquiv h hL (φ b)) hφ (cutHom h k) c) =
      sideAlphabet (.inl (unionAlphabet n
        (markAlphabet k (fun x : SomeMark u ls => (markStrand x).label) y)
        (markAlphabet k (fun x : SomeMark u ls => (markStrand x).label) z)) :
          LinkSide k (MarkVar u ls) n (NoneMark u ls)) := by
  have key : ∀ (y : SomeMark u ls) (b : B), y.1 = φ b →
      alphabetPoly (endAlphabet (fun b => markEquiv h hL (φ b)) hφ (cutHom h k) b) =
        (alphabetPoly (markAlphabet k (fun x : SomeMark u ls => (markStrand x).label) y)).map
          (markIncl (N := NoneMark u ls) (n := n)).toRingHom := by
    intro y b hy
    rw [map_alphabetPoly]
    have hc : col b = (markStrand y).label := by
      rw [← hφ b, ← hy]
      exact stageColour_markEquiv h hL y
    refine Polynomial.ext fun j => ?_
    rcases j with _ | j
    · simp [coeff_zero_alphabetPoly]
    rw [coeff_succ_alphabetPoly, coeff_succ_alphabetPoly]
    by_cases hj : j < col b
    · rw [dif_pos hj, dif_pos (hc ▸ hj), endAlphabet, boundaryAt, rename_X]
      obtain ⟨y₀, hy₀⟩ := y
      subst hy
      exact cutHom_some h hL hu hv ⟨_, hy₀⟩ _ _ rfl
    · rw [dif_neg hj, dif_neg (hc ▸ hj)]
  funext j
  change _ = markIncl (unionAlphabet n _ _ j)
  rw [unionAlphabet, unionAlphabet, key y b hy, key z c hz, ← Polynomial.map_mul,
    Polynomial.coeff_map]
  rfl

end Side

variable {k : Type} [Field k]

/-- What a factor at the marks `φ` becomes: a link with the marks of label `n` among `φ` on the
sides named by `top`, or a factor of the strands. -/
def IsPieceCut (G : Factor k (Σ s, Fin (innerColour u ls s))) {m : ℕ}
    (φ : Fin m → StageMark u ls) (top : Fin m → Bool)
    (c : (ℤ × LinkSide k (MarkVar u ls) n (NoneMark u ls) ×
      LinkSide k (MarkVar u ls) n (NoneMark u ls)) ⊕ Factor k (MarkVar u ls)) : Prop :=
  (∀ q, c = .inl q → (G.map (rename (cutVar h)).toRingHom).Renames (Factor.markLink q) ∧
    q.2.1.IsHomogeneous MarkedWeb.varDegree ∧ q.2.2.IsHomogeneous MarkedWeb.varDegree) ∧
  (∀ G', c = .inr G' → G.map (rename (cutVar h)).toRingHom = G'.map markIncl.toRingHom) ∧
  ∀ r, c.elim (fun q => (if r then q.2.1 else q.2.2).getRight?.toList) (fun _ => []) =
    (List.finRange m).filterMap fun b =>
      if top b = r then (markSide h hL k (φ b)).getRight? else none

/-- A factor at the marks with strands is what it becomes. -/
theorem isPieceCut_inr {G : Factor k (Σ s, Fin (innerColour u ls s))} {m : ℕ}
    {φ : Fin m → StageMark u ls} (top : Fin m → Bool) {G' : Factor k (MarkVar u ls)}
    (hG : G.map (rename (cutVar h)).toRingHom = G'.map markIncl.toRingHom)
    (hs : ∀ b, (markToken (φ b)).isSome) : IsPieceCut h hL G φ top (.inr G') := by
  refine ⟨fun q hq => (nomatch hq), fun G'' e => Sum.inr.inj e ▸ hG, fun r => ?_⟩
  refine (List.filterMap_eq_nil_iff.2 fun b _ => ?_).symm
  rw [getRight?_markSide_of_isSome h hL (hs b), ite_self]

/-- An arc between marks of one colour is its factor at any names of its two ends. -/
theorem arc_factor_eq {P : Type} {colP : P → ℕ} (A : Arc colP) {c : ℕ} (φ : Fin 2 → P)
    (hφ : ∀ b, colP (φ b) = c) (h₀ : φ 0 = A.1.1) (h₁ : φ 1 = A.1.2) (N : ℕ) :
    A.factor k N = Factor.ofWeb k N (arcWeb c) φ hφ := by
  obtain ⟨⟨p, q⟩, hpq⟩ := A
  obtain rfl : φ = ![p, q] := funext fun b => by fin_cases b <;> assumption
  obtain rfl : colP p = c := hφ 0
  rfl

variable (hu : ∀ t ∈ u, t = none) (hv : ∀ t ∈ v, t = none)

include hu hv in
/-- **A straight token**: a strand is its arc, a label `n` the link of its two marks. -/
theorem exists_arcCut (o : Option (Strand n)) (φ : Fin 2 → StageMark u ls)
    (hφ : ∀ b, markToken (φ b) = o) (top : Fin 2 → Bool) (h₀ : top 0 = true) (h₁ : top 1 = false)
    (hcol : ∀ b, stageColour u v ls (markEquiv h hL (φ b)) = tokenLabel o) :
    ∃ c, IsPieceCut h hL ((Factor.ofWeb k n (arcWeb (tokenLabel o))
        (fun b => markEquiv h hL (φ b)) hcol).map
          (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
            (innerColour u ls)).toRingHom) φ top c ∧
      (o = none → c.elim Factor.cutLink id =
        Factor.link n 0 (0 : Fin n → MvPolynomial (MarkVar u ls) k) 0) ∧
      ∀ (y : Fin 2 → SomeMark u ls), (∀ b, (y b).1 = φ b) →
        ∀ he : (markStrand (y 0)).label = (markStrand (y 1)).label,
          c.elim Factor.cutLink id =
            Arc.factor k n (colP := fun x : SomeMark u ls => (markStrand x).label)
              ⟨(y 0, y 1), he⟩ := by
  rcases o with _ | z
  · refine ⟨.inl (0, markSide h hL k (φ 0), markSide h hL k (φ 1)), ⟨fun q hq => ?_,
      fun G' e => (nomatch e), fun r => ?_⟩, fun _ => ?_, fun y hy => ?_⟩
    · obtain rfl := Sum.inl.inj hq
      refine ⟨?_, isHomogeneous_markSide h hL _, isHomogeneous_markSide h hL _⟩
      rw [Factor.map_map]
      have e : ∀ b, endAlphabet (fun b => markEquiv h hL (φ b)) hcol (cutHom h k) b =
          sideAlphabet (markSide h hL k (φ b)) :=
        fun b => funext fun i => endAlphabet_none h hL φ hcol (hφ b) i i rfl
      have := renames_arc n (cutHom h k) (fun b => markEquiv h hL (φ b)) hcol
      rw [e 0, e 1] at this
      exact this
    · cases r <;> simp [List.finRange_succ, List.filterMap_cons, h₀, h₁] <;>
        cases (markSide h hL k (φ _)).getRight? <;> rfl
    · simp only [Sum.elim_inl, Factor.cutLink, elim_markSide]
    · have := (y 0).2
      rw [hy 0, hφ 0] at this
      simp at this
  · have hs : ∀ b, (markToken (φ b)).isSome := fun b => by rw [hφ b]; rfl
    have hlab : ∀ b, (markStrand ⟨φ b, hs b⟩).label = tokenLabel (some z) := fun b => by
      rw [← tokenLabel_markToken ⟨φ b, hs b⟩, hφ b]
    refine ⟨.inr (Factor.ofWeb k n (arcWeb (tokenLabel (some z)))
      (fun b => (⟨φ b, hs b⟩ : SomeMark u ls)) hlab), isPieceCut_inr h hL top ?_ hs,
      fun e => (nomatch e), fun y hy he => ?_⟩
    · exact (congrArg (fun F : Factor k _ => (F.map _).map (rename (cutVar h)).toRingHom)
        (Factor.ofWeb_map (fun y : SomeMark u ls => markEquiv h hL y.1)
          (stageColour_markEquiv h hL) n (arcWeb (tokenLabel (some z)))
          (fun b => (⟨φ b, hs b⟩ : SomeMark u ls)) hlab).symm).trans
        (map_pushed h hL hu hv _)
    · exact (arc_factor_eq _ _ _ (Subtype.ext (hy 0).symm) (Subtype.ext (hy 1).symm) n).symm

/-- A birth is the same at its two strands in either order. -/
theorem splitLink_swap {M : Type} (g : M → ℕ) (p : M × M) :
    splitLink n k g p.swap = splitLink n k g p := by
  rw [splitLink, splitLink, unionAlphabet_comm, Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- A death is the same at its two strands in either order. -/
theorem mergeLink_swap {M : Type} (g : M → ℕ) (p : M × M) :
    mergeLink n k g p.swap = mergeLink n k g p := by
  rw [mergeLink, mergeLink, unionAlphabet_comm]
  rfl

include hu hv in
/-- **A vertex**: the link of its label `n` and the union of its two strands. -/
theorem exists_vertexCut {a b : ℕ} (hab : a + b = n) (split : Bool)
    (φ : Fin 3 → StageMark u ls) (y z : SomeMark u ls) (hy : y.1 = φ 0) (hz : z.1 = φ 1)
    (hw : markToken (φ 2) = none) (top : Fin 3 → Bool) (h₀ : top 0 = split) (h₁ : top 1 = split)
    (h₂ : top 2 = !split)
    (hcol : ∀ i, stageColour u v ls (markEquiv h hL (φ i)) = ![a, b, a + b] i) :
    ∃ c, IsPieceCut h hL ((Factor.ofWeb k n (vertexWeb a b split)
        (fun i => markEquiv h hL (φ i)) hcol).map
          (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
            (innerColour u ls)).toRingHom) φ top c ∧
      c.elim Factor.cutLink id =
        if split then splitLink n k (fun x : SomeMark u ls => (markStrand x).label) (y, z)
        else mergeLink n k (fun x : SomeMark u ls => (markStrand x).label) (y, z) := by
  let g := fun x : SomeMark u ls => (markStrand x).label
  obtain rfl : a = g y := by
    show a = (markStrand y).label
    rw [← stageColour_markEquiv h hL y, hy, hcol]
    rfl
  obtain rfl : b = g z := by
    show b = (markStrand z).label
    rw [← stageColour_markEquiv h hL z, hz, hcol]
    rfl
  let U := unionAlphabet n (markAlphabet k g y) (markAlphabet k g z)
  have hU : LinkSide.IsHomogeneous MarkedWeb.varDegree
      (Sum.inl U : LinkSide k (MarkVar u ls) n (NoneMark u ls)) := by
    intro x hx i
    obtain rfl := Sum.inl.inj hx
    exact isWeightedHomogeneous_unionAlphabet
      (fun j => isWeightedHomogeneous_X k MarkedWeb.varDegree (⟨y, j⟩ : MarkVar u ls))
      (fun j => isWeightedHomogeneous_X k MarkedWeb.varDegree (⟨z, j⟩ : MarkVar u ls)) i
  have hR := renames_vertex n (cutHom h k) hab split (fun i => markEquiv h hL (φ i)) hcol
  dsimp only at hR
  have hw' : (fun i => endAlphabet (fun i => markEquiv h hL (φ i)) hcol (cutHom h k) (2 : Fin 3)
      (Fin.cast hab.symm i)) = sideAlphabet (markSide h hL k (φ 2)) :=
    funext fun i => endAlphabet_none h hL φ hcol hw _ i rfl
  rw [hw', unionAlphabet_endAlphabet h hL hu hv φ hcol y z hy hz] at hR
  have hsy : (markSide h hL k (φ 0)).getRight? = none :=
    getRight?_markSide_of_isSome h hL (hy ▸ y.2)
  have hsz : (markSide h hL k (φ 1)).getRight? = none :=
    getRight?_markSide_of_isSome h hL (hz ▸ z.2)
  cases split
  · refine ⟨.inl (0, markSide h hL k (φ 2), .inl U), ⟨fun q hq => ?_, fun G' e => (nomatch e),
      fun r => ?_⟩, ?_⟩
    · obtain rfl := Sum.inl.inj hq
      rw [Factor.map_map]
      exact ⟨hR, isHomogeneous_markSide h hL _, hU⟩
    · cases r <;> simp [List.finRange_succ, List.filterMap_cons, h₀, h₁, h₂, hsy, hsz]
      cases (markSide h hL k (φ 2)).getRight? <;> rfl
    · simp only [Sum.elim_inl, Factor.cutLink, elim_markSide]
      rfl
  · refine ⟨.inl (-((g y * g z : ℕ) : ℤ), .inl U, markSide h hL k (φ 2)), ⟨fun q hq => ?_,
      fun G' e => (nomatch e), fun r => ?_⟩, ?_⟩
    · obtain rfl := Sum.inl.inj hq
      rw [Factor.map_map]
      exact ⟨hR, hU, isHomogeneous_markSide h hL _⟩
    · cases r <;> simp [List.finRange_succ, List.filterMap_cons, h₀, h₁, h₂, hsy, hsz]
      cases (markSide h hL k (φ 2)).getRight? <;> rfl
    · simp only [Sum.elim_inl, Factor.cutLink, elim_markSide]
      rfl

variable {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
  (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}

include hu hv in
/-- **The pieces of a layer with the labels `n` cut**: each piece, and their list. -/
theorem exists_layerCut (l : TokenLayer n) (φ : TokenLayer.End l → StageMark u ls)
    (hφ : ∀ e, markToken (φ e) = TokenLayer.endToken l e)
    (hcol : ∀ j b, stageColour u v ls (markEquiv h hL (φ (TokenLayer.pieceEnd l j b))) =
      TokenLayer.pieceColour l j b)
    (Ga Gs Gm : StageMark u ls × StageMark u ls → Factor k (MarkVar u ls))
    (Gc : ℕ × ℕ × Bool × (Fin 4 → StageMark u ls) → Factor k (MarkVar u ls))
    (hGa : ∀ A : Arc fun x : SomeMark u ls => (markStrand x).label,
      Ga (A.1.1.1, A.1.2.1) = A.factor k n)
    (hGs : ∀ y z : SomeMark u ls,
      Gs (y.1, z.1) = splitLink n k (fun x => (markStrand x).label) (y, z))
    (hGm : ∀ y z : SomeMark u ls,
      Gm (y.1, z.1) = mergeLink n k (fun x => (markStrand x).label) (y, z))
    (hGc : ∀ C : Corners fun x : SomeMark u ls => (markStrand x).label,
      Gc (C.1, C.2.1, C.2.2.1, fun j => (C.2.2.2.1 j).1) =
        Factor.ofCrossing n C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1 C.2.2.2.2) :
    ∃ c : ∀ _ : TokenLayer.Index l, (ℤ × LinkSide k (MarkVar u ls) n (NoneMark u ls) ×
        LinkSide k (MarkVar u ls) n (NoneMark u ls)) ⊕ Factor k (MarkVar u ls),
      (∀ j, IsPieceCut h hL
        ((TokenLayer.piecePlace n
          (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
            (innerColour u ls)).toRingHom l j
          (fun b => markEquiv h hL (φ (TokenLayer.pieceEnd l j b))) (hcol j)).factor n χ
            (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
              (innerColour u ls)).toRingHom)
        (fun b => φ (TokenLayer.pieceEnd l j b))
        (fun b => (TokenLayer.pieceEnd l j b).isRight) (c j)) ∧
      ((Finset.univ : Finset (TokenLayer.Index l)).toList.map
          fun j => (c j).elim Factor.cutLink id).Perm
        (List.replicate (TokenLayer.straightNones l) (Factor.link n 0 0 (0 : Fin n → _)) ++
          ((TokenLayer.straightEnds l).map (Ga ∘ Prod.map φ φ) ++
            ((TokenLayer.splitEnds l).map (Gs ∘ Prod.map φ φ) ++
              ((TokenLayer.mergeEnds l).map (Gm ∘ Prod.map φ φ) ++
                (TokenLayer.crossEnds l).map
                  fun C => Gc (C.1, C.2.1, C.2.2.1, φ ∘ C.2.2.2))))) := by
  obtain ⟨p, pc, q⟩ := l
  let K := (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
    (innerColour u ls)).toRingHom
  -- the straight tokens
  have straight : ∀ (o : Option (Strand n)) (t b : TokenLayer.End (p, pc, q)),
      TokenLayer.endToken _ t = o → TokenLayer.endToken _ b = o → t.isRight → b.isLeft →
      ∀ hc : ∀ i, stageColour u v ls (markEquiv h hL (φ (![t, b] i))) = tokenLabel o,
      ∃ c, IsPieceCut h hL ((Factor.ofWeb k n (arcWeb (tokenLabel o))
          (fun i => markEquiv h hL (φ (![t, b] i))) hc).map K) (fun i => φ (![t, b] i))
          (fun i => (![t, b] i).isRight) c ∧
        (o = none → c.elim Factor.cutLink id = Factor.link n 0 0 (0 : Fin n → _)) ∧
        (o.isSome → c.elim Factor.cutLink id = Ga (φ t, φ b)) := by
    intro o t b ht hb htr hbl hc
    obtain ⟨c, h₁, h₂, h₃⟩ := exists_arcCut h hL (k := k) hu hv o (fun i => φ (![t, b] i))
      (fun i => by fin_cases i <;> simp [hφ, ht, hb]) (fun i => (![t, b] i).isRight) (by simpa)
      (by simpa using Sum.isRight_eq_false.2 hbl) hc
    refine ⟨c, h₁, h₂, fun ho => ?_⟩
    have hy : ∀ i, (markToken (φ (![t, b] i))).isSome := fun i => by
      fin_cases i <;> simpa [hφ, ht, hb] using ho
    refine (h₃ (fun i => ⟨_, hy i⟩) (fun _ => rfl) ?_).trans (hGa _).symm
    rw [← stageColour_markEquiv h hL, ← stageColour_markEquiv h hL, hc, hc]
  -- the middle
  have middle : ∃ c, IsPieceCut h hL
        ((TokenLayer.piecePlace n K (p, pc, q) (.inr (.inr ()))
          (fun b => markEquiv h hL (φ (TokenLayer.coreEnd (p, pc, q) b)))
          (hcol (.inr (.inr ())))).factor n χ K)
        (fun b => φ (TokenLayer.coreEnd (p, pc, q) b))
        (fun b => (TokenLayer.coreEnd (p, pc, q) b).isRight) c ∧
      [c.elim Factor.cutLink id] = (TokenLayer.splitEnds (p, pc, q)).map (Gs ∘ Prod.map φ φ) ++
        ((TokenLayer.mergeEnds (p, pc, q)).map (Gm ∘ Prod.map φ φ) ++
          (TokenLayer.crossEnds (p, pc, q)).map
            fun C => Gc (C.1, C.2.1, C.2.2.1, φ ∘ C.2.2.2)) := by
    have hsome : ∀ b, (TokenLayer.endToken _ (TokenLayer.coreEnd (p, pc, q) b)).isSome →
        (markToken (φ (TokenLayer.coreEnd (p, pc, q) b))).isSome := fun b hb => by rwa [hφ]
    rcases pc with f | z | z | ⟨x, y, o⟩
    · exact f.elim
    · let e := fun b : Fin 3 => φ (TokenLayer.coreEnd (p, .inr (.inl z), q) b)
      have hs₀ := hsome (0 : Fin 3)
        (by simp [TokenLayer.coreEnd, TokenLayer.endToken, TokenLayer.dom, TokenLayer.tokensIn])
      have hs₁ := hsome (1 : Fin 3)
        (by simp [TokenLayer.coreEnd, TokenLayer.endToken, TokenLayer.dom, TokenLayer.tokensIn])
      obtain ⟨c, h₁, h₂⟩ := exists_vertexCut h hL (k := k) hu hv
        ((Nat.add_comm _ _).trans (TokenLayer.label_add_label_reverse z)) false e
        ⟨_, hs₀⟩ ⟨_, hs₁⟩ rfl rfl
        ((hφ _).trans (by simp [TokenLayer.coreEnd, TokenLayer.endToken, TokenLayer.cod,
          TokenLayer.tokensOut]))
        (fun b => (TokenLayer.coreEnd (p, .inr (.inl z), q) b).isRight)
        rfl rfl rfl (hcol (.inr (.inr ())))
      refine ⟨c, h₁, ?_⟩
      rw [h₂]
      cases hz : z.forward
      · simp [TokenLayer.splitEnds, TokenLayer.mergeEnds, TokenLayer.crossEnds, hz,
          ← hGm ⟨_, hs₀⟩ ⟨_, hs₁⟩]
      · simp [TokenLayer.splitEnds, TokenLayer.mergeEnds, TokenLayer.crossEnds, hz,
          ← mergeLink_swap _ ((⟨_, hs₀⟩, ⟨_, hs₁⟩) : SomeMark u ls × SomeMark u ls),
          ← hGm ⟨_, hs₁⟩ ⟨_, hs₀⟩]
    · let e := fun b : Fin 3 => φ (TokenLayer.coreEnd (p, .inr (.inr (.inl z)), q) b)
      have hs₀ := hsome (0 : Fin 3)
        (by simp [TokenLayer.coreEnd, TokenLayer.endToken, TokenLayer.cod, TokenLayer.tokensOut])
      have hs₁ := hsome (1 : Fin 3)
        (by simp [TokenLayer.coreEnd, TokenLayer.endToken, TokenLayer.cod, TokenLayer.tokensOut])
      obtain ⟨c, h₁, h₂⟩ := exists_vertexCut h hL (k := k) hu hv
        (TokenLayer.label_add_label_reverse z) true e ⟨_, hs₀⟩ ⟨_, hs₁⟩ rfl rfl
        ((hφ _).trans (by simp [TokenLayer.coreEnd, TokenLayer.endToken, TokenLayer.dom,
          TokenLayer.tokensIn]))
        (fun b => (TokenLayer.coreEnd (p, .inr (.inr (.inl z)), q) b).isRight)
        rfl rfl rfl (hcol (.inr (.inr ())))
      refine ⟨c, h₁, ?_⟩
      rw [h₂]
      cases hz : z.forward
      · simp [TokenLayer.splitEnds, TokenLayer.mergeEnds, TokenLayer.crossEnds, hz,
          ← splitLink_swap _ ((⟨_, hs₀⟩, ⟨_, hs₁⟩) : SomeMark u ls × SomeMark u ls),
          ← hGs ⟨_, hs₁⟩ ⟨_, hs₀⟩]
      · simp [TokenLayer.splitEnds, TokenLayer.mergeEnds, TokenLayer.crossEnds, hz,
          ← hGs ⟨_, hs₀⟩ ⟨_, hs₁⟩]
    · let e := fun b : Fin 4 => φ (TokenLayer.coreEnd (p, .inr (.inr (.inr (x, y, o))), q) b)
      have hs : ∀ b : Fin 4, (markToken (e b)).isSome := fun b => hsome b (by
        fin_cases b <;> simp [TokenLayer.coreEnd, TokenLayer.endToken, TokenLayer.dom,
          TokenLayer.cod, TokenLayer.tokensIn, TokenLayer.tokensOut, List.getElem_append])
      have hlab : ∀ b : Fin 4,
          (markStrand ⟨e b, hs b⟩).label = cornerColour y.colour x.colour b := fun b =>
        (stageColour_markEquiv h hL ⟨e b, hs b⟩).symm.trans (hcol (.inr (.inr ())) b)
      refine ⟨.inr (Factor.ofCrossing n y.colour x.colour (decide (strandCrossingSign x y o = 1))
        (χ _ _ (decide (strandCrossingSign x y o = 1)))
        (fun b => (⟨e b, hs b⟩ : SomeMark u ls)) hlab), isPieceCut_inr h hL _ ?_ hs, ?_⟩
      · exact (congrArg (fun F : Factor k _ => (F.map _).map (rename (cutVar h)).toRingHom)
          (Factor.ofCrossing_map (fun w : SomeMark u ls => markEquiv h hL w.1)
            (stageColour_markEquiv h hL) n y.colour x.colour
            (decide (strandCrossingSign x y o = 1)) (χ _ _ (decide (strandCrossingSign x y o = 1)))
            (fun b => (⟨e b, hs b⟩ : SomeMark u ls)) hlab).symm).trans
          (map_pushed h hL hu hv _)
      · simp only [TokenLayer.splitEnds, TokenLayer.mergeEnds, TokenLayer.crossEnds, List.map_nil,
          List.nil_append, List.map_cons, Sum.elim_inr, id_eq]
        exact congrArg (· :: []) (hGc ⟨y.colour, x.colour, _, fun b => ⟨e b, hs b⟩, hlab⟩).symm
  -- the layer
  have hp : ∀ i : Fin p.length, ∃ c, IsPieceCut h hL
        ((TokenLayer.piecePlace n K (p, pc, q) (.inl i)
          (fun b => markEquiv h hL (φ (TokenLayer.pieceEnd (p, pc, q) (.inl i) b)))
          (hcol (.inl i))).factor n χ K)
        (fun b => φ (TokenLayer.pieceEnd (p, pc, q) (.inl i) b))
        (fun b => (TokenLayer.pieceEnd (p, pc, q) (.inl i) b).isRight) c ∧
      (p[i] = none → c.elim Factor.cutLink id = Factor.link n 0 0 (0 : Fin n → _)) ∧
      (p[i].isSome → c.elim Factor.cutLink id =
        Ga (φ (TokenLayer.pieceEnd (p, pc, q) (.inl i) (0 : Fin 2)),
          φ (TokenLayer.pieceEnd (p, pc, q) (.inl i) (1 : Fin 2)))) := fun i => by
    rcases pc with f | z | z | ⟨x, y, o⟩
    · exact f.elim
    all_goals
      exact straight p[i] _ _
        (by simp [TokenLayer.endToken, TokenLayer.cod, List.getElem_append])
        (by simp [TokenLayer.endToken, TokenLayer.dom, List.getElem_append]) rfl rfl
        (hcol (.inl i))
  have hq : ∀ i : Fin q.length, ∃ c, IsPieceCut h hL
        ((TokenLayer.piecePlace n K (p, pc, q) (.inr (.inl i))
          (fun b => markEquiv h hL (φ (TokenLayer.pieceEnd (p, pc, q) (.inr (.inl i)) b)))
          (hcol (.inr (.inl i)))).factor n χ K)
        (fun b => φ (TokenLayer.pieceEnd (p, pc, q) (.inr (.inl i)) b))
        (fun b => (TokenLayer.pieceEnd (p, pc, q) (.inr (.inl i)) b).isRight) c ∧
      (q[i] = none → c.elim Factor.cutLink id = Factor.link n 0 0 (0 : Fin n → _)) ∧
      (q[i].isSome → c.elim Factor.cutLink id =
        Ga (φ (TokenLayer.pieceEnd (p, pc, q) (.inr (.inl i)) (0 : Fin 2)),
          φ (TokenLayer.pieceEnd (p, pc, q) (.inr (.inl i)) (1 : Fin 2)))) := fun i => by
    rcases pc with f | z | z | ⟨x, y, o⟩
    · exact f.elim
    all_goals
      exact straight q[i] _ _
        (by simp [TokenLayer.endToken, TokenLayer.cod, List.getElem_append, Nat.add_assoc])
        (by simp [TokenLayer.endToken, TokenLayer.dom, List.getElem_append, Nat.add_assoc]) rfl rfl
        (hcol (.inr (.inl i)))
  choose cp hp using hp
  choose cq hq using hq
  obtain ⟨cm, hm, hm'⟩ := middle
  refine ⟨fun | .inl i => cp i | .inr (.inl i) => cq i | .inr (.inr _) => cm, ?_, ?_⟩
  · rintro (i | i | ⟨⟩)
    · exact (hp i).1
    · exact (hq i).1
    · exact hm
  have hlist : (Finset.univ : Finset (TokenLayer.Index (p, pc, q))).toList.Perm
      ((List.finRange p.length).map Sum.inl ++
        ((List.finRange q.length).map (Sum.inr ∘ Sum.inl) ++ [Sum.inr (Sum.inr ())])) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 fun j => ?_
    · simp [List.nodup_append, List.nodup_map_iff_inj_on, List.nodup_finRange]
    · rcases j with i | i | ⟨⟩ <;> simp
  refine (hlist.map _).trans ?_
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine List.Perm.trans (List.Perm.append
    (perm_replicate_append p
      (fun i => (cp i).elim Factor.cutLink id)
      (fun i => Ga (φ (TokenLayer.pieceEnd (p, pc, q) (.inl i) (0 : Fin 2)),
        φ (TokenLayer.pieceEnd (p, pc, q) (.inl i) (1 : Fin 2))))
      (Factor.link n 0 0 (0 : Fin n → _)) (fun i hi => (hp i).2.1 hi) fun i hi => (hp i).2.2 hi)
    (List.Perm.append
      (perm_replicate_append q
        (fun i => (cq i).elim Factor.cutLink id)
        (fun i => Ga (φ (TokenLayer.pieceEnd (p, pc, q) (.inr (.inl i)) (0 : Fin 2)),
          φ (TokenLayer.pieceEnd (p, pc, q) (.inr (.inl i)) (1 : Fin 2))))
        (Factor.link n 0 0 (0 : Fin n → _)) (fun i hi => (hq i).2.1 hi) fun i hi => (hq i).2.2 hi)
      (List.Perm.of_eq hm'))) ?_
  simp only [TokenLayer.straightNones, TokenLayer.straightEnds, List.map_append, List.map_map,
    List.replicate_add, List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc]
  refine (List.perm_append_comm.append_right _).trans ?_
  simp only [List.append_assoc]
  rfl

end FoamCat

end
