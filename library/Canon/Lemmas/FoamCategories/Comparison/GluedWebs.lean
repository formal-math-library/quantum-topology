/-
Webs glued along their marks.
-/
import Canon.Algebra.BigOperators.Fin.Lemmas
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows
import Canon.Lemmas.FoamCategories.Comparison.PowerSumDerivative

/-!
# Webs glued along their marks

Finitely many webs have their boundary segments at marks, some of which are the ends.  If every
other mark leaves one web and enters one, and every end does one of the two once, then all their
vertices form one web on the ends.  Its rows are those of the webs, one web after the other.

## Main definitions

* `FoamCat.MarkedWeb.renameHom`: the substitution along a map of segments that keeps colours.
* `FoamCat.IsGluing`: the condition on the marks.
* `FoamCat.IsGluing.web`: the glued web.
* `FoamCat.IsGluing.rowEquiv`: its rows.

## Main results

* `FoamCat.IsGluing.isExact_rowRight_web`: exactness from a rank.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

namespace MarkedWeb

variable {B B' : Type} {col : B → ℕ} {col' : B' → ℕ} {W : MarkedWeb B col}
  {W' : MarkedWeb B' col'} (k : Type) [CommRing k] (f : B ⊕ W.Inner → B' ⊕ W'.Inner)
  (hf : ∀ s, W'.colour (f s) = W.colour s)

/-- The substitution along a map of segments that keeps colours. -/
def renameHom : MvPolynomial W.Var k →ₐ[k] MvPolynomial W'.Var k :=
  rename fun v => ⟨f v.1, Fin.cast (hf v.1).symm v.2⟩

/-- The substitution takes the generating polynomial of a union to that of the images. -/
theorem map_unionPoly_renameHom (l : List (B ⊕ W.Inner)) :
    (W.unionPoly k l).map (renameHom k f hf).toRingHom = W'.unionPoly k (l.map f) := by
  rw [unionPoly, unionPoly, Polynomial.map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  refine map_segmentPoly _ s (coeff_zero_segmentPoly _ _ _)
    ((natDegree_segmentPoly_le _ _ _).trans (le_of_eq (hf s))) fun i => ?_
  simp only [Function.comp_apply, coeff_succ_segmentPoly]
  rw [dif_pos (lt_of_lt_of_eq i.isLt (hf s).symm)]
  exact rename_X _ _

/-- The substitution takes the elementary symmetric polynomials of a union to those of the
images. -/
theorem renameHom_esymmUnion (l : List (B ⊕ W.Inner)) (j : ℕ) :
    renameHom k f hf (W.esymmUnion k l j) = W'.esymmUnion k (l.map f) j := by
  rw [esymmUnion_eq, esymmUnion_eq, ← map_unionPoly_renameHom k f hf, Polynomial.coeff_map]
  rfl

variable {f} in
/-- The substitution keeps homogeneous polynomials homogeneous. -/
theorem isWeightedHomogeneous_renameHom {k : Type} [CommRing k]
    (hf : ∀ s, W'.colour (f s) = W.colour s) {p : MvPolynomial W.Var k} {e : ℤ}
    (hp : IsWeightedHomogeneous varDegree p e) :
    IsWeightedHomogeneous varDegree (renameHom k f hf p) e := by
  rw [show renameHom k f hf =
      aeval (fun v : W.Var => (X ⟨f v.1, Fin.cast (hf v.1).symm v.2⟩ : MvPolynomial W'.Var k)) from
    algHom_ext fun v => by simp [renameHom]]
  exact isWeightedHomogeneous_aeval
    (g := fun v : W.Var => (X ⟨f v.1, Fin.cast (hf v.1).symm v.2⟩ : MvPolynomial W'.Var k))
    (fun v => isWeightedHomogeneous_X k varDegree
      (⟨f v.1, Fin.cast (hf v.1).symm v.2⟩ : W'.Var)) hp

variable {k f} {v : Fin W.numVertices} {v' : Fin W'.numVertices}
  (ho : W'.outs v' = (W.outs v).map f) (hi : W'.ins v' = (W.ins v).map f)

include hf ho in
/-- A vertex and its image have the same size. -/
theorem size_eq_of_outs_eq_map : W'.size v' = W.size v := by
  rw [size, size, ho, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun s _ => hf s)

include ho in
/-- A vertex and its image have the same contribution to the shift. -/
theorem pairProductSum_eq_of_outs_eq_map (hf : ∀ s, W'.colour (f s) = W.colour s) :
    pairProductSum ((W'.outs v').map W'.colour) = pairProductSum ((W.outs v).map W.colour) := by
  rw [ho, List.map_map]
  exact congrArg pairProductSum (List.map_congr_left fun s _ => hf s)

variable {r : Fin W.numRows} {r' : Fin W'.numRows} (hv : (W.row r).1 = v)
  (hv' : (W'.row r').1 = v') (hpos : ((W'.row r').2 : ℕ) = (W.row r).2)

include ho hi hv hv' hpos in
/-- The second entry of a row goes to that of its image. -/
theorem renameHom_rowRight :
    renameHom k f hf (W.rowRight k r) = W'.rowRight k r' := by
  rw [rowRight, rowRight, map_sub, renameHom_esymmUnion, renameHom_esymmUnion]
  subst hv hv'
  rw [ho, hi, hpos]

include ho hi hv hv' hpos in
/-- The first entry of a row goes to that of its image. -/
theorem renameHom_rowLeft (N : ℕ) :
    renameHom k f hf (W.rowLeft k N r) = W'.rowLeft k N r' := by
  have key : ∀ {m : ℕ} (i : Fin m) {m' : ℕ} (i' : Fin m'), m' = m → (i' : ℕ) = i →
      ∀ (l₁ l₂ : List (B ⊕ W.Inner)),
      renameHom k f hf (telescopingQuotient k (powerSumInElementary k m N)
          (fun j => W.esymmUnion k l₁ ((j : ℕ) + 1))
          (fun j => W.esymmUnion k l₂ ((j : ℕ) + 1)) i) =
        telescopingQuotient k (powerSumInElementary k m' N)
          (fun j => W'.esymmUnion k (l₁.map f) ((j : ℕ) + 1))
          (fun j => W'.esymmUnion k (l₂.map f) ((j : ℕ) + 1)) i' := by
    intro m i m' i' e e' l₁ l₂
    subst e
    obtain rfl : i' = i := Fin.ext e'
    simp only [← renameHom_esymmUnion k f hf]
    exact map_telescopingQuotient _ _ _ _ _
  rw [rowLeft, rowLeft]
  subst hv hv'
  rw [ho, hi]
  exact key _ _ (size_eq_of_outs_eq_map hf ho) hpos _ _

end MarkedWeb

/-- Positions in consecutive blocks are compared block first. -/
theorem finSigmaFinEquiv_lt_iff {M : ℕ} {n : Fin M → ℕ} (a b : Σ i, Fin (n i)) :
    finSigmaFinEquiv a < finSigmaFinEquiv b ↔
      a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < b.2) := by
  have key : ∀ x y : Σ i, Fin (n i), x.1 < y.1 → finSigmaFinEquiv x < finSigmaFinEquiv y := by
    intro x y hxy
    rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]
    have h₁ := Finset.sum_le_sum_of_subset (f := Fin.extendByZero n)
      (Finset.range_mono (Nat.succ_le_of_lt hxy))
    rw [Finset.sum_range_succ, Fin.extendByZero_val] at h₁
    have := x.2.isLt
    omega
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · simp [h, key a b h]
  · obtain ⟨i, x⟩ := a
    obtain ⟨i', y⟩ := b
    cases h
    rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]
    simp
  · simp [h.not_gt, h.ne', lt_asymm (key b a h)]

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ}

/-- The boundary segments that leave a web, over a family of webs. -/
def leavingEnds (W : ∀ i, MarkedWeb (B i) (col i)) : Set (Σ i, B i) :=
  {x | Sum.inl x.2 ∈ (List.ofFn (W x.1).outs).flatten}

/-- The boundary segments that enter a web, over a family of webs. -/
def enteringEnds (W : ∀ i, MarkedWeb (B i) (col i)) : Set (Σ i, B i) :=
  {x | Sum.inl x.2 ∈ (List.ofFn (W x.1).ins).flatten}

/-- The webs have their boundaries at the marks `E ⊕ I` of the right colours; a mark leaves at
most one and enters at most one, the marks in `I` do both and the ends `E` one of the two. -/
structure IsGluing (colE : E → ℕ) (colI : I → ℕ) (W : ∀ i, MarkedWeb (B i) (col i))
    (φ : ∀ i, B i → E ⊕ I) : Prop where
  /-- A boundary segment has the colour of its mark. -/
  colour_eq : ∀ i b, Sum.elim colE colI (φ i b) = col i b
  /-- A mark leaves at most one web. -/
  leave : Set.InjOn (fun x : Σ i, B i => φ x.1 x.2) (leavingEnds W)
  /-- A mark enters at most one web. -/
  enter : Set.InjOn (fun x : Σ i, B i => φ x.1 x.2) (enteringEnds W)
  /-- A mark that is no end leaves a web and enters one. -/
  inner : ∀ s, (∃ x ∈ leavingEnds W, φ x.1 x.2 = Sum.inr s) ∧
    ∃ x ∈ enteringEnds W, φ x.1 x.2 = Sum.inr s
  /-- An end leaves a web or enters one, not both. -/
  ends : ∀ e, (∃ x ∈ leavingEnds W, φ x.1 x.2 = Sum.inl e) ↔
    ¬∃ x ∈ enteringEnds W, φ x.1 x.2 = Sum.inl e

variable (W : ∀ i, MarkedWeb (B i) (col i)) (φ : ∀ i, B i → E ⊕ I)

/-- The segment of a piece in the glued web. -/
def glueSegment (i : Fin m) : B i ⊕ (W i).Inner → E ⊕ (I ⊕ Σ i, (W i).Inner) :=
  Sum.elim (fun b => Sum.map id Sum.inl (φ i b)) fun s => Sum.inr (Sum.inr ⟨i, s⟩)

variable {W φ}

/-- The places of two segments of the pieces in the glued web agree only if they do. -/
theorem glueSegment_injOn {T : Set (Σ i, B i ⊕ (W i).Inner)} {S : Set (Σ i, B i)}
    (hS : Set.InjOn (fun x : Σ i, B i => φ x.1 x.2) S)
    (hT : ∀ i b, (⟨i, Sum.inl b⟩ : Σ i, B i ⊕ (W i).Inner) ∈ T → (⟨i, b⟩ : Σ i, B i) ∈ S) :
    Set.InjOn (fun x => glueSegment W φ x.1 x.2) T := by
  rintro ⟨i, b | s⟩ hx ⟨i', b' | s'⟩ hy e <;> simp only [glueSegment, Sum.elim_inl,
    Sum.elim_inr] at e
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (hS (hT i b hx) (hT i' b' hy)
      (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩ e))
    rw [eq_of_heq h]
  · rcases hb : φ i b <;> simp [hb] at e
  · rcases hb : φ i' b' <;> simp [hb] at e
  · simp only [Sum.inr.injEq] at e
    cases e
    rfl

namespace IsGluing

variable (h : IsGluing colE colI W φ)
include h

/-- The colour of a segment of a piece is that of its place. -/
theorem colour_glueSegment (i : Fin m) (s : B i ⊕ (W i).Inner) :
    Sum.elim colE (Sum.elim colI fun x : Σ i, (W i).Inner => (W x.1).colInner x.2)
      (glueSegment W φ i s) = (W i).colour s := by
  rcases s with b | s
  · rw [MarkedWeb.colour, Sum.elim_inl, ← h.colour_eq]
    rcases hb : φ i b <;> simp [glueSegment, hb]
  · rfl

variable [Fintype I]

omit h [Fintype I] in
/-- The glued lists of segments at the vertices. -/
theorem mem_flatten_glued (L : ∀ i, Fin (W i).numVertices → List (B i ⊕ (W i).Inner))
    (s : E ⊕ (I ⊕ Σ i, (W i).Inner)) :
    s ∈ (List.ofFn fun v : Fin (∑ i, (W i).numVertices) =>
        (L _ (finSigmaFinEquiv.symm v).2).map (glueSegment W φ _)).flatten ↔
      ∃ i, ∃ x ∈ (List.ofFn (L i)).flatten, glueSegment W φ i x = s := by
  simp only [List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hs⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    exact ⟨_, x, ⟨_, ⟨_, rfl⟩, hx⟩, rfl⟩
  · rintro ⟨i, x, ⟨_, ⟨v, rfl⟩, hx⟩, rfl⟩
    refine ⟨_, ⟨finSigmaFinEquiv ⟨i, v⟩, rfl⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact List.mem_map_of_mem hx

omit h [Fintype I] in
/-- The glued lists have no repetitions if the pieces have none and agree at no marks. -/
theorem nodup_flatten_glued (L : ∀ i, Fin (W i).numVertices → List (B i ⊕ (W i).Inner))
    (hL : ∀ i, (List.ofFn (L i)).flatten.Nodup) {S : Set (Σ i, B i)}
    (hS : Set.InjOn (fun x : Σ i, B i => φ x.1 x.2) S)
    (hmem : ∀ i b, Sum.inl b ∈ (List.ofFn (L i)).flatten → (⟨i, b⟩ : Σ i, B i) ∈ S) :
    (List.ofFn fun v : Fin (∑ i, (W i).numVertices) =>
      (L _ (finSigmaFinEquiv.symm v).2).map (glueSegment W φ _)).flatten.Nodup := by
  have hin := glueSegment_injOn (T := {x | x.2 ∈ (List.ofFn (L x.1)).flatten}) hS hmem
  have hm : ∀ i v, ∀ x ∈ L i v, x ∈ (List.ofFn (L i)).flatten := fun i v x hx =>
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨v, rfl⟩, hx⟩
  rw [List.nodup_flatten]
  refine ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun v v' hlt => fun a ha ha' => ?_⟩
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
    exact ((List.nodup_flatten.1 (hL _)).1 _ (List.mem_ofFn.2 ⟨_, rfl⟩)).map_on fun x hx y hy e =>
      eq_of_heq (Sigma.mk.inj_iff.1 (hin (x₁ := ⟨_, x⟩) (x₂ := ⟨_, y⟩) (hm _ _ x hx) (hm _ _ y hy)
        e)).2
  · refine hlt.ne ?_
    obtain ⟨⟨i, u⟩, rfl⟩ := finSigmaFinEquiv.surjective v
    obtain ⟨⟨i', u'⟩, rfl⟩ := finSigmaFinEquiv.surjective v'
    rw [Equiv.symm_apply_apply] at ha ha'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x', hx', e⟩ := List.mem_map.1 ha'
    obtain ⟨rfl, hxx⟩ := Sigma.mk.inj_iff.1
      (hin (x₁ := ⟨i, x⟩) (x₂ := ⟨i', x'⟩) (hm _ _ x hx) (hm _ _ x' hx') e.symm)
    obtain rfl := eq_of_heq hxx
    have hp := List.pairwise_ofFn.1 (List.nodup_flatten.1 (hL i)).2
    rcases lt_trichotomy u u' with hu | rfl | hu
    · exact absurd hx' (hp hu hx)
    · rfl
    · exact absurd hx (hp hu hx')

/-- **The glued web**: the vertices of the pieces, one piece after the other. -/
def web : MarkedWeb E colE where
  Inner := I ⊕ Σ i, (W i).Inner
  colInner := Sum.elim colI fun x => (W x.1).colInner x.2
  numVertices := ∑ i, (W i).numVertices
  outs v := ((W _).outs (finSigmaFinEquiv.symm v).2).map (glueSegment W φ _)
  ins v := ((W _).ins (finSigmaFinEquiv.symm v).2).map (glueSegment W φ _)
  outs_ne_nil v := fun e => (W _).outs_ne_nil _ (List.map_eq_nil_iff.1 e)
  ins_ne_nil v := fun e => (W _).ins_ne_nil _ (List.map_eq_nil_iff.1 e)
  balanced v := by
    have key : ∀ (i : Fin m) (l : List (B i ⊕ (W i).Inner)),
        ((l.map (glueSegment W φ i)).map
          (Sum.elim colE (Sum.elim colI fun x => (W x.1).colInner x.2))).sum =
          (l.map (W i).colour).sum := fun i l => by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left fun s _ => h.colour_glueSegment i s)
    rw [key, key]
    exact (W _).balanced _
  outs_nodup := nodup_flatten_glued (fun i => (W i).outs) (fun i => (W i).outs_nodup) h.leave
    fun _ _ hb => hb
  ins_nodup := nodup_flatten_glued (fun i => (W i).ins) (fun i => (W i).ins_nodup) h.enter
    fun _ _ hb => hb
  inner_mem s := by
    rw [mem_flatten_glued (fun i => (W i).outs), mem_flatten_glued (fun i => (W i).ins)]
    rcases s with s | ⟨i, s⟩
    · obtain ⟨⟨⟨i, b⟩, hb, e⟩, ⟨i', b'⟩, hb', e'⟩ := h.inner s
      exact ⟨⟨i, Sum.inl b, hb, by simp [glueSegment, show φ i b = _ from e]⟩,
        ⟨i', Sum.inl b', hb', by simp [glueSegment, show φ i' b' = _ from e']⟩⟩
    · exact ⟨⟨i, Sum.inr s, ((W i).inner_mem s).1, rfl⟩, ⟨i, Sum.inr s, ((W i).inner_mem s).2, rfl⟩⟩
  boundary_mem e := by
    rw [mem_flatten_glued (fun i => (W i).outs), mem_flatten_glued (fun i => (W i).ins)]
    have key : ∀ (L : ∀ i, Fin (W i).numVertices → List (B i ⊕ (W i).Inner)),
        (∃ i, ∃ x ∈ (List.ofFn (L i)).flatten, glueSegment W φ i x = Sum.inl e) ↔
          ∃ x : Σ i, B i, Sum.inl x.2 ∈ (List.ofFn (L x.1)).flatten ∧ φ x.1 x.2 = Sum.inl e := by
      intro L
      constructor
      · rintro ⟨i, b | s, hx, he⟩
        · refine ⟨⟨i, b⟩, hx, ?_⟩
          rcases hb : φ i b <;> simp_all [glueSegment]
        · cases he
      · rintro ⟨⟨i, b⟩, hx, he⟩
        exact ⟨i, Sum.inl b, hx, by simp [glueSegment, show φ i b = _ from he]⟩
    rw [key, key]
    exact h.ends e

/-- The vertex of a piece in the glued web. -/
abbrev vertex (i : Fin m) (v : Fin (W i).numVertices) : Fin h.web.numVertices :=
  finSigmaFinEquiv (⟨i, v⟩ : Σ i, Fin (W i).numVertices)

/-- The segments that leave the vertex of a piece. -/
theorem outs_vertex (i : Fin m) (v : Fin (W i).numVertices) :
    h.web.outs (h.vertex i v) = ((W i).outs v).map (glueSegment W φ i) :=
  (congrArg (fun x : Σ i, Fin (W i).numVertices => ((W x.1).outs x.2).map (glueSegment W φ x.1))
    (Equiv.symm_apply_apply _ _) :)

/-- The segments that enter the vertex of a piece. -/
theorem ins_vertex (i : Fin m) (v : Fin (W i).numVertices) :
    h.web.ins (h.vertex i v) = ((W i).ins v).map (glueSegment W φ i) :=
  (congrArg (fun x : Σ i, Fin (W i).numVertices => ((W x.1).ins x.2).map (glueSegment W φ x.1))
    (Equiv.symm_apply_apply _ _) :)

/-- The vertex of a piece keeps its size. -/
theorem size_vertex (i : Fin m) (v : Fin (W i).numVertices) :
    h.web.size (h.vertex i v) = (W i).size v :=
  MarkedWeb.size_eq_of_outs_eq_map (h.colour_glueSegment i) (h.outs_vertex i v)

/-- The rows of the glued web are those of the pieces. -/
def rowEquiv : (Σ i, Fin (W i).numRows) ≃ Fin h.web.numRows :=
  (Equiv.sigmaCongrRight fun i => (finSigmaFinEquiv (n := fun v => (W i).size v)).symm).trans <|
    (Equiv.sigmaAssoc fun i (v : Fin (W i).numVertices) => Fin ((W i).size v)).symm.trans <|
      (Equiv.sigmaCongrRight fun x : Σ i, Fin (W i).numVertices =>
        finCongr (h.size_vertex x.1 x.2).symm).trans <|
        (Equiv.sigmaCongrLeft (β := fun v : Fin h.web.numVertices => Fin (h.web.size v))
          (finSigmaFinEquiv (n := fun i => (W i).numVertices))).trans finSigmaFinEquiv

/-- The vertex and the position of the row of a piece. -/
theorem row_rowEquiv (i : Fin m) (r : Fin (W i).numRows) :
    h.web.row (h.rowEquiv ⟨i, r⟩) =
      ⟨h.vertex i ((W i).row r).1, Fin.cast (h.size_vertex _ _).symm ((W i).row r).2⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

/-- The vertex of the row of a piece. -/
theorem row_rowEquiv_fst (i : Fin m) (r : Fin (W i).numRows) :
    (h.web.row (h.rowEquiv ⟨i, r⟩)).1 = h.vertex i ((W i).row r).1 :=
  congrArg Sigma.fst (h.row_rowEquiv i r)

/-- The position of the row of a piece. -/
theorem row_rowEquiv_snd (i : Fin m) (r : Fin (W i).numRows) :
    ((h.web.row (h.rowEquiv ⟨i, r⟩)).2 : ℕ) = ((W i).row r).2 :=
  congrArg (fun x : Σ v, Fin (h.web.size v) => (x.2 : ℕ)) (h.row_rowEquiv i r)

/-- The rows come one piece after the other, in the order of each piece. -/
theorem rowEquiv_lt_iff (x y : Σ i, Fin (W i).numRows) :
    h.rowEquiv x < h.rowEquiv y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2 : ℕ) < y.2) := by
  obtain ⟨i, r⟩ := x
  obtain ⟨j, s⟩ := y
  rw [← h.web.rowAt_row (h.rowEquiv ⟨i, r⟩), ← h.web.rowAt_row (h.rowEquiv ⟨j, s⟩)]
  refine (finSigmaFinEquiv_lt_iff _ _).trans ?_
  simp only [row_rowEquiv_fst, row_rowEquiv_snd]
  have hl := finSigmaFinEquiv_lt_iff (n := fun i => (W i).numVertices) ⟨i, ((W i).row r).1⟩
    ⟨j, ((W j).row s).1⟩
  have he := (finSigmaFinEquiv (n := fun i => (W i).numVertices)).injective.eq_iff
    (a := ⟨i, ((W i).row r).1⟩) (b := ⟨j, ((W j).row s).1⟩)
  refine (or_congr hl (and_congr_left fun _ => he)).trans ?_
  rcases eq_or_ne i j with rfl | hij
  · have e := finSigmaFinEquiv_lt_iff ((W i).row r) ((W i).row s)
    rw [show finSigmaFinEquiv ((W i).row r) = r from (W i).rowAt_row r,
      show finSigmaFinEquiv ((W i).row s) = s from (W i).rowAt_row s] at e
    simp only [lt_self_iff_false, false_or, true_and, Sigma.mk.injEq, heq_eq_eq]
    exact e.symm
  · simp [hij]

/-- A segment of a piece goes to its place. -/
abbrev pieceHom (k : Type) [CommRing k] (i : Fin m) :
    MvPolynomial (W i).Var k →ₐ[k] MvPolynomial h.web.Var k :=
  MarkedWeb.renameHom (W' := h.web) k (glueSegment W φ i) (h.colour_glueSegment i)

variable (k : Type) [CommRing k]

/-- The second entry of the row of a piece. -/
theorem rowRight_rowEquiv (i : Fin m) (r : Fin (W i).numRows) :
    h.web.rowRight k (h.rowEquiv ⟨i, r⟩) = h.pieceHom k i ((W i).rowRight k r) :=
  (MarkedWeb.renameHom_rowRight (h.colour_glueSegment i) (h.outs_vertex i _) (h.ins_vertex i _)
    rfl (h.row_rowEquiv_fst i r) (h.row_rowEquiv_snd i r)).symm

/-- The first entry of the row of a piece. -/
theorem rowLeft_rowEquiv (N : ℕ) (i : Fin m) (r : Fin (W i).numRows) :
    h.web.rowLeft k N (h.rowEquiv ⟨i, r⟩) = h.pieceHom k i ((W i).rowLeft k N r) :=
  (MarkedWeb.renameHom_rowLeft (h.colour_glueSegment i) (h.outs_vertex i _) (h.ins_vertex i _)
    rfl (h.row_rowEquiv_fst i r) (h.row_rowEquiv_snd i r) N).symm

/-- The odd generator of the row of a piece keeps its degree. -/
theorem rowDegree_rowEquiv (N : ℕ) (i : Fin m) (r : Fin (W i).numRows) :
    h.web.rowDegree N (h.rowEquiv ⟨i, r⟩) = (W i).rowDegree N r := by
  rw [MarkedWeb.rowDegree, MarkedWeb.rowDegree, h.row_rowEquiv_snd]

/-- The shift of the glued web is the sum of those of the pieces. -/
theorem shift_web : h.web.shift = ∑ i, (W i).shift := by
  simp only [MarkedWeb.shift, Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_
  refine (Fintype.sum_equiv (finSigmaFinEquiv (n := fun i => (W i).numVertices))
    _ _ fun _ => rfl).symm.trans ((Fintype.sum_sigma _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  exact congrArg Nat.cast (MarkedWeb.pairProductSum_eq_of_outs_eq_map (h.outs_vertex i v)
    (h.colour_glueSegment i))

/-- The variable of a mark in the glued web. -/
def markVar (v : Σ p, Fin (Sum.elim colE colI p)) : h.web.Var :=
  ⟨Sum.map id Sum.inl v.1, Fin.cast (by rcases v.1 with e | s <;> rfl) v.2⟩

/-- The ring of the marks in that of the glued web. -/
abbrev markHom : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k →ₐ[k] MvPolynomial h.web.Var k :=
  rename h.markVar

/-- The variables of the marks keep their degrees. -/
theorem isWeightedHomogeneous_markHom {p : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k}
    {e : ℤ} (hp : IsWeightedHomogeneous MarkedWeb.varDegree p e) :
    IsWeightedHomogeneous MarkedWeb.varDegree (h.markHom k p) e := by
  rw [show h.markHom k = aeval (fun v => (X (h.markVar v) : MvPolynomial h.web.Var k)) from
    algHom_ext fun v => by simp]
  exact isWeightedHomogeneous_aeval (g := fun v => (X (h.markVar v) : MvPolynomial h.web.Var k))
    (fun v => isWeightedHomogeneous_X k MarkedWeb.varDegree (h.markVar v)) hp

/-- The variable of a boundary segment of a piece is that of its mark. -/
theorem pieceHom_boundaryInclusion (i : Fin m) (p : MvPolynomial (W i).BoundaryVar k) :
    h.pieceHom k i ((W i).boundaryInclusion k p) =
      h.markHom k (ColouredKR.boundaryAt k (φ i) (h.colour_eq i) p) := by
  show rename _ (rename _ p) = rename _ (rename _ p)
  rw [rename_rename, rename_rename]
  rfl

/-- The variable of an end is that of its boundary segment. -/
theorem boundaryInclusion_web (p : MvPolynomial h.web.BoundaryVar k) :
    h.web.boundaryInclusion k p =
      h.markHom k (rename (fun v => (⟨Sum.inl v.1, v.2⟩ : Σ p, Fin (Sum.elim colE colI p))) p) := by
  rw [MarkedWeb.boundaryInclusion, markHom, rename_rename]
  rfl

/-- The rows of the glued web give the sum of the potentials of the pieces, at the marks. -/
theorem sum_rowLeft_mul_rowRight_eq_markHom (N : ℕ) (u : ∀ i, MvPolynomial (W i).BoundaryVar k)
    (hu : ∀ i, ∑ r, (W i).rowLeft k N r * (W i).rowRight k r =
      (W i).boundaryInclusion k (u i)) :
    ∑ r, h.web.rowLeft k N r * h.web.rowRight k r =
      h.markHom k (∑ i, ColouredKR.boundaryAt k (φ i) (h.colour_eq i) (u i)) := by
  rw [map_sum, ← h.rowEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h.pieceHom_boundaryInclusion k, ← hu i, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h.rowLeft_rowEquiv, h.rowRight_rowEquiv, map_mul]

/-- **The rows are exact if the segments have ranks**, constant on those leaving a vertex and
larger on those entering it. -/
theorem isExact_rowRight_web (K : Type) [Field K] [CharZero K]
    (ρ : E ⊕ (I ⊕ Σ i, (W i).Inner) → ℕ)
    (hout : ∀ i v, ∀ s ∈ (W i).outs v, ∀ t ∈ (W i).outs v,
      ρ (glueSegment W φ i s) = ρ (glueSegment W φ i t))
    (hlt : ∀ i v, ∀ s ∈ (W i).outs v, ∀ t ∈ (W i).ins v,
      ρ (glueSegment W φ i s) < ρ (glueSegment W φ i t)) :
    Koszul.IsExact (h.web.rowRight K) := by
  refine h.web.isExact_of_rank (RingHom.id _) ρ (fun v s hs t ht => ?_) (fun v s hs t ht => ?_)
    (fun _ _ _ => Polynomial.map_id) fun s => ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
    exact hout _ _ a ha b hb
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
    exact hlt _ _ a ha b hb
  · rw [Polynomial.map_id]
    exact h.web.segmentPoly_mem_coeffSub s fun v hv => hv

end IsGluing

end FoamCat

end
