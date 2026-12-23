import Canon.Lemmas.FurtherTheory.MarkedWeb.HomologyMaps
import Canon.Lemmas.FurtherTheory.MarkedWeb.KoszulHead
import Canon.Lemmas.FoamCategories.Comparison.GluedTotal
import Canon.Lemmas.FoamCategories.Comparison.MarkExclusion

/-!
# The homology of a web does not depend on its marks

A new mark on an inner segment adds an alphabet and, for each elementary symmetric polynomial, a row
whose second entry is the difference of the two alphabets.  These differences are regular, so the
rows and the new alphabet can be left out again (Khovanov–Rozansky, Propositions 10 and 27).

## Main definitions

* `FurtherTheory.MarkedWeb.addMark`: a web with one more mark.

## Main results

* `FurtherTheory.MarkedWeb.nonempty_homology_addMark`: the homology is the same.
-/

open MvPolynomial FoamCat FoamCat.MarkedWeb

namespace FurtherTheory.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : FoamCat.MarkedWeb B col)

section Kill

variable (k : Type) [CommRing k]

/-- The variables of the boundary segments set to zero. -/
noncomputable def killBoundary : MvPolynomial W.Var k →ₐ[k] MvPolynomial W.InnerVar k :=
  killEnds k col W.colInner

/-- The polynomials in the inner variables among all. -/
noncomputable def inclInner : MvPolynomial W.InnerVar k →ₐ[k] MvPolynomial W.Var k :=
  keepInner k col W.colInner

/-- The inner variables stay. -/
theorem killBoundary_inclInner (p : MvPolynomial W.InnerVar k) :
    killBoundary W k (inclInner W k p) = p :=
  killEnds_keepInner p

/-- The multiples of the boundary variables are the elements whose coefficients vanish when these
variables are set to zero. -/
theorem mem_boundaryMultiples_iff_killBoundary (x : W.Space k) :
    x ∈ W.boundaryMultiples k ↔ ∀ S, killBoundary W k (x S) = 0 := by
  have hI : (idealOfVars W.BoundaryVar k).map (W.boundaryInclusion k) =
      RingHom.ker (killBoundary W k).toRingHom := by
    refine le_antisymm ?_ ?_
    · rw [idealOfVars, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      change killBoundary W k (rename _ (X v)) = 0
      rw [rename_X]
      exact aeval_X _ _
    · rw [ColouredKR.ker_eq_span_of_section (killBoundary W k) (inclInner W k)
        (killBoundary_inclInner W k), Ideal.span_le]
      rintro _ ⟨⟨b | t, i⟩, rfl⟩
      · have h : killBoundary W k (X ⟨Sum.inl b, i⟩) = 0 := aeval_X _ _
        have h' : W.boundaryInclusion k (X ⟨b, i⟩) = X ⟨Sum.inl b, i⟩ := rename_X _ _
        dsimp only
        rw [h, map_zero, sub_zero, ← h']
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
      · have h : killBoundary W k (X ⟨Sum.inr t, i⟩) = X ⟨t, i⟩ := aeval_X _ _
        have h' : inclInner W k (X ⟨t, i⟩) = X ⟨Sum.inr t, i⟩ := rename_X _ _
        dsimp only
        rw [h, h', sub_self]
        exact zero_mem _
  rw [boundaryMultiples, hI, Submodule.restrictScalars_mem]
  constructor
  · intro hx S
    refine Submodule.smul_induction_on hx (fun p hp y _ => ?_) fun y z hy hz => ?_
    · rw [Finsupp.smul_apply, smul_eq_mul, map_mul, show killBoundary W k p = 0 from hp, zero_mul]
    · rw [Finsupp.add_apply, map_add, hy, hz, add_zero]
  · intro hx
    rw [← x.sum_single, Finsupp.sum]
    refine sum_mem fun S _ => ?_
    have h := Submodule.smul_mem_smul
      (show x S ∈ RingHom.ker (killBoundary W k).toRingHom from hx S)
      (Submodule.mem_top (R := MvPolynomial W.Var k) (x := (Finsupp.single S 1 : W.Space k)))
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h

/-- An element of the factorization with the boundary variables set to zero. -/
noncomputable def kill : W.Space k →+ (Finset (Fin W.numRows) →₀ MvPolynomial W.InnerVar k) :=
  Koszul.restrict (killBoundary W k).toRingHom (OrderIso.refl _).toOrderEmbedding

/-- The coefficients with the boundary variables set to zero. -/
theorem kill_apply (x : W.Space k) (S : Finset (Fin W.numRows)) :
    kill W k x S = killBoundary W k (x S) := by
  rw [kill, Koszul.restrict_apply]
  exact congrArg (fun S => killBoundary W k (x S)) Finset.map_refl

/-- Every element over the ring of the inner segments arises. -/
theorem kill_surjective : Function.Surjective (kill W k) :=
  Koszul.restrict_surjective _ _ fun p => ⟨inclInner W k p, killBoundary_inclInner W k p⟩

variable {k} (N : ℕ)

/-- The Koszul differential with the boundary variables set to zero. -/
noncomputable def reducedDifferential :
    (Finset (Fin W.numRows) →₀ MvPolynomial W.InnerVar k) →ₗ[MvPolynomial W.InnerVar k]
      (Finset (Fin W.numRows) →₀ MvPolynomial W.InnerVar k) :=
  FoamCat.Koszul.differential (fun r => killBoundary W k (W.rowLeft k N r))
    fun r => killBoundary W k (W.rowRight k r)

/-- The differential commutes with setting the boundary variables to zero. -/
theorem kill_differential (x : W.Space k) :
    kill W k (W.differential k N x) = reducedDifferential W N (kill W k x) :=
  Koszul.restrict_differential (killBoundary W k).toRingHom (OrderIso.refl _).toOrderEmbedding
    (a' := W.rowLeft k N) (b' := W.rowRight k) (fun _ => rfl) (fun _ => rfl)
    (fun r hr => absurd ⟨r, rfl⟩ hr) x

variable {N}

/-- Cycles are cycles with the boundary variables set to zero. -/
theorem mem_cycles_iff_kill {x : W.Space k} :
    x ∈ W.cycles k N ↔ reducedDifferential W N (kill W k x) = 0 := by
  rw [← kill_differential, Finsupp.ext_iff]
  simp only [kill_apply, Finsupp.zero_apply]
  exact mem_boundaryMultiples_iff_killBoundary W k _

/-- Boundaries are boundaries with the boundary variables set to zero. -/
theorem mem_boundaries_iff_kill {x : W.Space k} :
    x ∈ W.boundaries k N ↔ ∃ y, reducedDifferential W N y = kill W k x := by
  have hm : ∀ z : W.Space k, z ∈ W.boundaryMultiples k ↔ kill W k z = 0 := fun z => by
    rw [mem_boundaryMultiples_iff_killBoundary, Finsupp.ext_iff]
    simp only [kill_apply, Finsupp.zero_apply]
  constructor
  · intro hx
    obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨kill W k y, ?_⟩
    rw [map_add, (hm z).1 hz, add_zero, ← kill_differential]
    rfl
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := kill_surjective W k y
    refine Submodule.mem_sup.2 ⟨_, ⟨y, rfl⟩, x - W.differential k N y, (hm _).2 ?_,
      add_sub_cancel _ _⟩
    rw [map_sub, kill_differential, hy, sub_self]

/-- **The potential of a web vanishes with the boundary variables.** -/
theorem sum_killBoundary_rows (K : Type) [Field K] [CharZero K] (N : ℕ) :
    ∑ r, killBoundary W K (W.rowLeft K N r) * killBoundary W K (W.rowRight K r) = 0 := by
  classical
  have hb : ∀ b, killBoundary W K (W.segmentPower K N (Sum.inl b)) = 0 := fun b => by
    rw [← boundaryInclusion_boundaryPower]
    refine (killEnds_rename_inl (colI := W.colInner) (boundaryPower K col N b)).trans ?_
    have e : boundaryPower K col N b = rename (fun j => (⟨b, j⟩ : Σ b, Fin (col b)))
        (powerSumInElementary K (col b) N) :=
      AlgHom.congr_fun (φ₁ := aeval _) (φ₂ := rename _) (algHom_ext fun j => by simp) _
    rw [e, constantCoeff_rename, constantCoeff_eq, coeff_zero_powerSumInElementary, map_zero]
  have hl : ∀ l : List (B ⊕ W.Inner), l.Nodup → (∀ t, Sum.inr t ∈ l) →
      (l.map fun x => killBoundary W K (W.segmentPower K N x)).sum =
        ∑ t, killBoundary W K (W.segmentPower K N (Sum.inr t)) := fun l hl ht => by
    rw [← List.sum_toFinset _ hl]
    refine (Finset.sum_subset (s₁ := Finset.univ.map .inr) (fun x hx => ?_)
      fun x _ hx => ?_).symm.trans (Finset.sum_map _ _ _)
    · obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hx
      exact List.mem_toFinset.2 (ht t)
    · rcases x with b | t
      · exact hb b
      · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ t)) hx
  have h := congrArg (killBoundary W K) (W.sum_rowLeft_mul_rowRight_eq_flatten K N)
  rw [map_sum, map_sub, map_list_sum, map_list_sum, List.map_map, List.map_map] at h
  simp only [map_mul] at h
  refine h.trans (sub_eq_zero.2 ((hl _ W.outs_nodup fun t => (W.inner_mem t).1).trans
    (hl _ W.ins_nodup fun t => (W.inner_mem t).2).symm))

/-- The differential of a web squares to zero once the boundary variables are zero. -/
theorem reducedDifferential_reducedDifferential (K : Type) [Field K] [CharZero K] (N : ℕ)
    (y : Finset (Fin W.numRows) →₀ MvPolynomial W.InnerVar K) :
    reducedDifferential W N (reducedDifferential W N y) = 0 := by
  let a := fun r => killBoundary W K (W.rowLeft K N r)
  let b := fun r => killBoundary W K (W.rowRight K r)
  have h : FoamCat.Koszul.differential a b (FoamCat.Koszul.differential a b y) =
      (∑ r, a r * b r) • y := FoamCat.Koszul.linearCombination_linearCombination a b y
  refine h.trans ?_
  rw [sum_killBoundary_rows, zero_smul]

end Kill

section AddMark

variable {W} (s : W.Inner)

open Classical in
/-- The segment `s` is replaced by the new segment `none`. -/
noncomputable def redirect : B ⊕ W.Inner → B ⊕ Option W.Inner :=
  Sum.map id fun t => if t = s then none else some t

/-- The new segment `none` and the segment `s` are joined again. -/
def join : B ⊕ Option W.Inner → B ⊕ W.Inner :=
  Sum.map id fun t => t.getD s

/-- The old segments stay when the new one is joined. -/
theorem join_some (x : B ⊕ W.Inner) : join s (Sum.map id some x) = x := by
  rcases x with b | t <;> rfl

/-- Replacing a segment and joining again changes nothing. -/
theorem join_redirect (x : B ⊕ W.Inner) : join s (redirect s x) = x := by
  rcases x with b | t
  · rfl
  · by_cases h : t = s <;> simp [join, redirect, h]

/-- The segments at a vertex list, one vertex first. -/
theorem flatten_ofFn_cons {α : Type*} {n : ℕ} (l : List α) (f : Fin n → List α) :
    (List.ofFn (Fin.cons l f : Fin (n + 1) → List α)).flatten = l ++ (List.ofFn f).flatten := by
  simp [List.ofFn_succ]

/-- The segments at all vertices, renamed. -/
theorem flatten_ofFn_map {α β : Type*} {n : ℕ} (g : α → β) (f : Fin n → List α) :
    (List.ofFn fun v => (f v).map g).flatten = (List.ofFn f).flatten.map g := by
  rw [List.map_flatten, List.map_ofFn]
  rfl

variable (W) in
/-- A web with one more mark on the inner segment `s`: it ends at the mark now, and a new segment
of its colour leads from there to its old end. -/
@[reducible] noncomputable def addMark : FoamCat.MarkedWeb B col where
  Inner := Option W.Inner
  colInner t := W.colInner (t.getD s)
  numVertices := W.numVertices + 1
  outs := Fin.cons [Sum.inr none] fun v => (W.outs v).map (Sum.map id some)
  ins := Fin.cons [Sum.inr (some s)] fun v => (W.ins v).map (redirect s)
  outs_ne_nil := Fin.cases (List.cons_ne_nil _ _) fun v => by simpa using W.outs_ne_nil v
  ins_ne_nil := Fin.cases (List.cons_ne_nil _ _) fun v => by simpa using W.ins_ne_nil v
  balanced := Fin.cases rfl fun v => by
    have hc : ∀ x, Sum.elim col (fun t : Option W.Inner => W.colInner (t.getD s)) x =
        Sum.elim col W.colInner (join s x) := by rintro (b | t) <;> rfl
    simp only [Fin.cons_succ, List.map_map, Function.comp_def, hc, join_some, join_redirect]
    exact W.balanced v
  outs_nodup := by
    rw [flatten_ofFn_cons, flatten_ofFn_map]
    refine List.nodup_cons.2 ⟨fun h => ?_, W.outs_nodup.map (Function.LeftInverse.injective
      (join_some s))⟩
    obtain ⟨b | t, -, h⟩ := List.mem_map.1 h <;> simp at h
  ins_nodup := by
    rw [flatten_ofFn_cons, flatten_ofFn_map]
    refine List.nodup_cons.2 ⟨fun h => ?_, W.ins_nodup.map (Function.LeftInverse.injective
      (join_redirect s))⟩
    obtain ⟨b | t, -, h⟩ := List.mem_map.1 h
    · simp [redirect] at h
    · by_cases ht : t = s <;> simp [redirect, ht] at h
  inner_mem t := by
    rw [flatten_ofFn_cons, flatten_ofFn_map, flatten_ofFn_cons, flatten_ofFn_map]
    rcases t with _ | t
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _
        (List.mem_map.2 ⟨Sum.inr s, (W.inner_mem s).2, by simp [redirect]⟩)⟩
    · refine ⟨List.mem_cons_of_mem _ (List.mem_map.2 ⟨Sum.inr t, (W.inner_mem t).1, rfl⟩), ?_⟩
      by_cases ht : t = s
      · rw [ht]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (List.mem_map.2 ⟨Sum.inr t, (W.inner_mem t).2, by simp [redirect, ht]⟩)
  boundary_mem b := by
    rw [flatten_ofFn_cons, flatten_ofFn_map, flatten_ofFn_cons, flatten_ofFn_map]
    have h₁ : Sum.inl b ∈ [Sum.inr none] ++ (List.ofFn W.outs).flatten.map (Sum.map id some) ↔
        Sum.inl b ∈ (List.ofFn W.outs).flatten := by simp
    have h₂ : Sum.inl b ∈ [Sum.inr (some s)] ++ (List.ofFn W.ins).flatten.map (redirect s) ↔
        Sum.inl b ∈ (List.ofFn W.ins).flatten := by simp [redirect]
    rw [h₁, h₂]
    exact W.boundary_mem b

/-- Joining keeps the colours. -/
theorem colour_join (x : B ⊕ (addMark W s).Inner) :
    W.colour (join s x) = (addMark W s).colour x := by
  rcases x with b | t <;> rfl

/-- The segments that leave an old vertex. -/
theorem outs_eq_map_join (v : Fin W.numVertices) :
    W.outs v = ((addMark W s).outs v.succ).map (join s) := by
  simp only [Fin.cons_succ, List.map_map, Function.comp_def, join_some, List.map_id']

/-- The segments that enter an old vertex. -/
theorem ins_eq_map_join (v : Fin W.numVertices) :
    W.ins v = ((addMark W s).ins v.succ).map (join s) := by
  simp only [Fin.cons_succ, List.map_map, Function.comp_def, join_redirect, List.map_id']

/-- The size of an old vertex. -/
theorem size_succ_addMark (v : Fin W.numVertices) : W.size v = (addMark W s).size v.succ :=
  size_eq_of_outs_eq_map (colour_join s) (outs_eq_map_join s v)

/-- The rows of the old vertices among those of the web with the new mark. -/
noncomputable def oldRow : Fin W.numRows ↪o Fin (addMark W s).numRows :=
  OrderEmbedding.ofStrictMono (fun r => (addMark W s).rowAt (W.row r).1.succ
    (Fin.cast (size_succ_addMark s _) (W.row r).2)) fun r r' h => by
      rw [← W.rowAt_row r, ← W.rowAt_row r'] at h
      refine (finSigmaFinEquiv_lt_iff _ _).2 (((finSigmaFinEquiv_lt_iff _ _).1 h).imp
        (fun h => Fin.succ_lt_succ_iff.2 h) fun h => ⟨congrArg Fin.succ h.1, h.2⟩)

/-- The vertex and the position of an old row. -/
theorem row_oldRow (r : Fin W.numRows) : (addMark W s).row (oldRow s r) =
    ⟨(W.row r).1.succ, Fin.cast (size_succ_addMark s _) (W.row r).2⟩ :=
  row_rowAt _ _ _

/-- The rows that are not old are those of the new mark. -/
theorem mem_range_oldRow (r : Fin (addMark W s).numRows) :
    r ∈ Set.range (oldRow s) ↔ (((addMark W s).row r).1 : ℕ) ≠ 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [row_oldRow]
    exact Nat.succ_ne_zero _
  · intro h
    rw [← (addMark W s).rowAt_row r]
    generalize (addMark W s).row r = x at h ⊢
    obtain ⟨v', i⟩ := x
    obtain ⟨v, rfl⟩ := Fin.exists_succ_eq.2 fun h' : v' = (0 : Fin (W.numVertices + 1)) =>
      h (congrArg Fin.val h')
    exact ⟨W.rowAt v (Fin.cast (size_succ_addMark s v).symm i),
      congrArg (fun x : Σ v, Fin (W.size v) => (addMark W s).rowAt x.1.succ
        (Fin.cast (size_succ_addMark s _) x.2)) (W.row_rowAt _ _)⟩

variable (k : Type) [CommRing k] (N : ℕ)

/-- The new alphabet is identified with that of `s`. -/
noncomputable abbrev joinHom : MvPolynomial (addMark W s).Var k →ₐ[k] MvPolynomial W.Var k :=
  renameHom k (join s) (colour_join s)

/-- Elementary symmetric polynomials of unions when the alphabets are identified. -/
theorem joinHom_esymmUnion (l : List (B ⊕ (addMark W s).Inner)) (j : ℕ) :
    joinHom s k ((addMark W s).esymmUnion k l j) = W.esymmUnion k (l.map (join s)) j :=
  renameHom_esymmUnion k _ _ l j

/-- The entries of the old rows, and those of the new mark when the alphabets are identified. -/
theorem joinHom_entries :
    (∀ r, joinHom s k ((addMark W s).rowLeft k N (oldRow s r)) = W.rowLeft k N r) ∧
      (∀ r, joinHom s k ((addMark W s).rowRight k (oldRow s r)) = W.rowRight k r) ∧
        ∀ r, r ∉ Set.range (oldRow s) → joinHom s k ((addMark W s).rowRight k r) = 0 := by
  have h₁ : ∀ r, ((addMark W s).row (oldRow s r)).1 = (W.row r).1.succ := fun r => by
    rw [row_oldRow]
  have h₂ : ∀ r, ((W.row r).2 : ℕ) = ((addMark W s).row (oldRow s r)).2 := fun r => by
    rw [row_oldRow]
    rfl
  refine ⟨fun r => renameHom_rowLeft (colour_join s) (outs_eq_map_join s _) (ins_eq_map_join s _)
    (h₁ r) rfl (h₂ r) N, fun r => renameHom_rowRight (colour_join s) (outs_eq_map_join s _)
      (ins_eq_map_join s _) (h₁ r) rfl (h₂ r), fun r hr => ?_⟩
  have h0 : ((addMark W s).row r).1 = (0 : Fin (W.numVertices + 1)) :=
    Fin.ext (not_not.1 fun h => hr ((mem_range_oldRow s r).2 h))
  rw [rowRight, map_sub, joinHom_esymmUnion, joinHom_esymmUnion, sub_eq_zero]
  refine congrArg (fun l => W.esymmUnion k l _) ?_
  rw [h0]
  rfl

/-- The coefficients at the sets of old rows, with the new alphabet identified with that of `s`. -/
noncomputable def dropMark : (addMark W s).Space k →ₗ[k] W.Space k where
  toFun := Koszul.restrict (joinHom s k).toRingHom (oldRow s)
  map_add' x y := Finsupp.ext fun S => by simp [Koszul.restrict_apply]
  map_smul' c x := Finsupp.ext fun S => by simp [Koszul.restrict_apply]

/-- The coefficients of an element without the new mark. -/
theorem dropMark_apply (x : (addMark W s).Space k) (S : Finset (Fin W.numRows)) :
    dropMark s k x S = joinHom s k (x (S.map (oldRow s).toEmbedding)) :=
  Koszul.restrict_apply _ _ _ _

/-- The degree of a set of old rows. -/
theorem genDegree_map_oldRow (S : Finset (Fin W.numRows)) :
    (addMark W s).genDegree N (S.map (oldRow s).toEmbedding) = W.genDegree N S := by
  have hs : (addMark W s).shift = W.shift := by
    refine congrArg (-·) ((Fin.sum_univ_succ (n := W.numVertices) _).trans ?_)
    rw [show (pairProductSum (((addMark W s).outs (0 : Fin (W.numVertices + 1))).map
      (addMark W s).colour) : ℤ) = 0 from rfl, zero_add]
    exact Finset.sum_congr rfl fun v _ => congrArg _
      (pairProductSum_eq_of_outs_eq_map (outs_eq_map_join s v) (colour_join s)).symm
  rw [genDegree, genDegree, hs, Finset.sum_map]
  refine congrArg (W.shift + ·) (Finset.sum_congr rfl fun r _ => ?_)
  exact congrArg (fun x : Σ v, Fin ((addMark W s).size v) => 2 * ((x.2 : ℕ) + 1 : ℤ) - N - 1)
    (row_oldRow s r)

/-- Leaving out the new mark is a morphism of factorizations. -/
theorem isMorphism_dropMark : IsMorphism N (dropMark s k) 0 := by
  obtain ⟨hL, hR, h0⟩ := joinHom_entries s k N
  refine ⟨fun p x => Finsupp.ext fun S => ?_, fun ε j x hx S => ?_, LinearMap.ext fun x => ?_⟩
  · rw [dropMark_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, Finsupp.smul_apply,
      dropMark_apply, smul_eq_mul]
    congr 1
    exact (rename_rename _ _ p).trans rfl
  · rw [dropMark_apply, add_zero, add_zero, ← genDegree_map_oldRow s]
    refine ⟨fun h => ?_, isWeightedHomogeneous_renameHom (colour_join s) (hx _).2⟩
    rw [(hx _).1 (by rwa [Finset.card_map]), map_zero]
  · exact Koszul.restrict_differential (joinHom s k).toRingHom (oldRow s) hL hR h0 x


/-- The identification of the new alphabet with that of `s`, among the inner segments. -/
noncomputable def joinInner :
    MvPolynomial (addMark W s).InnerVar k →ₐ[k] MvPolynomial W.InnerVar k :=
  rename fun v => ⟨v.1.getD s, v.2⟩

/-- Identifying the alphabets commutes with setting the boundary variables to zero. -/
theorem killBoundary_joinHom (p : MvPolynomial (addMark W s).Var k) :
    killBoundary W k (joinHom s k p) = joinInner s k (killBoundary (addMark W s) k p) := by
  refine AlgHom.congr_fun (φ₁ := (killBoundary W k).comp (joinHom s k))
    (φ₂ := (joinInner s k).comp (killBoundary (addMark W s) k)) (algHom_ext fun v => ?_) p
  obtain ⟨b | t, i⟩ := v
  · have h₁ : joinHom s k (X ⟨Sum.inl b, i⟩) = X ⟨Sum.inl b, i⟩ := rename_X _ _
    have h₂ : killBoundary (addMark W s) k (X ⟨Sum.inl b, i⟩) = 0 := aeval_X _ _
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h₁, h₂, map_zero]
    exact aeval_X _ _
  · have h₁ : joinHom s k (X ⟨Sum.inr t, i⟩) = X ⟨Sum.inr (t.getD s), i⟩ := rename_X _ _
    have h₂ : killBoundary (addMark W s) k (X ⟨Sum.inr t, i⟩) = X ⟨t, i⟩ := aeval_X _ _
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h₁, h₂]
    exact (aeval_X _ _).trans (show joinInner s k (X ⟨t, i⟩) = _ from rename_X _ _).symm

/-- Leaving out the new mark commutes with setting the boundary variables to zero. -/
theorem kill_dropMark (x : (addMark W s).Space k) : kill W k (dropMark s k x) =
    Koszul.restrict (joinInner s k).toRingHom (oldRow s) (kill (addMark W s) k x) :=
  Finsupp.ext fun S => by
    rw [kill_apply, dropMark_apply, killBoundary_joinHom, Koszul.restrict_apply]
    exact congrArg _ (kill_apply _ _ _ _).symm

/-- The rows of the new mark. -/
noncomputable def markRows : Finset (Fin (addMark W s).numRows) :=
  Finset.univ.filter fun r => (((addMark W s).row r).1 : ℕ) = 0

/-- The new mark has the rows that are not old. -/
theorem mem_markRows (r : Fin (addMark W s).numRows) :
    r ∈ markRows s ↔ r ∉ Set.range (oldRow s) := by
  rw [mem_range_oldRow, not_not]
  simp [markRows]

/-- The rows of the new mark come first. -/
theorem lt_of_mem_markRows {r t : Fin (addMark W s).numRows} (ht : t ∈ markRows s)
    (hr : r ∉ markRows s) : t < r := by
  simp only [markRows, Finset.mem_filter, Finset.mem_univ, true_and] at ht hr
  rw [← (addMark W s).rowAt_row r, ← (addMark W s).rowAt_row t]
  exact (finSigmaFinEquiv_lt_iff _ _).2 (Or.inl (Fin.lt_def.2
    (show (((addMark W s).row t).1 : ℕ) < ((addMark W s).row r).1 by omega)))

/-- The row of the new mark for a variable of its alphabet. -/
noncomputable def markRow (i : Fin (W.colInner s)) : Fin (addMark W s).numRows :=
  (addMark W s).rowAt (0 : Fin (W.numVertices + 1)) i

/-- The rows of the new mark are those of the variables of its alphabet. -/
theorem mem_markRows_iff_exists {r : Fin (addMark W s).numRows} :
    r ∈ markRows s ↔ ∃ i, markRow s i = r := by
  simp only [markRows, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [← (addMark W s).rowAt_row r]
    generalize (addMark W s).row r = x at h ⊢
    obtain ⟨v, i⟩ := x
    obtain rfl : v = (0 : Fin (W.numVertices + 1)) := Fin.ext h
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact congrArg (fun x : Σ v, Fin ((addMark W s).size v) => (x.1 : ℕ)) (row_rowAt _ _ _)

/-- The rows of the new mark are in the order of the variables. -/
theorem markRow_lt_markRow {i j : Fin (W.colInner s)} : markRow s i < markRow s j ↔ i < j := by
  refine (finSigmaFinEquiv_lt_iff _ _).trans ⟨fun h => ?_, fun h => Or.inr ⟨rfl, h⟩⟩
  exact h.elim (fun h => absurd h (lt_irrefl _)) fun h => h.2

/-- The second entry of a row of the new mark is the difference of two variables. -/
theorem killBoundary_rowRight_markRow (i : Fin (W.colInner s)) :
    killBoundary (addMark W s) k ((addMark W s).rowRight k (markRow s i)) =
      X ⟨none, i⟩ - X ⟨some s, i⟩ := by
  refine (congrArg (killBoundary (addMark W s) k)
    ((addMark W s).rowRight_rowAt k (0 : Fin (W.numVertices + 1)) i)).trans ?_
  change killBoundary (addMark W s) k (((addMark W s).unionPoly k [Sum.inr none] -
    (addMark W s).unionPoly k [Sum.inr (some s)]).coeff ((i : ℕ) + 1)) = _
  rw [Polynomial.coeff_sub, unionPoly_singleton, unionPoly_singleton, coeff_succ_segmentPoly,
    coeff_succ_segmentPoly,
    dif_pos (show (i : ℕ) < (addMark W s).colour (Sum.inr none) from i.isLt),
    dif_pos (show (i : ℕ) < (addMark W s).colour (Sum.inr (some s)) from i.isLt), map_sub]
  exact congrArg₂ (· - ·) (aeval_X _ _) (aeval_X _ _)

/-- The old inner segments among those of the web with the new mark. -/
noncomputable def oldInner :
    MvPolynomial W.InnerVar k →ₐ[k] MvPolynomial (addMark W s).InnerVar k :=
  rename fun v => ⟨some v.1, v.2⟩

/-- The identification fixes the old inner segments. -/
theorem joinInner_oldInner (p : MvPolynomial W.InnerVar k) : joinInner s k (oldInner s k p) = p :=
  (rename_rename _ _ p).trans (rename_id_apply p)

/-- The kernel of the identification of the alphabets is generated by the second entries of the
rows of the new mark. -/
theorem ker_joinInner : RingHom.ker (joinInner s k).toRingHom = Ideal.span
    ((fun r => killBoundary (addMark W s) k ((addMark W s).rowRight k r)) '' markRows s) := by
  have hX : ∀ t i, joinInner s k (X ⟨t, i⟩) = X ⟨t.getD s, i⟩ := fun t i => rename_X _ _
  have hι : ∀ t i, oldInner s k (X ⟨t, i⟩) = X ⟨some t, i⟩ := fun t i => rename_X _ _
  rw [ColouredKR.ker_eq_span_of_section (joinInner s k) (oldInner s k) (joinInner_oldInner s k)]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨_ | t, i⟩, rfl⟩
    · refine Ideal.subset_span ⟨markRow s i, (mem_markRows_iff_exists s).2 ⟨i, rfl⟩, ?_⟩
      dsimp only
      rw [killBoundary_rowRight_markRow, hX, hι]
      rfl
    · dsimp only
      rw [hX, hι]
      exact (sub_self (X ⟨some t, i⟩ : MvPolynomial (addMark W s).InnerVar k)).symm ▸ zero_mem _
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_markRows_iff_exists s).1 hr
    refine Ideal.subset_span ⟨⟨none, i⟩, ?_⟩
    dsimp only
    rw [killBoundary_rowRight_markRow, hX, hι]
    rfl

/-- The second entries of the rows of the new mark are regular. -/
theorem isExactOn_markRows : FoamCat.Koszul.IsExactOn
    (fun r => killBoundary (addMark W s) k ((addMark W s).rowRight k r)) (markRows s) := by
  refine Koszul.isExactOn_of_regular _ _ fun r hr p hp => ?_
  obtain ⟨j, rfl⟩ := (mem_markRows_iff_exists s).1 hr
  let z : Fin (W.colInner s) → (addMark W s).InnerVar := fun i => ⟨none, i⟩
  let g : Fin (W.colInner s) → MvPolynomial (addMark W s).InnerVar k := fun i => X ⟨some s, i⟩
  have hz : Function.Injective z := fun i i' h => eq_of_heq (Sigma.mk.inj h).2
  have hg : ∀ i, g i ∈ supported k (Set.range z)ᶜ := fun i =>
    Algebra.subset_adjoin ⟨_, fun ⟨i', h⟩ => by simp [z] at h, rfl⟩
  have e : (fun r => killBoundary (addMark W s) k ((addMark W s).rowRight k r)) ''
      {r | r ∈ markRows s ∧ r < markRow s j} = ∅ ∪ (fun i => X (z i) - g i) '' {i | i < j} := by
    rw [Set.empty_union]
    ext q
    constructor
    · rintro ⟨r, ⟨hr, hlt⟩, rfl⟩
      obtain ⟨i, rfl⟩ := (mem_markRows_iff_exists s).1 hr
      exact ⟨i, (markRow_lt_markRow s).1 hlt, (killBoundary_rowRight_markRow s k i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨markRow s i, ⟨(mem_markRows_iff_exists s).2 ⟨i, rfl⟩, (markRow_lt_markRow s).2 hi⟩,
        killBoundary_rowRight_markRow s k i⟩
  rw [e] at hp ⊢
  rw [killBoundary_rowRight_markRow] at hp
  exact mem_span_of_linear hz hg (Set.empty_subset _) j p hp

variable (K : Type) [Field K] [CharZero K]

/-- **A new mark does not change the homology of a web** (Khovanov–Rozansky, Proposition 27). -/
theorem nonempty_homology_addMark (ε : ZMod 2) (j : ℤ) :
    Nonempty (((addMark W s).piece K N).homology ε j ≃ₗ[K] (W.piece K N).homology ε j) := by
  let D := reducedDifferential (addMark W s) (k := K) N
  let ρ := Koszul.restrict (joinInner s K).toRingHom (oldRow s)
  have hdd : ∀ y, D (D y) = 0 := reducedDifferential_reducedDifferential _ K N
  have hρ : ∀ y, ρ (D y) = reducedDifferential W N (ρ y) := fun y => by
    obtain ⟨y, rfl⟩ := kill_surjective (addMark W s) K y
    rw [← kill_dropMark, ← kill_differential, ← kill_differential, ← kill_dropMark]
    exact congrArg (kill W K) (LinearMap.congr_fun (isMorphism_dropMark s K N).2.2 y)
  have hρs : Function.Surjective ρ := Koszul.restrict_surjective _ _ fun p =>
    ⟨oldInner s K p, joinInner_oldInner s K p⟩
  -- elements without old part
  have hker : ∀ y, ρ y = 0 ↔ ∀ S, Disjoint S (markRows s) → y S ∈ Ideal.span
      ((fun r => killBoundary (addMark W s) K ((addMark W s).rowRight K r)) '' markRows s) := by
    intro y
    rw [← ker_joinInner]
    constructor
    · intro h S hS
      have e : (S.preimage (oldRow s) (oldRow s).injective.injOn).map
          (oldRow s).toEmbedding = S := by
        rw [Finset.map_eq_image]
        refine (Finset.image_preimage _ _ _).trans (Finset.filter_true_of_mem fun r hr => ?_)
        exact not_not.1 fun h => Finset.disjoint_left.1 hS hr ((mem_markRows s r).2 h)
      have h' := DFunLike.congr_fun h (S.preimage (oldRow s) (oldRow s).injective.injOn)
      rwa [Koszul.restrict_apply, e] at h'
    · intro h
      refine Finsupp.ext fun U => (Koszul.restrict_apply _ _ _ _).trans (h _ ?_)
      refine Finset.disjoint_left.2 fun r hr hr' => (mem_markRows s r).1 hr' ?_
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hr
      exact ⟨r, rfl⟩
  have hexact : ∀ y, D y = 0 → ρ y = 0 → ∃ z, ρ z = 0 ∧ D z = y := fun y hy h => by
    obtain ⟨z, hz, e⟩ := Koszul.exists_differential_eq (sum_killBoundary_rows _ K N)
      (isExactOn_markRows s K) (fun t ht r hr => lt_of_mem_markRows s ht hr) hy ((hker y).1 h)
    exact ⟨z, (hker z).2 hz, e⟩
  have h := nonempty_homology_equiv_of_bijective (isMorphism_dropMark s K N) ?_ ?_ ε j
  · rwa [add_zero] at h
  · intro x hx h
    obtain ⟨y, hy⟩ := (mem_boundaries_iff_kill W).1 h
    obtain ⟨y, rfl⟩ := hρs y
    rw [kill_dropMark, ← hρ] at hy
    obtain ⟨z, -, hz⟩ := hexact (kill (addMark W s) K x - D y)
      (by rw [map_sub, hdd, sub_zero]; exact (mem_cycles_iff_kill _).1 hx)
      (by rw [map_sub, ← hy, sub_self])
    refine (mem_boundaries_iff_kill _).2 ⟨y + z, ?_⟩
    rw [map_add]
    exact (congrArg (D y + ·) hz).trans (add_sub_cancel _ _)
  · intro z hz
    obtain ⟨y, hy⟩ := hρs (kill W K z)
    obtain ⟨w, hw, e⟩ := hexact (D y) (hdd y) (by rw [hρ, hy]; exact (mem_cycles_iff_kill _).1 hz)
    obtain ⟨x, hx⟩ := kill_surjective (addMark W s) K (y - w)
    refine ⟨x, (mem_cycles_iff_kill _).2 ?_, (mem_boundaries_iff_kill _).2 ⟨0, ?_⟩⟩
    · rw [hx, map_sub]
      exact sub_eq_zero.2 e.symm
    · rw [map_zero, map_sub, kill_dropMark, hx, map_sub]
      exact (sub_eq_zero.2 (hy.symm.trans (by rw [hw, sub_zero]))).symm

end AddMark

end FurtherTheory.MarkedWeb
