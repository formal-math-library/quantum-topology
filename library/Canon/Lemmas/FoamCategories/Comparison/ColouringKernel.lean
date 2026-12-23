/-
The ideal of the rows of a layered web is the kernel of evaluation at its colourings.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.RootKernel
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The colourings of a marked web

A colouring gives each segment a set of as many pigments as its colour, so that at each vertex
the sets leaving it are disjoint and have the same union as those entering it.  It evaluates the
variables of a segment at the elementary functions of its set.  Let the segments be ranked as in
`MarkedWeb.isExact_of_rank`, let the pigments be algebraically independent, fix disjoint sets on
the segments that leave no vertex, and let the sets entering a vertex be disjoint once the
vertices before it are coloured.  Then the polynomials that vanish at all colourings form the
ideal of the rows: at each vertex the roots of the union are distinct, so the kernel grows by its
rows alone.

## Main definitions

* `FoamCat.MarkedWeb.IsColouredAt`: the condition at a vertex.
* `FoamCat.MarkedWeb.colourPoint`: the evaluation of the variables at a colouring.

## Main results

* `FoamCat.MarkedWeb.aeval_colourPoint_rowRight`: colourings kill the rows.
* `FoamCat.MarkedWeb.mem_span_rowRight_iff`: the ideal of the rows is their kernel.
-/

noncomputable section

namespace FoamCat

open MvPolynomial SymModel

/-- The coefficients of the generating polynomial of a set of pigments. -/
theorem coeff_prod_one_add_pigments {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (S : Finset (Fin n)) (j : ℕ) :
    (∏ i ∈ S, (1 + Polynomial.C (x i) * Polynomial.X)).coeff j = elemOn x S j := by
  rw [elemOn_eq_sum_powersetCard]
  have h := congrArg (aeval x : MvPolynomial (Fin n) K →ₐ[K] K)
    (ElementarySyzygy.coeff_prod_lin (k := K) S j)
  rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, Polynomial.map_prod] at h
  simpa [ElementarySyzygy.lin] using h

/-- The degree of the generating polynomial of a set of pigments. -/
theorem natDegree_prod_one_add_pigments {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (S : Finset (Fin n)) :
    (∏ i ∈ S, (1 + Polynomial.C (x i) * Polynomial.X)).natDegree ≤ S.card :=
  (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ =>
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))).trans (by simp))

/-- The union of a list of sets. -/
def listUnion {α : Type*} [DecidableEq α] (L : List (Finset α)) : Finset α :=
  L.foldr (· ∪ ·) ∅

/-- The members of a union. -/
theorem mem_listUnion {α : Type*} [DecidableEq α] {L : List (Finset α)} {i : α} :
    i ∈ listUnion L ↔ ∃ A ∈ L, i ∈ A := by
  induction L with
  | nil => simp [listUnion]
  | cons A L ih => simp [listUnion, List.foldr_cons, ← ih]

/-- A disjoint union multiplies out. -/
theorem prod_listUnion {α M : Type*} [DecidableEq α] [CommMonoid M] (f : α → M) :
    ∀ {L : List (Finset α)}, L.Pairwise Disjoint →
      ∏ i ∈ listUnion L, f i = (L.map fun A => ∏ i ∈ A, f i).prod
  | [], _ => by simp [listUnion]
  | A :: L, h => by
    rw [List.pairwise_cons] at h
    rw [listUnion, List.foldr_cons, ← listUnion, Finset.prod_union, prod_listUnion f h.2,
      List.map_cons, List.prod_cons]
    rw [Finset.disjoint_right]
    intro i hi
    obtain ⟨B, hB, hiB⟩ := mem_listUnion.1 hi
    exact Finset.disjoint_right.1 (h.1 B hB) hiB

/-- A disjoint union has the sum of the sizes. -/
theorem card_listUnion {α : Type*} [DecidableEq α] :
    ∀ {L : List (Finset α)}, L.Pairwise Disjoint → (listUnion L).card = (L.map Finset.card).sum
  | [], _ => by simp [listUnion]
  | A :: L, h => by
    rw [List.pairwise_cons] at h
    rw [listUnion, List.foldr_cons, ← listUnion, Finset.card_union_of_disjoint,
      card_listUnion h.2, List.map_cons, List.sum_cons]
    rw [Finset.disjoint_right]
    intro i hi
    obtain ⟨B, hB, hiB⟩ := mem_listUnion.1 hi
    exact Finset.disjoint_right.1 (h.1 B hB) hiB

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) {n : ℕ}

/-- The sets leaving a vertex have the sizes of their colours, are disjoint and have the union of
those entering it. -/
def IsColouredAt (c : B ⊕ W.Inner → Finset (Fin n)) (v : Fin W.numVertices) : Prop :=
  (∀ s ∈ W.outs v, (c s).card = W.colour s) ∧ ((W.outs v).map c).Pairwise Disjoint ∧
    listUnion ((W.outs v).map c) = listUnion ((W.ins v).map c)

/-- A segment leaves no vertex. -/
def IsSource (s : B ⊕ W.Inner) : Prop :=
  ∀ v, s ∉ W.outs v

/-- The evaluation of the variables at a colouring. -/
def colourPoint {K : Type*} [Field K] (x : Fin n → K) (c : B ⊕ W.Inner → Finset (Fin n))
    (v : W.Var) : K :=
  elemOn x (c v.1) ((v.2 : ℕ) + 1)

variable {k : Type} [Field k] [CharZero k] {K : Type*} [Field K] [Algebra k K] {x : Fin n → K}

omit [CharZero k] in
/-- The generating polynomial of a segment at a colouring. -/
theorem map_segmentPoly_colourPoint (c : B ⊕ W.Inner → Finset (Fin n)) (s : B ⊕ W.Inner)
    (hs : (c s).card = W.colour s) :
    (segmentPoly W.colour k s).map (aeval (W.colourPoint x c)).toRingHom =
      ∏ i ∈ c s, (1 + Polynomial.C (x i) * Polynomial.X) :=
  map_segmentPoly _ s (by simp [coeff_prod_one_add_pigments])
    (hs ▸ natDegree_prod_one_add_pigments x (c s))
    fun i => by simp [colourPoint, coeff_prod_one_add_pigments]

omit [CharZero k] in
/-- The generating polynomial of a union at a colouring. -/
theorem map_unionPoly_colourPoint (c : B ⊕ W.Inner → Finset (Fin n)) {l : List (B ⊕ W.Inner)}
    (hs : ∀ s ∈ l, (c s).card = W.colour s) (hd : (l.map c).Pairwise Disjoint) :
    (W.unionPoly k l).map (aeval (W.colourPoint x c)).toRingHom =
      ∏ i ∈ listUnion (l.map c), (1 + Polynomial.C (x i) * Polynomial.X) := by
  rw [prod_listUnion _ hd, unionPoly, Polynomial.map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun s h =>
    W.map_segmentPoly_colourPoint c s (hs s h))

omit [CharZero k] in
/-- **Colourings kill the rows.** -/
theorem aeval_colourPoint_rowRight (c : B ⊕ W.Inner → Finset (Fin n))
    (hc : ∀ v, W.IsColouredAt c v) (hs : ∀ s, (c s).card = W.colour s)
    (hins : ∀ v, ((W.ins v).map c).Pairwise Disjoint) (r : Fin W.numRows) :
    aeval (W.colourPoint x c) (W.rowRight k r) = 0 := by
  refine ((W.map_rowRight_eq_zero_iff k (aeval (W.colourPoint x c)).toRingHom).2 fun v => ?_) r
  rw [W.map_unionPoly_colourPoint c (fun s _ => hs s) (hc v).2.1,
    W.map_unionPoly_colourPoint c (fun s _ => hs s) (hins v), (hc v).2.2]

omit [CharZero k] in
/-- The substitution of roots keeps the segments of a polynomial. -/
theorem rootsOf_mem_supported [DecidableEq (B ⊕ W.Inner)] :
    ∀ (l : List (B ⊕ W.Inner)) {S : Set (B ⊕ W.Inner)} {f : MvPolynomial W.Var k},
      f ∈ supported k {v : W.Var | v.1 ∈ S} → W.rootsOf l f ∈ supported k {v : W.Var | v.1 ∈ S}
  | [], _, _, hf => hf
  | s :: l, S, f, hf => by
    have ih := rootsOf_mem_supported l hf
    rw [rootsOf, AlgHom.comp_apply]
    generalize W.rootsOf l f = f' at ih ⊢
    induction ih using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rcases eq_or_ne v.1 s with e | e
      · rw [rootHom, aeval_X, if_pos e]
        refine ElementarySyzygy.coeff_mem_of_mem_coeffSub (prod_mem fun i _ => ?_) _
        exact ElementarySyzygy.lin_mem_coeffSub (show s ∈ S from e ▸ hv)
      · rw [rootHom_X_of_ne e]
        exact Algebra.subset_adjoin ⟨v, hv, rfl⟩
    | algebraMap a =>
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ a
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact mul_mem ha hb

omit [CharZero k] in
/-- Evaluation after the substitution of roots is evaluation at a colouring, when the roots of
each substituted segment are the pigments of its set. -/
theorem aeval_rootsOf [DecidableEq (B ⊕ W.Inner)] {l : List (B ⊕ W.Inner)} (hl : l.Nodup)
    (c : B ⊕ W.Inner → Finset (Fin n)) (y : W.Var → K)
    (hc : ∀ s ∈ l, (∏ i : Fin (W.colour s), (1 + Polynomial.C (y ⟨s, i⟩) * Polynomial.X)) =
      ∏ i ∈ c s, (1 + Polynomial.C (x i) * Polynomial.X))
    {S : Set (B ⊕ W.Inner)} (hy : ∀ v : W.Var, v.1 ∈ S → v.1 ∉ l → y v = W.colourPoint x c v)
    {f : MvPolynomial W.Var k} (hf : f ∈ supported k {v : W.Var | v.1 ∈ S}) :
    aeval y (W.rootsOf l f) = aeval (W.colourPoint x c) f := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨v, hv, rfl⟩ := hg
    rw [aeval_X]
    by_cases h : v.1 ∈ l
    · have h₁ := congrArg (fun P => ((Polynomial.map (aeval y).toRingHom P)).coeff ((v.2 : ℕ) + 1))
        (W.map_segmentPoly_rootsOf (K := k) l hl v.1 h)
      simp only [Polynomial.map_prod, Polynomial.coeff_map, coeff_succ_segmentPoly,
        dif_pos v.2.isLt] at h₁
      have hlin : ∀ i : Fin (W.colour v.1),
          (ElementarySyzygy.lin (k := k) (⟨v.1, i⟩ : W.Var)).map (aeval y).toRingHom =
            1 + Polynomial.C (y ⟨v.1, i⟩) * Polynomial.X := fun i => by
        simp [ElementarySyzygy.lin]
      simp only [hlin, hc v.1 h, coeff_prod_one_add_pigments] at h₁
      exact h₁
    · rw [W.rootsOf_X_of_notMem l v h, aeval_X, hy v hv h]
  | algebraMap a => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, map_mul, ha, hb]

/-- **Disjoint sets separate polynomials.**  With independent pigments a polynomial in segments
coloured by disjoint sets vanishes at this colouring only if it is zero. -/
theorem eq_zero_of_aeval_colourPoint (hx : AlgebraicIndependent k x) {S : Set (B ⊕ W.Inner)}
    (c : B ⊕ W.Inner → Finset (Fin n)) (hs : ∀ s ∈ S, (c s).card = W.colour s)
    (hd : S.Pairwise fun s t => Disjoint (c s) (c t))
    {f : MvPolynomial W.Var k} (hf : f ∈ supported k {v : W.Var | v.1 ∈ S})
    (h0 : aeval (W.colourPoint x c) f = 0) : f = 0 := by
  classical
  set T := {s : B ⊕ W.Inner | s ∈ f.vars.image Sigma.fst} with hT
  have hfT : f ∈ supported k {v : W.Var | v.1 ∈ T} :=
    mem_supported.2 fun v hv => Finset.mem_image_of_mem _ hv
  have hTS : T ⊆ S := fun s hs' => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs'
    exact mem_supported.1 hf hv
  set l := (f.vars.image Sigma.fst).toList with hl
  have hmem : ∀ {s}, s ∈ l → s ∈ S := fun h => hTS (Finset.mem_toList.1 h)
  -- the pigments of each set enumerate its roots
  let g : {v : W.Var // v.1 ∈ l} → Fin n := fun v =>
    (c v.1.1).orderEmbOfFin (hs _ (hmem v.2)) v.1.2
  have hg : Function.Injective g := fun ⟨⟨s, i⟩, hsl⟩ ⟨⟨t, j⟩, htl⟩ e => by
    have hst : s = t := by
      by_contra hne
      refine Finset.disjoint_left.1 (hd (hmem hsl) (hmem htl) hne)
        (Finset.orderEmbOfFin_mem _ (hs _ (hmem hsl)) i) ?_
      simp only [g] at e
      rw [e]
      exact Finset.orderEmbOfFin_mem _ (hs _ (hmem htl)) j
    subst hst
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((Finset.orderEmbOfFin _ _).injective e)))
  let y : W.Var → K := fun v => if h : v.1 ∈ l then x (g ⟨v, h⟩) else 0
  have hkey : aeval y (W.rootsOf l f) = 0 := by
    rw [W.aeval_rootsOf (x := x) (Finset.nodup_toList _) c y (fun s hsl => ?_)
      (fun v hv hv' => absurd (Finset.mem_toList.2 hv) hv') hfT, h0]
    rw [← Finset.map_orderEmbOfFin_univ (c s) (hs s (hmem hsl)), Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => by
      simp only [y, g]
      rw [dif_pos (show s ∈ l from hsl)]
      rfl
  have hroots := W.rootsOf_mem_supported l hfT
  rw [supported_eq_range_rename] at hroots
  obtain ⟨f', hf'⟩ := hroots
  apply W.rootsOf_injective l
  rw [map_zero, ← hf']
  have h1 : aeval (fun v : {v : W.Var // v.1 ∈ T} => x (g ⟨v.1, Finset.mem_toList.2 v.2⟩)) f' =
      0 := by
    rw [← hkey, ← hf']
    refine Eq.trans ?_ (aeval_rename (R := k) Subtype.val y f').symm
    refine congrArg (fun q => aeval q f') (_root_.funext fun v => ?_)
    simp only [y, Function.comp_apply]
    rw [dif_pos (show v.1.1 ∈ l from Finset.mem_toList.2 v.2)]
  have hi : AlgebraicIndependent k
      fun v : {v : W.Var // v.1 ∈ T} => x (g ⟨v.1, Finset.mem_toList.2 v.2⟩) :=
    hx.comp _ fun a b e => Subtype.ext
      (congrArg (fun w : {v : W.Var // v.1 ∈ l} => w.1) (hg e))
  rw [hi.eq_zero_of_aeval_eq_zero f' h1, map_zero]

variable {ρ : B ⊕ W.Inner → ℕ} {d : Fin W.numVertices → ℕ}
  {c₀ : B ⊕ W.Inner → Finset (Fin n)}

/-- The segments known when the vertices of a set are coloured. -/
def knownSegments (S : Finset (Fin W.numVertices)) : Set (B ⊕ W.Inner) :=
  {s | W.IsSource s ∨ ∃ v ∈ S, s ∈ W.outs v}

/-- The rows of the vertices of a set. -/
def rowsOn (k : Type) [CommRing k] (S : Finset (Fin W.numVertices)) : Set (MvPolynomial W.Var k) :=
  {g | ∃ r, (W.row r).1 ∈ S ∧ W.rowRight k r = g}

omit [CharZero k] in
/-- A segment that leaves a vertex is no source. -/
theorem exists_mem_outs {s : B ⊕ W.Inner} (h : ¬ W.IsSource s) : ∃ v, s ∈ W.outs v := by
  simpa [IsSource] using h

omit [CharZero k] in
/-- The segments entering a vertex are known when the vertices above it are coloured. -/
theorem mem_knownSegments_of_mem_ins (hout : ∀ v, ∀ s ∈ W.outs v, ρ s = d v)
    (hin : ∀ v, ∀ t ∈ W.ins v, d v < ρ t) {S : Finset (Fin W.numVertices)}
    {a : Fin W.numVertices} (ha : ∀ v, d a < d v → v ∈ S) {t : B ⊕ W.Inner}
    (ht : t ∈ W.ins a) : t ∈ W.knownSegments S := by
  by_cases hsrc : W.IsSource t
  · exact Or.inl hsrc
  · obtain ⟨v, hv⟩ := W.exists_mem_outs hsrc
    exact Or.inr ⟨v, ha v (hout v t hv ▸ hin a t ht), hv⟩

omit [CharZero k] in
/-- The sets of the known segments have the sizes of their colours. -/
theorem card_of_mem_knownSegments (hc₀ : ∀ s, W.IsSource s → (c₀ s).card = W.colour s)
    {S : Finset (Fin W.numVertices)} {c : B ⊕ W.Inner → Finset (Fin n)}
    (hb : ∀ s, W.IsSource s → c s = c₀ s) (hc : ∀ v ∈ S, W.IsColouredAt c v) :
    ∀ s ∈ W.knownSegments S, (c s).card = W.colour s := by
  rintro s (hs | ⟨v, hv, hs⟩)
  · rw [hb s hs, hc₀ s hs]
  · exact (hc v hv).1 s hs

omit [CharZero k] in
/-- The polynomial of a union of known segments has known coefficients. -/
theorem unionPoly_mem_coeffSub {S : Finset (Fin W.numVertices)} {l : List (B ⊕ W.Inner)}
    (hl : ∀ s ∈ l, s ∈ W.knownSegments S) :
    W.unionPoly k l ∈ ElementarySyzygy.coeffSub (k := k) {u : W.Var | u.1 ∈ W.knownSegments S} :=
  list_prod_mem fun P hP => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hP
    exact W.segmentPoly_mem_coeffSub s fun u hu => show u.1 ∈ _ from hu ▸ hl s hs

omit [CharZero k] in
/-- The rows of an upper set of vertices are polynomials in its known segments. -/
theorem rowsOn_subset_supported (hout : ∀ v, ∀ s ∈ W.outs v, ρ s = d v)
    (hin : ∀ v, ∀ t ∈ W.ins v, d v < ρ t) {S : Finset (Fin W.numVertices)}
    (hup : ∀ v v', v ∈ S → d v < d v' → v' ∈ S) :
    ∀ g ∈ W.rowsOn k S, g ∈ supported k {u : W.Var | u.1 ∈ W.knownSegments S} := by
  rintro _ ⟨r, hr, rfl⟩
  rw [rowRight_eq]
  exact ElementarySyzygy.coeff_mem_of_mem_coeffSub (sub_mem
    (W.unionPoly_mem_coeffSub fun s hs => Or.inr ⟨_, hr, hs⟩)
    (W.unionPoly_mem_coeffSub fun t ht =>
      W.mem_knownSegments_of_mem_ins hout hin (fun v => hup _ v hr) ht)) _

/-- Roots with the generating polynomial of a set of pigments are these pigments. -/
theorem exists_pigments_of_roots {N : ℕ} (hx : Function.Injective x) {U : Finset (Fin n)}
    (hU : U.card = N) {r : Fin N → K}
    (h : ∏ i, (1 + Polynomial.C (r i) * Polynomial.X) =
      ∏ i ∈ U, (1 + Polynomial.C (x i) * Polynomial.X)) :
    ∃ g : Fin N → Fin n,
      Function.Injective g ∧ Finset.univ.image g = U ∧ ∀ i, x (g i) = r i := by
  classical
  have hmult : Finset.univ.val.map r = U.val.map x := by
    have e₁ := rootPoly_prod r
    have e₂ := rootPoly_prod fun i => x (U.orderEmbOfFin hU i)
    have hU' : ∏ i, (1 + Polynomial.C (x (U.orderEmbOfFin hU i)) * Polynomial.X) =
        ∏ i ∈ U, (1 + Polynomial.C (x i) * Polynomial.X) := by
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ U hU, Finset.prod_map]
      rfl
    rw [hU', ← h, e₁] at e₂
    have e₃ := congrArg Polynomial.roots e₂
    have hroots : ∀ r' : Fin N → K,
        (∏ i, (Polynomial.X - Polynomial.C (r' i))).roots = Finset.univ.val.map r' := fun r' => by
      have h' := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map r')
      rw [Multiset.map_map] at h'
      exact h'
    rw [hroots, hroots] at e₃
    rw [e₃]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ U hU, Finset.map_val, Multiset.map_map]
    rfl
  have hpig : ∀ i, ∃ u ∈ U, x u = r i := fun i => by
    have h' : r i ∈ U.val.map x :=
      hmult ▸ Multiset.mem_map_of_mem r (Finset.mem_univ_val i)
    obtain ⟨u, hu, hxu⟩ := Multiset.mem_map.1 h'
    exact ⟨u, hu, hxu⟩
  choose g hgU hg using hpig
  have hginj : Function.Injective g := fun i j e => by
    have hnd : (Finset.univ.val.map r).Nodup := hmult ▸ U.nodup.map hx
    exact Multiset.inj_on_of_nodup_map hnd i (Finset.mem_univ_val i) j (Finset.mem_univ_val j)
      (by rw [← hg i, ← hg j, e])
  exact ⟨g, hginj, Finset.eq_of_subset_of_card_le
    (fun u hu => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact hgU i)
    (by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin, hU]), hg⟩

omit [CharZero k] in
/-- Distinct pigments at the roots of some segments colour these segments. -/
theorem exists_colouring_of_roots [DecidableEq (B ⊕ W.Inner)] {l : List (B ⊕ W.Inner)}
    (hl : l.Nodup) (c : B ⊕ W.Inner → Finset (Fin n)) (q : W.Var → K)
    {g : Fin (W.rootList l).length → Fin n} (hg : Function.Injective g)
    (hq : ∀ i, x (g i) = q (W.rootList l)[(i : ℕ)]) :
    ∃ c' : B ⊕ W.Inner → Finset (Fin n), (∀ s, s ∉ l → c' s = c s) ∧
      (∀ s ∈ l, (c' s).card = W.colour s) ∧ (l.map c').Pairwise Disjoint ∧
      listUnion (l.map c') = Finset.univ.image g ∧
      ∀ s ∈ l, ∏ j : Fin (W.colour s), (1 + Polynomial.C (q ⟨s, j⟩) * Polynomial.X) =
        ∏ i ∈ c' s, (1 + Polynomial.C (x i) * Polynomial.X) := by
  classical
  set z : Fin (W.rootList l).length → W.Var := fun i => (W.rootList l)[(i : ℕ)] with hz
  have hzinj : Function.Injective z := fun i j e =>
    Fin.ext ((W.nodup_rootList hl).getElem_inj_iff.1 e)
  let c' : B ⊕ W.Inner → Finset (Fin n) := fun s =>
    if s ∈ l then (Finset.univ.filter fun i => (z i).1 = s).image g else c s
  have hc' : ∀ s ∈ l, c' s = (Finset.univ.filter fun i => (z i).1 = s).image g :=
    fun s hs => if_pos hs
  have hsize : ∀ s ∈ l, ∃ e : Fin (W.colour s) ≃ {i // (z i).1 = s},
      ∀ j, z (e j).1 = ⟨s, j⟩ := fun s hs => by
    have hex : ∀ j : Fin (W.colour s), ∃ i, z i = ⟨s, j⟩ := fun j => by
      obtain ⟨i, hi⟩ := List.get_of_mem (l := W.rootList l) (a := (⟨s, j⟩ : W.Var))
        (List.mem_flatMap.2 ⟨s, hs, List.mem_ofFn.2 ⟨j, rfl⟩⟩)
      exact ⟨i, hi⟩
    choose e he using hex
    refine ⟨Equiv.ofBijective (fun j => ⟨e j, by rw [he]⟩) ⟨fun i j h => ?_, fun i => ?_⟩, he⟩
    · have h' := congrArg z (congrArg Subtype.val h)
      simp only [he] at h'
      simpa using h'
    · obtain ⟨i, hi⟩ := i
      subst hi
      exact ⟨(z i).2, Subtype.ext (hzinj (he _))⟩
  refine ⟨c', fun s hs => if_neg hs, fun s hs => ?_, ?_, ?_, fun s hs => ?_⟩
  · obtain ⟨e, -⟩ := hsize s hs
    rw [hc' s hs, Finset.card_image_of_injective _ hg, ← Fintype.card_subtype,
      ← Fintype.card_congr e, Fintype.card_fin]
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {s t} hs ht hne => ?_) hl
    rw [hc' s hs, hc' t ht, Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hu'
    rw [Finset.mem_filter] at hi hj
    exact hne (by rw [← hi.2, ← hj.2, hg e])
  · ext u
    rw [mem_listUnion, Finset.mem_image]
    constructor
    · rintro ⟨A, hA, hu⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hA
      rw [hc' s hs] at hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · rintro ⟨i, -, rfl⟩
      have hi : (z i).1 ∈ l := W.fst_mem_of_mem_rootList (List.getElem_mem i.isLt)
      refine ⟨c' (z i).1, List.mem_map_of_mem hi, ?_⟩
      rw [hc' _ hi]
      exact Finset.mem_image_of_mem g (by simp)
  · obtain ⟨e, he⟩ := hsize s hs
    rw [hc' s hs, Finset.prod_image fun i _ j _ h => hg h,
      Finset.prod_subtype (p := fun i => (z i).1 = s) _ (by simp), ← e.prod_comp]
    exact Finset.prod_congr rfl fun j _ => by rw [hq]; exact congrArg _ (by rw [← he j])

/-- **The kernel grows by the rows of one vertex**, whatever the relations between the variables
of the sources. -/
theorem mem_span_rowsOn_insert [DecidableEq (B ⊕ W.Inner)] (hx : Function.Injective x)
    {G₀ : Set (MvPolynomial W.Var k)}
    (hG₀ : ∀ g ∈ G₀, g ∈ supported k {u : W.Var | W.IsSource u.1})
    (hout : ∀ v, ∀ s ∈ W.outs v, ρ s = d v) (hin : ∀ v, ∀ t ∈ W.ins v, d v < ρ t)
    (hc₀ : ∀ s, W.IsSource s → (c₀ s).card = W.colour s)
    (hins : ∀ c v, (∀ s, W.IsSource s → c s = c₀ s) →
      (∀ v', d v < d v' → W.IsColouredAt c v') → ((W.ins v).map c).Pairwise Disjoint)
    {S : Finset (Fin W.numVertices)} {a : Fin W.numVertices} (haS : a ∉ S)
    (hupS : ∀ v v', v ∈ S → d v < d v' → v' ∈ S) (haup : ∀ v', d a < d v' → v' ∈ S)
    (ih : ∀ g ∈ supported k {u : W.Var | u.1 ∈ W.knownSegments S},
      (∀ c, (∀ s, W.IsSource s → c s = c₀ s) → (∀ v ∈ S, W.IsColouredAt c v) →
        aeval (W.colourPoint x c) g = 0) → g ∈ Ideal.span (G₀ ∪ W.rowsOn k S))
    {f : MvPolynomial W.Var k}
    (hf : f ∈ supported k {u : W.Var | u.1 ∈ W.knownSegments (insert a S)})
    (h : ∀ c, (∀ s, W.IsSource s → c s = c₀ s) → (∀ v ∈ insert a S, W.IsColouredAt c v) →
      aeval (W.colourPoint x c) f = 0) :
    f ∈ Ideal.span (G₀ ∪ W.rowsOn k (insert a S)) := by
  set l := W.outs a with hl
  have hlnd : l.Nodup := (List.nodup_flatten.1 W.outs_nodup).1 _ (List.mem_ofFn.2 ⟨a, rfl⟩)
  have hknown : ∀ s ∈ W.knownSegments S, s ∉ l := by
    rintro s (hs | ⟨v, hv, hs⟩)
    · exact hs a
    · intro hs'
      have hd := List.pairwise_ofFn.1 (List.nodup_flatten.1 W.outs_nodup).2
      rcases lt_or_gt_of_ne (fun e : v = a => haS (e ▸ hv)) with hlt | hlt
      · exact hd hlt hs hs'
      · exact hd hlt hs' hs
  have hinsK : ∀ t ∈ W.ins a, t ∈ W.knownSegments S := fun t ht =>
    W.mem_knownSegments_of_mem_ins hout hin haup ht
  have hrows := W.rowsOn_subset_supported (k := k) hout hin hupS
  set Q := W.unionPoly k (W.ins a) with hQ
  set V := {u : W.Var | u.1 ∈ W.knownSegments S} with hV
  have hQV : Q ∈ ElementarySyzygy.coeffSub (k := k) V := W.unionPoly_mem_coeffSub hinsK
  set P : Set (W.Var → K) := {p | ∃ c, (∀ s, W.IsSource s → c s = c₀ s) ∧
    (∀ v ∈ S, W.IsColouredAt c v) ∧ W.colourPoint x c = p} with hP
  have hunion : ∀ c, (∀ s, W.IsSource s → c s = c₀ s) → (∀ v ∈ S, W.IsColouredAt c v) →
      (listUnion ((W.ins a).map c)).card = (W.rootList l).length ∧
        Q.map (aeval (W.colourPoint x c)).toRingHom =
          ∏ i ∈ listUnion ((W.ins a).map c), (1 + Polynomial.C (x i) * Polynomial.X) := by
    intro c hb hc
    have hd := hins c a hb fun v hv => hc v (haup v hv)
    have hcard : ∀ t ∈ W.ins a, (c t).card = W.colour t := fun t ht =>
      W.card_of_mem_knownSegments hc₀ hb hc t (hinsK t ht)
    refine ⟨?_, W.map_unionPoly_colourPoint c hcard hd⟩
    rw [card_listUnion hd, length_rootList, List.map_map, hl, ← size, ← sum_ins_eq_size]
    exact congrArg List.sum (List.map_congr_left hcard)
  set z : Fin (W.rootList l).length → W.Var := fun i => (W.rootList l)[(i : ℕ)] with hz
  have hzinj : Function.Injective z := fun i j e =>
    Fin.ext ((W.nodup_rootList hlnd).getElem_inj_iff.1 e)
  have hzV : ∀ i, z i ∉ V := fun i hi =>
    hknown _ hi (W.fst_mem_of_mem_rootList (List.getElem_mem _))
  have hPr : ∀ p ∈ P, ∃ r : Fin (W.rootList l).length → K, Function.Injective r ∧
      Q.map (aeval p).toRingHom = ∏ i, (1 + Polynomial.C (r i) * Polynomial.X) := by
    rintro _ ⟨c, hb, hc, rfl⟩
    obtain ⟨hlen, hmap⟩ := hunion c hb hc
    refine ⟨fun i => x ((listUnion ((W.ins a).map c)).orderEmbOfFin hlen i),
      hx.comp (Finset.orderEmbOfFin _ hlen).injective, ?_⟩
    rw [hmap]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ _ hlen, Finset.prod_map]
    rfl
  have hker : ∀ g ∈ supported k V, (∀ p ∈ P, aeval p g = 0) →
      g ∈ Ideal.span (G₀ ∪ W.rowsOn k S) := fun g hg hg0 =>
    ih g hg fun c hb hc => hg0 _ ⟨c, hb, hc, rfl⟩
  have hsplit : ∀ u : W.Var, u.1 ∈ W.knownSegments (insert a S) →
      u.1 ∈ l ∨ u.1 ∈ W.knownSegments S := by
    rintro u (hu | ⟨v, hv, hu⟩)
    · exact Or.inr (Or.inl hu)
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Or.inl hu
      · exact Or.inr (Or.inr ⟨v, hv, hu⟩)
  have hfl : W.rootsOf l f ∈ supported k (V ∪ Set.range z) := by
    refine supported_mono (fun u hu => ?_) (W.rootsOf_mem_supported l hf)
    rcases hsplit u hu with h' | h'
    · obtain ⟨i, hi⟩ := List.get_of_mem (l := W.rootList l) (a := u)
        (List.mem_flatMap.2 ⟨u.1, h', List.mem_ofFn.2 ⟨u.2, rfl⟩⟩)
      exact Or.inr ⟨i, hi⟩
    · exact Or.inl h'
  have hroots := mem_span_of_eval_roots z hzinj hzV hQV (W.coeff_zero_unionPoly k _) hPr hker
    hfl fun q ⟨p, ⟨c, hb, hc, hcp⟩, hqp⟩ heq => by
      subst hcp
      obtain ⟨hlen, hmap⟩ := hunion c hb hc
      have hlin : ∀ i, (ElementarySyzygy.lin (k := k) (z i)).map (aeval q).toRingHom =
          1 + Polynomial.C (q (z i)) * Polynomial.X := fun i => by
        simp [ElementarySyzygy.lin]
      rw [Polynomial.map_prod, map_aeval_congr hqp hQV, hmap] at heq
      simp only [hlin] at heq
      obtain ⟨g, hg, hgU, hgq⟩ :=
        exists_pigments_of_roots hx hlen (r := fun i => q (z i)) heq
      obtain ⟨c', hc'ne, hc'card, hc'd, hc'U, hc'prod⟩ :=
        W.exists_colouring_of_roots hlnd c q hg hgq
      have hcs : ∀ s ∈ W.knownSegments S, c' s = c s := fun s hs => hc'ne s (hknown s hs)
      have hb' : ∀ s, W.IsSource s → c' s = c₀ s := fun s hs =>
        (hcs s (Or.inl hs)).trans (hb s hs)
      have hcol : ∀ v ∈ insert a S, W.IsColouredAt c' v := by
        intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · refine ⟨hc'card, hc'd, ?_⟩
          rw [List.map_congr_left fun t ht => hcs t (hinsK t ht), hc'U, hgU]
        · refine ⟨fun s hs => ?_, ?_, ?_⟩
          · rw [hcs s (Or.inr ⟨v, hv, hs⟩)]
            exact (hc v hv).1 s hs
          · rw [List.map_congr_left fun s hs => hcs s (Or.inr ⟨v, hv, hs⟩)]
            exact (hc v hv).2.1
          · rw [List.map_congr_left fun s hs => hcs s (Or.inr ⟨v, hv, hs⟩),
              List.map_congr_left fun t ht =>
                hcs t (W.mem_knownSegments_of_mem_ins hout hin (fun v' => hupS v v' hv) ht)]
            exact (hc v hv).2.2
      rw [W.aeval_rootsOf (x := x) hlnd c' q hc'prod (S := W.knownSegments (insert a S))
        (fun u hu hul => ?_) hf]
      · exact h c' hb' hcol
      · have hu' := (hsplit u hu).resolve_left hul
        rw [hqp u hu']
        simp only [colourPoint, hcs _ hu']
  have hVl : V ⊆ {u : W.Var | u.1 ∉ l} := fun u hu => hknown _ hu
  refine W.mem_span_of_rootsOf_mem l (Ideal.span_le.2 ?_ hroots)
  rintro g (hg | ⟨i, rfl⟩)
  · refine Ideal.subset_span ⟨g, ?_, W.rootsOf_eq_self ?_⟩
    · rcases hg with hg | ⟨r, hr, rfl⟩
      · exact Or.inl hg
      · exact Or.inr ⟨r, Finset.mem_insert_of_mem hr, rfl⟩
    · rcases hg with hg | hg
      · exact supported_mono (fun u hu => hVl (Or.inl hu)) (hG₀ g hg)
      · exact supported_mono hVl (hrows g hg)
  · have hi : (i : ℕ) < W.size a := lt_of_lt_of_eq i.isLt (W.length_rootList l)
    refine Ideal.subset_span ⟨W.rowRight k (W.rowAt a ⟨i, hi⟩),
      Or.inr ⟨_, by rw [row_rowAt]; exact Finset.mem_insert_self a S, rfl⟩, ?_⟩
    rw [rowRight_rowAt, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, Polynomial.map_sub,
      ← hQ]
    have hQl : Q.map (W.rootsOf (K := k) l).toRingHom = Q := by
      refine Polynomial.ext fun j => ?_
      rw [Polynomial.coeff_map]
      exact W.rootsOf_eq_self (supported_mono hVl
        (ElementarySyzygy.coeff_mem_of_mem_coeffSub hQV j))
    simp only [← AlgHom.toRingHom_eq_coe, ← hl]
    rw [W.map_unionPoly_rootsOf hlnd, hQl]

/-- **The kernel at the colourings of an upper set of vertices**, from the kernel at the sources. -/
theorem mem_span_rowsOn (hx : Function.Injective x) {G₀ : Set (MvPolynomial W.Var k)}
    (hG₀ : ∀ g ∈ G₀, g ∈ supported k {u : W.Var | W.IsSource u.1})
    (hbase : ∀ f ∈ supported k {u : W.Var | W.IsSource u.1},
      aeval (W.colourPoint x c₀) f = 0 → f ∈ Ideal.span G₀)
    (hout : ∀ v, ∀ s ∈ W.outs v, ρ s = d v) (hin : ∀ v, ∀ t ∈ W.ins v, d v < ρ t)
    (hc₀ : ∀ s, W.IsSource s → (c₀ s).card = W.colour s)
    (hins : ∀ c v, (∀ s, W.IsSource s → c s = c₀ s) →
      (∀ v', d v < d v' → W.IsColouredAt c v') → ((W.ins v).map c).Pairwise Disjoint)
    (S : Finset (Fin W.numVertices)) :
    (∀ v v', v ∈ S → d v < d v' → v' ∈ S) →
    ∀ f ∈ supported k {u : W.Var | u.1 ∈ W.knownSegments S},
      (∀ c, (∀ s, W.IsSource s → c s = c₀ s) → (∀ v ∈ S, W.IsColouredAt c v) →
        aeval (W.colourPoint x c) f = 0) → f ∈ Ideal.span (G₀ ∪ W.rowsOn k S) := by
  classical
  induction S using Finset.induction_on_min_value d with
  | empty =>
    intro _ f hf h
    refine Ideal.span_mono Set.subset_union_left (hbase f (supported_mono (fun u hu => ?_) hf)
      (h c₀ (fun _ _ => rfl) (by simp)))
    rcases hu with hu | ⟨v, hv, -⟩
    · exact hu
    · simp at hv
  | insert a S haS hmin ih =>
    intro hup f hf h
    have hupS : ∀ v v', v ∈ S → d v < d v' → v' ∈ S := fun v v' hv hlt =>
      (Finset.mem_insert.1 (hup v v' (Finset.mem_insert_of_mem hv) hlt)).resolve_left fun e => by
        have := hmin v hv
        rw [e] at hlt
        omega
    have haup : ∀ v', d a < d v' → v' ∈ S := fun v' hlt =>
      (Finset.mem_insert.1 (hup a v' (Finset.mem_insert_self a S) hlt)).resolve_left fun e =>
        absurd hlt (by rw [e]; exact lt_irrefl _)
    exact W.mem_span_rowsOn_insert hx hG₀ hout hin hc₀ hins haS hupS haup (ih hupS) hf h

/-- **The ideal of the rows is the kernel of evaluation at the colourings.** -/
theorem mem_span_rowRight_iff (hx : AlgebraicIndependent k x)
    (hout : ∀ v, ∀ s ∈ W.outs v, ρ s = d v) (hin : ∀ v, ∀ t ∈ W.ins v, d v < ρ t)
    (hc₀ : ∀ s, W.IsSource s → (c₀ s).card = W.colour s)
    (hd₀ : {s | W.IsSource s}.Pairwise fun s t => Disjoint (c₀ s) (c₀ t))
    (hins : ∀ c v, (∀ s, W.IsSource s → c s = c₀ s) →
      (∀ v', d v < d v' → W.IsColouredAt c v') → ((W.ins v).map c).Pairwise Disjoint)
    {f : MvPolynomial W.Var k} :
    f ∈ Ideal.span (Set.range (W.rowRight k)) ↔
      ∀ c, (∀ s, W.IsSource s → c s = c₀ s) → (∀ v, W.IsColouredAt c v) →
        aeval (W.colourPoint x c) f = 0 := by
  classical
  refine ⟨fun hf c hb hc => ?_, fun h => ?_⟩
  · have hcard : ∀ s, (c s).card = W.colour s := fun s => by
      by_cases hs : W.IsSource s
      · rw [hb s hs, hc₀ s hs]
      · obtain ⟨v, hv⟩ := not_forall.1 hs
        rw [not_not] at hv
        exact (hc v).1 s hv
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨r, rfl⟩ := hg
      exact W.aeval_colourPoint_rowRight c hc hcard (fun v => hins c v hb fun v' _ => hc v') r
    | zero => exact map_zero _
    | add a b _ _ ha hb' => rw [map_add, ha, hb', add_zero]
    | smul a b _ hb' => rw [smul_eq_mul, map_mul, hb', mul_zero]
  · have hall : f ∈ supported k {u : W.Var | u.1 ∈ W.knownSegments Finset.univ} := by
      refine mem_supported.2 fun u _ => ?_
      by_cases hs : W.IsSource u.1
      · exact Or.inl hs
      · obtain ⟨v, hv⟩ := not_forall.1 hs
        rw [not_not] at hv
        exact Or.inr ⟨v, Finset.mem_univ v, hv⟩
    have hroot : ∀ g ∈ supported k {u : W.Var | W.IsSource u.1},
        aeval (W.colourPoint x c₀) g = 0 → g ∈ Ideal.span ∅ := fun g hg h0 => by
      rw [W.eq_zero_of_aeval_colourPoint hx c₀ hc₀ hd₀ hg h0]
      exact zero_mem _
    refine Ideal.span_mono ?_ (W.mem_span_rowsOn hx.injective (G₀ := ∅) (fun g hg => hg.elim)
      hroot hout hin hc₀ hins Finset.univ
      (fun _ v' _ _ => Finset.mem_univ v') f hall fun c hb hc =>
        h c hb fun v => hc v (Finset.mem_univ v))
    rintro _ (hg | ⟨r, -, rfl⟩)
    · exact hg.elim
    · exact ⟨r, rfl⟩

end MarkedWeb

end FoamCat

end
