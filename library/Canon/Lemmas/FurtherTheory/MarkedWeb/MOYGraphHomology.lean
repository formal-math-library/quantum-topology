import Canon.FoamCategories.MarkedWeb
import Canon.Lemmas.FurtherTheory.MarkedWeb.BlockElementary
import Canon.Lemmas.FurtherTheory.MarkedWeb.ExteriorRows
import Canon.Lemmas.FoamCategories.ColouredKR.RowWeights
import Canon.Lemmas.FoamCategories.Comparison.PowerSumDerivative
import Canon.Lemmas.FoamCategories.Comparison.TurnPair
import Canon.Lemmas.KhovanovRozansky.MOYDigon
import Canon.Topology.Knot.KhovanovRozansky.GraphHomology

/-!
# The factorization of a marked web and the homology of its MOY graph

A marked web without boundary and without marks is a MOY graph without loops.  The Koszul
factorization of the web, in the elementary symmetric polynomials of the segments, is then the
complex `C(Γ)` of the graph, an exterior algebra over the polynomials that are symmetric in the
variables of each edge: the rings agree by the fundamental theorem of symmetric polynomials, the
rows of the web are the generators of `C(Γ)`, and the telescoping quotients are one of the choices
of the first entries.  So both have the same homology, in degrees that differ by the shift of the
web.

## Main definitions

* `FurtherTheory.IsWebOfGraph`: a marked web is a MOY graph.
* `FurtherTheory.IsWebOfGraph.toSpace`: the module of the web as that of the graph.

## Main results

* `FurtherTheory.IsWebOfGraph.toSpace_differential`, `FurtherTheory.IsWebOfGraph.toSpace_mem_iff`:
  the differentials and the bigradings agree.
* `FurtherTheory.IsWebOfGraph.exists_surjective_gradedHomology`: the homology.
* `FurtherTheory.isWebOfGraph_digon`: the digon as an example.
-/

open MvPolynomial

namespace FurtherTheory

open FoamCat MOYGraph.gradedHomology

/-- An injective substitution of homogeneous polynomials of the weights of the variables keeps and
reflects homogeneity. -/
theorem isWeightedHomogeneous_aeval_iff {k σ τ : Type*} [CommRing k] {u : σ → ℤ} {w : τ → ℤ}
    {g : σ → MvPolynomial τ k} (hg : ∀ i, IsWeightedHomogeneous w (g i) (u i))
    (hinj : Function.Injective (aeval g : MvPolynomial σ k →ₐ[k] _)) {P : MvPolynomial σ k}
    {D : ℤ} :
    IsWeightedHomogeneous w (aeval g P) D ↔ IsWeightedHomogeneous u P D := by
  classical
  refine ⟨fun h => ?_, fun h => isWeightedHomogeneous_aeval hg h⟩
  have key : ∀ Q : MvPolynomial σ k, aeval g (weightedHomogeneousComponent u D Q) =
      weightedHomogeneousComponent w D (aeval g Q) := fun Q => by
    induction Q using MvPolynomial.induction_on' with
    | monomial μ c =>
      have hm := isWeightedHomogeneous_monomial u μ c (m := Finsupp.weight u μ) rfl
      rw [weightedHomogeneousComponent_of_mem hm,
        weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_aeval hg hm)]
      split_ifs <;> simp
    | add p q hp hq => simp only [map_add, hp, hq]
  have h1 : weightedHomogeneousComponent u D P = P :=
    hinj ((key P).trans h.weightedHomogeneousComponent_same)
  rw [← h1]
  exact weightedHomogeneousComponent_isWeightedHomogeneous D P

/-- The marked web `W` has the edges of the MOY graph `Γ` as inner segments and its vertices as
vertices: `φ` and `ν` match them, with the labels and the ends. -/
structure IsWebOfGraph {B : Type} {col : B → ℕ} (W : MarkedWeb B col) {n : ℕ} (Γ : MOYGraph n)
    (φ : W.Inner ≃ Γ.E) (ν : Fin W.numVertices ≃ Γ.V) : Prop where
  /-- The labels agree. -/
  label : ∀ s, Γ.label (φ s) = W.colInner s
  /-- The segments leave the vertices that the edges leave. -/
  src : ∀ v s, Sum.inr s ∈ W.outs v ↔ Γ.src (φ s) = ν v
  /-- The segments enter the vertices that the edges enter. -/
  tgt : ∀ v s, Sum.inr s ∈ W.ins v ↔ Γ.tgt (φ s) = ν v

namespace IsWebOfGraph

variable {B : Type} {col : B → ℕ} {W : MarkedWeb B col} {n : ℕ} {Γ : MOYGraph n}
  {φ : W.Inner ≃ Γ.E} {ν : Fin W.numVertices ≃ Γ.V} [IsEmpty B] [IsEmpty Γ.O]

variable (Γ φ) in
/-- The segments are the edges. -/
def segment : B ⊕ W.Inner ≃ Γ.E ⊕ Γ.O :=
  (Equiv.emptySum B W.Inner).trans (φ.trans (Equiv.sumEmpty Γ.E Γ.O).symm)

/-- The edge of an inner segment. -/
theorem segment_inr (s : W.Inner) : segment Γ φ (Sum.inr s : B ⊕ W.Inner) = Sum.inl (φ s) :=
  rfl

/-- The colour of a segment is the label of its edge. -/
theorem size_segment (h : IsWebOfGraph W Γ φ ν) (s : B ⊕ W.Inner) :
    W.colour s = size Γ (segment Γ φ s) := by
  rcases s with b | s
  · exact isEmptyElim b
  · exact (h.label s).symm

/-- The variables of the segments and of the edges. -/
def varEquiv (h : IsWebOfGraph W Γ φ ν) : W.Var ≃ Σ c, Fin (size Γ c) :=
  Equiv.sigmaCongr (segment Γ φ) fun s => finCongr (h.size_segment s)

variable (k : Type) [CommRing k]

/-- The elementary symmetric polynomials of the segments as polynomials in the variables of the
edges. -/
noncomputable def toPolynomial (h : IsWebOfGraph W Γ φ ν) :
    MvPolynomial W.Var k →ₐ[k] MvPolynomial (Σ c, Fin (size Γ c)) k :=
  (blockElementary (size Γ) k Finset.univ).comp (rename h.varEquiv)

/-- The generating polynomial of a segment. -/
theorem map_segmentPoly_toPolynomial (h : IsWebOfGraph W Γ φ ν) (s : B ⊕ W.Inner) :
    (segmentPoly W.colour k s).map (h.toPolynomial k).toRingHom =
      ∏ i : Fin (size Γ (segment Γ φ s)),
        ElementarySyzygy.lin (⟨segment Γ φ s, i⟩ : Σ c, Fin (size Γ c)) := by
  refine map_segmentPoly _ s ?_ ?_ fun i => ?_
  · rw [Polynomial.coeff_zero_prod]
    exact Finset.prod_eq_one fun i _ => ElementarySyzygy.coeff_zero_lin _
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ElementarySyzygy.natDegree_lin_le _).trans
      (by simp [h.size_segment])
  · have h1 : (∏ i : Fin (size Γ (segment Γ φ s)),
        ElementarySyzygy.lin (k := k) (⟨segment Γ φ s, i⟩ : Σ c, Fin (size Γ c))) =
        (∏ i, ElementarySyzygy.lin (k := k) i).map
          (rename (R := k) (Sigma.mk (segment Γ φ s))).toRingHom := by
      simp [Polynomial.map_prod, ElementarySyzygy.lin]
    rw [h1, Polynomial.coeff_map, coeff_prod_lin_univ]
    have h2 : h.varEquiv ⟨s, i⟩ = ⟨segment Γ φ s, finCongr (h.size_segment s) i⟩ := rfl
    simp only [toPolynomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, rename_X,
      h2, blockElementary_X_of_mem (Finset.mem_univ _)]
    rfl

/-- Products over the edges that leave or enter a vertex. -/
theorem prod_darts {A : Type*} [CommMonoid A] (Γ : MOYGraph n) (v : Γ.V) (b : Bool) (G : Γ.E → A) :
    ∏ d : Γ.DartsAt v, (if (!d.1.2) = b then G d.1.1 else 1) =
      ∏ e with cond b (Γ.src e) (Γ.tgt e) = v, G e := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun d => Γ.dartEnd d = v) (by simp)
    fun d : Γ.E × Bool => if (!d.2) = b then G d.1 else 1, Finset.prod_filter, Finset.prod_filter,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases b <;> simp [MOYGraph.dartEnd]

omit [IsEmpty Γ.O] in
/-- Products over the segments that leave or enter a vertex. -/
theorem prod_segments {A : Type*} [CommMonoid A] {l : List (B ⊕ W.Inner)} (hl : l.Nodup)
    {p : Γ.E → Prop} [DecidablePred p] (hp : ∀ s, Sum.inr s ∈ l ↔ p (φ s)) {G : Γ.E → A}
    {G' : B ⊕ W.Inner → A} (hG : ∀ s, G' (Sum.inr s) = G (φ s)) :
    (l.map G').prod = ∏ e with p e, G e := by
  classical
  rw [← List.prod_toFinset G' hl]
  refine Finset.prod_nbij' (fun s => Sum.elim (fun b => isEmptyElim b) φ s)
    (fun e => Sum.inr (φ.symm e)) ?_ ?_ ?_ ?_ ?_
  · rintro (b | s) hs
    · exact isEmptyElim b
    · simpa using (hp s).1 (List.mem_toFinset.1 hs)
  · intro e he
    rw [List.mem_toFinset, hp, φ.apply_symm_apply]
    exact (Finset.mem_filter.1 he).2
  · rintro (b | s) -
    · exact isEmptyElim b
    · simp
  · simp
  · rintro (b | s) -
    · exact isEmptyElim b
    · exact hG s

/-- The elementary symmetric polynomials at a vertex. -/
theorem toPolynomial_esymmUnion (h : IsWebOfGraph W Γ φ ν) {l : List (B ⊕ W.Inner)} (hl : l.Nodup)
    {v : Γ.V} {b : Bool}
    (hp : ∀ s, Sum.inr s ∈ l ↔ cond b (Γ.src (φ s)) (Γ.tgt (φ s)) = v) (j : ℕ) :
    h.toPolynomial k (W.esymmUnion k l j) =
      rename (fun x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c)))
        (MOYGraph.vertexDuplex.esymmOf k (MOYGraph.vertexDuplex.isOut Γ v) b j) := by
  classical
  let G : Γ.E → Polynomial (MvPolynomial (Σ c, Fin (size Γ c)) k) := fun e =>
    ∏ i : Fin (Γ.label e), ElementarySyzygy.lin (⟨Sum.inl e, i⟩ : Σ c, Fin (size Γ c))
  have h1 : (W.unionPoly k l).map (h.toPolynomial k).toRingHom =
      ∏ e with cond b (Γ.src e) (Γ.tgt e) = v, G e := by
    rw [MarkedWeb.unionPoly, Polynomial.map_list_prod, List.map_map]
    exact prod_segments hl hp fun s => h.map_segmentPoly_toPolynomial k (Sum.inr s)
  have h2 : (∏ x with MOYGraph.vertexDuplex.isOut Γ v x = b,
      ElementarySyzygy.lin (k := k) x).map
      (rename (R := k) fun x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1) =>
        (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))).toRingHom =
      ∏ e with cond b (Γ.src e) (Γ.tgt e) = v, G e := by
    rw [Polynomial.map_prod, Finset.prod_filter, Fintype.prod_sigma, ← prod_darts Γ v b G]
    refine Finset.prod_congr rfl fun d _ => ?_
    by_cases hd : (!d.1.2) = b
    · rw [if_pos hd]
      refine Finset.prod_congr rfl fun i _ => (if_pos hd).trans ?_
      simp [ElementarySyzygy.lin]
    · rw [if_neg hd]
      exact Finset.prod_eq_one fun i _ => if_neg hd
  rw [MarkedWeb.esymmUnion_eq, MOYGraph.vertexDuplex.esymmOf, ← ElementarySyzygy.coeff_prod_lin]
  exact (Polynomial.coeff_map _ _).symm.trans
    ((congrArg (fun P => Polynomial.coeff P j) (h1.trans h2.symm)).trans (Polynomial.coeff_map _ _))

omit [CommRing k] [IsEmpty Γ.O] in
/-- The number of variables that leave or enter a vertex. -/
theorem card_isOut {l : List (B ⊕ W.Inner)} (h : IsWebOfGraph W Γ φ ν) (hl : l.Nodup)
    {v : Γ.V} {b : Bool} (hp : ∀ s, Sum.inr s ∈ l ↔ cond b (Γ.src (φ s)) (Γ.tgt (φ s)) = v) :
    (Finset.univ.filter fun x => MOYGraph.vertexDuplex.isOut Γ v x = b).card =
      (l.map W.colour).sum := by
  have h1 : ∑ d : Γ.DartsAt v, (if (!d.1.2) = b then Γ.label d.1.1 else 0) =
      ∑ e with cond b (Γ.src e) (Γ.tgt e) = v, Γ.label e :=
    prod_darts (A := Multiplicative ℕ) Γ v b Γ.label
  have h2 : (l.map W.colour).sum = ∑ e with cond b (Γ.src e) (Γ.tgt e) = v, Γ.label e :=
    prod_segments (A := Multiplicative ℕ) (G := Γ.label) (G' := W.colour) hl hp
      fun s => (h.label s).symm
  rw [h2, ← h1, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : (!d.1.2) = b
  · rw [if_pos hd]
    exact (Finset.sum_congr rfl fun i _ => if_pos hd).trans (by simp)
  · rw [if_neg hd]
    exact Finset.sum_eq_zero fun i _ => if_neg hd

omit [IsEmpty B] in
variable (W) in
/-- The segments that leave a vertex are different. -/
theorem nodup_outs (v : Fin W.numVertices) : (W.outs v).Nodup :=
  (List.nodup_flatten.1 W.outs_nodup).1 _ (by simp)

omit [IsEmpty B] in
variable (W) in
/-- The segments that enter a vertex are different. -/
theorem nodup_ins (v : Fin W.numVertices) : (W.ins v).Nodup :=
  (List.nodup_flatten.1 W.ins_nodup).1 _ (by simp)

omit [IsEmpty Γ.O] in
/-- The number of rows at a vertex. -/
theorem length_eq (h : IsWebOfGraph W Γ φ ν) (v : Fin W.numVertices) :
    MOYGraph.vertexDuplex.length Γ (ν v) = W.size v := by
  rw [MOYGraph.vertexDuplex.length, MOYGraph.vertexDuplex.lengthOf,
    h.card_isOut (b := true) (nodup_outs W v) (h.src v),
    h.card_isOut (b := false) (nodup_ins W v) (h.tgt v)]
  have hb : ((W.outs v).map W.colour).sum = ((W.ins v).map W.colour).sum := W.balanced v
  rw [← hb, max_self]
  rfl

/-- The rows of the web and the generators of the complex of the graph. -/
def rowEquiv (h : IsWebOfGraph W Γ φ ν) : Fin W.numRows ≃ Index Γ :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongr ν fun v => finCongr (h.length_eq v).symm)

/-- The elementary symmetric polynomials of the segments as elements of the ring of coefficients
of the complex of the graph. -/
noncomputable def toCoefficients (h : IsWebOfGraph W Γ φ ν) :
    MvPolynomial W.Var k →ₐ[k] Coefficients Γ k :=
  (MOYGraph.gradedHomology.toCoefficients Γ k).comp <| (h.toPolynomial k).codRestrict _ fun _ =>
    blockElementary_mem_blockSymmetric _

variable (Γ) in
/-- Without loops there are no relations between the coefficients. -/
theorem injective_toCoefficients :
    Function.Injective (MOYGraph.gradedHomology.toCoefficients Γ k) := fun x y hxy => by
  have h1 := Ideal.Quotient.eq.1 hxy
  rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at h1
  exact sub_eq_zero.1 h1

/-- The elementary symmetric polynomials of the edges are independent. -/
theorem injective_toPolynomial (h : IsWebOfGraph W Γ φ ν) :
    Function.Injective (h.toPolynomial k) :=
  (injective_blockElementary _).comp (rename_injective _ h.varEquiv.injective)

/-- The ring of the web is that of the graph. -/
theorem bijective_toCoefficients (h : IsWebOfGraph W Γ φ ν) :
    Function.Bijective (h.toCoefficients k) := by
  refine ⟨fun p q hpq => h.injective_toPolynomial k
    (congrArg Subtype.val (injective_toCoefficients Γ k hpq)), fun x => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, hq⟩ := exists_blockElementary_of_mem hx
  obtain ⟨p, rfl⟩ := (renameEquiv k h.varEquiv).surjective q
  exact ⟨p, congrArg (MOYGraph.gradedHomology.toCoefficients Γ k) (Subtype.ext hq)⟩

/-- The degrees of the coefficients agree. -/
theorem toCoefficients_mem_iff (h : IsWebOfGraph W Γ φ ν) (p : MvPolynomial W.Var k) (d : ℤ) :
    h.toCoefficients k p ∈ coefficientsDegree Γ k d ↔
      IsWeightedHomogeneous MarkedWeb.varDegree p d := by
  have hg : ∀ v, IsWeightedHomogeneous (fun _ => (2 : ℤ)) (h.toPolynomial k (X v))
      (MarkedWeb.varDegree v) := fun v => by
    have h2 : h.varEquiv v = ⟨segment Γ φ v.1, finCongr (h.size_segment v.1) v.2⟩ := rfl
    rw [toPolynomial, AlgHom.comp_apply, rename_X, h2,
      blockElementary_X_of_mem (Finset.mem_univ _), esymm, map_sum]
    refine IsWeightedHomogeneous.sum _ _ _ fun t ht => ?_
    rw [map_prod]
    simp only [rename_X]
    convert IsWeightedHomogeneous.prod t (fun i =>
      (X (⟨segment Γ φ v.1, i⟩ : Σ c, Fin (size Γ c)) : MvPolynomial _ k)) (fun _ => 2)
      (fun i _ => isWeightedHomogeneous_X k (fun _ => (2 : ℤ)) _) using 1
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2, nsmul_eq_mul, MarkedWeb.varDegree]
    push_cast
    simp [mul_comm]
  have hu := aeval_unique (h.toPolynomial k)
  have hinj := h.injective_toPolynomial k
  rw [hu] at hinj
  refine Iff.trans ?_ (isWeightedHomogeneous_aeval_iff hg hinj)
  have hp : aeval (fun v => h.toPolynomial k (X v)) p = h.toPolynomial k p :=
    (congrArg (fun f : MvPolynomial W.Var k →ₐ[k] _ => f p) hu).symm
  rw [hp]
  constructor
  · rintro ⟨x, hx, hxp⟩
    have hx' : x.1 = h.toPolynomial k p := congrArg Subtype.val (injective_toCoefficients Γ k hxp)
    rw [← hx']
    exact hx
  · exact fun hp => ⟨_, hp, rfl⟩

variable (Γ) in
omit [IsEmpty Γ.O] in
/-- The elementary symmetric polynomials of the edges that leave or enter a vertex. -/
noncomputable def esymmVertex (v : Γ.V) (b : Bool) (j : ℕ) : Γ.vertexRing k v :=
  ⟨MOYGraph.vertexDuplex.esymmOf k (MOYGraph.vertexDuplex.isOut Γ v) b j,
    mem_blockSymmetric_of_rename_eq fun _ =>
      MOYGraph.vertexDuplex.rename_esymmOf k _ (fun _ => rfl) _ _⟩

/-- The elementary symmetric polynomials at a vertex, in the ring of coefficients. -/
theorem toCoefficients_esymmUnion (h : IsWebOfGraph W Γ φ ν) {l : List (B ⊕ W.Inner)}
    (hl : l.Nodup) {v : Γ.V} {b : Bool}
    (hp : ∀ s, Sum.inr s ∈ l ↔ cond b (Γ.src (φ s)) (Γ.tgt (φ s)) = v) (j : ℕ) :
    h.toCoefficients k (W.esymmUnion k l j) = ofVertex Γ k v (esymmVertex Γ k v b j) :=
  congrArg (MOYGraph.gradedHomology.toCoefficients Γ k)
    (Subtype.ext (h.toPolynomial_esymmUnion k hl hp j))

/-- The second entries of the rows. -/
theorem toCoefficients_rowRight (h : IsWebOfGraph W Γ φ ν) (r : Fin W.numRows) :
    h.toCoefficients k (W.rowRight k r) = ofVertex Γ k (h.rowEquiv r).1
      (MOYGraph.vertexDuplex.sigma Γ k (h.rowEquiv r).1 ((h.rowEquiv r).2 + 1)) := by
  rw [MarkedWeb.rowRight, map_sub,
    h.toCoefficients_esymmUnion k (b := true) (nodup_outs W _) (h.src _),
    h.toCoefficients_esymmUnion k (b := false) (nodup_ins W _) (h.tgt _), ← map_sub]
  rfl

variable (Γ) in
omit [IsEmpty Γ.O] in
/-- The telescoping quotients as a choice of the first entries. -/
noncomputable def telescopingChoice (v : Γ.V) (i : Fin (MOYGraph.vertexDuplex.length Γ v)) :
    Γ.vertexRing k v :=
  telescopingQuotient k (powerSumInElementary k _ n) (fun i => esymmVertex Γ k v true (i + 1))
    (fun i => esymmVertex Γ k v false (i + 1)) i

/-- The first entries of the rows. -/
theorem toCoefficients_rowLeft (h : IsWebOfGraph W Γ φ ν) (r : Fin W.numRows) :
    h.toCoefficients k (W.rowLeft k n r) = ofVertex Γ k (h.rowEquiv r).1
      (telescopingChoice Γ k (h.rowEquiv r).1 (h.rowEquiv r).2) := by
  have hcast : ∀ {m m' : ℕ} (hm : m = m') (a b : ℕ → Coefficients Γ k) (i : Fin m),
      telescopingQuotient k (powerSumInElementary k m n) (fun i => a i) (fun i => b i) i =
        telescopingQuotient k (powerSumInElementary k m' n) (fun i => a i) (fun i => b i)
          (Fin.cast hm i) := by
    rintro m _ rfl a b i
    rfl
  rw [MarkedWeb.rowLeft, map_telescopingQuotient, telescopingChoice, map_telescopingQuotient]
  refine Eq.trans ?_ (hcast (h.length_eq (W.row r).1).symm
    (fun i => ofVertex Γ k (ν (W.row r).1) (esymmVertex Γ k _ true (i + 1)))
    (fun i => ofVertex Γ k (ν (W.row r).1) (esymmVertex Γ k _ false (i + 1))) (W.row r).2)
  congr 1
  · funext i
    exact h.toCoefficients_esymmUnion k (b := true) (nodup_outs W _) (h.src _) _
  · funext i
    exact h.toCoefficients_esymmUnion k (b := false) (nodup_ins W _) (h.tgt _) _

/-- The generators of the complex of the graph, in the order of the rows of the web. -/
noncomputable def generators (h : IsWebOfGraph W Γ φ ν) :
    Module.Basis (Fin W.numRows) (Coefficients Γ k) (Index Γ → Coefficients Γ k) :=
  (Pi.basisFun (Coefficients Γ k) (Index Γ)).reindex h.rowEquiv.symm

omit [IsEmpty Γ.O] in
/-- The generator of a row. -/
theorem generators_apply (h : IsWebOfGraph W Γ φ ν) (r : Fin W.numRows) :
    h.generators k r = Pi.single (h.rowEquiv r) 1 := by
  classical
  rw [generators, Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]

omit [IsEmpty Γ.O] in
/-- The coordinate of a row. -/
theorem coord_generators (h : IsWebOfGraph W Γ φ ν) (r : Fin W.numRows) :
    (h.generators k).coord r = LinearMap.proj (h.rowEquiv r) :=
  LinearMap.ext fun f => by
    rw [Module.Basis.coord_apply, generators, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
      Pi.basisFun_repr, LinearMap.proj_apply]

/-- **The module of the factorization of the web is that of the complex of the graph.** -/
noncomputable def toSpace (h : IsWebOfGraph W Γ φ ν) : W.Space k ≃ₗ[k] Space Γ k :=
  (Finsupp.mapRange.linearEquiv
    (AlgEquiv.ofBijective (h.toCoefficients k) (h.bijective_toCoefficients k)).toLinearEquiv).trans
    ((h.generators k).ExteriorAlgebra.repr.symm.restrictScalars k)

/-- The image of a multiple of a basis element. -/
theorem toSpace_single (h : IsWebOfGraph W Γ φ ν) (S : Finset (Fin W.numRows))
    (p : MvPolynomial W.Var k) :
    h.toSpace k (Finsupp.single S p) =
      h.toCoefficients k p • (h.generators k).ExteriorAlgebra S := by
  simp [toSpace]

/-- **The differentials agree.** -/
theorem toSpace_differential (h : IsWebOfGraph W Γ φ ν) (x : W.Space k) :
    h.toSpace k (W.differential k n x) = differential (telescopingChoice Γ k) (h.toSpace k x) := by
  have ha : (fun p : Index Γ => ofVertex Γ k p.1 (telescopingChoice Γ k p.1 p.2)) =
      ∑ r, ofVertex Γ k (h.rowEquiv r).1
        (telescopingChoice Γ k (h.rowEquiv r).1 (h.rowEquiv r).2) • h.generators k r := by
    simp only [generators_apply]
    rw [h.rowEquiv.sum_comp fun p : Index Γ =>
      ofVertex Γ k p.1 (telescopingChoice Γ k p.1 p.2) • (Pi.single p 1 : Index Γ → _)]
    exact pi_eq_sum_univ' _
  have hc : (∑ p : Index Γ, ofVertex Γ k p.1 (MOYGraph.vertexDuplex.sigma Γ k p.1 (p.2 + 1)) •
      LinearMap.proj p : (Index Γ → Coefficients Γ k) →ₗ[Coefficients Γ k] Coefficients Γ k) =
      ∑ r, ofVertex Γ k (h.rowEquiv r).1
        (MOYGraph.vertexDuplex.sigma Γ k (h.rowEquiv r).1 ((h.rowEquiv r).2 + 1)) •
          (h.generators k).coord r := by
    simp only [coord_generators]
    exact (h.rowEquiv.sum_comp fun p : Index Γ =>
      ofVertex Γ k p.1 (MOYGraph.vertexDuplex.sigma Γ k p.1 (p.2 + 1)) •
        (LinearMap.proj p : (Index Γ → Coefficients Γ k) →ₗ[_] _)).symm
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single S p =>
    rw [toSpace_single, differential, ha, hc, LinearMap.restrictScalars_apply, map_smul,
      LinearMap.add_apply, LinearMap.mulLeft_apply, ExteriorRows.koszul_monomial,
      MarkedWeb.differential_eq, MarkedWeb.koszul, Finsupp.linearCombination_single,
      Finset.smul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.smul_single, toSpace_single, smul_eq_mul, map_mul, map_mul, map_pow, map_neg,
      map_one, smul_smul, apply_ite (h.toCoefficients k), toCoefficients_rowRight,
      toCoefficients_rowLeft]
    rfl

omit [IsEmpty Γ.O] in
/-- A product of generators is zero or, up to the sign, a monomial of the same degree. -/
theorem prod_basisVector (h : IsWebOfGraph W Γ φ ν) (l : List (Index Γ)) :
    (l.map (basisVector Γ k)).prod = 0 ∨ ∃ S : Finset (Fin W.numRows),
      ∑ r ∈ S, MOYGraph.gradedHomology.shift Γ (h.rowEquiv r) =
        (l.map (MOYGraph.gradedHomology.shift Γ)).sum ∧ ∃ m : ℕ,
          (l.map (basisVector Γ k)).prod =
            (-1 : Coefficients Γ k) ^ m • (h.generators k).ExteriorAlgebra S := by
  induction l with
  | nil => exact .inr ⟨∅, by simp, 0, by simp [ExteriorRows.monomial_empty]⟩
  | cons p l ih =>
    rcases ih with h0 | ⟨S, hS, m, hm⟩
    · exact .inl (by rw [List.map_cons, List.prod_cons, h0, mul_zero])
    · obtain ⟨r, rfl⟩ := h.rowEquiv.surjective p
      rw [List.map_cons, List.prod_cons, hm, basisVector, ← generators_apply, mul_smul_comm,
        ExteriorRows.ι_mul_monomial]
      by_cases hr : r ∈ S
      · exact .inl (by rw [if_pos hr, smul_zero])
      · refine .inr ⟨insert r S, ?_, m + (S.filter (· < r)).card, ?_⟩
        · rw [Finset.sum_insert hr, hS, List.map_cons, List.sum_cons]
        · rw [if_neg hr, smul_smul, pow_add, ExteriorRows.sign]

omit [IsEmpty Γ.O] in
/-- The degree through the coefficients of the monomials. -/
theorem mem_degree_iff (h : IsWebOfGraph W Γ φ ν) (j : ℤ) (x : Space Γ k) :
    x ∈ degree Γ k j ↔ ∀ S : Finset (Fin W.numRows), (h.generators k).ExteriorAlgebra.repr x S ∈
      coefficientsDegree Γ k (j - ∑ r ∈ S, MOYGraph.gradedHomology.shift Γ (h.rowEquiv r)) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, c, hc, rfl⟩ := hx
      intro S
      rcases h.prod_basisVector k l with h0 | ⟨T, hT, m, hm⟩
      · rw [h0, smul_zero, map_zero]
        exact zero_mem _
      · rw [hm, smul_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_apply]
        split_ifs with hS
        · subst hS
          rw [hT]
          rcases neg_one_pow_eq_or (Coefficients Γ k) m with h1 | h1 <;> rw [h1]
          · rwa [mul_one]
          · rw [mul_neg_one]
            exact neg_mem hc
        · exact zero_mem _
    | zero => exact fun S => by rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => exact fun S => by rw [map_add]; exact add_mem (hx S) (hy S)
    | smul c x _ hx =>
      intro S
      rw [← algebraMap_smul (Coefficients Γ k) c x, map_smul, Finsupp.smul_apply, algebraMap_smul]
      exact Submodule.smul_mem _ c (hx S)
  · intro hx
    rw [← (h.generators k).ExteriorAlgebra.sum_repr x]
    refine sum_mem fun S _ => Submodule.subset_span
      ⟨S.sort.map h.rowEquiv, (h.generators k).ExteriorAlgebra.repr x S, ?_, ?_⟩
    · convert hx S using 2
      rw [List.map_map, ← List.sum_toFinset _ (S.sort_nodup _), Finset.sort_toFinset]
      rfl
    · rw [ExteriorRows.monomial_eq_prod, List.map_map]
      simp only [generators_apply]
      rfl

/-- The coefficients of the monomials. -/
theorem repr_toSpace (h : IsWebOfGraph W Γ φ ν) (x : W.Space k) (S : Finset (Fin W.numRows)) :
    (h.generators k).ExteriorAlgebra.repr (h.toSpace k x) S = h.toCoefficients k (x S) := by
  simp [toSpace]

/-- **The bigradings agree** up to the shift of the web. -/
theorem toSpace_mem_iff (h : IsWebOfGraph W Γ φ ν) (ε : ZMod 2) (j : ℤ) (x : W.Space k) :
    h.toSpace k x ∈ (CliffordAlgebra.evenOdd 0 ε).restrictScalars k ⊓ degree Γ k j ↔
      x ∈ W.piece k n ε (j + W.shift) := by
  have hshift : ∀ S : Finset (Fin W.numRows), j + W.shift - W.genDegree n S =
      j - ∑ r ∈ S, MOYGraph.gradedHomology.shift Γ (h.rowEquiv r) := fun S => by
    rw [MarkedWeb.genDegree, add_comm j, add_sub_add_left_eq_sub]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    show 2 * (((W.row r).2 : ℕ) + 1 : ℤ) - n - 1 = 2 * (((W.row r).2 : ℕ) : ℤ) + 1 - n
    ring
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem,
    ExteriorRows.mem_evenOdd_iff (h.generators k), h.mem_degree_iff k]
  simp only [repr_toSpace, toCoefficients_mem_iff, ← hshift]
  refine ⟨fun hx S => ⟨fun hS => ?_, hx.2 S⟩, fun hx => ⟨fun S hS => ?_, fun S => (hx S).2⟩⟩
  · exact (h.bijective_toCoefficients k).1 ((hx.1 S hS).trans (map_zero _).symm)
  · rw [(hx S).1 hS, map_zero]

omit [IsEmpty Γ.O] [IsEmpty B] in
/-- The elementary symmetric polynomials at a vertex are homogeneous. -/
theorem isWeightedHomogeneous_esymmVertex (v : Γ.V) (b : Bool) (j : ℕ) :
    IsWeightedHomogeneous (fun _ => (2 : ℤ)) (esymmVertex Γ k v b j).1 (2 * j) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun t ht => ?_
  convert IsWeightedHomogeneous.prod t (fun x => (X x : MvPolynomial _ k)) (fun _ => 2)
    (fun x _ => isWeightedHomogeneous_X k (fun _ => (2 : ℤ)) x) using 1
  rw [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2, nsmul_eq_mul, mul_comm]

omit [IsEmpty Γ.O] [IsEmpty B] in
/-- The power sum of the edges that leave or enter a vertex, through their elementary symmetric
polynomials. -/
theorem aeval_esymmVertex {v : Γ.V} {b : Bool} {m : ℕ}
    (hm : (Finset.univ.filter fun x => MOYGraph.vertexDuplex.isOut Γ v x = b).card = m) :
    (aeval (fun i : Fin m => esymmVertex Γ k v b (i + 1)) (powerSumInElementary k m n)).1 =
      ∑ x with MOYGraph.vertexDuplex.isOut Γ v x = b, X x ^ (n + 1) := by
  classical
  let s := Finset.univ.filter fun x => MOYGraph.vertexDuplex.isOut Γ v x = b
  let e := s.equivFinOfCardEq hm
  have h := aeval_powerSumInElementary_of_roots k n fun l : Fin m => (X (e.symm l).1 :
    MvPolynomial (Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1)) k)
  rw [← Subalgebra.coe_val, ← AlgHom.comp_apply, comp_aeval]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 2
    funext i
    show MOYGraph.vertexDuplex.esymmOf k (MOYGraph.vertexDuplex.isOut Γ v) b (i + 1) = _
    rw [MOYGraph.vertexDuplex.esymmOf, ← ElementarySyzygy.coeff_prod_lin]
    congr 1
    rw [← Finset.prod_coe_sort]
    exact (e.symm.prod_comp fun x : s => ElementarySyzygy.lin (k := k) x.1).symm
  · exact (e.symm.sum_comp fun x : s => (X x.1 : MvPolynomial _ k) ^ (n + 1)).trans
      (Finset.sum_coe_sort s fun x => X x ^ (n + 1))

omit [IsEmpty Γ.O] in
/-- The telescoping quotients are a choice of the first entries. -/
theorem isChoice_telescopingChoice (h : IsWebOfGraph W Γ φ ν) :
    IsChoice (telescopingChoice Γ k) := by
  intro v
  obtain ⟨v, rfl⟩ := ν.surjective v
  constructor
  · intro i
    show IsWeightedHomogeneous (fun _ => (2 : ℤ)) (telescopingChoice Γ k (ν v) i).1 _
    rw [← Subalgebra.coe_val, telescopingChoice, map_telescopingQuotient]
    convert isWeightedHomogeneous_telescopingQuotient
      (isWeightedHomogeneous_powerSumInElementary k _ n)
      (fun i => by simpa using isWeightedHomogeneous_esymmVertex k (ν v) true (i + 1))
      (fun i => by simpa using isWeightedHomogeneous_esymmVertex k (ν v) false (i + 1)) i using 1
    · rfl
    · ring
  · have hlen := h.length_eq v
    have hb : ((W.outs v).map W.colour).sum = ((W.ins v).map W.colour).sum := W.balanced v
    have h1 := (h.card_isOut (b := true) (nodup_outs W v) (h.src v)).trans hlen.symm
    have h2 := (h.card_isOut (b := false) (nodup_ins W v) (h.tgt v)).trans (hb.symm.trans hlen.symm)
    refine (sum_telescopingQuotient_mul_eq _ _ _).trans (Subtype.ext ?_)
    rw [AddSubgroupClass.coe_sub, aeval_esymmVertex k h1, aeval_esymmVertex k h2]
    rfl

/-- **The homology of the web is that of the graph**: the homology `H(Γ)` in the `ℤ/2`-degree `ε`
and the `ℤ`-degree `j` is the quotient of the cycles of the web of parity `ε` and of degree `j`,
shifted by the shift of the web, by the boundaries among them. -/
theorem exists_surjective_gradedHomology (h : IsWebOfGraph W Γ φ ν) (ε : ZMod 2) (j : ℤ) :
    ∃ q : ↥((W.piece k n ε (j + W.shift) : Submodule k (W.Space k)) ⊓
        LinearMap.ker ((W.differential k n (A := MvPolynomial W.Var k)).restrictScalars k)) →ₗ[k]
        Γ.gradedHomology k ⟨telescopingChoice Γ k, h.isChoice_telescopingChoice k⟩ ε j,
      Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y, W.differential k n y = x.1 := by
  have hd := h.toSpace_differential k
  let e : ↥((W.piece k n ε (j + W.shift) : Submodule k (W.Space k)) ⊓
      LinearMap.ker ((W.differential k n (A := MvPolynomial W.Var k)).restrictScalars k)) →ₗ[k]
      ↥(cycles (telescopingChoice Γ k) ε j) :=
    ((h.toSpace k).toLinearMap.comp (Submodule.subtype _)).codRestrict _ fun x =>
      ⟨(h.toSpace_mem_iff k ε j x.1).2 x.2.1, LinearMap.mem_ker.2 ((hd x.1).symm.trans
        ((congrArg _ (LinearMap.mem_ker.1 x.2.2)).trans (map_zero _)))⟩
  refine ⟨(Submodule.mkQ _).comp e, (Submodule.mkQ_surjective _).comp fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := (h.toSpace k).surjective y.1
    have hy := y.2
    rw [← hx] at hy
    exact ⟨⟨x, (h.toSpace_mem_iff k ε j x).1 hy.1, LinearMap.mem_ker.2 ((h.toSpace k).injective
      ((hd x).trans ((LinearMap.mem_ker.1 hy.2).trans (map_zero _).symm)))⟩, Subtype.ext hx⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := (h.toSpace k).surjective z
      exact ⟨z, (h.toSpace k).injective ((hd z).trans hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨h.toSpace k z, (hd z).symm.trans (congrArg _ hz)⟩

end IsWebOfGraph

/-! ### The digon -/

/-- The digon: a segment of colour `2` that splits into two segments of colour `1`, which merge
again. -/
def digonWeb : MarkedWeb Empty Empty.elim where
  Inner := Fin 3
  colInner := ![2, 1, 1]
  numVertices := 2
  outs := ![[Sum.inr 0], [Sum.inr 1, Sum.inr 2]]
  ins := ![[Sum.inr 1, Sum.inr 2], [Sum.inr 0]]
  outs_ne_nil := by decide
  ins_ne_nil := by decide
  balanced := by decide
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem := fun s => by fin_cases s <;> simp
  boundary_mem := fun b => b.elim

/-- The digon is the digon graph of Khovanov and Rozansky. -/
theorem isWebOfGraph_digon (n : ℕ) (hn : 3 ≤ n) :
    IsWebOfGraph digonWeb (MOYGraph.digon n hn) (Equiv.refl (Fin 3)) (Equiv.refl (Fin 2)) where
  label := fun _ => rfl
  src := fun (v : Fin 2) (s : Fin 3) => by
    change (Sum.inr s : Empty ⊕ Fin 3) ∈ (![[Sum.inr 0], [Sum.inr 1, Sum.inr 2]] : Fin 2 → _) v ↔
      (![0, 1, 1] : Fin 3 → Fin 2) s = v
    fin_cases v <;> fin_cases s <;> simp
  tgt := fun (v : Fin 2) (s : Fin 3) => by
    change (Sum.inr s : Empty ⊕ Fin 3) ∈ (![[Sum.inr 1, Sum.inr 2], [Sum.inr 0]] : Fin 2 → _) v ↔
      (![1, 0, 0] : Fin 3 → Fin 2) s = v
    fin_cases v <;> fin_cases s <;> simp

end FurtherTheory
