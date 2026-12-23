import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.LineGauge
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Sites
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndLines

/-!
# States on the lines of a bordism

In a decorated bordism without points the indices at the ends of edges of lines may be chosen to
agree where two edges meet.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {M N : DefectObj (trivialRTData k)} {W : Prebordism M N}

/-- The tail and the head of an edge of a line. -/
def lineEnd {K : StratifiedComplex (trivialRTLabel k) 0} (e : LineCell K) : Fin 2 → ℕ :=
  ![tail e, head e]

theorem lineEnd_mem {K : StratifiedComplex (trivialRTLabel k) 0} (e : LineCell K) (s : Fin 2) :
    lineEnd e s ∈ e.cell := by
  fin_cases s
  · exact tail_mem e
  · exact head_mem e

theorem exists_lineEnd_eq {K : StratifiedComplex (trivialRTLabel k) 0} (e : LineCell K) {v : ℕ}
    (hv : v ∈ e.cell) : ∃ s, lineEnd e s = v := by
  rcases eq_head_or_tail e hv with h | h
  · exact ⟨1, h.symm⟩
  · exact ⟨0, h.symm⟩

variable (W) in
/-- Indices at the ends of edges of lines that agree where edges meet and with the ends. -/
def IsLineState (cin : ObjectColouring M.complex) (cout : ObjectColouring N.complex)
    (x : ∀ e : LineCell W.complex, Fin 2 → Fin e.label.rank) : Prop :=
  (∀ e e' s s', lineEnd e s = lineEnd e' s' → (x e s : ℕ) = x e' s') ∧
    (∀ e s (p : LineCell M.complex), p.cell.image W.inMap = {lineEnd e s} →
      (x e s : ℕ) = cin.2 p) ∧
    ∀ e s (p : LineCell N.complex), p.cell.image W.outMap = {lineEnd e s} → (x e s : ℕ) = cout.2 p

variable (hW : W.IsDecorated) (c : GraphChoices W.complex)

/-- The place at which an end of an edge is contracted. -/
def lineSite (e : LineCell W.complex) (s : Fin 2) :
    ContractionSite W.inMap W.outMap c.pointIso M.complex N.complex :=
  (Equiv.ofBijective _ (hW.isContractedOnce c)).symm ⟨e, lineEnd e s, lineEnd_mem e s⟩

theorem siteIncidence_lineSite (e : LineCell W.complex) (s : Fin 2) :
    siteIncidence W.inMap W.outMap (lineSite hW c e s) = ⟨e, lineEnd e s, lineEnd_mem e s⟩ :=
  (Equiv.ofBijective _ (hW.isContractedOnce c)).apply_symm_apply _

include hW in
/-- A vertex on an edge of a line has the label of the edge if it is on a line. -/
theorem label_eq_of_mem {e : LineCell W.complex} {v : ℕ} (hv : v ∈ e.cell) {x : LineMultimodule k}
    (hx : W.complex.label {v} = some ⟨1, x⟩) : x = e.label := by
  rcases hW.frontier e.label_eq (singleton_subset_iff.2 hv) hx with h | h
  · exact eq_of_heq (Sigma.ext_iff.1 h).2
  · exact absurd h (lt_irrefl _)

/-- The contraction site of an end of an edge at a vertex inside a line. -/
theorem lineSite_eq (z : LineVertex W.complex M.complex N.complex W.inMap W.outMap)
    (e : LineCell W.complex) (s : Fin 2) (h : lineEnd e s = z.1.1) :
    lineSite hW c e s = .inl ⟨z, e, h ▸ lineEnd_mem e s⟩ := by
  refine (hW.isContractedOnce c).1 ((siteIncidence_lineSite hW c e s).trans ?_)
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

theorem lineSite_eq_in (q : LineCell M.complex) (e : LineCell W.complex) (s : Fin 2)
    (h : q.cell.image W.inMap = {lineEnd e s}) :
    lineSite hW c e s = .inr (.inr (.inl ⟨(q, ⟨e, lineEnd e s, lineEnd_mem e s⟩), h⟩)) :=
  (hW.isContractedOnce c).1 (siteIncidence_lineSite hW c e s)

theorem lineSite_eq_out (q : LineCell N.complex) (e : LineCell W.complex) (s : Fin 2)
    (h : q.cell.image W.outMap = {lineEnd e s}) :
    lineSite hW c e s = .inr (.inr (.inr ⟨(q, ⟨e, lineEnd e s, lineEnd_mem e s⟩), h⟩)) :=
  (hW.isContractedOnce c).1 (siteIncidence_lineSite hW c e s)

include hW in
/-- There is an edge at every vertex inside a line. -/
theorem exists_lineEnd (z : LineVertex W.complex M.complex N.complex W.inMap W.outMap) :
    ∃ (e : LineCell W.complex) (s : Fin 2), lineEnd e s = z.1.1 := by
  obtain ⟨e, -, he, -⟩ := hW.hasFacets.exists_line_edges z.2.1 fun h =>
    h.elim z.2.2.1 z.2.2.2
  exact ⟨e, exists_lineEnd_eq e he⟩

variable [IsEmpty (PointVertex W.complex)] (cin : ObjectColouring M.complex)
  (cout : ObjectColouring N.complex)

include hW in
theorem siteIndex_lt (Y : ∀ z : LineVertex W.complex M.complex N.complex W.inMap W.outMap,
      Fin z.1.2.rank) (Y' : ∀ z : PointVertex W.complex, PointColouring z.1.2.sphere)
    (e : LineCell W.complex) {v : ℕ} (hv : v ∈ e.cell)
    (p : ContractionSite W.inMap W.outMap c.pointIso M.complex N.complex)
    (hp : siteIncidence W.inMap W.outMap p = ⟨e, v, hv⟩) :
    siteIndex W.inMap W.outMap cin cout Y Y' p < e.label.rank := by
  have hend : ∀ {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ},
      (∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s) →
      ∀ q : LineCell O.complex, q.cell.image f = {v} → q.label = e.label := fun hf q hq =>
    label_eq_of_mem hW hv (hq ▸ (hf _ q.mem_faces).trans q.label_eq)
  rcases p with ⟨z, e', he'⟩ | ⟨z, -⟩ | ⟨⟨q, i⟩, hq⟩ | ⟨⟨q, i⟩, hq⟩
  · obtain rfl : e' = e := congrArg Sigma.fst hp
    exact (Y z).isLt.trans_eq (congrArg _ (label_eq_of_mem hW he' z.2.1))
  · exact (IsEmpty.false z).elim
  · obtain rfl : i = ⟨e, v, hv⟩ := hp
    exact (cin.2 q).isLt.trans_eq (congrArg _ (hend hW.label_in q hq))
  · obtain rfl : i = ⟨e, v, hv⟩ := hp
    exact (cout.2 q).isLt.trans_eq (congrArg _ (hend hW.label_out q hq))

/-- The state that indices at the vertices inside lines give. -/
def lineState (Y : ∀ z : LineVertex W.complex M.complex N.complex W.inMap W.outMap,
      Fin z.1.2.rank) (e : LineCell W.complex) (s : Fin 2) : Fin e.label.rank :=
  ⟨siteIndex W.inMap W.outMap cin cout Y isEmptyElim (lineSite hW c e s),
    siteIndex_lt hW c cin cout Y _ e (lineEnd_mem e s) _ (siteIncidence_lineSite hW c e s)⟩

include hW c in
/-- An end of an edge lies in an end of the bordism or at a vertex inside a line. -/
theorem lineEnd_cases (e : LineCell W.complex) (s : Fin 2) :
    (∃ z : LineVertex W.complex M.complex N.complex W.inMap W.outMap, lineEnd e s = z.1.1) ∨
      (∃ q : LineCell M.complex, q.cell.image W.inMap = {lineEnd e s}) ∨
        ∃ q : LineCell N.complex, q.cell.image W.outMap = {lineEnd e s} := by
  have h := siteIncidence_lineSite hW c e s
  generalize lineSite hW c e s = p at h
  rcases p with ⟨z, e', he'⟩ | ⟨z, -⟩ | ⟨⟨q, i⟩, hq⟩ | ⟨⟨q, i⟩, hq⟩
  · exact .inl ⟨z, (congrArg (fun i : Incidence W.complex => i.2.1) h).symm⟩
  · exact (IsEmpty.false z).elim
  · exact .inr (.inl ⟨q, hq.trans (congrArg (fun i : Incidence W.complex => {i.2.1}) h)⟩)
  · exact .inr (.inr ⟨q, hq.trans (congrArg (fun i : Incidence W.complex => {i.2.1}) h)⟩)

/-- The index of a state at a vertex inside a line. -/
theorem lineState_eq (Y : ∀ z : LineVertex W.complex M.complex N.complex W.inMap W.outMap,
      Fin z.1.2.rank) (z) (e : LineCell W.complex) (s : Fin 2) (h : lineEnd e s = z.1.1) :
    (lineState hW c cin cout Y e s : ℕ) = Y z :=
  congrArg (siteIndex W.inMap W.outMap cin cout Y isEmptyElim) (lineSite_eq hW c z e s h)

theorem lineState_eq_in (Y : ∀ z : LineVertex W.complex M.complex N.complex W.inMap W.outMap,
      Fin z.1.2.rank) (q : LineCell M.complex) (e : LineCell W.complex) (s : Fin 2)
    (h : q.cell.image W.inMap = {lineEnd e s}) :
    (lineState hW c cin cout Y e s : ℕ) = cin.2 q :=
  congrArg (siteIndex W.inMap W.outMap cin cout Y isEmptyElim) (lineSite_eq_in hW c q e s h)

theorem lineState_eq_out (Y : ∀ z : LineVertex W.complex M.complex N.complex W.inMap W.outMap,
      Fin z.1.2.rank) (q : LineCell N.complex) (e : LineCell W.complex) (s : Fin 2)
    (h : q.cell.image W.outMap = {lineEnd e s}) :
    (lineState hW c cin cout Y e s : ℕ) = cout.2 q :=
  congrArg (siteIndex W.inMap W.outMap cin cout Y isEmptyElim) (lineSite_eq_out hW c q e s h)

theorem isLineState_lineState (Y : ∀ z : LineVertex W.complex M.complex N.complex W.inMap W.outMap,
      Fin z.1.2.rank) : IsLineState W cin cout (lineState hW c cin cout Y) := by
  refine ⟨fun e e' s s' h => ?_, fun e s p => lineState_eq_in hW c cin cout Y p e s,
    fun e s p => lineState_eq_out hW c cin cout Y p e s⟩
  rcases lineEnd_cases hW c e s with ⟨z, hz⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [lineState_eq hW c cin cout Y z e s hz, lineState_eq hW c cin cout Y z e' s' (h ▸ hz)]
  · rw [lineState_eq_in hW c cin cout Y q e s hq, lineState_eq_in hW c cin cout Y q e' s' (h ▸ hq)]
  · rw [lineState_eq_out hW c cin cout Y q e s hq,
      lineState_eq_out hW c cin cout Y q e' s' (h ▸ hq)]

theorem lineState_bijective : Function.Bijective fun Y =>
    (⟨lineState hW c cin cout Y, isLineState_lineState hW c cin cout Y⟩ :
      {x // IsLineState W cin cout x}) := by
  refine ⟨fun Y Y' h => funext fun z => Fin.ext ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨e, s, hz⟩ := exists_lineEnd hW z
    rw [← lineState_eq hW c cin cout Y z e s hz, ← lineState_eq hW c cin cout Y' z e s hz,
      Subtype.mk.inj h]
  · choose e s hz using exists_lineEnd hW (M := M) (N := N)
    refine ⟨fun z => ⟨x (e z) (s z), ?_⟩, Subtype.ext (funext fun e' => funext fun s' =>
      Fin.ext ?_)⟩
    · exact (x (e z) (s z)).isLt.trans_eq (congrArg _
        (label_eq_of_mem hW (hz z ▸ lineEnd_mem (e z) (s z)) z.2.1).symm)
    · change (lineState hW c cin cout _ e' s' : ℕ) = x e' s'
      rcases lineEnd_cases hW c e' s' with ⟨z, h⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [lineState_eq hW c cin cout _ z e' s' h]
        exact hx.1 _ _ _ _ ((hz z).trans h.symm)
      · rw [lineState_eq_in hW c cin cout _ q e' s' hq, hx.2.1 e' s' q hq]
      · rw [lineState_eq_out hW c cin cout _ q e' s' hq, hx.2.2 e' s' q hq]

include hW in
/-- The sum over the indices at the ends of edges of lines as one over states that agree where edges
meet. -/
theorem sum_edgeFactor_eq_finsum (a : ∀ f : Flag W.complex, Fin f.1.label.rank)
    [Fintype (∀ i : Incidence W.complex, Fin i.1.label.rank)] :
    ∑ x, c.edgeFactor W.inMap W.outMap cin cout a x =
      ∑ᶠ x : {x // IsLineState W cin cout x},
        ∏ᶠ e : LineCell W.complex, c.edgeMatrix a e (x.1 e 1) (x.1 e 0) := by
  classical
  have hf : ∀ (K : StratifiedComplex (trivialRTLabel k) 0)
      (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ),
      Finite (LineCell K) ∧ Finite (LineVertex K M N fi fo) := fun K M N fi fo =>
    ⟨inferInstance, inferInstance⟩
  have := (hf W.complex M.complex N.complex W.inMap W.outMap).1
  have := (hf W.complex M.complex N.complex W.inMap W.outMap).2
  have := Fintype.ofFinite (LineCell W.complex)
  have := Fintype.ofFinite (LineVertex W.complex M.complex N.complex W.inMap W.outMap)
  have := Fintype.ofFinite (PointVertex W.complex)
  have := fun z : PointVertex W.complex => Fintype.ofFinite (PointColouring z.1.2.sphere)
  rw [c.sum_edgeFactor W.inMap W.outMap (hW.isContractedOnce c) cin cout a,
    ← finsum_comp_equiv (Equiv.ofBijective _ (lineState_bijective hW c cin cout)),
    finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun Y _ => ?_
  rw [Fintype.sum_unique, Fintype.prod_empty, one_mul, finprod_eq_prod_of_fintype]
  refine prod_congr rfl fun e _ => ?_
  have hh : GraphChoices.siteIndex W.inMap W.outMap cin cout Y default
      ((Equiv.ofBijective _ (hW.isContractedOnce c)).symm ⟨e, head e, head_mem e⟩) =
      lineState hW c cin cout Y e 1 := rfl
  have ht : GraphChoices.siteIndex W.inMap W.outMap cin cout Y default
      ((Equiv.ofBijective _ (hW.isContractedOnce c)).symm ⟨e, tail e, tail_mem e⟩) =
      lineState hW c cin cout Y e 0 := rfl
  rw [hh, ht]
  rfl

include hW in
/-- The state sum over the indices on flags and the states on the lines. -/
theorem stateSum_eq_finsum :
    c.stateSum W.inMap W.outMap cin cout =
      c.regionWeight M.complex N.complex W.inMap W.outMap *
        ∑ᶠ a : ∀ f : Flag W.complex, Fin f.1.label.rank,
          c.surfaceFactor W.inMap W.outMap cin cout a * ∑ᶠ x : {x // IsLineState W cin cout x},
            ∏ᶠ e : LineCell W.complex, c.edgeMatrix a e (x.1 e 1) (x.1 e 0) := by
  have hf : ∀ K : StratifiedComplex (trivialRTLabel k) 0,
      Finite (∀ f : Flag K, Fin f.1.label.rank) ∧ Finite (∀ i : Incidence K, Fin i.1.label.rank) :=
    fun K => ⟨inferInstance, inferInstance⟩
  have := (hf W.complex).1
  have := (hf W.complex).2
  have := Fintype.ofFinite (∀ f : Flag W.complex, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence W.complex, Fin i.1.label.rank)
  refine (c.stateSum_eq_sum _ _ _ _).trans (congrArg _ ((finsum_eq_sum_of_fintype _).symm.trans
    (finsum_congr fun a => ?_)))
  rw [← sum_edgeFactor_eq_finsum hW c cin cout a, mul_sum]
  exact sum_congr rfl fun x _ => c.summand_eq_mul _ _ _ _ _ _

end DefectTQFT
