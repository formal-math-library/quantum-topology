/-
Unital triples of families of circles on the surface of a diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedData

/-!
# Unital triples of families of circles

Whether a triple of families of circles is unital depends on the three families alone.  So it is a
relation between three families on the surface of a fixed diagram, and the four triples of four
families in general position are related.

## Main definitions

* `FurtherProofs.FloerNaturality.AreFamilies E c`: families of circles that make a multi-diagram.
* `FurtherProofs.FloerNaturality.AreFamilies.multi`: the multi-diagram.
* `FurtherProofs.FloerNaturality.AreUnital δ E c`,
  `FurtherProofs.FloerNaturality.IsUnitalTriple δ E a b c`: unital triples.

## Main results

* `FurtherProofs.FloerNaturality.AreFamilies.isUnitalTriple_iff`: the triples of a block.
* `FurtherProofs.FloerNaturality.AreFamilies.isUnitalTriple_and_iff`: quadruples.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {n N : ℕ} {c : Fin n → Fin E.d → Circle → E.Surface}

/-- Families of circles on the surface of the diagram `E` that make a multi-diagram with its
basepoints: each can serve in a diagram, they cross in pairs and no point is on three of them. -/
structure AreFamilies (E : PointedDiagram) (c : Fin n → Fin E.d → Circle → E.Surface) : Prop where
  /-- There are at least two families. -/
  two_le : 2 ≤ n
  /-- Each family can serve in a diagram. -/
  isDiagramFamily : ∀ i, IsDiagramFamily E (c i)
  /-- The families cross in pairs. -/
  crosses : ∀ i j, i ≠ j → CurveFamily.Crosses (c i) (c j)
  /-- No point is on three of them. -/
  no_triple : ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    circleSet (c i) ∩ circleSet (c j) ∩ circleSet (c l) = ∅

/-- The multi-diagram of the families. -/
abbrev AreFamilies.multi (h : AreFamilies E c) : MultiDiagram n where
  two_le := h.two_le
  genus := E.genus
  k := E.k
  d := E.d
  d_add_one := E.d_add_one
  d_pos := E.d_pos
  Surface := E.Surface
  isOfType := E.isOfType
  curve := c
  w := E.w
  curve_isSmoothEmbedding i := (h.isDiagramFamily i).isSmoothEmbedding
  curve_disjoint i := (h.isDiagramFamily i).disjoint
  transverse := h.crosses
  no_triple_point i j l hij hjl hil m m' m'' := subset_eq_empty (inter_subset_inter
    (inter_subset_inter (subset_iUnion (fun m => range (c i m)) m)
      (subset_iUnion (fun m => range (c j m)) m')) (subset_iUnion (fun m => range (c l m)) m''))
    (h.no_triple i j l hij hjl hil)
  w_injective := E.w_injective
  w_notMem m i := (h.isDiagramFamily i).w_notMem m
  component i := (h.isDiagramFamily i).component

/-- Some of the families. -/
theorem AreFamilies.comp (h : AreFamilies E c) {e : Fin N → Fin n} (he : Injective e)
    (hN : 2 ≤ N) : AreFamilies E (c ∘ e) :=
  ⟨hN, fun i => h.isDiagramFamily (e i), fun _ _ hij => h.crosses _ _ (he.ne hij),
    fun _ _ _ hij hjl hil => h.no_triple _ _ _ (he.ne hij) (he.ne hjl) (he.ne hil)⟩

/-- The pairs of families are admissible when all families together are. -/
theorem AreFamilies.isAdmissible_withCircles (h : AreFamilies E c) (hA : h.multi.IsAdmissible)
    {i j : Fin n} (hij : i ≠ j) : (Isotopy.withCircles (h.isDiagramFamily i) (h.isDiagramFamily j)
      (h.crosses i j hij)).IsAdmissible :=
  hA.pair hij

/-- No point is on three families of a multi-diagram. -/
theorem circleSet_inter_eq_empty (D : MultiDiagram N) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) : circleSet (D.curve i) ∩ circleSet (D.curve j) ∩ circleSet (D.curve l) = ∅ :=
  eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨m', hm'⟩ := mem_iUnion.1 hx'
    obtain ⟨m'', hm''⟩ := mem_iUnion.1 hx''
    exact (D.no_triple_point i j l hij hjl hil m m' m'').le ⟨⟨hm, hm'⟩, hm''⟩

/-- The families of a multi-diagram. -/
theorem areFamilies_curve (D : MultiDiagram N) {i j : Fin N} (hij : i ≠ j) :
    AreFamilies (D.pair i j hij) D.curve :=
  ⟨D.two_le, isDiagramFamily_curve D hij, D.transverse, fun _ _ _ => circleSet_inter_eq_empty D⟩

/-- The circles of the diagram do not matter for families that make a multi-diagram. -/
theorem AreFamilies.of_withCircles {a b : Fin E.d → Circle → E.Surface} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
    (h : AreFamilies (Isotopy.withCircles ha hb hx) c) : AreFamilies E c :=
  ⟨h.two_le, fun i => ⟨(h.isDiagramFamily i).1, (h.isDiagramFamily i).2, (h.isDiagramFamily i).3,
    (h.isDiagramFamily i).4⟩, h.crosses, h.no_triple⟩

/-- Families with the same circles are joined. -/
theorem systemsJoined_of_range_eq (hk : E.k = 1) {a a' : Fin E.d → Circle → E.Surface}
    (ha : IsDiagramFamily E a) (ha' : IsDiagramFamily E a')
    (h : range (range ∘ a') = range (range ∘ a)) : MOV.SystemsJoined (range E.w) a a' :=
  .single ⟨(isDiagramFamily_iff_isSystem hk).1 ha, (isDiagramFamily_iff_isSystem hk).1 ha',
    .inl (((isDiagramFamily_iff_isSystem hk).1 ha).isSmoothCircleIsotopy h)⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {δ : PointedDegree}

/-- The three families of circles on the surface of `E` form a *unital triple*: they make a block,
and for all data and all regular paths at the vertices the product of the highest classes is the
highest class. -/
def AreUnital (δ : PointedDegree) (E : PointedDiagram) (c : Fin 3 → Fin E.d → Circle → E.Surface) :
    Prop :=
  ∃ h : AreFamilies E c, IsBlock h.multi ∧
    ∀ (Δ : MultiAnalyticData h.multi) (P Q R : h.multi.PathOn),
      Δ.IsRegularPath 3 0 1 (by decide) P → Δ.IsRegularPath 3 1 2 (by decide) Q →
        Δ.IsRegularPath 3 0 2 (by decide) R →
          HasUnit (topChains δ) Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
            P Q R

/-- The families `a`, `b`, `c` form a unital triple. -/
abbrev IsUnitalTriple (δ : PointedDegree) (E : PointedDiagram)
    (a b c : Fin E.d → Circle → E.Surface) : Prop :=
  AreUnital δ E ![a, b, c]

/-- The circles of the diagram do not matter for unital triples. -/
theorem AreUnital.of_withCircles {a b : Fin E.d → Circle → E.Surface} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
    {c : Fin 3 → Fin E.d → Circle → E.Surface}
    (h : AreUnital δ (Isotopy.withCircles ha hb hx) c) : AreUnital δ E c :=
  let ⟨h, hB, hu⟩ := h
  ⟨h.of_withCircles, hB, hu⟩

variable (hδ : IsMoveDegree δ) (hδ' : HasProductDegree δ) (h : AreFamilies E c)
  (hB : IsBlock h.multi) {i j l o : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hδ hδ' h hB

/-- **The triples of a block**: one product decides. -/
theorem AreFamilies.isUnitalTriple_iff {Δ : MultiAnalyticData h.multi} {P Q R : h.multi.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hR : Δ.IsRegularPath 3 i l hil R) :
    IsUnitalTriple δ E (c i) (c j) (c l) ↔ HasUnit (topChains δ) Δ hij hjl hil P Q R := by
  have he := injective_vec₃ hij hjl hil
  have hc : ![c i, c j, c l] = c ∘ ![i, j, l] := by
    funext m
    fin_cases m <;> rfl
  have hf := fun {Δ' : MultiAnalyticData (h.multi.face _ he (by norm_num))}
      {P' Q' R' : h.multi.PathOn} => hB.hasUnit_face_iff (a := 0) (b := 1) (c := 2) (Δ' := Δ')
    (P' := P') (Q' := Q') (R' := R') hδ hδ' he (by norm_num) (by decide) (by decide) (by decide)
    hP hQ hR
  rw [IsUnitalTriple, hc]
  constructor
  · rintro ⟨h', -, hu⟩
    have h01 := (isRegularPath_face he (by norm_num) (a := 0) (b := 1) (by decide)).2 hP
    have h12 := (isRegularPath_face he (by norm_num) (a := 1) (b := 2) (by decide)).2 hQ
    have h02 := (isRegularPath_face he (by norm_num) (a := 0) (b := 2) (by decide)).2 hR
    exact (hf h01 h12 h02).1 (hu _ P Q R h01 h12 h02)
  · exact fun hu => ⟨h.comp he (by norm_num), hB.face he (by norm_num),
      fun Δ' P' Q' R' hP' hQ' hR' => (hf hP' hQ' hR').2 hu⟩

omit hij hjl hil in
/-- **The four triples of a quadruple.** -/
theorem AreFamilies.isUnitalTriple_and_iff (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hio : i ≠ o)
    (hjo : j ≠ o) (hlo : l ≠ o) :
    IsUnitalTriple δ E (c i) (c j) (c l) ∧ IsUnitalTriple δ E (c i) (c l) (c o) ↔
      IsUnitalTriple δ E (c j) (c l) (c o) ∧ IsUnitalTriple δ E (c i) (c j) (c o) := by
  obtain ⟨Δ⟩ := h.multi.nonempty_multiAnalyticData
  have hpath : ∀ {a b : Fin n} (hab : a ≠ b), ∃ P, Δ.IsRegularPath 3 a b hab P := by
    intro a b hab
    obtain ⟨P, -, -, hP⟩ := (Δ.pairData a b hab).exists_generic_near_complexStructure
      (Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num) ENNReal.ofNat_ne_top hab)
      Filter.univ_mem
    exact ⟨P, hP⟩
  obtain ⟨P, hP⟩ := hpath hij
  obtain ⟨Q, hQ⟩ := hpath hjl
  obtain ⟨R, hR⟩ := hpath hil
  obtain ⟨A, hA⟩ := hpath hio
  obtain ⟨B, hB'⟩ := hpath hjo
  obtain ⟨C, hC⟩ := hpath hlo
  rw [h.isUnitalTriple_iff hδ hδ' hB hij hjl hil hP hQ hR,
    h.isUnitalTriple_iff hδ hδ' hB hil hlo hio hR hC hA,
    h.isUnitalTriple_iff hδ hδ' hB hjl hlo hjo hQ hC hB',
    h.isUnitalTriple_iff hδ hδ' hB hij hjo hio hP hB' hA]
  exact hB.hasUnit_and_iff (isTopChoice_topChains hδ hδ') Δ hij hjl hil hP hQ hR hA hB' hC

end FurtherProofs.FloerNaturality
