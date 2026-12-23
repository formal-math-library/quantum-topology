/-
Maps of segments between marked webs that keep the vertices.
-/
import Canon.Lemmas.FoamCategories.Comparison.GradedHomology

/-!
# Webs with the same vertices up to marks

A map of the segments of a web to those of another with the same boundary renames the variables.
If at each vertex the segments of positive colour that leave and those that enter go, up to marks,
to those of a vertex of the other web, or to the same segments, it gives a map of the modules over
the ring of the boundary.  If there are such maps both ways and going back and forth only moves
segments along marks, the modules are isomorphic and the homologies of the factorizations agree,
with degrees moved by the difference of the shifts.

* `FoamCat.MarkedWeb.SegmentMap`: the maps of segments.
* `FoamCat.MarkedWeb.SegmentMap.quotMap`: the maps of modules.
* `FoamCat.MarkedWeb.SegmentEquiv`: maps both ways.
* `FoamCat.MarkedWeb.SegmentEquiv.quotEquiv`: **the isomorphism of modules**.
* `FoamCat.MarkedWeb.SegmentEquiv.homologyEquiv`: **the isomorphism of homologies**.
-/

noncomputable section

namespace FoamCat.MarkedWeb

open MvPolynomial

variable {B : Type} {col : B → ℕ} (W W' : MarkedWeb B col)

/-- The segments of positive colour of a list. -/
def live (l : List (B ⊕ W.Inner)) : List (B ⊕ W.Inner) :=
  l.filter fun s => W.colour s ≠ 0

/-- Two segments that are the only ones of positive colour at a mark, on either side of it. -/
def Straight (s t : B ⊕ W.Inner) : Prop :=
  ∃ v, W.live (W.outs v) = [s] ∧ W.live (W.ins v) = [t]

/-- Two lists of segments agree up to their order and marks. -/
def JoinedLists (l l' : List (B ⊕ W.Inner)) : Prop :=
  ∃ m, l.Perm m ∧ List.Forall₂ (Relation.EqvGen W.Straight) m l'

/-- A map of the segments that keeps the boundary and the positive colours and takes each vertex
to a vertex or to nothing. -/
structure SegmentMap where
  /-- The image of a segment. -/
  seg : B ⊕ W.Inner → B ⊕ W'.Inner
  /-- The boundary stays. -/
  seg_inl : ∀ b, seg (Sum.inl b) = Sum.inl b
  /-- Positive colours stay. -/
  colour_seg : ∀ s, W.colour s ≠ 0 → W'.colour (seg s) = W.colour s
  /-- A vertex goes to a vertex or its two sides go to the same segments. -/
  vertex : ∀ v, W'.JoinedLists ((W.live (W.outs v)).map seg) ((W.live (W.ins v)).map seg) ∨
    ∃ v', W'.JoinedLists ((W.live (W.outs v)).map seg) (W'.live (W'.outs v')) ∧
      W'.JoinedLists ((W.live (W.ins v)).map seg) (W'.live (W'.ins v'))

variable {W W'} {k : Type} [CommRing k]

/-- Segments of colour zero do not change the union. -/
theorem unionPoly_live (l : List (B ⊕ W.Inner)) :
    W.unionPoly k (W.live l) = W.unionPoly k l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [live, List.filter_cons]
    by_cases h : W.colour s = 0
    · have : IsEmpty (Fin (W.colour s)) := by rw [h]; infer_instance
      have h1 : segmentPoly W.colour k s = 1 := by simp [segmentPoly]
      rw [if_neg (by simp [h])]
      simpa [unionPoly, h1, live] using ih
    · rw [if_pos (by simp [h])]
      simp only [unionPoly, List.map_cons, List.prod_cons]
      exact congrArg _ ih

/-- The union does not see the order. -/
theorem unionPoly_perm {l l' : List (B ⊕ W.Inner)} (h : l.Perm l') :
    W.unionPoly k l = W.unionPoly k l' :=
  (h.map _).prod_eq

/-- A member of the live segments has positive colour. -/
theorem colour_ne_zero_of_mem_live {l : List (B ⊕ W.Inner)} {s : B ⊕ W.Inner}
    (h : s ∈ W.live l) : W.colour s ≠ 0 := by
  simpa [live] using (List.mem_filter.1 h).2

namespace Straight

variable {s t : B ⊕ W.Inner} (h : W.Straight s t)
include h

/-- The two sides of a mark have one colour. -/
theorem colour_eq : W.colour s = W.colour t := by
  obtain ⟨v, ho, hi⟩ := h
  have e : ∀ l : List (B ⊕ W.Inner), ((W.live l).map W.colour).sum = (l.map W.colour).sum :=
    fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [live, List.filter_cons]
        by_cases ha : W.colour a = 0
        · simpa [ha, live] using ih
        · simpa [ha, live] using ih
  have b := W.balanced v
  change ((W.outs v).map W.colour).sum = ((W.ins v).map W.colour).sum at b
  have b' := (e (W.outs v)).trans (b.trans (e (W.ins v)).symm)
  rw [ho, hi] at b'
  simpa using b'

/-- The variables on the two sides of a mark agree modulo the rows. -/
theorem sub_mem (i : Fin (W.colour s)) (j : Fin (W.colour t)) (hij : (i : ℕ) = j) :
    X ⟨s, i⟩ - X ⟨t, j⟩ ∈ Ideal.span (Set.range (W.rowRight k)) := by
  have hc := h.colour_eq
  obtain ⟨v, ho, hi⟩ := h
  let π := Ideal.Quotient.mk (Ideal.span (Set.range (W.rowRight k)))
  have key := (W.map_rowRight_eq_zero_iff k π).1
    (fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)) v
  rw [← unionPoly_live (W.outs v), ← unionPoly_live (W.ins v), ho, hi, unionPoly_singleton,
    unionPoly_singleton] at key
  have key' := congrArg (fun P => Polynomial.coeff P ((i : ℕ) + 1)) key
  simp only [Polynomial.coeff_map, coeff_succ_segmentPoly, i.isLt, dif_pos,
    show (i : ℕ) < W.colour t from hc ▸ i.isLt] at key'
  rw [show j = (⟨i, hc ▸ i.isLt⟩ : Fin (W.colour t)) from Fin.ext hij.symm]
  exact Ideal.Quotient.eq.1 key'

end Straight

/-- Segments joined by marks have one colour, and their variables agree modulo the rows. -/
theorem sub_mem_of_eqvGen {s t : B ⊕ W.Inner} (h : Relation.EqvGen W.Straight s t) :
    W.colour s = W.colour t ∧ ∀ (i : Fin (W.colour s)) (j : Fin (W.colour t)), (i : ℕ) = j →
      X ⟨s, i⟩ - X ⟨t, j⟩ ∈ Ideal.span (Set.range (W.rowRight k)) := by
  induction h with
  | rel s t h => exact ⟨h.colour_eq, fun i j => h.sub_mem i j⟩
  | refl s =>
    refine ⟨rfl, fun i j hij => ?_⟩
    rw [Fin.ext hij, sub_self]
    exact Submodule.zero_mem _
  | symm s t _ ih =>
    refine ⟨ih.1.symm, fun i j hij => ?_⟩
    rw [← neg_sub]
    exact neg_mem (ih.2 j i hij.symm)
  | trans s t u _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun i j hij => ?_⟩
    rw [← sub_add_sub_cancel _ (X ⟨t, ⟨i, ih₁.1 ▸ i.isLt⟩⟩) _]
    exact add_mem (ih₁.2 i ⟨i, _⟩ rfl) (ih₂.2 _ j hij)

/-- Lists that agree up to their order and marks have one union modulo the rows. -/
theorem JoinedLists.map_unionPoly {l l' : List (B ⊕ W.Inner)} (h : W.JoinedLists l l') :
    (W.unionPoly k l).map (Ideal.Quotient.mk (Ideal.span (Set.range (W.rowRight k)))) =
      (W.unionPoly k l').map (Ideal.Quotient.mk (Ideal.span (Set.range (W.rowRight k)))) := by
  obtain ⟨m, hp, hm⟩ := h
  rw [unionPoly_perm hp]
  clear hp
  induction hm with
  | nil => rfl
  | @cons s t m l' hst _ ih =>
    simp only [unionPoly, List.map_cons, List.prod_cons, Polynomial.map_mul] at ih ⊢
    refine congrArg₂ (· * ·) ?_ ih
    obtain ⟨hc, hj⟩ := sub_mem_of_eqvGen (k := k) hst
    refine map_segmentPoly _ s ?_ ?_ fun i => ?_
    · rw [Polynomial.coeff_map, coeff_zero_segmentPoly, map_one]
    · exact (Polynomial.natDegree_map_le).trans
        ((natDegree_segmentPoly_le _ _ _).trans hc.ge)
    · rw [Polynomial.coeff_map, coeff_succ_segmentPoly, dif_pos (i.isLt.trans_eq hc)]
      exact Ideal.Quotient.eq.2 (hj i _ rfl)

namespace SegmentMap

variable (f : SegmentMap W W')

/-- The map of variables. -/
def varMap (v : W.Var) : W'.Var :=
  ⟨f.seg v.1, Fin.cast (f.colour_seg v.1 fun h => by
    have := v.2.isLt
    omega).symm v.2⟩

variable (k) in
/-- The map of polynomials. -/
def polyMap : MvPolynomial W.Var k →ₐ[k] MvPolynomial W'.Var k :=
  rename f.varMap

/-- The boundary stays. -/
theorem polyMap_boundaryInclusion (p : MvPolynomial W.BoundaryVar k) :
    f.polyMap k (W.boundaryInclusion k p) = W'.boundaryInclusion k p := by
  rw [polyMap, boundaryInclusion, rename_rename]
  exact congrArg (fun g => rename g p)
    (funext fun v => Sigma.ext (f.seg_inl v.1)
      ((Fin.heq_ext_iff (congrArg W'.colour (f.seg_inl v.1))).2 rfl))

/-- The generating polynomial of a union goes to that of the images. -/
theorem map_unionPoly (l : List (B ⊕ W.Inner)) :
    (W.unionPoly k l).map (f.polyMap k).toRingHom =
      W'.unionPoly k ((W.live l).map f.seg) := by
  rw [← unionPoly_live, unionPoly, unionPoly, Polynomial.map_list_prod, List.map_map,
    List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
  have hc := f.colour_seg s (colour_ne_zero_of_mem_live hs)
  refine map_segmentPoly _ s (coeff_zero_segmentPoly _ _ _) ?_ fun i => ?_
  · exact (natDegree_segmentPoly_le _ _ _).trans hc.le
  · rw [Function.comp_apply, coeff_succ_segmentPoly, dif_pos (i.isLt.trans_eq hc.symm)]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyMap, rename_X, varMap]
    rfl

/-- The rows go to the ideal of the rows. -/
theorem polyMap_mem {p : MvPolynomial W.Var k}
    (hp : p ∈ Ideal.span (Set.range (W.rowRight k))) :
    f.polyMap k p ∈ Ideal.span (Set.range (W'.rowRight k)) := by
  let π := Ideal.Quotient.mk (Ideal.span (Set.range (W'.rowRight k)))
  have h' := (W'.map_rowRight_eq_zero_iff k π).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have h := (W.map_rowRight_eq_zero_iff k (π.comp (f.polyMap k).toRingHom)).2 fun v => by
    rw [← Polynomial.map_map, ← Polynomial.map_map, map_unionPoly, map_unionPoly]
    rcases f.vertex v with e | ⟨v', ho, hi⟩
    · exact e.map_unionPoly
    · rw [ho.map_unionPoly, hi.map_unionPoly, unionPoly_live, unionPoly_live, h']
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact h r
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]

/-- The degrees stay. -/
theorem isWeightedHomogeneous_polyMap {p : MvPolynomial W.Var k} {j : ℤ}
    (hp : IsWeightedHomogeneous varDegree p j) :
    IsWeightedHomogeneous varDegree (f.polyMap k p) j := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ p d hd
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun v _ => rfl

end SegmentMap

variable (W W') in
/-- Maps of segments both ways that only move segments along marks. -/
structure SegmentEquiv where
  /-- The map forwards. -/
  toMap : SegmentMap W W'
  /-- The map backwards. -/
  invMap : SegmentMap W' W
  /-- There and back. -/
  left_joined : ∀ s, W.colour s ≠ 0 → Relation.EqvGen W.Straight s (invMap.seg (toMap.seg s))
  /-- Back and there. -/
  right_joined : ∀ s, W'.colour s ≠ 0 →
    Relation.EqvGen W'.Straight s (toMap.seg (invMap.seg s))

/-- The equivalence backwards. -/
def SegmentEquiv.symm (e : SegmentEquiv W W') : SegmentEquiv W' W :=
  ⟨e.invMap, e.toMap, e.right_joined, e.left_joined⟩

/-- Going back and forth is the identity modulo the rows. -/
theorem SegmentEquiv.polyMap_sub_mem (e : SegmentEquiv W W') (p : MvPolynomial W.Var k) :
    e.invMap.polyMap k (e.toMap.polyMap k p) - p ∈
      Ideal.span (Set.range (W.rowRight k)) := by
  let π := Ideal.Quotient.mkₐ k (Ideal.span (Set.range (W.rowRight k)))
  have h : (π.comp (e.invMap.polyMap k)).comp (e.toMap.polyMap k) = π := by
    refine algHom_ext fun v => ?_
    obtain ⟨s, i⟩ := v
    obtain ⟨-, hj⟩ := sub_mem_of_eqvGen (k := k)
      (e.left_joined s fun h0 => by have := i.isLt; omega)
    simp only [AlgHom.comp_apply, SegmentMap.polyMap, rename_X, π, Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.2 (hj i _ rfl)).symm
  refine Ideal.Quotient.eq.1 ?_
  exact AlgHom.congr_fun h p

section Stabilisation

variable {k : Type} [Field k] {N : ℕ} {w : MvPolynomial (Σ b, Fin (col b)) k}
  {hexact : Koszul.IsExact (W.rowRight k)}
  {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}
  {hexact' : Koszul.IsExact (W'.rowRight k)}
  {hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w}

/-- **The map of modules of a map of segments.** -/
def SegmentMap.quotMap (f : SegmentMap W W') :
    (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot :=
  Submodule.mapQ _ _
    { toFun := fun P => (show (W'.stabilisation N w hexact' hW').P from f.polyMap k P)
      map_add' := fun P Q => map_add (f.polyMap k) P Q
      map_smul' := fun r P => by
        refine (map_mul (f.polyMap k) (W.boundaryInclusion k r) _).trans ?_
        rw [f.polyMap_boundaryInclusion]
        rfl }
    fun _ hp => f.polyMap_mem hp

/-- The map on a class. -/
theorem SegmentMap.quotMap_mk (f : SegmentMap W W') (P : MvPolynomial W.Var k) :
    (f.quotMap : (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot)
        (Submodule.Quotient.mk (show (W.stabilisation N w hexact hW).P from P)) =
      Submodule.Quotient.mk (show (W'.stabilisation N w hexact' hW').P from f.polyMap k P) :=
  rfl

/-- The maps back and forth are inverse. -/
theorem SegmentEquiv.quotMap_quotMap (e : SegmentEquiv W W')
    (q : (W.stabilisation N w hexact hW).Quot) :
    e.invMap.quotMap
        ((e.toMap.quotMap : _ →ₗ[MvPolynomial W.BoundaryVar k]
          (W'.stabilisation N w hexact' hW').Quot) q) = q := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (Submodule.Quotient.eq _).2 (e.polyMap_sub_mem P)

/-- **Webs with the same vertices up to marks have isomorphic modules.** -/
def SegmentEquiv.quotEquiv (e : SegmentEquiv W W') :
    (W.stabilisation N w hexact hW).Quot ≃ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot :=
  LinearEquiv.ofLinearMap e.toMap.quotMap e.invMap.quotMap
    (LinearMap.ext fun q => e.symm.quotMap_quotMap q)
    (LinearMap.ext fun q => e.quotMap_quotMap q)

/-- **They have isomorphic homologies.** -/
def SegmentEquiv.homologyEquiv (e : SegmentEquiv W W') (J : Ideal (MvPolynomial W.BoundaryVar k)) :
    (W.stabilisation N w hexact hW).homology J ≃ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').homology J :=
  LinearEquiv.ofLinearMap (Koszul.Stabilisation.homologyMap J e.quotEquiv.toLinearMap)
    (Koszul.Stabilisation.homologyMap J e.quotEquiv.symm.toLinearMap)
    (by rw [← Koszul.Stabilisation.homologyMap_comp, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self]; exact Koszul.Stabilisation.homologyMap_id J)
    (by rw [← Koszul.Stabilisation.homologyMap_comp, LinearEquiv.comp_coe,
      LinearEquiv.self_trans_symm]; exact Koszul.Stabilisation.homologyMap_id J)

/-- A map of segments moves the degrees of classes by the difference of the shifts. -/
theorem SegmentMap.homologyMap_quotMap_mem_homologyPiece (f : SegmentMap W W')
    {J : Ideal (MvPolynomial W.BoundaryVar k)} {ε : ZMod 2} {j : ℤ}
    {q : (W.stabilisation N w hexact hW).homology J}
    (hq : q ∈ W.homologyPiece N w hexact hW J ε j) :
    Koszul.Stabilisation.homologyMap J (f.quotMap : _ →ₗ[MvPolynomial W.BoundaryVar k]
        (W'.stabilisation N w hexact' hW').Quot) q ∈
      W'.homologyPiece N w hexact' hW' J ε (j + (W'.shift - W.shift)) := by
  obtain ⟨g, G, hg, hG, hGg⟩ := exists_isLift_isMorphism
    (f.quotMap : (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot) (W'.shift - W.shift) fun P i hP =>
    ⟨f.polyMap k P, by
      have := f.isWeightedHomogeneous_polyMap hP
      rwa [show i + (W'.shift - W.shift) - W'.shift = i - W.shift by ring], f.quotMap_mk P⟩
  exact homologyMap_mem_homologyPiece hg hG hGg hq

end Stabilisation

end FoamCat.MarkedWeb

end
