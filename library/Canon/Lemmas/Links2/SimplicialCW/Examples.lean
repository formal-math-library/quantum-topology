/-
Examples of Δ-complexes.
-/
import Canon.Lemmas.Links2.SimplicialCW.CharMap

/-!
# Examples of Δ-complexes

## Main definitions

* `Published2.SimplicialCW.standard n`: the standard simplex with its faces.
* `Published2.SimplicialCW.digon`: the circle made of two vertices and two edges, which is not a
  simplicial complex because the edges have the same end points.
-/

open Set Topology

namespace Published2.SimplicialCW

private theorem map_apply {k n : ℕ} {g : Fin (k + 1) → Fin (n + 1)} (hg : StrictMono g)
    (t : stdSimplex ℝ (Fin (k + 1))) (j : Fin (k + 1)) : stdSimplex.map g t (g j) = t j := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [hg.injective.eq_iff, Finset.filter_eq']

private theorem map_pos_iff {k n : ℕ} {g : Fin (k + 1) → Fin (n + 1)} (hg : StrictMono g)
    {t : stdSimplex ℝ (Fin (k + 1))} (ht : ∀ j, 0 < t j) (i : Fin (n + 1)) :
    0 < stdSimplex.map g t i ↔ i ∈ range g := by
  constructor
  · intro h
    by_contra hi
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_false_of_mem
      fun j _ hj => hi ⟨j, hj⟩, Finset.sum_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨j, rfl⟩
    rw [map_apply hg]
    exact ht j

/-- The standard simplex as a complex: its simplices are its faces, given by the increasing maps
between the vertices. -/
noncomputable def standard (n : ℕ) : DeltaComplexStructure (stdSimplex ℝ (Fin (n + 1))) where
  simplex k := {g : Fin (k + 1) → Fin (n + 1) // StrictMono g}
  charMap k g := ⟨stdSimplex.map g.1, stdSimplex.continuous_map g.1⟩
  injOn_charMap k g t _ t' _ h := stdSimplex.ext (funext fun j => by
    rw [← map_apply g.2 t, ← map_apply g.2 t']
    exact DFunLike.congr_fun h (g.1 j))
  existsUnique_mem s := by
    obtain ⟨k, g, t, hg, ht, rfl⟩ := exists_face s
    refine ⟨⟨k, g, hg⟩, ⟨t, ht, rfl⟩, ?_⟩
    rintro ⟨k', g', hg'⟩ ⟨t', ht', h⟩
    have hr : range g' = range g := Set.ext fun i => by
      rw [← map_pos_iff hg' ht', ← map_pos_iff hg ht]
      exact iff_of_eq (congrArg (fun s : stdSimplex ℝ (Fin (n + 1)) => 0 < s i) h)
    obtain rfl : k' = k := by
      have := congrArg Set.ncard hr
      rw [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hg'.injective,
        Set.ncard_image_of_injective _ hg.injective] at this
      simpa using this
    obtain rfl := (hg'.range_inj hg).1 hr
    rfl
  face_eq k g i := ⟨⟨g.1 ∘ i.succAbove, g.2.comp (Fin.strictMono_succAbove i)⟩,
    fun t => stdSimplex.map_comp_apply _ _ t⟩
  isOpen_iff A := ⟨fun h k g => h.preimage (stdSimplex.continuous_map g.1), fun h => by
    convert h n ⟨id, strictMono_id⟩ using 1
    exact Set.ext fun t => by
      change _ ↔ stdSimplex.map id t ∈ A
      rw [stdSimplex.map_id_apply]⟩

/-- The standard simplex is a simplicial complex. -/
theorem isSimplicial_standard (n : ℕ) : (standard n).IsSimplicial := by
  have hv : ∀ k (g : (standard n).simplex k) i,
      (standard n).charMap k g (stdSimplex.vertex i) = stdSimplex.vertex (g.1 i) :=
    fun k g i => stdSimplex.map_vertex g.1 i
  refine ⟨fun k g i j h => ?_, fun k g g' h => ?_⟩
  · simp only [hv] at h
    exact g.2.injective (stdSimplex.vertex_injective h)
  · simp only [hv] at h
    refine Subtype.ext ((g.2.range_inj g'.2).1 ?_)
    rw [range_comp' stdSimplex.vertex, range_comp' stdSimplex.vertex] at h
    exact stdSimplex.vertex_injective.image_injective h

/-- Two arcs in the plane with the same end points. -/
def Digon : Type := {p : ℝ × ℝ // (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (p.2 = 0 ∨ p.2 = p.1 * (1 - p.1))}

instance : TopologicalSpace Digon := instTopologicalSpaceSubtype

instance : T2Space Digon :=
  inferInstanceAs (T2Space {p : ℝ × ℝ // (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (p.2 = 0 ∨ p.2 = p.1 * (1 - p.1))})

/-- The simplices of the circle with two vertices and two edges. -/
def digonSimplex : ℕ → Type
  | 0 => Bool
  | 1 => Bool
  | _ + 2 => Empty

/-- A vertex of the circle with two vertices and two edges. -/
def digonVertex (b : Bool) : Digon := ⟨(cond b 1 0, 0), by cases b <;> simp, Or.inl rfl⟩

/-- An edge of the circle with two vertices and two edges. -/
def digonEdge (b : Bool) : C(stdSimplex ℝ (Fin 2), Digon) where
  toFun t := ⟨(t 1, cond b 1 0 * (t 1 * (1 - t 1))),
    ⟨stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩, by cases b <;> simp⟩
  continuous_toFun := by
    have h : Continuous fun t : stdSimplex ℝ (Fin 2) => t 1 :=
      (continuous_apply 1).comp continuous_subtype_val
    exact Continuous.subtype_mk
      (h.prodMk (continuous_const.mul (h.mul (continuous_const.sub h)))) _

private theorem digonEdge_vertex (b : Bool) (i : Fin 2) :
    digonEdge b (stdSimplex.vertex i) = digonVertex (decide (i = 1)) := by
  have h : (stdSimplex.vertex i : stdSimplex ℝ (Fin 2)) 1 = if i = 1 then 1 else 0 := by
    fin_cases i <;> simp
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change (stdSimplex.vertex i : stdSimplex ℝ (Fin 2)) 1 = cond (decide (i = 1)) 1 0
    rw [h]
    fin_cases i <;> simp
  · change cond b 1 0 * ((stdSimplex.vertex i : stdSimplex ℝ (Fin 2)) 1 *
      (1 - (stdSimplex.vertex i : stdSimplex ℝ (Fin 2)) 1)) = 0
    rw [h]
    fin_cases i <;> simp

private theorem exists_digonEdge_eq (x : Digon) : ∃ b t, digonEdge b t = x := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, x.1.2 = cond b 1 0 * (x.1.1 * (1 - x.1.1)) :=
    x.2.2.elim (fun h => ⟨false, by simp [h]⟩) fun h => ⟨true, by simp [h]⟩
  refine ⟨b, ⟨![1 - x.1.1, x.1.1], fun i => ?_, by simp⟩, Subtype.ext (Prod.ext rfl hb.symm)⟩
  fin_cases i
  · exact sub_nonneg.2 x.2.1.2
  · exact x.2.1.1

/-- The characteristic maps of the circle with two vertices and two edges. -/
def digonCharMap : ∀ n, digonSimplex n → C(stdSimplex ℝ (Fin (n + 1)), Digon)
  | 0, b => .const _ (digonVertex b)
  | 1, b => digonEdge b

private theorem mem_vertex_iff (b : Bool) (x : Digon) :
    x ∈ digonCharMap 0 b '' {t | ∀ i, 0 < t i} ↔ x.1 = (cond b 1 0, 0) := by
  constructor
  · rintro ⟨t, -, rfl⟩
    rfl
  · intro h
    exact ⟨(default : stdSimplex ℝ (Fin 1)), fun _ => one_pos, Subtype.ext h.symm⟩

private theorem mem_edge_iff (b : Bool) (x : Digon) :
    x ∈ digonCharMap 1 b '' {t | ∀ i, 0 < t i} ↔
      0 < x.1.1 ∧ x.1.1 < 1 ∧ x.1.2 = cond b 1 0 * (x.1.1 * (1 - x.1.1)) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨ht 1, ?_, rfl⟩
    have := stdSimplex.add_eq_one t
    have h0 := ht 0
    change t 1 < 1
    linarith
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨![1 - x.1.1, x.1.1], ?_, by simp⟩, ?_, Subtype.ext (Prod.ext rfl h.symm)⟩
    · intro i
      fin_cases i
      · exact (sub_pos.2 h1).le
      · exact h0.le
    · intro i
      fin_cases i
      · exact sub_pos.2 h1
      · exact h0

/-- The circle made of two vertices and two edges. -/
def digon : DeltaComplexStructure Digon where
  simplex := digonSimplex
  charMap := digonCharMap
  injOn_charMap := by
    rintro (_ | _ | n) b s - t - h
    · exact (inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim _ _
    · have h1 : s 1 = t 1 := congrArg (fun x : Digon => x.1.1) h
      have hs := stdSimplex.add_eq_one s
      have ht := stdSimplex.add_eq_one t
      exact stdSimplex.ext (funext fun i => by fin_cases i <;> simp <;> linarith)
    · exact b.elim
  existsUnique_mem := by
    intro x
    obtain h0 | h0 := x.2.1.1.eq_or_lt
    · have hx : x.1 = (0, 0) := Prod.ext h0.symm (by have := x.2.2; simp_all)
      refine ⟨⟨0, false⟩, (mem_vertex_iff _ _).2 hx, ?_⟩
      rintro ⟨_ | _ | n, b⟩ h
      · have := (mem_vertex_iff _ _).1 h
        cases b
        · rfl
        · simp [hx] at this
      · exact absurd ((mem_edge_iff _ _).1 h).1 (by simp [← h0])
      · exact b.elim
    obtain h1 | h1 := x.2.1.2.eq_or_lt
    · have hx : x.1 = (1, 0) := Prod.ext h1 (by have := x.2.2; simp_all)
      refine ⟨⟨0, true⟩, (mem_vertex_iff _ _).2 hx, ?_⟩
      rintro ⟨_ | _ | n, b⟩ h
      · have := (mem_vertex_iff _ _).1 h
        cases b
        · simp [hx] at this
        · rfl
      · exact absurd ((mem_edge_iff _ _).1 h).2.1 (by simp [h1])
      · exact b.elim
    have hne : x.1.1 * (1 - x.1.1) ≠ 0 := (mul_pos h0 (sub_pos.2 h1)).ne'
    obtain ⟨b, hb⟩ : ∃ b : Bool, x.1.2 = cond b 1 0 * (x.1.1 * (1 - x.1.1)) :=
      x.2.2.elim (fun h => ⟨false, by simp [h]⟩) fun h => ⟨true, by simp [h]⟩
    refine ⟨⟨1, b⟩, (mem_edge_iff _ _).2 ⟨h0, h1, hb⟩, ?_⟩
    rintro ⟨_ | _ | n, b'⟩ h
    · have := congrArg Prod.fst ((mem_vertex_iff _ _).1 h)
      cases b'
      · exact absurd this h0.ne'
      · exact absurd this h1.ne
    · have := hb.symm.trans ((mem_edge_iff _ _).1 h).2.2
      cases b <;> cases b' <;> simp_all
    · exact b'.elim
  face_eq := by
    rintro (_ | n) b i
    · refine ⟨(decide (i.succAbove 0 = 1) : Bool), fun t => ?_⟩
      rw [(inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim t (stdSimplex.vertex 0)]
      change digonEdge b (stdSimplex.map i.succAbove (stdSimplex.vertex 0)) = digonVertex _
      rw [stdSimplex.map_vertex]
      exact digonEdge_vertex b _
    · exact b.elim
  isOpen_iff A := by
    refine ⟨fun h n α => h.preimage (digonCharMap n α).continuous, fun h => ?_⟩
    have hA : Aᶜ = ⋃ b, digonEdge b '' (digonEdge b ⁻¹' Aᶜ) := by
      ext x
      obtain ⟨b, t, rfl⟩ := exists_digonEdge_eq x
      exact ⟨fun hx => mem_iUnion.2 ⟨b, t, hx, rfl⟩, fun hx => by
        obtain ⟨b', t', ht', hx⟩ := mem_iUnion.1 hx
        exact hx ▸ ht'⟩
    rw [← isClosed_compl_iff, hA]
    exact isClosed_iUnion_of_finite fun b =>
      (digonEdge b).continuous.isClosedMap _ (h 1 b).isClosed_compl

/-- The end points of an edge of the circle do not depend on the edge. -/
theorem digon_charMap_vertex (b : Bool) (i : Fin 2) :
    digon.charMap 1 b (stdSimplex.vertex i) = digonVertex (decide (i = 1)) :=
  digonEdge_vertex b i

/-- The vertices of every simplex of the circle are distinct. -/
theorem injective_digon_vertex :
    ∀ n (α : digon.simplex n), Function.Injective fun i => digon.charMap n α (stdSimplex.vertex i)
  | 0, _ => fun i j _ => (inferInstance : Subsingleton (Fin 1)).elim i j
  | 1, b => fun i j h => by
    have h1 := congrArg (fun x : Digon => x.1.1)
      ((digon_charMap_vertex b i).symm.trans (h.trans (digon_charMap_vertex b j)))
    fin_cases i <;> fin_cases j <;> simp_all [digonVertex]
  | _ + 2, e => e.elim

/-- The circle made of two vertices and two edges is not a simplicial complex. -/
theorem not_isSimplicial_digon : ¬ digon.IsSimplicial := by
  intro h
  have : (false : Bool) = true := h.2 1 false true (congrArg range (funext fun i =>
    (digon_charMap_vertex false i).trans (digon_charMap_vertex true i).symm))
  simp at this

end Published2.SimplicialCW
