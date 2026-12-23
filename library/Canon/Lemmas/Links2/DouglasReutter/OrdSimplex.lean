import Canon.SimplicialComplex.OrdFourSimplex
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# The ordered simplices of dimension at most four in one type

* `Published2.DouglasReutter.OrdSimplex K`: the vertices, edges, triangles, tetrahedra and
  4-simplices of a complex with linearly ordered vertices.
* `Published2.DouglasReutter.OrdSimplex.support`: the set of vertices of such a simplex; it
  determines the simplex, and every face with at most five vertices occurs.
-/

open PreAbstractSimplicialComplex

namespace Published2.DouglasReutter

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The simplices of dimension at most four of a complex with linearly ordered vertices, each
with its vertices in increasing order. -/
inductive OrdSimplex (K : PreAbstractSimplicialComplex V)
  /-- A vertex. -/
  | vertex (v : K.vertices)
  /-- An edge. -/
  | edge (e : K.OrdEdge)
  /-- A triangle. -/
  | triangle (t : K.OrdTriangle)
  /-- A tetrahedron. -/
  | tetrahedron (κ : K.OrdTetrahedron)
  /-- A 4-simplex. -/
  | fourSimplex (μ : K.OrdFourSimplex)

namespace OrdSimplex

/-- The set of vertices of a simplex. -/
def support : OrdSimplex K → Finset V
  | vertex v => {v.1}
  | edge e => {e.1.1, e.1.2}
  | triangle t => {t.1.1, t.1.2.1, t.1.2.2}
  | tetrahedron κ => {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2}
  | fourSimplex μ => {μ.1.1, μ.1.2.1, μ.1.2.2.1, μ.1.2.2.2.1, μ.1.2.2.2.2}

/-- The set of vertices of a simplex is a face of the complex. -/
theorem support_mem (s : OrdSimplex K) : s.support ∈ K.faces := by
  cases s with
  | vertex v => exact v.2
  | edge e => exact e.2.2
  | triangle t => exact t.2.2.2
  | tetrahedron κ => exact κ.2.2.2.2
  | fourSimplex μ => exact μ.2.2.2.2.2

/-- The vertices of a simplex in increasing order. -/
private def toList : OrdSimplex K → List V
  | vertex v => [v.1]
  | edge e => [e.1.1, e.1.2]
  | triangle t => [t.1.1, t.1.2.1, t.1.2.2]
  | tetrahedron κ => [κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2]
  | fourSimplex μ => [μ.1.1, μ.1.2.1, μ.1.2.2.1, μ.1.2.2.2.1, μ.1.2.2.2.2]

private theorem isChain_toList (s : OrdSimplex K) : s.toList.IsChain (· < ·) := by
  cases s with
  | vertex v => simp [toList]
  | edge e => simp [toList, e.2.1]
  | triangle t => simp [toList, t.2.1, t.2.2.1]
  | tetrahedron κ => simp [toList, κ.2.1, κ.2.2.1, κ.2.2.2.1]
  | fourSimplex μ => simp [toList, μ.2.1, μ.2.2.1, μ.2.2.2.1, μ.2.2.2.2.1]

private theorem toFinset_toList (s : OrdSimplex K) : s.toList.toFinset = s.support := by
  cases s <;> simp [toList, support]

private theorem toList_injective : Function.Injective (toList (K := K)) := by
  intro s t h
  cases s <;> cases t <;> simp [toList] at h ⊢
  · exact Subtype.ext h
  all_goals exact Subtype.ext (by simp [Prod.ext_iff, h])

/-- A simplex is determined by the set of its vertices. -/
theorem support_injective : Function.Injective (support (K := K)) := by
  intro s t h
  have hs := (List.isChain_iff_pairwise.1 (isChain_toList s))
  have ht := (List.isChain_iff_pairwise.1 (isChain_toList t))
  refine toList_injective (List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm)
    (hs.imp le_of_lt) (ht.imp le_of_lt) ?_)
  exact List.perm_of_nodup_nodup_toFinset_eq (hs.imp ne_of_lt) (ht.imp ne_of_lt)
    (by rw [toFinset_toList, toFinset_toList, h])

/-- Every face with at most five vertices is the set of vertices of a simplex. -/
theorem exists_support_eq {s : Finset V} (hs : s ∈ K.faces) (hc : s.card ≤ 5) :
    ∃ σ : OrdSimplex K, σ.support = s := by
  have hl : (s.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort s).pairwise
  have hf : (s.sort (· ≤ ·)).toFinset = s := Finset.sort_toFinset s _
  have hn : (s.sort (· ≤ ·)).length ≤ 5 := by rwa [Finset.length_sort]
  have hne := (K.isRelLowerSet_faces hs).1
  revert hl hf hn
  generalize s.sort (· ≤ ·) = l
  intro hl hf hn
  subst hf
  match l, hl, hn with
  | [], _, _ => simp at hne
  | [a], _, _ => exact ⟨vertex ⟨a, show {a} ∈ K.faces by simpa using hs⟩, by simp [support]⟩
  | [a, b], hl, _ =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hl
    exact ⟨edge ⟨(a, b), hl.1, by simpa using hs⟩, by simp [support]⟩
  | [a, b, c], hl, _ =>
    simp at hl
    exact ⟨triangle ⟨(a, b, c), hl.1.1, hl.2, by simpa using hs⟩, by simp [support]⟩
  | [a, b, c, d], hl, _ =>
    simp at hl
    exact ⟨tetrahedron ⟨(a, b, c, d), hl.1.1, hl.2.1.1, hl.2.2, by simpa using hs⟩,
      by simp [support]⟩
  | [a, b, c, d, e], hl, _ =>
    simp at hl
    exact ⟨fourSimplex ⟨(a, b, c, d, e), hl.1.1, hl.2.1.1, hl.2.2.1.1, hl.2.2.2,
      by simpa using hs⟩, by simp [support]⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _, hn => simp at hn; omega

/-- A finite complex has finitely many simplices of dimension at most four. -/
instance [Finite K.faces] : Finite (OrdSimplex K) :=
  Finite.of_injective (fun s => (⟨s.support, s.support_mem⟩ : K.faces)) fun _ _ h =>
    support_injective (congrArg Subtype.val h)

/-- The simplices by their dimension. -/
def equivSum : OrdSimplex K ≃ K.vertices ⊕ K.OrdEdge ⊕ K.OrdTriangle ⊕ K.OrdTetrahedron ⊕
    K.OrdFourSimplex where
  toFun
    | vertex v => .inl v
    | edge e => .inr (.inl e)
    | triangle t => .inr (.inr (.inl t))
    | tetrahedron κ => .inr (.inr (.inr (.inl κ)))
    | fourSimplex μ => .inr (.inr (.inr (.inr μ)))
  invFun
    | .inl v => vertex v
    | .inr (.inl e) => edge e
    | .inr (.inr (.inl t)) => triangle t
    | .inr (.inr (.inr (.inl κ))) => tetrahedron κ
    | .inr (.inr (.inr (.inr μ))) => fourSimplex μ
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with v | e | t | κ | μ <;> rfl

/-- A product over all simplices is the product of those over the simplices of each dimension. -/
theorem finprod_eq [Finite K.faces] {k : Type*} [CommMonoid k] (f : OrdSimplex K → k) :
    ∏ᶠ s, f s = (∏ᶠ v, f (vertex v)) * ((∏ᶠ e, f (edge e)) * ((∏ᶠ t, f (triangle t)) *
      ((∏ᶠ κ, f (tetrahedron κ)) * ∏ᶠ μ, f (fourSimplex μ)))) := by
  have := Finite.of_injective (vertex (K := K)) fun _ _ => by simp
  have := Finite.of_injective (edge (K := K)) fun _ _ => by simp
  have := Finite.of_injective (triangle (K := K)) fun _ _ => by simp
  have := Finite.of_injective (tetrahedron (K := K)) fun _ _ => by simp
  have := Finite.of_injective (fourSimplex (K := K)) fun _ _ => by simp
  have := Fintype.ofFinite K.vertices
  have := Fintype.ofFinite K.OrdEdge
  have := Fintype.ofFinite K.OrdTriangle
  have := Fintype.ofFinite K.OrdTetrahedron
  have := Fintype.ofFinite K.OrdFourSimplex
  rw [← finprod_comp_equiv equivSum.symm, finprod_eq_prod_of_fintype, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [finprod_eq_prod_of_fintype]
  rfl

end OrdSimplex

end Published2.DouglasReutter
