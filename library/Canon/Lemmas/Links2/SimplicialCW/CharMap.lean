/-
The characteristic maps of a simplicial complex.
-/
import Canon.AlgebraicTopology.DeltaComplex.Basic
import Mathlib.Topology.UnitInterval

/-!
# The characteristic maps of a simplicial complex

The characteristic map of a simplex in a Δ-complex may identify points of the boundary. In a
simplicial complex it does not: the map is a homeomorphism onto the closed simplex.

## Main results

* `Published2.SimplicialCW.injective_charMap`: the characteristic maps are injective.
* `Published2.SimplicialCW.closure_image`: the closure of an open simplex is the closed simplex.
-/

universe u

open Set Topology

namespace Published2.SimplicialCW

/-- A point of the standard simplex lies in the open simplex of one of its faces: it is the image of
a point with positive coordinates under an order-preserving injection of the vertices. -/
theorem exists_face {n : ℕ} (s : stdSimplex ℝ (Fin (n + 1))) :
    ∃ (k : ℕ) (g : Fin (k + 1) → Fin (n + 1)) (t : stdSimplex ℝ (Fin (k + 1))),
      StrictMono g ∧ (∀ i, 0 < t i) ∧ stdSimplex.map g t = s := by
  classical
  set S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => 0 < s i with hS
  have hzero : ∀ i, i ∉ S → s i = 0 := fun i hi =>
    le_antisymm (not_lt.1 fun h => hi (by simp [hS, h])) (s.2.1 i)
  have hsum : ∑ i ∈ S, s i = 1 := by
    rw [← stdSimplex.sum_eq_one s]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := hne.card_pos; omega⟩
  set g := S.orderEmbOfFin hk with hg
  have himage : Finset.univ.image g = S := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, image_univ, hg, Finset.range_orderEmbOfFin]
  refine ⟨k, g, ⟨fun i => s (g i), fun i => s.2.1 _, ?_⟩, g.strictMono, ?_, ?_⟩
  · rw [← hsum, ← himage, Finset.sum_image g.injective.injOn]
  · intro i
    have : g i ∈ S := Finset.orderEmbOfFin_mem S hk i
    exact (Finset.mem_filter.1 this).2
  · ext i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hi : i ∈ S
    · obtain ⟨j, rfl⟩ : ∃ j, g j = i := by
        rw [← himage] at hi
        simpa using hi
      have : Finset.univ.filter (fun x => g x = g j) = {j} := by
        ext x
        simp [g.injective.eq_iff]
      rw [this, Finset.sum_singleton]
      rfl
    · rw [hzero i hi]
      refine Finset.sum_eq_zero fun x hx => absurd ?_ hi
      rw [← (Finset.mem_filter.1 hx).2]
      exact Finset.orderEmbOfFin_mem S hk x

variable {X : Type u} [TopologicalSpace X] (K : DeltaComplexStructure X)

/-- The restriction of a characteristic map to a face of any dimension is a characteristic map. -/
theorem exists_charMap_face {n : ℕ} (α : K.simplex n) {k : ℕ} (g : Fin (k + 1) → Fin (n + 1))
    (hg : StrictMono g) :
    ∃ β : K.simplex k, ∀ t, K.charMap n α (stdSimplex.map g t) = K.charMap k β t := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by
      have := Fintype.card_le_of_injective g hg.injective
      simp at this
      omega
    subst hk
    refine ⟨α, fun t => ?_⟩
    have : g = id := hg.eq_id
    rw [this, stdSimplex.map_id_apply]
  | succ n ih =>
    by_cases hs : Function.Surjective g
    · have h1 := Fintype.card_le_of_injective g hg.injective
      have h2 := Fintype.card_le_of_surjective g hs
      simp only [Fintype.card_fin] at h1 h2
      obtain rfl : k = n + 1 := by omega
      refine ⟨α, fun t => ?_⟩
      have : g = id := hg.eq_id
      rw [this, stdSimplex.map_id_apply]
    · obtain ⟨i, hi⟩ := not_forall.1 hs
      have h : ∀ j, ∃ z, i.succAbove z = g j := fun j =>
        Fin.exists_succAbove_eq fun e => hi ⟨j, e⟩
      choose g' hg' using h
      have hmono : StrictMono g' := fun a b hab => by
        rw [← Fin.succAbove_lt_succAbove_iff (p := i), hg', hg']
        exact hg hab
      obtain ⟨β, hβ⟩ := K.face_eq n α i
      obtain ⟨γ, hγ⟩ := ih β g' hmono
      have hgg : g = i.succAbove ∘ g' := funext fun j => (hg' j).symm
      exact ⟨γ, fun t => by rw [hgg, ← stdSimplex.map_comp_apply, hβ, hγ]⟩

/-- If the vertices of every simplex are distinct, as in a simplicial complex, the characteristic
maps are injective. -/
theorem injective_charMap
    (hK : ∀ n (α : K.simplex n), Function.Injective fun i => K.charMap n α (stdSimplex.vertex i))
    {n : ℕ} (α : K.simplex n) : Function.Injective (K.charMap n α) := by
  intro s s' h
  obtain ⟨k, g, t, hg, ht, rfl⟩ := exists_face s
  obtain ⟨k', g', t', hg', ht', rfl⟩ := exists_face s'
  obtain ⟨β, hβ⟩ := exists_charMap_face K α g hg
  obtain ⟨β', hβ'⟩ := exists_charMap_face K α g' hg'
  obtain ⟨p, -, hp⟩ := K.existsUnique_mem (K.charMap k β t)
  have e : (⟨k, β⟩ : Σ n, K.simplex n) = ⟨k', β'⟩ :=
    (hp ⟨k, β⟩ ⟨t, ht, rfl⟩).trans (hp ⟨k', β'⟩ ⟨t', ht', by rw [← hβ', ← h, hβ]⟩).symm
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq e
  have htt : t = t' := K.injOn_charMap k β ht ht' (by rw [← hβ, ← hβ', h])
  have hgg : g = g' := by
    funext j
    apply hK n α
    change K.charMap n α (stdSimplex.vertex (g j)) = K.charMap n α (stdSimplex.vertex (g' j))
    rw [← stdSimplex.map_vertex, ← stdSimplex.map_vertex, hβ, hβ']
  rw [htt, hgg]

/-- The open simplex is dense in the simplex. -/
theorem dense_openSimplex (n : ℕ) : Dense {t : stdSimplex ℝ (Fin (n + 1)) | ∀ i, 0 < t i} := by
  intro t
  let b : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.barycenter
  let f : unitInterval → stdSimplex ℝ (Fin (n + 1)) := fun s =>
    ⟨(1 - (s : ℝ)) • (t : Fin (n + 1) → ℝ) + (s : ℝ) • (b : Fin (n + 1) → ℝ),
      convex_stdSimplex ℝ _ t.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = t := by
    simp only [f, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    rfl
  rw [← h0]
  refine map_mem_closure hf (dense_compl_singleton (0 : unitInterval) 0) fun s hs i => ?_
  have hb : 0 < b i := by
    change 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).1 i
    rw [stdSimplex.barycenter_apply, Fintype.card_fin]
    positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (t.2.1 i))
    (mul_pos (lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)) hb)

/-- The closure of an open simplex is the closed simplex. -/
theorem closure_image [T2Space X] {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    closure (f '' {t | ∀ i, 0 < t i}) = range f := by
  refine ((isCompact_range f.continuous).isClosed.closure_subset_iff.2
    (image_subset_range _ _)).antisymm ?_
  rintro _ ⟨t, rfl⟩
  exact map_mem_closure f.continuous (dense_openSimplex n t) fun s hs => ⟨s, hs, rfl⟩

end Published2.SimplicialCW
