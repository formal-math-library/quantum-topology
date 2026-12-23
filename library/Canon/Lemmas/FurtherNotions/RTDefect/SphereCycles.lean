/-
Cycles of edges on decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.FurtherTheory.RTDefect.PiercedSphere
import Canon.Lemmas.FurtherTheory.RTDefect.StarOrder
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace
import Canon.Lemmas.FurtherNotions.RTDefect.StratumEuler
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cycles of edges on decorated spheres

A set of edges of a triangulated sphere with an even number of edges at every vertex separates the
triangles: they can be coloured with two colours so that exactly the edges of the set lie between
triangles of different colours.

## Main results

* `FurtherNotions.RTDefect.sum_triangles`: the two triangles at an edge.
* `FurtherNotions.RTDefect.exists_colouring`: the colours of the triangles.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherNotions.RTDefect

/-- The vertices of a circle. -/
theorem exists_vertex_eq {L : Fin 4 → Type u} {T : StratifiedComplex L 2} (C : CyclicOrder T)
    {u : ℕ} (hu : u ∈ T.vertices) : ∃ i, C.vertex (i + 1) = u := by
  have key (j : ℕ) : C.vertex (j + C.size - 1 + 1) = C.vertex j := by
    rw [Nat.sub_add_cancel (by have := C.size_pos; omega), C.periodic]
  obtain ⟨i, -, h | h⟩ := (C.isSome_label {u}).1 hu
  · exact ⟨_, (key i).trans (singleton_injective h).symm⟩
  · exact ⟨_, (key i).trans (mem_singleton.1 (h ▸ mem_insert_self _ _))⟩

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- The faces with `n` vertices. -/
def facesOf (S : StratifiedComplex L 1) (n : ℕ) : Finset (Finset ℕ) :=
  S.finite_faces.toFinset.filter fun s => s.card = n

/-- They are the faces with this number of vertices. -/
theorem mem_facesOf {n : ℕ} {s : Finset ℕ} : s ∈ facesOf S n ↔ s ∈ S.faces ∧ s.card = n := by
  rw [facesOf, mem_filter, Set.Finite.mem_toFinset]
  rfl

section Vertex

variable {v : ℕ} (C : CyclicOrder (S.link v))

/-- A vertex does not belong to its link. -/
theorem ne_vertex (i : ℕ) : v ≠ C.vertex i := fun e =>
  (mem_faces_link.1 (C.vertex_mem i)).1 (mem_singleton.2 e)

/-- The triangles at a vertex are those to the edges of its link. -/
theorem triangle_mem_facesOf (i : ℕ) : {v, C.vertex i, C.vertex (i + 1)} ∈ facesOf S 3 :=
  mem_facesOf.2 ⟨(C.triangle i).1,
    card_eq_three.2 ⟨_, _, _, ne_vertex C i, ne_vertex C _, C.vertex_ne_succ i, rfl⟩⟩

/-- There are no others. -/
theorem exists_triangle {t : Finset ℕ} (ht : t ∈ facesOf S 3) (hv : v ∈ t) :
    ∃ i, t = {v, C.vertex i, C.vertex (i + 1)} := by
  obtain ⟨hf, hc⟩ := mem_facesOf.1 ht
  have he := card_erase_of_mem hv
  have hl : t.erase v ∈ (S.link v).faces := mem_faces_link.2
    ⟨notMem_erase v t, card_pos.1 (by omega), by rwa [insert_erase hv]⟩
  obtain ⟨j, -, h | h⟩ := (C.isSome_label _).1 (mem_faces.1 hl)
  · rw [h, card_singleton] at he
    omega
  · exact ⟨j, by rw [← h, insert_erase hv]⟩

/-- The two triangles at an edge. -/
theorem sum_triangles (i : ℕ) {M : Type*} [AddCommMonoid M] (g : Finset ℕ → M) :
    ∑ t ∈ (facesOf S 3).filter ({v, C.vertex (i + 1)} ⊆ ·), g t =
      g {v, C.vertex i, C.vertex (i + 1)} + g {v, C.vertex (i + 1), C.vertex (i + 2)} := by
  have h₀ := C.vertex_ne_succ i
  have h₂ : C.vertex i ≠ C.vertex (i + 2) := fun h => by
    have h₃ := C.three_le
    have h := (Nat.modEq_iff_dvd' (by omega : i ≤ i + 2)).1 (C.vertex_eq_iff.1 h)
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [← sum_pair (f := g)]
  · congr 1
    ext t
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ht, hs⟩
      obtain ⟨j, rfl⟩ := exists_triangle C ht (hs (mem_insert_self _ _))
      have h := hs (mem_insert_of_mem (mem_singleton_self _))
      rw [mem_insert, mem_insert, mem_singleton] at h
      rcases h.resolve_left (ne_vertex C _).symm with h | h
      · exact .inr (by rw [h, C.vertex_eq_iff.2 (Nat.ModEq.add_right 1 (C.vertex_eq_iff.1 h))])
      · exact .inl (by
          rw [h, C.vertex_eq_iff.2 (Nat.ModEq.add_right_cancel' 1 (C.vertex_eq_iff.1 h))])
    · rintro (rfl | rfl)
      · exact ⟨triangle_mem_facesOf C i, by intro; simp; tauto⟩
      · exact ⟨triangle_mem_facesOf C (i + 1), by intro; simp; tauto⟩
  · intro h
    have := h ▸ (show C.vertex i ∈ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ) by simp)
    simp [h₀, h₂, (ne_vertex C i).symm] at this

include C in
/-- The triangles at a vertex have the same colour if no edge at the vertex separates them. -/
theorem eq_of_sum_eq_zero {g : Finset ℕ → ZMod 2}
    (h : ∀ u, {v, u} ∈ facesOf S 2 → ∑ t ∈ (facesOf S 3).filter ({v, u} ⊆ ·), g t = 0)
    {s t : Finset ℕ} (hs : s ∈ facesOf S 3) (ht : t ∈ facesOf S 3) (hvs : v ∈ s) (hvt : v ∈ t) :
    g s = g t := by
  have key (i : ℕ) : g {v, C.vertex i, C.vertex (i + 1)} = g {v, C.vertex 0, C.vertex (0 + 1)} := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h' := h (C.vertex (i + 1)) (mem_facesOf.2
        ⟨(mem_faces_link.1 (C.vertex_mem (i + 1))).2.2, card_pair (ne_vertex C _)⟩)
      rw [sum_triangles C i g, CharTwo.add_eq_zero] at h'
      exact h'.symm.trans ih
  obtain ⟨i, rfl⟩ := exists_triangle C hs hvs
  obtain ⟨j, rfl⟩ := exists_triangle C ht hvt
  exact (key i).trans (key j).symm

end Vertex

section Incidence

/-- The incidence matrix of the faces with `m` and with `n` vertices. -/
def incidence (S : StratifiedComplex L 1) (m n : ℕ) : Matrix (facesOf S m) (facesOf S n) (ZMod 2) :=
  Matrix.of fun s t => if s.1 ⊆ t.1 then 1 else 0

/-- It sums up over the faces that contain a given one. -/
theorem incidence_mulVec {m n : ℕ} (g : Finset ℕ → ZMod 2) (s : facesOf S m) :
    (incidence S m n).mulVec (fun t => g t) s = ∑ t ∈ (facesOf S n).filter (s.1 ⊆ ·), g t := by
  rw [sum_filter, ← sum_coe_sort]
  exact sum_congr rfl fun t _ => by simp [incidence]

/-- Functions on faces are those of sets of vertices. -/
theorem exists_extension {n : ℕ} (g : facesOf S n → ZMod 2) :
    ∃ G : Finset ℕ → ZMod 2, g = fun t => G t.1 :=
  ⟨fun s => if h : s ∈ facesOf S n then g ⟨s, h⟩ else 0, funext fun t => by simp⟩

/-- The number of edges of a triangle at one of its vertices is even. -/
theorem incidence_mul : incidence S 1 2 * incidence S 2 3 = 0 := by
  ext v t
  obtain ⟨hv, hv'⟩ := mem_facesOf.1 v.2
  obtain ⟨ht, ht'⟩ := mem_facesOf.1 t.2
  obtain ⟨a, ha⟩ := card_eq_one.1 hv'
  refine (incidence_mulVec (fun e => if e ⊆ t.1 then 1 else 0) v).trans ?_
  rw [ha, ← sum_filter, filter_filter]
  by_cases hat : a ∈ t.1
  · obtain ⟨b, c, hbc, hb⟩ := card_eq_two.1 ((card_erase_of_mem hat).trans (by rw [ht']))
    have hm (x : ℕ) : x ≠ a ∧ x ∈ t.1 ↔ x = b ∨ x = c := by
      rw [← mem_erase, hb, mem_insert, mem_singleton]
    have key : (facesOf S 2).filter (fun e => {a} ⊆ e ∧ e ⊆ t.1) = {{a, b}, {a, c}} := by
      ext e
      rw [mem_filter, mem_facesOf, mem_insert, mem_singleton, singleton_subset_iff]
      constructor
      · rintro ⟨⟨-, he⟩, hae, het⟩
        obtain ⟨x, hx⟩ := card_eq_one.1 ((card_erase_of_mem hae).trans (by rw [he]))
        have hx' := mem_erase.1 (hx ▸ mem_singleton_self x : x ∈ e.erase a)
        rw [← insert_erase hae, hx]
        exact ((hm x).1 ⟨hx'.1, het hx'.2⟩).imp (fun h => by rw [h]) fun h => by rw [h]
      · have aux {x : ℕ} (hx : x ≠ a ∧ x ∈ t.1) :
            ({a, x} ∈ S.faces ∧ ({a, x} : Finset ℕ).card = 2) ∧ a ∈ ({a, x} : Finset ℕ) ∧
              {a, x} ⊆ t.1 :=
          have h := insert_subset hat (singleton_subset_iff.2 hx.2)
          ⟨⟨S.isSome_of_subset ht h (by simp), card_pair hx.1.symm⟩, by simp, h⟩
        rintro (rfl | rfl)
        exacts [aux ((hm b).2 (.inl rfl)), aux ((hm c).2 (.inr rfl))]
    rw [key, sum_pair]
    · rfl
    · intro h
      have hba := ((hm b).2 (.inl rfl)).1
      have := h ▸ (by simp : b ∈ ({a, b} : Finset ℕ))
      simp [hba, hbc] at this
  · rw [filter_false_of_mem fun e _ h => hat (h.2 (singleton_subset_iff.1 h.1))]
    rfl

/-- In a connected complex the functions on the vertices with the same value at both ends of every
edge are constant. -/
theorem finrank_ker_vertices (hS : PreconnectedSpace S.Space) (h₀ : (facesOf S 1).Nonempty) :
    Module.finrank (ZMod 2) (incidence S 1 2).transpose.mulVecLin.ker = 1 := by
  obtain ⟨v₀, hv₀⟩ := h₀
  obtain ⟨v, rfl⟩ := card_eq_one.1 (mem_facesOf.1 hv₀).2
  have key (g : Finset ℕ → ZMod 2) {a b : ℕ} (hab : a ≠ b) (he : {a, b} ∈ facesOf S 2) :
      (incidence S 1 2).transpose.mulVec (fun v => g v) ⟨_, he⟩ = g {a} + g {b} := by
    have h : (facesOf S 1).filter (· ⊆ {a, b}) = {{a}, {b}} := by
      ext s
      rw [mem_filter, mem_facesOf, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨-, hs⟩, h⟩
        obtain ⟨x, rfl⟩ := card_eq_one.1 hs
        simpa using h
      · rintro (rfl | rfl)
        · exact ⟨⟨mem_vertices_of_mem (mem_facesOf.1 he).1 (by simp), rfl⟩, by simp⟩
        · exact ⟨⟨mem_vertices_of_mem (mem_facesOf.1 he).1 (by simp), rfl⟩, by simp⟩
    rw [← sum_pair fun h => hab (singleton_injective h), ← h, sum_filter, ← sum_coe_sort]
    exact sum_congr rfl fun t _ => by simp [incidence]
  refine finrank_eq_one ⟨fun _ => 1, ?_⟩ (fun h => ?_) fun g => ?_
  · refine funext fun e => ?_
    obtain ⟨e, he⟩ := e
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_facesOf.1 he).2
    exact key (fun _ => 1) hab he
  · exact one_ne_zero (congrFun (congrArg Subtype.val h) ⟨_, hv₀⟩)
  · obtain ⟨g, hg⟩ := g
    obtain ⟨G, rfl⟩ := exists_extension g
    refine ⟨G {v}, Subtype.ext (funext fun t => ?_)⟩
    obtain ⟨t, ht⟩ := t
    obtain ⟨w, rfl⟩ := card_eq_one.1 (mem_facesOf.1 ht).2
    refine (mul_one _).trans ?_
    refine mem_of_adjacent hS (O := {u | G {v} = G {u}}) (mem_facesOf.1 hv₀).1 rfl
      (fun a b hab ha => ?_) (mem_facesOf.1 ht).1
    rcases eq_or_ne a b with rfl | hne
    · exact ha
    have h := (key G hne (mem_facesOf.2 ⟨hab, card_pair hne⟩)).symm.trans (congrFun hg _)
    exact (ha : _ = _).trans (CharTwo.add_eq_zero.1 h)

variable (hC : ∀ v ∈ S.vertices, Nonempty (CyclicOrder (S.link v)))
include hC

/-- On a connected surface all triangles have the same colour if no edge separates them. -/
theorem finrank_ker_triangles (hS : PreconnectedSpace S.Space) (h₀ : (facesOf S 3).Nonempty) :
    Module.finrank (ZMod 2) (incidence S 2 3).mulVecLin.ker = 1 := by
  obtain ⟨s, hs⟩ := h₀
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_facesOf.1 hs).1
  have hvV := mem_vertices_of_mem (mem_facesOf.1 hs).1 hv
  refine finrank_eq_one ⟨fun _ => 1, ?_⟩ (fun h => ?_) fun g => ?_
  · refine funext fun e => (incidence_mulVec (fun _ => 1) e).trans ?_
    obtain ⟨he, he'⟩ := mem_facesOf.1 e.2
    obtain ⟨a, b, hab, h⟩ := card_eq_two.1 he'
    rw [h] at he ⊢
    obtain ⟨C⟩ := hC a (mem_vertices_of_mem he (by simp))
    obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := b)
      (mem_faces_link.2 ⟨by simpa using hab, by simp, he⟩)
    rw [sum_triangles]
    rfl
  · exact one_ne_zero (congrFun (congrArg Subtype.val h) ⟨s, hs⟩)
  · obtain ⟨g, hg⟩ := g
    obtain ⟨G, rfl⟩ := exists_extension g
    have h (e : Finset ℕ) (he : e ∈ facesOf S 2) :
        ∑ t ∈ (facesOf S 3).filter (e ⊆ ·), G t = 0 :=
      (incidence_mulVec G ⟨e, he⟩).symm.trans (congrFun hg ⟨e, he⟩)
    refine ⟨G s, Subtype.ext (funext fun t => (mul_one _).trans ?_)⟩
    obtain ⟨t, ht⟩ := t
    obtain ⟨w, hw⟩ := nonempty_of_mem_faces (mem_facesOf.1 ht).1
    refine mem_of_adjacent hS (O := {u | ∀ t ∈ facesOf S 3, u ∈ t → G s = G t}) hvV ?_ ?_
      (mem_vertices_of_mem (mem_facesOf.1 ht).1 hw) t ht hw
    · exact fun t ht hvt => eq_of_sum_eq_zero (hC v hvV).some (fun u hu => h _ hu) hs ht hv hvt
    · intro a b hab ha t ht hbt
      rcases eq_or_ne b a with rfl | hne
      · exact ha t ht hbt
      obtain ⟨C⟩ := hC b (mem_vertices_of_mem hab (by simp))
      obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := a)
        (mem_faces_link.2 ⟨by simpa using hne, by simp, pair_comm a b ▸ hab⟩)
      exact (ha _ (triangle_mem_facesOf C (i + 1)) (by simp)).trans
        (eq_of_sum_eq_zero C (fun u hu => h _ hu) (triangle_mem_facesOf C _) ht (by simp) hbt)

/-- The colours of the triangles, if the surface has the Euler characteristic two. -/
theorem exists_colouring_of_card (hS : PreconnectedSpace S.Space)
    (hχ : (facesOf S 1).card + (facesOf S 3).card = (facesOf S 2).card + 2)
    {c : Finset ℕ → ZMod 2}
    (hc : ∀ v ∈ facesOf S 1, ∑ e ∈ (facesOf S 2).filter (v ⊆ ·), c e = 0) :
    ∃ g : Finset ℕ → ZMod 2,
      ∀ e ∈ facesOf S 2, ∑ t ∈ (facesOf S 3).filter (e ⊆ ·), g t = c e := by
  have hV : (facesOf S 1).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨t, ht⟩ : (facesOf S 3).Nonempty := card_pos.1 (by rw [h, card_empty] at hχ; omega)
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_facesOf.1 ht).1
    exact notMem_empty {v} (h ▸ mem_facesOf.2
      ⟨mem_vertices_of_mem (mem_facesOf.1 ht).1 hv, card_singleton v⟩)
  have hT : (facesOf S 3).Nonempty := by
    obtain ⟨s, hs⟩ := hV
    obtain ⟨v, rfl⟩ := card_eq_one.1 (mem_facesOf.1 hs).2
    exact ⟨_, triangle_mem_facesOf (hC v (mem_facesOf.1 hs).1).some 0⟩
  have h₁ := (incidence S 2 3).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (incidence S 1 2).transpose.mulVecLin.finrank_range_add_finrank_ker
  have h₃ := (incidence S 1 2).mulVecLin.finrank_range_add_finrank_ker
  have h₄ := (incidence S 1 2).rank_transpose
  rw [finrank_ker_triangles hC hS hT] at h₁
  rw [finrank_ker_vertices hS hV] at h₂
  simp only [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₁ h₂ h₃ h₄
  have h₅ : (incidence S 2 3).mulVecLin.range = (incidence S 1 2).mulVecLin.ker := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by omega)
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      incidence_mul, Matrix.zero_mulVec]
  obtain ⟨g, hg⟩ : (fun e : facesOf S 2 => c e) ∈ (incidence S 2 3).mulVecLin.range := by
    rw [h₅, LinearMap.mem_ker]
    exact funext fun v => (incidence_mulVec c v).trans (hc v v.2)
  obtain ⟨G, rfl⟩ := exists_extension g
  exact ⟨G, fun e he => (incidence_mulVec G ⟨e, he⟩).symm.trans (congrFun hg ⟨e, he⟩)⟩

end Incidence

section Sphere

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
  (hS : IsDefectSphere D.adjacency (i := 0) S)

include hS

/-- The neighbours of a vertex of a decorated sphere form a circle. -/
theorem nonempty_cyclicOrder {v : ℕ} (hv : v ∈ S.vertices) : Nonempty (CyclicOrder (S.link v)) := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  exact exists_cyclicOrder (FurtherTheory.RTDefect.isDefectSphere_link hS hv) A.adjacency_surface

/-- A decorated sphere has the Euler characteristic two. -/
theorem card_facesOf :
    (facesOf S 1).card + (facesOf S 3).card = (facesOf S 2).card + 2 := by
  obtain ⟨-, o, ⟨e⟩⟩ := hS
  let G : Finset (Finset ℕ) :=
    ((range 4).powerset.filter fun t => t ≠ ∅ ∧ t ≠ range 4).image (Finset.image (2 * ·))
  have hG (s : Finset ℕ) : s ∈ G ↔ s ∈ (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o
      (StratifiedComplex.empty (bulkLabels.{u} 3) 4)).faces := by
    rw [DefectData.mem_faces_joinSphere (by norm_num)]
    simp only [G, mem_image, mem_filter, mem_powerset, ← nonempty_iff_ne_empty,
      Finset.ssubset_iff_subset_ne]
    exact exists_congr fun t => ⟨fun ⟨⟨h, h', h''⟩, h₀⟩ => ⟨h', ⟨h, h''⟩, h₀.symm⟩,
      fun ⟨h', ⟨h, h''⟩, h₀⟩ => ⟨⟨h, h', h''⟩, h₀.symm⟩⟩
  have h := sum_eq_of_homeomorph (F := S.finite_faces.toFinset) (G := G)
    ((Homeomorph.setCongr (DefectData.points_underlying S).symm).trans e.toHomeomorph)
    (fun s hs => (Set.Finite.mem_toFinset _).1 hs) (fun s hs => (hG s).1 hs)
    (fun x => iff_of_true ((hG _).2 (e.toHomeomorph _).2.2.2.1)
      ((Set.Finite.mem_toFinset _).2 x.2.2.2.1))
  have hcard (s : Finset ℕ) (hs : s ∈ S.finite_faces.toFinset) :
      s.card ∈ ({1, 2, 3} : Finset ℕ) := by
    have hs := (Set.Finite.mem_toFinset _).1 hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have h₁ := S.card_le hx
    have h₂ := x.1.is_le
    have h₃ := card_pos.2 (nonempty_of_mem_faces hs)
    simp only [mem_insert, mem_singleton]
    omega
  have hsum (n : ℕ) : ∑ s ∈ S.finite_faces.toFinset with s.card = n, (-1 : ℤ) ^ (s.card + 1) =
      (facesOf S n).card * (-1) ^ (n + 1) := by
    rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul]
    rfl
  rw [show ∑ s ∈ G, (-1 : ℤ) ^ (s.card + 1) = 2 by decide +kernel,
    ← sum_fiberwise_of_maps_to hcard, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, hsum, hsum, hsum] at h
  norm_num at h
  omega

/-- A decorated sphere is connected. -/
theorem preconnectedSpace : PreconnectedSpace S.Space := by
  obtain ⟨f⟩ := DefectData.nonempty_homeomorph_sphere hS
  have h : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  exact f.symm.surjective.denseRange.preconnectedSpace f.symm.continuous

/-- A set of edges of a decorated sphere with an even number of edges at every vertex separates the
triangles into two colours. -/
theorem exists_colouring {c : Finset ℕ → ZMod 2}
    (hc : ∀ v ∈ facesOf S 1, ∑ e ∈ (facesOf S 2).filter (v ⊆ ·), c e = 0) :
    ∃ g : Finset ℕ → ZMod 2,
      ∀ e ∈ facesOf S 2, ∑ t ∈ (facesOf S 3).filter (e ⊆ ·), g t = c e :=
  exists_colouring_of_card (fun v hv => nonempty_cyclicOrder hS hv) (preconnectedSpace hS)
    (card_facesOf hS) hc

end Sphere

end FurtherNotions.RTDefect

end
