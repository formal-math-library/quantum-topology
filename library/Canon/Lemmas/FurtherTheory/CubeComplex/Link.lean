/-
The links of the vertices of a cube complex.
-/
import Canon.Lemmas.Topology.CubeComplex.Subcube
import Canon.Topology.SpecialCubeComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The links of the vertices of a cube complex

Each corner of an `n`-cube gives a simplex of the link of its vertex, with the ends of the `n`
sides at the corner as vertices, and a face of this simplex comes from a corner of a face of the
cube. So the sets of ends at corners form an abstract simplicial complex on the ends at the
vertex. When the closed cubes embed and meet in common faces, a corner gives `n` different ends
and is determined by them. Nonpositive curvature says that links are simplicial in this sense
and flag.
-/

noncomputable section

universe u

namespace FurtherTheory.CubeComplexes

open CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- An end at a corner starts at the image of the corner. -/
theorem origin_of_mem_endsAt {n : ℕ} {e : K.cell n} {c : Fin n → Bool} {a : K.End}
    (h : a ∈ K.endsAt e c) : a.origin = K.map e (corner c) := by
  obtain ⟨i, hi⟩ := h
  rw [hi.eq_side, K.origin_side]

/-- An end is the end at a corner of its edge. -/
theorem endsAt_one (a : K.End) : K.endsAt a.1 (fun _ => a.2) = {a} := by
  have h : K.IsEdgeAt a.1 (fun _ => a.2) 0 a := fun t => by
    congr 1
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  ext b
  refine ⟨fun ⟨i, hi⟩ => ?_, fun hb => ⟨0, by rw [Set.mem_singleton_iff.1 hb]; exact h⟩⟩
  rw [Subsingleton.elim i 0] at hi
  exact hi.unique K h

/-- A set of directions at a corner of a cube is the set of directions at a corner of a face: the
face has one direction for each of them, with the same ends. -/
theorem exists_face_corner {n : ℕ} (e : K.cell n) (c : Fin n → Bool) {m : ℕ}
    (g : Fin m ↪ Fin n) : ∃ (e' : K.cell m) (c' : Fin m → Bool) (π : Equiv.Perm (Fin m)),
      K.map e' (corner c') = K.map e (corner c) ∧
        ∀ (i : Fin m) (a : K.End), K.IsEdgeAt e' c' i a ↔ K.IsEdgeAt e c (g (π i)) a := by
  obtain ⟨e', ψ, hr, hv, hψ⟩ := K.exists_face_of e ⟨g, fun _ => false, c⟩
  have hm : ∀ i, ∃ j, g j = ψ.free i := fun i => by
    have : ψ.free i ∈ Set.range g := hr ▸ Set.mem_range_self i
    exact this
  choose π hπ using hm
  have hinj : Function.Injective π := fun i j h =>
    ψ.free.injective (by rw [← hπ, ← hπ, h])
  let c' : Fin m → Bool := fun i => xor (ψ.flip i) (c (ψ.free i))
  have hc : ψ.applyCorner c' = c := funext fun j => by
    by_cases hj : j ∈ Set.range ψ.free
    · obtain ⟨i, rfl⟩ := hj
      rw [ψ.applyCorner_free]
      simp [c']
    · rw [ψ.applyCorner_fixed _ hj]
      exact hv j (hr ▸ hj)
  refine ⟨e', c', Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), ?_, fun i a => ?_⟩
  · rw [← hψ, ψ.apply_corner, hc]
  · have hs := hψ.side_eq c' i
    rw [hc, ← hπ] at hs
    exact ⟨fun h => h.eq_side ▸ hs ▸ K.isEdgeAt_side e c _,
      fun h => h.eq_side ▸ hs.symm ▸ K.isEdgeAt_side e' c' i⟩

/-- Some of the ends at a corner are all the ends at a corner of a cube of as many dimensions as
there are of them. -/
theorem exists_endsAt_eq_of_subset {n : ℕ} (e : K.cell n) (c : Fin n → Bool)
    {t : Finset K.End} (ht : (t : Set K.End) ⊆ K.endsAt e c) :
    ∃ (e' : K.cell t.card) (c' : Fin t.card → Bool),
      K.map e' (corner c') = K.map e (corner c) ∧ K.endsAt e' c' = t := by
  choose d hd using fun a : t => ht a.2
  have hinj : Function.Injective d := fun a b h => by
    refine Subtype.ext ((hd a).unique K ?_)
    rw [h]
    exact hd b
  obtain ⟨e', c', π, hmap, hiff⟩ :=
    exists_face_corner K e c (t.equivFin.symm.toEmbedding.trans ⟨d, hinj⟩)
  refine ⟨e', c', hmap, Set.ext fun a => ⟨?_, fun ha => ?_⟩⟩
  · rintro ⟨i, hi⟩
    have h := (hiff i a).1 hi
    rw [h.unique K (hd _)]
    exact Subtype.coe_prop _
  · refine ⟨π.symm (t.equivFin ⟨a, ha⟩), (hiff _ a).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    simpa using hd ⟨a, ha⟩

/-- The ends at a vertex. -/
abbrev EndsAtVertex (v : X) : Type u :=
  {a : K.End // a.origin = v}

/-- **The link of a vertex**: the abstract simplicial complex on the ends at the vertex whose
simplices are the sets of ends at corners of cubes. -/
def linkComplex (v : X) : AbstractSimplicialComplex (EndsAtVertex K v) where
  faces := {s | s.Nonempty ∧ ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool),
    K.endsAt e c = Subtype.val '' (s : Set (EndsAtVertex K v))}
  isRelLowerSet_faces := by
    classical
    rintro s ⟨hs, n, e, c, hec⟩
    refine ⟨hs, fun t hts ht => ⟨ht, ?_⟩⟩
    obtain ⟨e', c', -, h⟩ := exists_endsAt_eq_of_subset K e c
      (t := t.map (Function.Embedding.subtype _)) (by
        rw [hec, Finset.coe_map]
        exact Set.image_mono (Finset.coe_subset.2 hts))
    exact ⟨_, e', c', h.trans (by rw [Finset.coe_map]; rfl)⟩
  singleton_mem a := ⟨Finset.singleton_nonempty a, 1, a.1.1, fun _ => a.1.2, by
    rw [endsAt_one]
    simp⟩

/-- A set of ends at a vertex is a simplex of the link exactly when it is not empty and is the
set of ends at a corner of a cube. -/
theorem mem_linkComplex_iff (v : X) (s : Finset (EndsAtVertex K v)) :
    s ∈ (linkComplex K v).faces ↔ s.Nonempty ∧ ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool),
      K.endsAt e c = Subtype.val '' (s : Set (EndsAtVertex K v)) :=
  Iff.rfl

/-- **Nonpositive curvature is Gromov's link condition**: the ends at a corner are different,
the corner is determined by them, and a set of at least three ends is the set of ends at a corner
as soon as all its proper nonempty subsets are. -/
theorem isNonpositivelyCurved_iff :
    K.IsNonpositivelyCurved ↔
      (∀ (n : ℕ) (e : K.cell n) (c : Fin n → Bool) (i j : Fin n) (a : K.End),
        K.IsEdgeAt e c i a → K.IsEdgeAt e c j a → i = j) ∧
      (∀ (n : ℕ) (e e' : K.cell (n + 1)) (c c' : Fin (n + 1) → Bool),
        K.endsAt e c = K.endsAt e' c' → e = e' ∧ c = c') ∧
      ∀ s : Finset K.End, 3 ≤ s.card →
        (∀ t ⊂ s, t.Nonempty → ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = t) →
          ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = s := by
  classical
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun s hs hfaces => h₃ s (Finset.card_pos.1 (by omega)) ?_⟩
    intro a ha b hb hab
    have hlt : ({a, b} : Finset K.End) ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨by simp [Finset.insert_subset_iff,
        Finset.mem_coe.1 ha, Finset.mem_coe.1 hb], fun h => ?_⟩
      rw [← h] at hs
      exact absurd (hs.trans Finset.card_le_two) (by omega)
    obtain ⟨n, e, c, hec⟩ := hfaces _ hlt ⟨a, by simp⟩
    obtain ⟨e', c', -, h⟩ := exists_endsAt_eq_of_subset K e c
      (t := ({a, b} : Finset K.End)) hec.symm.subset
    rw [Finset.coe_pair] at h
    generalize hk : ({a, b} : Finset K.End).card = k at e' c' h
    obtain rfl : k = 2 := hk.symm.trans (Finset.card_pair hab)
    exact ⟨hab, e', c', h⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun s hs hp => ?_⟩
    suffices H : ∀ t : Finset K.End, t.Nonempty → t ⊆ s →
        ∃ (n : ℕ) (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = t from H s hs subset_rfl
    intro t
    induction t using Finset.strongInduction with
    | H t ih =>
      intro ht hts
      rcases Nat.lt_or_ge t.card 3 with hcard | hcard
      · obtain hone | htwo : t.card = 1 ∨ t.card = 2 := by
          have := ht.card_pos
          omega
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hone
          exact ⟨1, a.1, fun _ => a.2, by rw [endsAt_one, Finset.coe_singleton]⟩
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 htwo
          obtain ⟨-, e, c, h⟩ := hp (hts (Finset.mem_insert_self a _))
            (hts (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab
          exact ⟨2, e, c, h.trans (Finset.coe_pair).symm⟩
      · exact h₃ t hcard fun r hr hrne => ih r hr hrne (hr.subset.trans hts)

/-- The intersection of two closed cubes is a face of each or is empty. -/
def MeetInFaces : Prop :=
  ∀ (n k : ℕ) (e : K.cell n) (f : K.cell k),
    (Set.range (K.map e) ∩ Set.range (K.map f)).Nonempty →
      ∃ (F : Set (Fin n)) (d : Fin n → Bool),
        Set.range (K.map e) ∩ Set.range (K.map f) =
          K.map e '' {x | ∀ i ∈ F, x i = endPoint (d i)}

/-- **In a complex whose closed cubes embed and meet in common faces the links are simplicial
complexes**: the simplex of a corner has different vertices and is determined by them. -/
theorem links_simplicial_of_regular (hinj : ∀ (n : ℕ) (e : K.cell n), Function.Injective (K.map e))
    (hmeet : MeetInFaces K) :
    (∀ (n : ℕ) (e : K.cell n) (c : Fin n → Bool) (i j : Fin n) (a : K.End),
        K.IsEdgeAt e c i a → K.IsEdgeAt e c j a → i = j) ∧
      ∀ (n : ℕ) (e e' : K.cell (n + 1)) (c c' : Fin (n + 1) → Bool),
        K.endsAt e c = K.endsAt e' c' → e = e' ∧ c = c' := by
  have hcorner : ∀ {n : ℕ} {c c' : Fin n → Bool}, corner c = corner c' → c = c' := fun h =>
    funext fun j => StandardCube.endPoint_injective (congrFun h j)
  refine ⟨fun n e c i j a hi hj => ?_, fun n e e' c c' h => ?_⟩
  · have h := K.origin_reverse_side e c i
    rw [← hi.eq_side, hj.eq_side, K.origin_reverse_side] at h
    have := congrFun (hcorner (hinj n e h)) i
    by_contra hne
    simp [Function.update_of_ne hne] at this
  · have hfull : ∀ (e e' : K.cell (n + 1)) (c c' : Fin (n + 1) → Bool),
        K.endsAt e c = K.endsAt e' c' → Set.range (K.map e) ⊆ Set.range (K.map e') := by
      intro e e' c c' h
      have hside : ∀ i, ∃ j, K.side e c i = K.side e' c' j := fun i => by
        have : K.side e c i ∈ K.endsAt e' c' := h ▸ ⟨i, K.isEdgeAt_side e c i⟩
        obtain ⟨j, hj⟩ := this
        exact ⟨j, hj.eq_side⟩
      have h0 : K.map e (corner c) ∈ Set.range (K.map e') := by
        obtain ⟨j, hj⟩ := hside 0
        rw [← K.origin_side e c 0, hj, K.origin_side]
        exact ⟨_, rfl⟩
      obtain ⟨F, d, hF⟩ := hmeet _ _ e e' ⟨_, ⟨_, rfl⟩, h0⟩
      have hin : ∀ x : Cube (n + 1), K.map e x ∈ Set.range (K.map e') →
          ∀ i ∈ F, x i = endPoint (d i) := fun x hx => by
        obtain ⟨w, hw, hz⟩ := (hF ▸ ⟨⟨x, rfl⟩, hx⟩ :
          K.map e x ∈ K.map e '' {x | ∀ i ∈ F, x i = endPoint (d i)})
        exact hinj _ e hz ▸ hw
      have hfree : ∀ i, i ∉ F := fun i hi => by
        have h₂ := hin (corner (Function.update c i (!c i))) (by
          obtain ⟨j, hj⟩ := hside i
          rw [← K.origin_reverse_side e c i, hj, K.origin_reverse_side]
          exact ⟨_, rfl⟩) i hi
        have := StandardCube.endPoint_injective ((hin _ h0 i hi).trans h₂.symm)
        simp at this
      rintro _ ⟨x, rfl⟩
      have : K.map e x ∈ K.map e '' {x | ∀ i ∈ F, x i = endPoint (d i)} :=
        ⟨x, fun i hi => absurd hi (hfree i), rfl⟩
      rw [← hF] at this
      exact this.2
    obtain rfl : e = e' := by
      obtain ⟨y, hy⟩ := hfull e e' c c' h ⟨midpoint (n + 1), rfl⟩
      obtain ⟨k, ψ, g, w, hw, rfl, hg⟩ := K.exists_rep e' y
      rw [hg] at hy
      have he := K.eq_of_interior_eq hw (isInterior_midpoint _) hy
      simp only [Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      simp only [heq_eq_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hψ : Set.range ψ.free = Set.univ := Set.range_eq_univ.2
        (Finite.injective_iff_surjective.1 ψ.free.injective)
      have hyint : IsInterior (ψ.apply (midpoint (n + 1))) := fun j =>
        (ψ.mem_range_free_iff (isInterior_midpoint _) j).1 (hψ ▸ Set.mem_univ j)
      have := K.eq_of_interior_eq hyint (isInterior_midpoint _) (hg (midpoint _))
      simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at this
      exact this.1.symm
    refine ⟨rfl, hcorner (hinj _ e ?_)⟩
    obtain ⟨i, hi⟩ : K.side e c 0 ∈ K.endsAt e c' := h ▸ ⟨0, K.isEdgeAt_side e c 0⟩
    rw [← K.origin_side e c 0, hi.eq_side, K.origin_side]

end FurtherTheory.CubeComplexes
