import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.Topology.PiecewiseLinear.Shadow.StateSum
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-!
# Sets of triangles as simplicial complexes

A finite set of three-element sets generates a simplicial complex, which the standard basis
vectors realise in a vector space. The Euler characteristic of the set of triangles is that of
the complex, and its coherent orientations are the orientations of the complex in dimension two.
-/

open Finset Geometry

namespace Published3.Links.TriangleSurface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- The simplicial complex that a set of triangles generates: its simplices are the nonempty
parts of the triangles. -/
def complex (T : Finset (Finset α)) : PreAbstractSimplicialComplex α where
  faces := {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}
  isRelLowerSet_faces := fun _ ⟨h, t, ht, hst⟩ =>
    ⟨h, fun _ hu hn => ⟨hn, t, ht, hu.trans hst⟩⟩

/-- The geometric simplicial complex of a set of triangles, on the standard basis vectors. -/
noncomputable def realization (T : Finset (Finset α)) : SimplicialComplex ℝ (α →₀ ℝ) :=
  SimplicialComplex.onFinsupp (complex T)

/-- The embedding of the points as standard basis vectors. -/
noncomputable def basisVector : α ↪ (α →₀ ℝ) :=
  ⟨fun a => Finsupp.single a 1, Finsupp.single_left_injective one_ne_zero⟩

/-- The simplices of the geometric complex are the images of those of the abstract one. -/
theorem mem_realization {s : Finset (α →₀ ℝ)} :
    s ∈ (realization T).faces ↔ ∃ u ∈ (complex T).faces, u.map basisVector = s := by
  simp only [map_eq_image]
  rfl

/-- The simplices of the complex are the vertices, the edges and the triangles of the set. -/
theorem mem_complex_iff (hT : ∀ t ∈ T, t.card = 3) {s : Finset α} :
    s ∈ (complex T).faces ↔ s ∈ (Canon.TriangleSurface.vertices T).map ⟨_, singleton_injective⟩ ∪
      Canon.TriangleSurface.edges T ∪ T := by
  simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, Canon.TriangleSurface.mem_vertices,
    Canon.TriangleSurface.mem_edges]
  constructor
  · rintro ⟨hs, t, ht, hst⟩
    have h1 := card_pos.2 hs
    have h3 := card_le_card hst
    rw [hT t ht] at h3
    rcases (by omega : s.card = 1 ∨ s.card = 2 ∨ s.card = 3) with h | h | h
    · obtain ⟨v, rfl⟩ := card_eq_one.1 h
      exact Or.inl (Or.inl ⟨v, ⟨t, ht, singleton_subset_iff.1 hst⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨h, t, ht, hst⟩)
    · exact Or.inr (eq_of_subset_of_card_le hst (by rw [hT t ht, h]) ▸ ht)
  · rintro ((⟨v, ⟨t, ht, hv⟩, rfl⟩ | ⟨h, t, ht, hst⟩) | ht)
    · exact ⟨singleton_nonempty v, t, ht, singleton_subset_iff.2 hv⟩
    · exact ⟨card_pos.1 (by omega), t, ht, hst⟩
    · exact ⟨card_pos.1 (by rw [hT s ht]; omega), s, ht, Subset.rfl⟩

/-- The Euler characteristic of a set of triangles is that of the simplicial complex which the
triangles generate. -/
theorem eulerChar_realization (hT : ∀ t ∈ T, t.card = 3) :
    (realization T).eulerChar = Canon.TriangleSurface.eulerChar T := by
  have hF : (realization T).faces =
      (((Canon.TriangleSurface.vertices T).map ⟨_, singleton_injective⟩ ∪
        Canon.TriangleSurface.edges T ∪ T).map (mapEmbedding basisVector).toEmbedding :
          Finset (Finset (α →₀ ℝ))) := by
    ext s
    rw [mem_realization, mem_coe, mem_map]
    exact exists_congr fun u => and_congr (mem_complex_iff hT) Iff.rfl
  have hsum : ∀ (S : Finset (Finset α)) (n : ℕ), (∀ s ∈ S, s.card = n) →
      ∑ s ∈ S, (-1 : ℤ) ^ (((mapEmbedding (basisVector (α := α))).toEmbedding s).card + 1) =
        S.card * (-1) ^ (n + 1) := fun S n h => by
    rw [sum_congr rfl fun s hs => by
      rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map, h s hs], sum_const,
      nsmul_eq_mul]
  have h1 : ∀ s ∈ (Canon.TriangleSurface.vertices T).map ⟨_, singleton_injective⟩,
      s.card = 1 := fun s hs => by
    obtain ⟨v, -, rfl⟩ := mem_map.1 hs
    exact card_singleton v
  have h2 : ∀ s ∈ Canon.TriangleSurface.edges T, s.card = 2 := fun s hs =>
    (Canon.TriangleSurface.mem_edges.1 hs).1
  rw [SimplicialComplex.eulerChar,
    finsum_set_coe_eq_finsum_mem (f := fun s : Finset (α →₀ ℝ) => (-1 : ℤ) ^ (s.card + 1)), hF,
    finsum_mem_coe_finset, sum_map, sum_union, sum_union]
  · rw [hsum _ 1 h1, hsum _ 2 h2, hsum _ 3 hT, Canon.TriangleSurface.eulerChar, card_map]
    ring
  · exact disjoint_left.2 fun s hs hs' => by simpa [h1 s hs] using h2 s hs'
  · refine disjoint_left.2 fun s hs hs' => ?_
    rcases mem_union.1 hs with h | h
    · simpa [h1 s h] using hT s hs'
    · simpa [h2 s h] using hT s hs'

/-- The listings of the triangles of the complex are those of the triangles of the set. -/
theorem isOrderedFace_iff (hT : ∀ t ∈ T, t.card = 3) {v : Fin 3 → α →₀ ℝ} :
    (realization T).IsOrderedFace v ↔ ∃ a b c, ({a, b, c} : Finset α) ∈ T ∧
      v = ![basisVector a, basisVector b, basisVector c] := by
  constructor
  · rintro ⟨hv, hmem⟩
    obtain ⟨u, ⟨-, t, ht, hut⟩, hu⟩ := mem_realization.1 hmem
    have hu3 : u.card = 3 := by
      rw [← card_map basisVector, hu, card_image_of_injective _ hv, card_univ, Fintype.card_fin]
    have hget : ∀ i, ∃ a ∈ u, basisVector a = v i := fun i =>
      mem_map.1 (hu ▸ mem_image_of_mem v (mem_univ i))
    choose a ha hav using hget
    have hlist : v = ![basisVector (a 0), basisVector (a 1), basisVector (a 2)] := by
      funext i
      fin_cases i <;> simp [hav]
    refine ⟨a 0, a 1, a 2, ?_, hlist⟩
    have hu' : u = {a 0, a 1, a 2} := map_injective basisVector (by
      rw [hu, hlist]
      ext x
      simp [Fin.exists_fin_succ, eq_comm])
    rw [← hu', eq_of_subset_of_card_le hut (by rw [hT t ht, hu3])]
    exact ht
  · rintro ⟨a, b, c, h, rfl⟩
    obtain ⟨hab, hbc, hac⟩ := Canon.TriangleSurface.ne_of_card_eq_three (hT _ h)
    refine ⟨?_, mem_realization.2 ⟨{a, b, c}, ⟨by simp, _, h, Subset.rfl⟩, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · ext x
      simp [Fin.exists_fin_succ, eq_comm]

/-- A function of three points that changes sign under the adjacent transpositions is multiplied
by the sign of any permutation. -/
theorem comp_perm_eq_sign_mul {X : Type*} {f : (Fin 3 → X) → ℤ}
    (h01 : ∀ v, f (v ∘ Equiv.swap 0 1) = -f v) (h12 : ∀ v, f (v ∘ Equiv.swap 1 2) = -f v)
    (v : Fin 3 → X) (π : Equiv.Perm (Fin 3)) :
    f (v ∘ π) = (Equiv.Perm.sign π : ℤ) * f v := by
  have hπ : π ∈ Submonoid.closure
      (Set.range fun i : Fin 2 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hπ using Submonoid.closure_induction generalizing v with
  | mem π hπ =>
    obtain ⟨i, rfl⟩ := hπ
    fin_cases i
    · simpa using h01 v
    · simpa using h12 v
  | one => simp
  | mul π σ _ _ h h' =>
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h', h, Equiv.Perm.sign_mul]
    push_cast
    ring

open Classical in
/-- The sign of a listing of a triangle: `1` for the positive orders and `-1` for the others. -/
noncomputable def listingSign (T : Finset (Finset α)) (P : α → α → α → Prop)
    (v : Fin 3 → α →₀ ℝ) : ℤ :=
  if (realization T).IsOrderedFace v then
    if ∃ a b c, v = ![basisVector a, basisVector b, basisVector c] ∧ P a b c then 1 else -1
  else 0

open Classical in
/-- The sign of the listing `a`, `b`, `c` of a triangle. -/
theorem listingSign_apply (hT : ∀ t ∈ T, t.card = 3) (P : α → α → α → Prop) {a b c : α}
    (h : ({a, b, c} : Finset α) ∈ T) :
    listingSign T P ![basisVector a, basisVector b, basisVector c] =
      if P a b c then 1 else -1 := by
  rw [listingSign, if_pos ((isOrderedFace_iff hT).2 ⟨a, b, c, h, rfl⟩)]
  refine if_congr ⟨?_, fun hP => ⟨a, b, c, rfl, hP⟩⟩ rfl rfl
  rintro ⟨a', b', c', he, hP⟩
  have h0 := basisVector.injective (congrFun he 0)
  have h1 := basisVector.injective (congrFun he 1)
  have h2 := basisVector.injective (congrFun he 2)
  rwa [h0, h1, h2]

/-- A rotation of a listing of a triangle keeps its class. -/
theorem rotate_iff {P : α → α → α → Prop} (hP : Canon.TriangleSurface.IsCoherent T P) {a b c : α}
    (h : ({a, b, c} : Finset α) ∈ T) : P a b c ↔ P b c a := by
  have h' : ({b, c, a} : Finset α) ∈ T := by convert h using 1; ext; simp; tauto
  have h'' : ({c, a, b} : Finset α) ∈ T := by convert h using 1; ext; simp; tauto
  exact ⟨hP.rotate a b c h, fun hp => hP.rotate c a b h'' (hP.rotate b c a h' hp)⟩

/-- Exchanging two neighbours in a listing changes its sign. -/
theorem listingSign_comp_swap (hT : ∀ t ∈ T, t.card = 3) {P : α → α → α → Prop}
    (hP : Canon.TriangleSurface.IsCoherent T P) (v : Fin 3 → α →₀ ℝ) :
    listingSign T P (v ∘ Equiv.swap 0 1) = -listingSign T P v ∧
      listingSign T P (v ∘ Equiv.swap 1 2) = -listingSign T P v := by
  by_cases hv : (realization T).IsOrderedFace v
  · obtain ⟨a, b, c, h, rfl⟩ := (isOrderedFace_iff hT).1 hv
    have h1 : ({b, a, c} : Finset α) ∈ T := by rwa [Finset.insert_comm]
    have h2 : ({a, c, b} : Finset α) ∈ T := by rwa [pair_comm]
    have e1 : ![basisVector a, basisVector b, basisVector c] ∘ Equiv.swap (0 : Fin 3) 1 =
        ![basisVector b, basisVector a, basisVector c] := by
      funext i
      fin_cases i <;> rfl
    have e2 : ![basisVector a, basisVector b, basisVector c] ∘ Equiv.swap (1 : Fin 3) 2 =
        ![basisVector a, basisVector c, basisVector b] := by
      funext i
      fin_cases i <;> rfl
    rw [e1, e2, listingSign_apply hT P h, listingSign_apply hT P h1, listingSign_apply hT P h2,
      ← rotate_iff hP (a := b) (b := a) h1, hP.swap a b c h]
    by_cases hp : P a b c <;> simp [hp]
  · have hσ : ∀ σ : Equiv.Perm (Fin 3), listingSign T P (v ∘ σ) = 0 := fun σ =>
      if_neg fun h => hv ⟨(σ.injective_comp v).1 h.1, by
        rw [← image_univ_equiv σ, image_image]
        exact h.2⟩
    rw [hσ, hσ, listingSign, if_neg hv, neg_zero, and_self]

/-- The orientation in dimension two that a coherent orientation of the triangles gives. -/
noncomputable def orientation (hT : ∀ t ∈ T, t.card = 3) {P : α → α → α → Prop}
    (hP : Canon.TriangleSurface.IsCoherent T P) : (realization T).Orientation 2 where
  toFun := listingSign T P
  toFun_eq_zero v hv := if_neg hv
  toFun_eq_one_or v hv := by
    rw [listingSign, if_pos hv]
    split_ifs <;> simp
  toFun_comp_perm := comp_perm_eq_sign_mul (fun v => (listingSign_comp_swap hT hP v).1)
    fun v => (listingSign_comp_swap hT hP v).2
  opposite a b g hab _ ha hb := by
    obtain ⟨a', x, y, h, he⟩ := (isOrderedFace_iff hT).1 ha
    obtain ⟨b', x', y', h', he'⟩ := (isOrderedFace_iff hT).1 hb
    have hx : x' = x := basisVector.injective ((congrFun he' 1).symm.trans (congrFun he 1))
    have hy : y' = y := basisVector.injective ((congrFun he' 2).symm.trans (congrFun he 2))
    subst hx hy
    have hne : a' ≠ b' := fun e => hab ((congrFun he 0).trans (e ▸ (congrFun he' 0).symm))
    have hrot : ∀ z, ({z, x', y'} : Finset α) = {x', y', z} := fun z => by
      ext; simp; tauto
    rw [he, he', listingSign_apply hT P h, listingSign_apply hT P h', rotate_iff hP h,
      rotate_iff hP h', hP.opposite x' y' a' b' (hrot a' ▸ h) (hrot b' ▸ h') hne]
    by_cases hp : P x' y' b' <;> simp [hp]

/-- An orientation of the complex in dimension two orients the triangles coherently. -/
theorem isCoherent_of_orientation (hT : ∀ t ∈ T, t.card = 3) (ω : (realization T).Orientation 2)
    {P : α → α → α → Prop} (hω : ∀ a b c, ({a, b, c} : Finset α) ∈ T →
      (P a b c ↔ ω.toFun ![basisVector a, basisVector b, basisVector c] = 1)) :
    Canon.TriangleSurface.IsCoherent T P := by
  have hrot : ∀ a b c : α, ω.toFun ![basisVector b, basisVector c, basisVector a] =
      ω.toFun ![basisVector a, basisVector b, basisVector c] := fun a b c => by
    have h := ω.toFun_comp_perm ![basisVector a, basisVector b, basisVector c] (finRotate 3)
    rw [sign_finRotate] at h
    convert h using 2
    · funext i
      fin_cases i <;> rfl
    · simp
  have hswap : ∀ a b c : α, ω.toFun ![basisVector b, basisVector a, basisVector c] =
      -ω.toFun ![basisVector a, basisVector b, basisVector c] := fun a b c => by
    have h := ω.toFun_comp_perm ![basisVector a, basisVector b, basisVector c] (Equiv.swap 0 1)
    rw [Equiv.Perm.sign_swap (by decide)] at h
    convert h using 2
    · funext i
      fin_cases i <;> rfl
    · simp
  have hone : ∀ a b c : α, ({a, b, c} : Finset α) ∈ T →
      ω.toFun ![basisVector a, basisVector b, basisVector c] = 1 ∨
        ω.toFun ![basisVector a, basisVector b, basisVector c] = -1 := fun a b c h =>
    ω.toFun_eq_one_or _ ((isOrderedFace_iff hT).2 ⟨a, b, c, h, rfl⟩)
  have hcyc : ∀ {a b c : α}, ({a, b, c} : Finset α) ∈ T → ({b, c, a} : Finset α) ∈ T :=
    fun h => by convert h using 1; ext; simp; tauto
  refine ⟨fun a b c h hp => ?_, fun a b c h => ?_, fun a b c d h h' hcd => ?_⟩
  · rw [hω _ _ _ (hcyc h), hrot, ← hω _ _ _ h]
    exact hp
  · rw [hω _ _ _ h, hω b a c (by rwa [Finset.insert_comm]), hswap]
    rcases hone _ _ _ h with e | e <;> simp [e]
  · have hc : ({c, a, b} : Finset α) ∈ T := hcyc (hcyc h)
    have hd : ({d, a, b} : Finset α) ∈ T := hcyc (hcyc h')
    have hop : ω.toFun ![basisVector c, basisVector a, basisVector b] =
        -ω.toFun ![basisVector d, basisVector a, basisVector b] :=
      ω.opposite (basisVector c) (basisVector d) ![basisVector a, basisVector b]
        (fun e => hcd (basisVector.injective e))
        (mem_realization.2 ⟨{a, b}, ⟨by simp, _, h, by simp [insert_subset_iff]⟩, by
          ext x; simp [Fin.exists_fin_succ, eq_comm]⟩)
        ((isOrderedFace_iff hT).2 ⟨c, a, b, hc, rfl⟩)
        ((isOrderedFace_iff hT).2 ⟨d, a, b, hd, rfl⟩)
    rw [hω _ _ _ h, hω _ _ _ h', hrot c a b, hrot d a b, hop]
    rcases hone _ _ _ hd with e | e <;> simp [e]

/-- A coherent orientation of a set of triangles is an orientation in dimension two of the
simplicial complex which the triangles generate: its positive orders are the listings with sign
`1`. -/
theorem isCoherent_iff_orientation (hT : ∀ t ∈ T, t.card = 3) (P : α → α → α → Prop) :
    Canon.TriangleSurface.IsCoherent T P ↔ ∃ ω : (realization T).Orientation 2,
      ∀ a b c, ({a, b, c} : Finset α) ∈ T →
        (P a b c ↔ ω.toFun ![basisVector a, basisVector b, basisVector c] = 1) := by
  constructor
  · intro hP
    refine ⟨orientation hT hP, fun a b c h => ?_⟩
    rw [show (orientation hT hP).toFun = listingSign T P from rfl, listingSign_apply hT P h]
    by_cases hp : P a b c <;> simp [hp]
  · rintro ⟨ω, hω⟩
    exact isCoherent_of_orientation hT ω hω

/-- An orientation of a complex in dimension two is one of its regions, when no edge lies in three
triangles; with such an edge there is none. -/
theorem exists_orientation_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (f : (Fin 3 → E) → ℤ) :
    (∃ ω : K.Orientation 2, ω.toFun = f) ↔
      (∀ x y, ¬K.IsSingularEdge x y) ∧ ∃ ε : K.RegionOrientation, ε.toFun = f := by
  have hface : ∀ {a x y : E}, K.IsOrderedFace ![a, x, y] → univ.image ![x, y] ∈ K.faces :=
    fun h => K.down_closed h.2 (fun z hz => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      exact mem_image.2 ⟨i.succ, mem_univ _, by fin_cases i <;> rfl⟩) (univ_nonempty.image _)
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨fun x y ⟨hxy, h3⟩ => ?_, ⟨ω.toFun, ω.toFun_eq_zero, ω.toFun_eq_one_or,
      ω.toFun_comp_perm, fun a b x y hab _ ha hb => ω.opposite a b ![x, y] hab (hface ha) ha hb⟩,
      rfl⟩
    obtain ⟨S, hS, hS3⟩ := Set.exists_subset_encard_eq h3
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.1 hS3
    have hthird : ∀ t ∈ ({t₁, t₂, t₃} : Set (Finset E)),
        ∃ z, t = {z, x, y} ∧ K.IsOrderedFace ![z, x, y] := fun t ht => by
      obtain ⟨htK, ht3, hx, hy⟩ := hS ht
      obtain ⟨z, hz, rfl⟩ := Canon.TriangleSurface.exists_eq_insert
        (u := {x, y}) (q := t) (by simp [insert_subset_iff, hx, hy]) (by rw [ht3, card_pair hxy])
      refine ⟨z, rfl, ?_, ?_⟩
      · simp only [mem_insert, mem_singleton, not_or] at hz
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · convert htK using 1
        ext w
        simp [Fin.exists_fin_succ, eq_comm]
    obtain ⟨a, rfl, ha⟩ := hthird t₁ (by simp)
    obtain ⟨b, rfl, hb⟩ := hthird t₂ (by simp)
    obtain ⟨c, rfl, hc⟩ := hthird t₃ (by simp)
    have e1 := ω.opposite a b ![x, y] (fun h => h12 (by rw [h])) (hface ha) ha hb
    have e2 := ω.opposite a c ![x, y] (fun h => h13 (by rw [h])) (hface ha) ha hc
    have e3 := ω.opposite b c ![x, y] (fun h => h23 (by rw [h])) (hface hb) hb hc
    rcases ω.toFun_eq_one_or _ ha with h | h <;> rw [Matrix.vecCons] at h <;> omega
  · rintro ⟨hK, ε, rfl⟩
    refine ⟨⟨ε.toFun, ε.toFun_eq_zero, ε.toFun_eq_one_or, ε.toFun_comp_perm,
      fun a b g hab _ ha hb => ?_⟩, rfl⟩
    have hg : g = ![g 0, g 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hg] at ha hb ⊢
    exact ε.opposite a b _ _ hab (hK _ _) ha hb

/-- A coherent orientation of a set of triangles is an orientation of the regions of the complex
which the triangles generate, in the case that no edge lies in three triangles; with such an edge
there is no coherent orientation. -/
theorem isCoherent_iff_regionOrientation (hT : ∀ t ∈ T, t.card = 3) (P : α → α → α → Prop) :
    Canon.TriangleSurface.IsCoherent T P ↔
      (∀ x y, ¬(realization T).IsSingularEdge x y) ∧ ∃ ε : (realization T).RegionOrientation,
        ∀ a b c, ({a, b, c} : Finset α) ∈ T →
          (P a b c ↔ ε.toFun ![basisVector a, basisVector b, basisVector c] = 1) := by
  rw [isCoherent_iff_orientation hT]
  constructor
  · rintro ⟨ω, hω⟩
    obtain ⟨hK, ε, hε⟩ := (exists_orientation_iff _ _).1 ⟨ω, rfl⟩
    exact ⟨hK, ε, hε ▸ hω⟩
  · rintro ⟨hK, ε, hε⟩
    obtain ⟨ω, hω⟩ := (exists_orientation_iff _ _).2 ⟨hK, ε, rfl⟩
    exact ⟨ω, hω ▸ hε⟩

end Published3.Links.TriangleSurface
