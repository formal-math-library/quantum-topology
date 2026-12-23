/-
Complexes on numbered points given by lists of triangles, with orientations and frames.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.TriangleListModel

/-!
# Complexes with listed triangles

A complex in a vector space is listed when numbered points span it, the triangles being those of a
finite set of triples of numbers.  Its singular edges, orientations of regions and frames are then
given by tables, as for the complexes on basis vectors of
`Geometry.SimplicialComplex.TriangleModel`.

## Main definitions

* `FurtherTheory.ShadowFrames.IsListed`: complexes with listed triangles.
* `FurtherTheory.ShadowFrames.IsListed.orientation`, `FurtherTheory.ShadowFrames.IsListed.frame`.
-/

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {n : ℕ}

/-- The faces of `T` are the triangles of `Δ` and their faces, on the points `p`. -/
structure IsListed (T : Geometry.SimplicialComplex ℝ E) (Δ : Finset (Finset (Fin n)))
    (p : Fin n → E) : Prop where
  injective : Function.Injective p
  mem_faces_iff (s : Finset E) :
    s ∈ T.faces ↔ ∃ u : Finset (Fin n), (u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t) ∧ u.image p = s

namespace IsListed

variable {T : Geometry.SimplicialComplex ℝ E} {Δ : Finset (Finset (Fin n))} {p : Fin n → E}
  (h : IsListed T Δ p)

include h

theorem eq_image_of_mem_faces {s : Finset E} (hs : s ∈ T.faces) {x : E} (hx : x ∈ s) :
    ∃ i, p i = x := by
  obtain ⟨u, -, rfl⟩ := (h.mem_faces_iff s).1 hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, rfl⟩

theorem image_mem_faces (u : Finset (Fin n)) :
    u.image p ∈ T.faces ↔ u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t := by
  rw [h.mem_faces_iff]
  exact ⟨fun ⟨u', hu, e⟩ => Finset.image_injective h.injective e ▸ hu, fun hu => ⟨u, hu, rfl⟩⟩

theorem finite_faces : T.faces.Finite := by
  refine ((Finset.univ : Finset (Finset (Fin n))).finite_toSet.image
    fun u => u.image p).subset fun s hs => ?_
  obtain ⟨u, -, rfl⟩ := (h.mem_faces_iff s).1 hs
  exact ⟨u, Finset.mem_univ _, rfl⟩

/-- Listings of faces are listings of their numbers. -/
theorem isOrderedFace_iff {m : ℕ} (v : Fin (m + 1) → E) :
    T.IsOrderedFace v ↔ ∃ a : Fin (m + 1) → Fin n, v = p ∘ a ∧ Function.Injective a ∧
      ∃ t ∈ Δ, Finset.univ.image a ⊆ t := by
  constructor
  · rintro ⟨hi, hv⟩
    choose a ha using fun i => h.eq_image_of_mem_faces hv
      (Finset.mem_image_of_mem v (Finset.mem_univ i))
    refine ⟨a, funext fun i => (ha i).symm, fun i j e => hi (by rw [← ha i, ← ha j, e]), ?_⟩
    rw [show v = p ∘ a from funext fun i => (ha i).symm, ← Finset.image_image] at hv
    exact ((h.image_mem_faces _).1 hv).2
  · rintro ⟨a, rfl, hi, ht⟩
    refine ⟨h.injective.comp hi, ?_⟩
    rw [← Finset.image_image, h.image_mem_faces]
    exact ⟨Finset.univ_nonempty.image a, ht⟩

section Singular

variable (hΔ : ∀ t ∈ Δ, t.card = 3)

include hΔ

/-- A singular edge joins two numbered points in three of the triangles. -/
theorem isSingularEdge_iff (w x : E) :
    T.IsSingularEdge w x ↔ ∃ i j : Fin n, w = p i ∧ x = p j ∧ i ≠ j ∧
      3 ≤ (Δ.filter fun t => i ∈ t ∧ j ∈ t).card := by
  have key : ∀ i j : Fin n, {t | t ∈ T.faces ∧ t.card = 3 ∧ p i ∈ t ∧ p j ∈ t} =
      ((Δ.filter fun t => i ∈ t ∧ j ∈ t).image fun u => u.image p : Finset (Finset E)) := by
    intro i j
    ext s
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨hs, hc, hi, hj⟩
      obtain ⟨u, ⟨-, t, ht, hut⟩, rfl⟩ := (h.mem_faces_iff s).1 hs
      rw [Finset.card_image_of_injective _ h.injective] at hc
      obtain rfl : u = t := Finset.eq_of_subset_of_card_le hut (by rw [hc, hΔ t ht])
      exact ⟨u, ⟨ht, h.injective.mem_finset_image.1 hi, h.injective.mem_finset_image.1 hj⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hi, hj⟩, rfl⟩
      exact ⟨(h.image_mem_faces u).2 ⟨⟨i, hi⟩, u, hu, subset_rfl⟩,
        by rw [Finset.card_image_of_injective _ h.injective, hΔ u hu],
        Finset.mem_image_of_mem p hi, Finset.mem_image_of_mem p hj⟩
  constructor
  · rintro ⟨hne, h'⟩
    obtain ⟨t, ht, -, hw, hx⟩ := Set.encard_ne_zero.1 (fun h0 : Set.encard
      {t | t ∈ T.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t} = 0 => by
        rw [h0] at h'; exact absurd h' (by simp))
    obtain ⟨i, rfl⟩ := h.eq_image_of_mem_faces ht hw
    obtain ⟨j, rfl⟩ := h.eq_image_of_mem_faces ht hx
    rw [key, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ (Finset.image_injective h.injective),
      Nat.ofNat_le_cast] at h'
    exact ⟨i, j, rfl, rfl, fun e => hne (congrArg p e), h'⟩
  · rintro ⟨i, j, rfl, rfl, hij, h'⟩
    refine ⟨fun e => hij (h.injective e), ?_⟩
    rw [key, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ (Finset.image_injective h.injective), Nat.ofNat_le_cast]
    exact h'

theorem branches_eq (i : Fin n) : T.branches (p i) = p '' (nbrs Δ i : Set (Fin n)) := by
  ext x
  simp only [branches, Set.mem_ofPred_eq, h.isSingularEdge_iff hΔ, Set.mem_image, nbrs,
    Finset.coe_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', j, e, rfl, h'⟩
    exact ⟨j, h.injective e ▸ h', rfl⟩
  · rintro ⟨j, h', rfl⟩
    exact ⟨i, j, rfl, rfl, h'⟩

theorem ncard_branches (i : Fin n) : (T.branches (p i)).ncard = (nbrs Δ i).card := by
  rw [h.branches_eq hΔ, Set.ncard_image_of_injective _ h.injective, Set.ncard_coe_finset]

/-- A vertex with singular edges has a number. -/
theorem exists_eq_of_branches {w : E} (hw : (T.branches w).ncard ≠ 0) : ∃ i, p i = w := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hw
  obtain ⟨i, j, e, -⟩ := (h.isSingularEdge_iff hΔ w x).1 hx
  exact ⟨i, e.symm⟩

theorem sameCorner_of_near {i : Fin n} {s t : Finset (Fin n)} (hst : Near Δ i s t) :
    T.SameCorner (p i) (s.image p) (t.image p) := by
  rcases hst with rfl | ⟨hs, ht, z, hz, hiz, hc⟩
  · exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨(h.image_mem_faces s).2 ⟨?_, s, hs, subset_rfl⟩,
      (h.image_mem_faces t).2 ⟨?_, t, ht, subset_rfl⟩, ?_, ?_, p z, ?_, ?_, ?_⟩
    · exact Finset.card_pos.1 (by rw [hΔ s hs]; norm_num)
    · exact Finset.card_pos.1 (by rw [hΔ t ht]; norm_num)
    · rw [Finset.card_image_of_injective _ h.injective, hΔ s hs]
    · rw [Finset.card_image_of_injective _ h.injective, hΔ t ht]
    · rw [← Finset.image_inter _ _ h.injective, hz, Finset.image_insert, Finset.image_singleton]
    · exact fun e => hiz (h.injective e)
    · rw [h.isSingularEdge_iff hΔ]
      rintro ⟨i', z', e, e', -, h'⟩
      rw [← h.injective e, ← h.injective e'] at h'
      omega

/-- The triangles are those of `Δ`. -/
theorem exists_image_eq {s : Finset E} (hs : s ∈ T.faces) (hc : s.card = 3) :
    ∃ t ∈ Δ, t.image p = s := by
  obtain ⟨u, ⟨-, t, ht, hut⟩, rfl⟩ := (h.mem_faces_iff s).1 hs
  rw [Finset.card_image_of_injective _ h.injective] at hc
  exact ⟨t, ht, by rw [Finset.eq_of_subset_of_card_le hut (by rw [hc, hΔ t ht])]⟩

/-- What is kept across the edges that are not singular is kept in every corner. -/
theorem eq_of_sameCorner {κ : Type*} {c : Finset E → κ} {d : Finset (Fin n) → κ}
    (hc : ∀ t ∈ Δ, c (t.image p) = d t)
    (hd : ∀ s ∈ Δ, ∀ t ∈ Δ, ∀ i j, s ∩ t = {i, j} → i ≠ j →
      (Δ.filter fun u => i ∈ u ∧ j ∈ u).card < 3 → d s = d t)
    {w : E} {s t : Finset E} (hst : T.SameCorner w s t) : c s = c t := by
  induction hst with
  | refl => rfl
  | tail _ h' ih =>
    obtain ⟨hs, ht, hs3, ht3, z, hz, hwz, hn⟩ := h'
    obtain ⟨a, ha, rfl⟩ := h.exists_image_eq hΔ hs hs3
    obtain ⟨b, hb, rfl⟩ := h.exists_image_eq hΔ ht ht3
    rw [← Finset.image_inter _ _ h.injective] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hz ▸ Finset.mem_insert_self w {z})
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hz ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self z))
    rw [← Finset.image_singleton, ← Finset.image_insert] at hz
    have hij : i ≠ j := fun e => hwz (congrArg p e)
    rw [ih, hc a ha, hc b hb]
    refine hd a ha b hb i j (Finset.image_injective h.injective hz) hij ?_
    by_contra h3
    exact hn ((h.isSingularEdge_iff hΔ _ _).2 ⟨i, j, rfl, rfl, hij, not_lt.1 h3⟩)

end Singular

section Tables

variable [NeZero n]

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] h in
/-- The number of a point. -/
def number (p : Fin n → E) (w : E) : Fin n :=
  Function.invFun p w

theorem number_apply (i : Fin n) : number p (p i) = i :=
  Function.leftInverse_invFun h.injective i

theorem number_comp {m : ℕ} (a : Fin m → Fin n) : number p ∘ p ∘ a = a :=
  funext fun l => h.number_apply (a l)

variable (hΔ : ∀ t ∈ Δ, t.card = 3)

include hΔ

open Classical in
/-- The orientation of regions with the table `f` of signs. -/
def orientation (f : (Fin 3 → Fin n) → ℤ)
    (hf : ∀ a, Function.Injective a → (∃ t ∈ Δ, Finset.univ.image a ⊆ t) → f a = 1 ∨ f a = -1)
    (hp : ∀ a (π : Equiv.Perm (Fin 3)), Function.Injective a →
      (∃ t ∈ Δ, Finset.univ.image a ⊆ t) → f (a ∘ π) = (Equiv.Perm.sign π : ℤ) * f a)
    (ho : ∀ a b x y : Fin n, a ≠ b → (∀ c ∈ [a, b], Function.Injective ![c, x, y] ∧
      ∃ t ∈ Δ, Finset.univ.image ![c, x, y] ⊆ t) →
        (Δ.filter fun u => x ∈ u ∧ y ∈ u).card < 3 → f ![a, x, y] = -f ![b, x, y]) :
    T.RegionOrientation where
  toFun v := if T.IsOrderedFace v then f (number p ∘ v) else 0
  toFun_eq_zero v hv := if_neg hv
  toFun_eq_one_or v hv := by
    rw [if_pos hv]
    obtain ⟨a, rfl, hi, ht⟩ := (h.isOrderedFace_iff v).1 hv
    rw [h.number_comp]
    exact hf a hi ht
  toFun_comp_perm v π := by
    by_cases hv : T.IsOrderedFace v
    · obtain ⟨a, rfl, hi, ht⟩ := (h.isOrderedFace_iff v).1 hv
      have h' : T.IsOrderedFace ((p ∘ a) ∘ π) := by
        refine (h.isOrderedFace_iff _).2 ⟨a ∘ π, rfl, hi.comp π.injective, ?_⟩
        obtain ⟨t, ht, hs⟩ := ht
        exact ⟨t, ht, fun x hx => by
          obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
          exact hs (Finset.mem_image_of_mem a (Finset.mem_univ _))⟩
      rw [if_pos hv, if_pos h', Function.comp_assoc, h.number_comp, h.number_comp, hp a π hi ht]
    · have h' : ¬T.IsOrderedFace (v ∘ π) := fun hv' => hv
        ⟨by simpa [Function.comp_assoc] using hv'.1.comp π.symm.injective, by
          have e : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
            rw [← Finset.image_image, Finset.image_univ_equiv]
          exact e ▸ hv'.2⟩
      rw [if_neg hv, if_neg h', mul_zero]
  opposite a b x y hab hs ha hb := by
    obtain ⟨u, hu, hui, hut⟩ := (h.isOrderedFace_iff _).1 ha
    obtain ⟨u', hu', hui', hut'⟩ := (h.isOrderedFace_iff _).1 hb
    rw [if_pos ha, if_pos hb]
    have e₁ : u' 1 = u 1 := h.injective ((congrFun hu' 1).symm.trans (congrFun hu 1))
    have e₂ : u' 2 = u 2 := h.injective ((congrFun hu' 2).symm.trans (congrFun hu 2))
    have eu : ![u 0, u 1, u 2] = u := by ext l; fin_cases l <;> rfl
    have eu' : ![u' 0, u 1, u 2] = u' := by ext l; fin_cases l <;> simp [e₁, e₂]
    have := ho (u 0) (u' 0) (u 1) (u 2)
      (fun e => hab ((congrFun hu 0).trans ((congrArg p e).trans (congrFun hu' 0).symm)))
      (by simp [eu, eu', hui, hui', hut, hut']) (by
        by_contra hc
        exact hs ((h.isSingularEdge_iff hΔ _ _).2
          ⟨u 1, u 2, congrFun hu 1, congrFun hu 2, fun e => absurd (hui e) (by decide), by omega⟩))
    rw [hu, hu', h.number_comp, h.number_comp]
    rwa [eu, eu'] at this

/-- The frame with the tables `side`, `first`, `pr` and `quad`. -/
def frame (side : Fin n → Fin n → Fin 3 → Fin n) (first : Fin n → Fin n → Bool)
    (pr : Fin n → Fin 2 → Fin n) (quad : Fin n → Fin 4 → Fin n)
    (hs : ∀ i, ∀ j ∈ nbrs Δ i, Function.Injective (side i j) ∧ ∀ y,
      (Function.Injective ![i, j, y] ∧ ∃ t ∈ Δ, Finset.univ.image ![i, j, y] ⊆ t) ↔
        y ∈ Finset.univ.image (side i j))
    (hf : ∀ i, ∀ j ∈ nbrs Δ i, first i j = !first j i)
    (hp : ∀ i, (nbrs Δ i).card = 2 → Finset.univ.image (pr i) = nbrs Δ i ∧ ∀ l : Fin 3,
      Near Δ i {i, pr i 0, side i (pr i 0) l} {i, pr i 1, side i (pr i 1) l.rev})
    (hq : ∀ i, (nbrs Δ i).card = 4 → Finset.univ.image (quad i) = nbrs Δ i ∧
      ∀ p q a c, planarTarget p a = q → planarTarget q c = p →
        Near Δ i {i, quad i p, side i (quad i p) a} {i, quad i q, side i (quad i q) c}) :
    T.GermFrame where
  side w x l := p (side (number p w) (number p x) l)
  isFirst w x := first (number p w) (number p x) = true
  pairNumbering w l := p (pr (number p w) l)
  quadNumbering w l := p (quad (number p w) l)
  side_spec w x hwx := by
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (h.isSingularEdge_iff hΔ w x).1 hwx
    obtain ⟨hinj, hrange⟩ := hs i j (by simp [nbrs, hij, hc])
    simp only [h.number_apply]
    refine ⟨h.injective.comp hinj, fun y => ?_⟩
    rw [h.isOrderedFace_iff]
    constructor
    · rintro ⟨a, ha, hai, hat⟩
      have h0 : a 0 = i := h.injective (congrFun ha 0).symm
      have h1 : a 1 = j := h.injective (congrFun ha 1).symm
      have ea : ![i, j, a 2] = a := by ext l; fin_cases l <;> simp [h0, h1]
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1 ((hrange (a 2)).1 ⟨by rwa [ea], by rwa [ea]⟩)
      exact ⟨l, (congrArg p hl).trans (congrFun ha 2).symm⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨hi', ht'⟩ := (hrange (side i j l)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ l))
      exact ⟨![i, j, side i j l], by ext m; fin_cases m <;> rfl, hi', ht'⟩
  isFirst_spec w x hwx := by
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (h.isSingularEdge_iff hΔ w x).1 hwx
    have := hf i j (by simp [nbrs, hij, hc])
    simp [h.number_apply, this]
  pair_spec w hw := by
    obtain ⟨i, rfl⟩ := h.exists_eq_of_branches hΔ (w := w) (by omega)
    rw [h.ncard_branches hΔ] at hw
    obtain ⟨hr, hc⟩ := hp i hw
    simp only [h.number_apply]
    refine ⟨?_, fun l => ?_⟩
    · rw [h.branches_eq hΔ, ← hr, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.range_comp']
    · simpa [Finset.image_insert] using h.sameCorner_of_near hΔ (hc l)
  quad_spec w hw := by
    obtain ⟨i, rfl⟩ := h.exists_eq_of_branches hΔ (w := w) (by omega)
    rw [h.ncard_branches hΔ] at hw
    obtain ⟨hr, hc⟩ := hq i hw
    simp only [h.number_apply]
    refine ⟨?_, fun p' q a c hpq hqp => ?_⟩
    · rw [h.branches_eq hΔ, ← hr, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.range_comp']
    · simpa [Finset.image_insert] using h.sameCorner_of_near hΔ (hc p' q a c hpq hqp)

end Tables

end IsListed

end FurtherTheory.ShadowFrames

end
