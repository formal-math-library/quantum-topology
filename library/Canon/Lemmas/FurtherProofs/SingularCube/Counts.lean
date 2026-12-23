/-
The maps of a cube of resolutions from the numbers of closed planar surfaces.
-/
import Canon.Lemmas.Khovanov.Odd.CircleComparison
import Canon.Lemmas.FurtherProofs.SingularCube.Points

/-!
# Planar unlinks from closed planar surfaces

Let the points of a diagram act on the groups at the vertices of its cube of resolutions, and let
the maps of the edges commute with them.  The groups are free on the labellings of the circles, and
the edges are Khovanov's maps up to signs, as soon as the numbers of closed planar surfaces are
known: all circles are born, there is at most one saddle, the points act, and all circles die.

## Main definitions

* `FurtherProofs.SingularCube.pointsMap`: several points act.
* `FurtherProofs.SingularCube.IsPlanarCount`: these numbers at a vertex.
* `FurtherProofs.SingularCube.IsSaddleCount`: these numbers at an edge.
* `FurtherProofs.SingularCube.IsMergerCount`: these numbers if one circle merges with the Hopf
  link.

## Main results

* `FurtherProofs.SingularCube.exists_forall_eq_smul_edgeMap_of_isPlanarCount`
* `FurtherProofs.SingularCube.exists_eq_restrict_of_isMergerCount`
-/

open Diagram SingularInstanton Function

namespace FurtherProofs.SingularCube

section Counts

variable {X C A : Type*} [AddCommGroup A] (c : X → C) (x : X → A →+ A) (g : A) (δ : A →+ ℤ)

/-- The points of the list `l` act on `a`. -/
def pointsMap (l : List X) (a : A) : A := l.foldr (fun e => x e) a

/-- Numbers of closed planar surfaces: all circles are born, the points of a list act, and all
circles die.  The number vanishes if a circle has no point, and it is a sign if each circle has one.
If it does not vanish, one point more makes it vanish. -/
structure IsPlanarCount : Prop where
  eq_zero (l : List X) (k : C) : (∀ e ∈ l, c e ≠ k) → δ (pointsMap x l g) = 0
  exists_eq (l : List X) : l.Nodup → (∀ k, ∃! e, e ∈ l ∧ c e = k) →
    ∃ s : ℤˣ, δ (pointsMap x l g) = s
  eq_zero_of_ne (l : List X) (e : X) : δ (pointsMap x l g) ≠ 0 → δ (pointsMap x (e :: l) g) = 0

/-- Numbers of closed planar surfaces with one saddle, after which its circles are `a` and `b`, or
`a` alone if `a = b`.  Here `g` is the value of the saddle on the births.  The circles at the saddle
count as one circle. -/
structure IsSaddleCount (a b : C) : Prop where
  eq_zero (l : List X) (k : C) : k ≠ a → k ≠ b → (∀ e ∈ l, c e ≠ k) → δ (pointsMap x l g) = 0
  exists_eq (l : List X) : l.Nodup → (∀ k, k ≠ a → k ≠ b → ∃! e, e ∈ l ∧ c e = k) →
    (∃! e, e ∈ l ∧ (c e = a ∨ c e = b)) → ∃ s : ℤˣ, δ (pointsMap x l g) = s
  eq_zero_of_ne (l : List X) (e : X) : δ (pointsMap x l g) ≠ 0 → δ (pointsMap x (e :: l) g) = 0

/-- Numbers of planar surfaces in which the circle `a` is born and merges with the Hopf link.  Here
`g` is the value of the merger on the births. -/
structure IsMergerCount (a : C) : Prop where
  eq_zero (l : List X) (k : C) : k ≠ a → (∀ e ∈ l, c e ≠ k) → δ (pointsMap x l g) = 0
  exists_eq (l : List X) : l.Nodup → (∀ k, k ≠ a → ∃! e, e ∈ l ∧ c e = k) → (∀ e ∈ l, c e ≠ a) →
    ∃ s : ℤˣ, δ (pointsMap x l g) = s
  eq_zero_of_ne (l : List X) (e : X) : δ (pointsMap x l g) ≠ 0 → δ (pointsMap x (e :: l) g) = 0

end Counts

/-- Elements with dual functionals are a basis, if the rank fits. -/
private theorem exists_equiv_of_dual {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (hK : ∃ (K : AddSubgroup (ι → ℤ)) (π : K →+ A), Surjective π) (μ : ι → A) (r : ι → A →+ ℤ)
    (h : ∀ i j, ∃ s : ℤˣ, r j (μ i) = if i = j then (s : ℤ) else 0) :
    ∃ φ : (ι → ℤ) ≃+ A, (∀ i, φ (Pi.single i 1) = μ i) ∧
      ∀ j, ∃ s : ℤˣ, ∀ a, φ.symm a j = s * r j a := by
  choose s hs using fun i => h i i
  let R : A →+ ι → ℤ := AddMonoidHom.pi fun j => (s j : ℤ) • r j
  have hR (i) : R (μ i) = Pi.single i 1 := funext fun j => by
    change (s j : ℤ) • r j (μ i) = _
    rcases eq_or_ne i j with rfl | hij
    · rw [hs, if_pos rfl, smul_eq_mul, Int.units_coe_mul_self, Pi.single_eq_same]
    · obtain ⟨t, ht⟩ := h i j
      rw [ht, if_neg hij, smul_zero, Pi.single_eq_of_ne hij.symm]
  have hsurj : Surjective R := fun f => ⟨∑ i, f i • μ i, by
    simp only [map_sum, map_zsmul, hR, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]⟩
  have hinj : Injective R := by
    obtain ⟨K, π, hπ⟩ := hK
    have h : Injective (R.comp π).toIntLinearMap :=
      OrzechProperty.injective_of_surjective_of_injective K.subtype.toIntLinearMap _
        K.subtype_injective (hsurj.comp hπ)
    refine (injective_iff_map_eq_zero R).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := hπ a
    rw [show b = 0 from h (ha.trans (map_zero _).symm), map_zero]
  refine ⟨(AddEquiv.ofBijective R ⟨hinj, hsurj⟩).symm, fun i => ?_, fun j => ⟨s j, fun a => rfl⟩⟩
  rw [AddEquiv.symm_apply_eq]
  exact (hR i).symm

section Points

variable {X A : Type*} [AddCommGroup A] {x : X → A →+ A}

private theorem pointsMap_append (l l' : List X) (a : A) :
    pointsMap x (l ++ l') a = pointsMap x l (pointsMap x l' a) := List.foldr_append ..

theorem pointsMap_zsmul (l : List X) (n : ℤ) (a : A) :
    pointsMap x l (n • a) = n • pointsMap x l a := by
  induction l with
  | nil => rfl
  | cons e l ih => exact (congrArg (x e) ih).trans (map_zsmul ..)

/-- The points of a list act, and a functional follows. -/
private def pointsDual (x : X → A →+ A) (δ : A →+ ℤ) (l : List X) : A →+ ℤ where
  toFun a := δ (pointsMap x l a)
  map_zero' := by simpa using congrArg δ (pointsMap_zsmul (x := x) l 0 0)
  map_add' a b := by
    rw [← map_add]
    refine congrArg δ ?_
    induction l with
    | nil => rfl
    | cons e l ih => exact (congrArg (x e) ih).trans (map_add ..)

variable (hx : ∀ e e' a, x e (x e' a) = x e' (x e a))
include hx

private theorem pointsMap_perm {l l' : List X} (h : l.Perm l') (a : A) :
    pointsMap x l a = pointsMap x l' a :=
  have : LeftCommutative fun e (a : A) => x e a := ⟨hx⟩
  h.foldr_eq a

private theorem pointsMap_comm (l : List X) (e : X) (a : A) :
    pointsMap x l (x e a) = x e (pointsMap x l a) := by
  have h := pointsMap_perm hx (List.perm_append_singleton e l) a
  rwa [pointsMap_append] at h

/-- No point acts twice. -/
private theorem pointsMap_eq_zero (hx' : ∀ e a, x e (x e a) = 0) {l : List X} (hl : ¬ l.Nodup)
    (a : A) : pointsMap x l a = 0 := by
  obtain ⟨e, he⟩ := List.exists_duplicate_iff_not_nodup.2 hl
  obtain ⟨l', hl'⟩ := (List.duplicate_iff_sublist.1 he).exists_perm_append
  rw [pointsMap_perm hx hl']
  exact hx' e _

end Points

section Words

variable {X C A : Type*} [AddCommGroup A] {c : X → C} {x : X → A →+ A} {p : C → X}

/-- The points of the circles in `S`. -/
private noncomputable def word (p : C → X) (S : Finset C) : List X := S.toList.map p

variable (hp : ∀ k, c (p k) = k)
include hp

private theorem mem_word {S : Finset C} {e : X} : e ∈ word p S ↔ c e ∈ S ∧ p (c e) = e := by
  simp only [word, List.mem_map, Finset.mem_toList]
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨k, hk, rfl⟩
  rw [hp]
  exact ⟨hk, rfl⟩

private theorem nodup_word (S : Finset C) : (word p S).Nodup :=
  S.nodup_toList.map (LeftInverse.injective hp)

private theorem existsUnique_mem_word {S : Finset C} {k : C} (hk : k ∈ S) :
    ∃! e, e ∈ word p S ∧ c e = k := by
  refine ⟨p k, ⟨(mem_word hp).2 (by simpa [hp] using hk), hp k⟩, ?_⟩
  rintro e ⟨he, rfl⟩
  exact ((mem_word hp).1 he).2.symm

variable [DecidableEq C] (hx : ∀ e e' a, x e (x e' a) = x e' (x e a))
include hx

omit hp in
private theorem pointsMap_insert {S : Finset C} {k : C} (hk : k ∉ S) (a : A) :
    pointsMap x (word p (insert k S)) a = x (p k) (pointsMap x (word p S) a) :=
  pointsMap_perm hx ((Finset.toList_insert hk).map p) a

private theorem pointsMap_sdiff {S U : Finset C} (hS : S ⊆ U) (a : A) :
    pointsMap x (word p (U \ S)) (pointsMap x (word p S) a) = pointsMap x (word p U) a := by
  rw [← pointsMap_append]
  refine pointsMap_perm hx ((List.perm_ext_iff_of_nodup ?_ (nodup_word hp U)).2 fun e => ?_) a
  · refine (nodup_word hp _).append (nodup_word hp _) fun e he he' => ?_
    exact (Finset.mem_sdiff.1 ((mem_word hp).1 he).1).2 ((mem_word hp).1 he').1
  · rw [List.mem_append, mem_word hp, mem_word hp, mem_word hp, Finset.mem_sdiff]
    have := @hS (c e)
    tauto

/-- The functionals of other circles vanish, if a circle without a point gives zero. -/
private theorem apply_eq_zero (hx' : ∀ e a, x e (x e a) = 0) {g : A} {δ : A →+ ℤ} {U : Finset C}
    (h0 : ∀ (l : List X), ∀ k ∈ U, (∀ e ∈ l, c e ≠ k) → δ (pointsMap x l g) = 0) {S T : Finset C}
    (hS : S ⊆ U) (hT : T ⊆ U) (hST : S ≠ T) :
    δ (pointsMap x (word p (U \ T)) (pointsMap x (word p S) g)) = 0 := by
  rw [← pointsMap_append]
  by_cases hTS : T ⊆ S
  · obtain ⟨k, hk, hk'⟩ := Finset.not_subset.1 fun h => hST (h.antisymm hTS)
    rw [pointsMap_eq_zero hx hx', map_zero]
    refine fun h => List.disjoint_of_nodup_append h (a := p k) ?_ ?_
    · rw [mem_word hp, hp, Finset.mem_sdiff]
      exact ⟨⟨hS hk, hk'⟩, rfl⟩
    · rw [mem_word hp, hp]
      exact ⟨hk, rfl⟩
  · obtain ⟨k, hk, hk'⟩ := Finset.not_subset.1 hTS
    refine h0 _ k (hT hk) fun e he => ?_
    rw [List.mem_append, mem_word hp, mem_word hp, Finset.mem_sdiff] at he
    rintro rfl
    tauto

end Words

section Vertex

variable {X C A : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A] {c : X → C} {x : X → A →+ A}
  {p : C → X} (hp : ∀ k, c (p k) = k) {g : A} {δ : A →+ ℤ}
include hp

/-- The circles of a labelling with the label `x`. -/
private abbrev marked (l : C → Bool) : Finset C := Finset.univ.filter fun k => l k = true

omit hp [DecidableEq C] in
private theorem marked_injective : Injective (marked (C := C)) := fun l l' h => funext fun k => by
  exact Bool.eq_iff_iff.2 (by simpa [marked] using Finset.ext_iff.1 h k)

/-- One point on the generator. -/
private theorem IsPlanarCount.exists_x_g (hx : ∀ e e' a, x e (x e' a) = x e' (x e a))
    (h : IsPlanarCount c x g δ) (e : X) : ∃ s : ℤˣ, ∀ T : Finset C,
      δ (pointsMap x (word p (Finset.univ \ T)) (x e g)) = if T = {c e} then (s : ℤ) else 0 := by
  have h1 (l) : δ (pointsMap x l (x e g)) = δ (pointsMap x (e :: l) g) := by
    rw [pointsMap_comm hx]
    rfl
  obtain ⟨s, hs⟩ := h.exists_eq (e :: word p (Finset.univ \ {c e}))
    (List.nodup_cons.2 ⟨fun h' => by simpa using ((mem_word hp).1 h').1, nodup_word hp _⟩)
    fun k => by
      by_cases hk : k = c e
      · subst hk
        refine ⟨e, by simp, ?_⟩
        rintro e' ⟨he, he'⟩
        refine (List.mem_cons.1 he).resolve_right fun h' => ?_
        simpa [he'] using ((mem_word hp).1 h').1
      · refine ⟨p k, ⟨List.mem_cons_of_mem _ ((mem_word hp).2 (by simp [hp, hk])), hp k⟩, ?_⟩
        rintro e' ⟨he, rfl⟩
        rcases List.mem_cons.1 he with rfl | h'
        · exact (hk rfl).elim
        · exact ((mem_word hp).1 h').2.symm
  refine ⟨s, fun T => ?_⟩
  rw [h1]
  split_ifs with hT
  · rw [hT, hs]
  · rcases T.eq_empty_or_nonempty with rfl | hT'
    · obtain ⟨t, ht⟩ := h.exists_eq (word p (Finset.univ \ ∅)) (nodup_word hp _) fun k =>
        existsUnique_mem_word hp (by simp)
      exact h.eq_zero_of_ne _ e (ht ▸ t.ne_zero)
    · obtain ⟨k, hk, hk'⟩ : ∃ k ∈ T, k ≠ c e := by
        by_contra! h'
        exact hT (Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hT', h'⟩)
      refine h.eq_zero _ k fun e' he => ?_
      rcases List.mem_cons.1 he with rfl | h'
      · exact hk'.symm
      · rintro rfl
        simpa [hk] using ((mem_word hp).1 h').1

omit hp in
private theorem marked_update {l : C → Bool} (k : C) :
    marked (update l k true) = insert k (marked l) := by
  ext j
  rcases eq_or_ne j k with rfl | hj
  · simp
  · simp [hj]

/-- **The group of a planar unlink** is free on the labellings of its circles. -/
private theorem IsPlanarCount.exists_equiv (hx : ∀ e e' a, x e (x e' a) = x e' (x e a))
    (hx' : ∀ e a, x e (x e a) = 0)
    (hK : ∃ (K : AddSubgroup ((C → Bool) → ℤ)) (π : K →+ A), Surjective π)
    (h : IsPlanarCount c x g δ) : ∃ φ : ((C → Bool) → ℤ) ≃+ A,
      φ (Pi.single (fun _ => false) 1) = g ∧
      (∀ e, ∃ s : ℤˣ, ∀ l, x e (φ (Pi.single l 1)) = (s : ℤ) •
        if l (c e) = false then φ (Pi.single (update l (c e) true) 1) else 0) ∧
      ∀ l, ∃ s : ℤˣ, ∀ a,
        φ.symm a l = s * δ (pointsMap x (word p (Finset.univ \ marked l)) a) := by
  obtain ⟨φ, h1, h2⟩ := exists_equiv_of_dual hK (fun l => pointsMap x (word p (marked l)) g)
    (fun l => pointsDual x δ (word p (Finset.univ \ marked l))) fun l l' => by
      change ∃ s : ℤˣ, δ _ = _
      split_ifs with hl
      · subst hl
        rw [pointsMap_sdiff hp hx (Finset.subset_univ _)]
        exact h.exists_eq _ (nodup_word hp _) fun k =>
          existsUnique_mem_word hp (Finset.mem_univ k)
      · exact ⟨1, apply_eq_zero hp hx hx' (fun l k _ => h.eq_zero l k) (Finset.subset_univ _)
          (Finset.subset_univ _) (marked_injective.ne hl)⟩
  refine ⟨φ, by simp [h1, word, marked, pointsMap], fun e => ?_, h2⟩
  -- the point acts as the one that was chosen on its circle, up to sign
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, x e g = (s : ℤ) • x (p (c e)) g := by
    obtain ⟨s, hs⟩ := h.exists_x_g hp hx e
    obtain ⟨t, ht⟩ := h.exists_x_g hp hx (p (c e))
    refine ⟨s * t, φ.symm.injective (funext fun l => ?_)⟩
    obtain ⟨r, hr⟩ := h2 l
    rw [map_zsmul, Pi.smul_apply, hr, hr]
    change (r : ℤ) * δ _ = _ • ((r : ℤ) * δ _)
    rw [hs, ht, hp]
    split_ifs
    · rw [smul_eq_mul, Units.val_mul]
      linear_combination (-(r * s : ℤ)) * Int.units_coe_mul_self t
    · simp
  refine ⟨s, fun l => ?_⟩
  have h3 : x e (φ (Pi.single l 1)) =
      (s : ℤ) • x (p (c e)) (pointsMap x (word p (marked l)) g) := by
    rw [h1, ← pointsMap_comm hx, hs, pointsMap_zsmul, pointsMap_comm hx]
  rw [h3]
  refine congrArg _ ?_
  split_ifs with hl
  · rw [h1, marked_update, pointsMap_insert hx (by simpa using hl)]
  · refine pointsMap_eq_zero (l := p (c e) :: word p (marked l)) hx hx' (fun h' => ?_) g
    exact (List.nodup_cons.1 h').1 ((mem_word hp).2 (by simpa [hp] using hl))

end Vertex

section Saddle

variable {X C A : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A] {c : X → C} {x : X → A →+ A}
  {p : C → X} (hp : ∀ k, c (p k) = k) {g : A} {δ : A →+ ℤ} {a b : C}
include hp

omit [Fintype C] [DecidableEq C] in
/-- The circles at the saddle count as one. -/
private theorem IsSaddleCount.exists_word (h : IsSaddleCount c x g δ a b) {V : Finset C}
    (hV : ∀ k, k ≠ a → k ≠ b → k ∈ V) (hV' : ∃! k, k ∈ V ∧ (k = a ∨ k = b)) :
    ∃ s : ℤˣ, δ (pointsMap x (word p V) g) = s := by
  refine h.exists_eq _ (nodup_word hp V) (fun k ha hb => existsUnique_mem_word hp (hV k ha hb)) ?_
  obtain ⟨k, ⟨hk, hk'⟩, hk''⟩ := hV'
  refine ⟨p k, ⟨(mem_word hp).2 (by simpa [hp] using hk), by rwa [hp]⟩, ?_⟩
  rintro e ⟨he, he'⟩
  rw [mem_word hp] at he
  rw [← he.2, hk'' _ ⟨he.1, he'⟩]

/-- A functional finds the value of a saddle. -/
private theorem IsSaddleCount.exists_apply_eq (h : IsSaddleCount c x g δ a b) :
    ∃ (T : Finset C) (s : ℤˣ), δ (pointsMap x (word p (Finset.univ \ T)) g) = s := by
  refine ⟨({b} : Finset C).erase a, h.exists_word hp (fun k ha hb => by simp [hb]) ?_⟩
  refine ⟨a, by simp, ?_⟩
  rintro k ⟨hk, rfl | rfl⟩
  · rfl
  · simpa using hk

/-- The value of a saddle has no circle or one, as it merges or splits circles. -/
private theorem IsSaddleCount.card_eq (hx : ∀ e e' a, x e (x e' a) = x e' (x e a))
    (h : IsSaddleCount c x g δ a b) {T : Finset C}
    (hT : δ (pointsMap x (word p (Finset.univ \ T)) g) ≠ 0) : T.card = if a = b then 0 else 1 := by
  have h0 (k) (hk : k ∈ T) : k = a ∨ k = b := by
    by_contra! h'
    refine hT (h.eq_zero _ k h'.1 h'.2 fun e he => ?_)
    rintro rfl
    simpa [hk] using ((mem_word hp).1 he).1
  -- a circle at the saddle without a point cannot be filled
  have h1 {V : Finset C} (ha : a ∉ V) (hV : δ (pointsMap x (word p V) g) ≠ 0) :
      δ (pointsMap x (word p (insert a V)) g) = 0 := by
    rw [pointsMap_insert hx ha]
    exact h.eq_zero_of_ne _ (p a) hV
  split_ifs with hab
  · subst hab
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    obtain rfl : k = a := or_self_iff.1 (h0 k hk)
    obtain ⟨s, hs⟩ := h.exists_word hp (V := insert k (Finset.univ \ T))
      (fun j hj _ => by simpa [hj] using fun h' => hj (or_self_iff.1 (h0 j h')))
      ⟨k, by simp, fun j hj => or_self_iff.1 hj.2⟩
    exact s.ne_zero (hs.symm.trans (h1 (by simp [hk]) hT))
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · obtain ⟨s, hs⟩ := h.exists_word hp (V := insert a (Finset.univ \ T))
        (fun j hj hj' => by simpa [hj] using fun h' => (h0 j h').elim hj hj')
        ⟨a, by simp, by
          rintro j ⟨hj, rfl | rfl⟩
          · rfl
          · simpa [hb] using hj⟩
      exact (s.ne_zero (hs.symm.trans (h1 (by simp [ha]) hT))).elim
    · refine Finset.card_eq_one.2 ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun k hk => ?_⟩⟩
      exact (h0 k hk).resolve_right fun h' => hb (h' ▸ hk)
    · refine Finset.card_eq_one.2 ⟨b, Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun k hk => ?_⟩⟩
      exact (h0 k hk).resolve_left fun h' => ha (h' ▸ hk)
    · obtain ⟨s, hs⟩ := h.exists_word hp (V := Finset.univ.erase a) (fun j hj _ => by simp [hj])
        ⟨b, by simp [Ne.symm hab], by
          rintro j ⟨hj, rfl | rfl⟩
          · simp at hj
          · rfl⟩
      refine (hT ?_).elim
      rw [← h1 (Finset.notMem_erase a _) (hs ▸ s.ne_zero), Finset.insert_erase (Finset.mem_univ a),
        Finset.sdiff_eq_self_iff_disjoint.2]
      exact Finset.disjoint_right.2 fun k hk => ((h0 k hk).elim (fun h' => ha (h' ▸ hk))
        fun h' => hb (h' ▸ hk)).elim

end Saddle

/-- **A cube is Khovanov's, up to signs of its edges**, if closed planar surfaces have the right
numbers. -/
theorem exists_forall_eq_smul_edgeMap_of_isPlanarCount {P : PD}
    {M : (Fin P.numCrossings → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
    (F : ∀ v u : Fin P.numCrossings → Fin 2, M v →+ M u) (x : ∀ v, P.mirror.Edge → M v →+ M v)
    (g : ∀ v, M v) (δ : ∀ v, M v →+ ℤ)
    (hx : ∀ v e e' a, x v e (x v e' a) = x v e' (x v e a)) (hx' : ∀ v e a, x v e (x v e a) = 0)
    (hK : ∀ v, ∃ (K : AddSubgroup ((P.mirror.Circle (mirrorState v) → Bool) → ℤ)) (π : K →+ M v),
      Surjective π)
    (hg : ∀ v, IsPlanarCount (P.mirror.circleOf (mirrorState v)) (x v) (g v) (δ v))
    (hF : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∀ e z,
      F (update u i 1) u (x _ e z) = x u e (F _ u z))
    (hFg : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 →
      IsSaddleCount (P.mirror.circleOf (mirrorState u)) (x u) (F (update u i 1) u (g _)) (δ u)
        (P.mirror.circleOf (mirrorState u) (P.mirror.edgeOf (i, 0)))
        (P.mirror.circleOf (mirrorState u) (P.mirror.edgeOf (i, 2)))) :
    ∃ φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v,
      (∀ v e, ∃ s : ℤˣ, ∀ a,
        x v e (φ v a) = (s : ℤ) • φ v (circleMap v (P.mirror.circleOf _ e) a)) ∧
      (∀ v, ∃ s : ℤˣ, φ v (topLabel v) = (s : ℤ) • g v) ∧
      ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∃ ε : ℤˣ, ∀ a,
        F (update u i 1) u (φ _ a) = (ε : ℤ) • φ u (edgeMap _ u i a) := by
  have hp (v : Fin P.numCrossings → Fin 2) :=
    surjInv_eq (P.mirror.circleOf_surjective (mirrorState v))
  choose φ hφ hφx hr using fun v => (hg v).exists_equiv (hp v) (hx v) (hx' v) (hK v)
  obtain ⟨ψ, h1, h2, h3⟩ := exists_forall_eq_smul_edgeMap F x φ (fun v e => by
    obtain ⟨s, hs⟩ := hφx v e
    refine ⟨s, eq_smul_circleMap_of_single fun l => ?_⟩
    rw [hs, circleMap_single]
    split_ifs <;> simp) hF (fun u i hi l hl => by
    obtain ⟨s, hs⟩ := hr u l
    have h1 : φ (update u i 1) (topLabel _) = g _ := hφ _
    rw [hs, h1] at hl
    have h2 := (hFg u i hi).card_eq (hp u) (hx u) (right_ne_zero_of_mul hl)
    rcases mergeOrSplit_mirrorState (P := P) hi rfl with h | h
    · have h3 := KhovanovOdd.card_circles_of_refines h (P.mirror.circleOf_surjective _)
        (P.mirror.circleOf_surjective _)
      rw [marked, if_pos h.2.1] at h2
      omega
    · have h3 := KhovanovOdd.card_circles_of_refines h (P.mirror.circleOf_surjective _)
        (P.mirror.circleOf_surjective _)
      rw [marked, if_neg h.1] at h2
      omega) fun u i hi => by
    obtain ⟨T, s, hs⟩ := (hFg u i hi).exists_apply_eq (hp u)
    refine ⟨g _, fun m y hm => ?_⟩
    rw [hm, pointsMap_zsmul, map_zsmul, smul_eq_mul] at hs
    exact isUnit_of_mul_isUnit_left (hs ▸ s.isUnit)
  exact ⟨ψ, h2, fun v => ⟨1, by rw [h1, Units.val_one, one_smul]; exact hφ v⟩, h3⟩

/-- **A merger with the Hopf link** is the restriction to the labellings with the label `1` on its
circle. -/
theorem exists_eq_restrict_of_isMergerCount {X C A A' : Type*} [Fintype C] [DecidableEq C]
    [AddCommGroup A] [AddCommGroup A'] {c : X → C} (hc : Surjective c) {x : X → A →+ A} {g : A}
    (φ : ((C → Bool) → ℤ) ≃+ A)
    (hφ : ∀ e, ∃ s : ℤˣ, ∀ l : C → Bool, x e (φ (Pi.single l 1)) =
      (s : ℤ) • if l (c e) = false then φ (Pi.single (update l (c e) true) 1) else 0)
    (hg : ∃ s : ℤˣ, φ (Pi.single (fun _ => false) 1) = (s : ℤ) • g) (k : C) (μ : A →+ A')
    {x' : X → A' →+ A'} {δ : A' →+ ℤ} (hμ : ∀ e a, μ (x e a) = x' e (μ a))
    (hx : ∀ e e' a, x' e (x' e' a) = x' e' (x' e a)) (hx' : ∀ e a, x' e (x' e a) = 0)
    (hK : ∃ (K : AddSubgroup ({l : C → Bool // l k = false} → ℤ)) (π : K →+ A'), Surjective π)
    (hμg : IsMergerCount c x' (μ g) δ k) :
    ∃ φ' : ({l : C → Bool // l k = false} → ℤ) ≃+ A', ∀ a, μ (φ a) = φ' fun l => a l.1 := by
  obtain ⟨p, hp⟩ : ∃ p : C → X, ∀ j, c (p j) = j := ⟨_, surjInv_eq hc⟩
  let U : Finset C := Finset.univ.erase k
  -- the labellings come from the generator
  have h1 (l : C → Bool) : ∃ s : ℤˣ, μ (φ (Pi.single l 1)) =
      (s : ℤ) • pointsMap x' (word p (marked l)) (μ g) := by
    have h (S : Finset C) : ∃ s : ℤˣ, μ (φ (Pi.single (fun j => decide (j ∈ S)) 1)) =
        (s : ℤ) • pointsMap x' (word p S) (μ g) := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨s, hs⟩ := hg
        exact ⟨s, by simp [hs, word, pointsMap]⟩
      | insert j S hj ih =>
        obtain ⟨s, hs⟩ := ih
        obtain ⟨t, ht⟩ := hφ (p j)
        refine ⟨t * s, ?_⟩
        have h2 : (fun i => decide (i ∈ insert j S)) = update (fun i => decide (i ∈ S)) j true := by
          funext i
          rcases eq_or_ne i j with rfl | hi
          · simp
          · simp [hi]
        have h3 := ht fun i => decide (i ∈ S)
        rw [hp, if_pos (by simpa using hj), ← h2] at h3
        rw [pointsMap_insert hx hj, Units.val_mul, mul_smul, ← map_zsmul (x' (p j)), ← hs, ← hμ, h3,
          map_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
    convert h (marked l) using 5
    simp
  -- those without the circle `k` are a basis
  have hU {l : C → Bool} (hl : l k = false) : marked l ⊆ U := fun j hj => by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    simp [hl] at hj
  have hsign : ∃ s : ℤˣ, δ (pointsMap x' (word p U) (μ g)) = s :=
    hμg.exists_eq _ (nodup_word hp U) (fun j hj => existsUnique_mem_word hp (by simp [U, hj]))
      fun e he => by simpa [U] using ((mem_word hp).1 he).1
  obtain ⟨φ', h2, h3⟩ := exists_equiv_of_dual hK
    (fun l => pointsMap x' (word p (marked l.1)) (μ g))
    (fun l => pointsDual x' δ (word p (U \ marked l.1))) fun l l' => by
      change ∃ s : ℤˣ, δ _ = _
      split_ifs with hl
      · subst hl
        rwa [pointsMap_sdiff hp hx (hU l.2)]
      · exact ⟨1, apply_eq_zero hp hx hx'
          (fun w j hj => hμg.eq_zero w j (Finset.ne_of_mem_erase hj)) (hU l.2) (hU l'.2)
          (marked_injective.ne (Subtype.val_injective.ne hl))⟩
  refine exists_eq_restrict φ k μ (fun a => ?_) (fun l hl => ?_) φ'
  · rw [← φ'.apply_symm_apply a, ← Finset.univ_sum_single (φ'.symm a), map_sum]
    refine AddMonoidHom.mem_range.1 (sum_mem fun l _ => ?_)
    obtain ⟨s, hs⟩ := h1 l.1
    rw [← mul_one (φ'.symm a l), ← smul_eq_mul, Pi.single_smul, map_zsmul, h2,
      ← one_smul ℤ (pointsMap ..), ← Int.units_coe_mul_self s, mul_smul, ← hs]
    exact zsmul_mem (zsmul_mem (AddMonoidHom.mem_range.2 ⟨_, rfl⟩) _) _
  · obtain ⟨s, hs⟩ := h1 l
    have hS : (marked l).erase k ⊆ U := Finset.erase_subset_erase k (Finset.subset_univ _)
    rw [hs, ← Finset.insert_erase (show k ∈ marked l by simpa using hl),
      pointsMap_insert hx (Finset.notMem_erase k _), ← pointsMap_comm hx]
    refine smul_eq_zero_of_right _ (φ'.symm.injective (funext fun l' => ?_))
    obtain ⟨t, ht⟩ := h3 l'
    rw [ht, map_zero, Pi.zero_apply]
    refine mul_eq_zero_of_right _ ?_
    change δ _ = 0
    by_cases h : (marked l).erase k = marked l'.1
    · obtain ⟨r, hr⟩ := hsign
      rw [← h, pointsMap_sdiff hp hx hS, pointsMap_comm hx]
      exact hμg.eq_zero_of_ne _ _ (hr ▸ r.ne_zero)
    · refine apply_eq_zero hp hx hx' (fun w j hj hw => ?_) hS (hU l'.2) h
      rw [pointsMap_comm hx]
      refine hμg.eq_zero (p k :: w) j (Finset.ne_of_mem_erase hj) fun e he => ?_
      rcases List.mem_cons.1 he with rfl | he
      · rw [hp]
        exact (Finset.ne_of_mem_erase hj).symm
      · exact hw e he

end FurtherProofs.SingularCube
