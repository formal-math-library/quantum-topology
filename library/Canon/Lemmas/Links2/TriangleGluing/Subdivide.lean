import Canon.Lemmas.Links2.TriangleGluing.Merge

/-!
# The 1-3 move

* `subdivide g x`: the triangle `x` of the surface is cut into three triangles from an inner point.
* `canMerge_subdivide`: the three triangles can be merged.
* `merge_subdivide`: merging them gives the surface back.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} [DecidableEq τ]

/-- The place of an old side after the triangle `x` is cut into three triangles: the side `k` of `x`
is the side `k` of the part `k`. -/
def sideAfter (x : τ) (s : τ × Fin 3) : ({y // y ≠ x} ⊕ Fin 3) × Fin 3 :=
  (if h : s.1 = x then .inr s.2 else .inl ⟨s.1, h⟩, s.2)

theorem sideAfter_self (x : τ) (i : Fin 3) : sideAfter x (x, i) = (.inr i, i) :=
  Prod.ext (dif_pos rfl) rfl

theorem sideAfter_coe (x : τ) (y : {y // y ≠ x}) (i : Fin 3) : sideAfter x (y, i) = (.inl y, i) :=
  Prod.ext (dif_neg y.2) rfl

theorem sideAfter_injective (x : τ) : Function.Injective (sideAfter x) := by
  refine Function.LeftInverse.injective (g := fun s => (s.1.elim Subtype.val fun _ => x, s.2)) ?_
  rintro ⟨y, i⟩
  obtain rfl | hy := eq_or_ne y x
  · rw [sideAfter_self]
    rfl
  · rw [sideAfter_coe x ⟨y, hy⟩]
    rfl

/-- A side of the new triangles is an old one or lies between two parts of `x`. -/
theorem forall_side {x : τ} {P : ({y // y ≠ x} ⊕ Fin 3) × Fin 3 → Prop}
    (h1 : ∀ s, P (sideAfter x s)) (h2 : ∀ k l, k ≠ l → P (.inr k, l)) (s) : P s := by
  obtain ⟨y | k, i⟩ := s
  · exact sideAfter_coe x y i ▸ h1 (y, i)
  · obtain rfl | h := eq_or_ne k i
    · exact sideAfter_self x k ▸ h1 (x, k)
    · exact h2 k i h

/-- The gluing of the new sides when `x` is cut into three parts: the old sides are glued as before,
and the side `l` of the part `k` is glued to the side `k` of the part `l`. -/
def subdividePartner (g : TriangleGluing τ) (x : τ) :
    ({y // y ≠ x} ⊕ Fin 3) × Fin 3 → ({y // y ≠ x} ⊕ Fin 3) × Fin 3
  | (.inl y, i) => sideAfter x (g.partner (y, i))
  | (.inr k, l) => if k = l then sideAfter x (g.partner (x, k)) else (.inr l, k)

/-- The bijections of the vertices for `subdividePartner`: between two parts, the inner point and
the common vertex of `x` are fixed. -/
def subdivideMap (g : TriangleGluing τ) (x : τ) :
    ({y // y ≠ x} ⊕ Fin 3) × Fin 3 → Equiv.Perm (Fin 3)
  | (.inl y, i) => g.vertexMap (y, i)
  | (.inr k, l) => if k = l then g.vertexMap (x, k) else Equiv.swap k l

variable (g : TriangleGluing τ) (x : τ)

theorem subdivide_sideAfter (s : τ × Fin 3) :
    subdividePartner g x (sideAfter x s) = sideAfter x (g.partner s) ∧
      subdivideMap g x (sideAfter x s) = g.vertexMap s := by
  obtain ⟨y, i⟩ := s
  obtain rfl | hy := eq_or_ne y x
  · rw [sideAfter_self]
    exact ⟨if_pos rfl, if_pos rfl⟩
  · rw [sideAfter_coe x ⟨y, hy⟩]
    exact ⟨rfl, rfl⟩

theorem subdivide_of_ne {k l : Fin 3} (h : k ≠ l) : subdividePartner g x (.inr k, l) = (.inr l, k) ∧
    subdivideMap g x (.inr k, l) = Equiv.swap k l :=
  ⟨if_neg h, if_neg h⟩

/-- The **1-3 move**: the triangle `x` is cut into three triangles along the segments from an inner
point to its vertices.  The part `Sum.inr k` has the inner point in place of the vertex `k`. -/
def subdivide : TriangleGluing ({y // y ≠ x} ⊕ Fin 3) where
  partner := subdividePartner g x
  vertexMap := subdivideMap g x
  partner_partner := forall_side
    (fun s => by
      rw [(g.subdivide_sideAfter x s).1, (g.subdivide_sideAfter x _).1, g.partner_partner])
    fun k l h => by rw [(g.subdivide_of_ne x h).1, (g.subdivide_of_ne x h.symm).1]
  partner_ne := forall_side
    (fun s h => g.partner_ne s (sideAfter_injective x ((g.subdivide_sideAfter x s).1.symm.trans h)))
    fun k l h h' => h (congrArg Prod.snd ((g.subdivide_of_ne x h).1.symm.trans h'))
  vertexMap_self := forall_side
    (fun s => by
      rw [(g.subdivide_sideAfter x s).1, (g.subdivide_sideAfter x s).2]
      exact g.vertexMap_self s)
    fun k l h => by
      rw [(g.subdivide_of_ne x h).1, (g.subdivide_of_ne x h).2]
      exact Equiv.swap_apply_right k l
  vertexMap_partner := forall_side
    (fun s => by
      rw [(g.subdivide_sideAfter x s).1, (g.subdivide_sideAfter x s).2,
        (g.subdivide_sideAfter x _).2]
      exact g.vertexMap_partner s)
    fun k l h => by
      rw [(g.subdivide_of_ne x h).1, (g.subdivide_of_ne x h).2, (g.subdivide_of_ne x h.symm).2,
        Equiv.swap_inv, Equiv.swap_comm]

/-- The three parts of a triangle can be merged. -/
theorem canMerge_subdivide : (g.subdivide x).CanMerge Sum.inr fun _ => 1 where
  injective := Sum.inr_injective
  partner_eq _ _ h := (g.subdivide_of_ne x h).1
  vertexMap_eq k l h := (congrArg (fun π : Equiv.Perm (Fin 3) => π k)
    (g.subdivide_of_ne x h).2).trans (Equiv.swap_apply_left k l)

/-- The triangle of the old surface that a triangle becomes after the three parts of `x` are merged.
-/
def mergedTriangle (y : Option {y : {y // y ≠ x} ⊕ Fin 3 // y ∉ Set.range Sum.inr}) : τ :=
  y.elim x fun y => y.1.elim Subtype.val fun _ => x

theorem sideBefore_inr (s : Option {y : {y // y ≠ x} ⊕ Fin 3 // y ∉ Set.range Sum.inr} × Fin 3) :
    sideBefore Sum.inr (fun _ => 1) s = sideAfter x (mergedTriangle x s.1, s.2) ∧
      vertexBefore Sum.inr (fun _ => 1) s = 1 := by
  obtain ⟨_ | ⟨y | k, hy⟩, i⟩ := s
  · exact ⟨(sideAfter_self x i).symm, rfl⟩
  · exact ⟨(sideAfter_coe x y i).symm, rfl⟩
  · exact (hy ⟨k, rfl⟩).elim

/-- **The 3-1 move is inverse to the 1-3 move**: if the triangle `x` is cut and its parts are
merged, then the sides are glued as in the beginning. -/
theorem merge_subdivide (s : Option {y : {y // y ≠ x} ⊕ Fin 3 // y ∉ Set.range Sum.inr} × Fin 3) :
    (mergedTriangle x ((merge (g.canMerge_subdivide x)).partner s).1,
        ((merge (g.canMerge_subdivide x)).partner s).2) = g.partner (mergedTriangle x s.1, s.2) ∧
      (merge (g.canMerge_subdivide x)).vertexMap s = g.vertexMap (mergedTriangle x s.1, s.2) := by
  refine ⟨sideAfter_injective x ?_, Equiv.ext fun a => ?_⟩
  · rw [← (sideBefore_inr x _).1, sideBefore_partner, (sideBefore_inr x s).1]
    exact (g.subdivide_sideAfter x _).1
  · have h := vertexBefore_vertexMap (g.canMerge_subdivide x) s a
    rw [(sideBefore_inr x _).2, (sideBefore_inr x s).2, (sideBefore_inr x s).1] at h
    exact h.trans (congrArg (fun π : Equiv.Perm (Fin 3) => π a) (g.subdivide_sideAfter x _).2)

end Published2.TriangleGluing
