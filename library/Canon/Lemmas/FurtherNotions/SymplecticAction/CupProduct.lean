/-
The cup product of two cocycles on the fundamental class of a surface is invariant under the
automorphisms of the extended surface group.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli

/-!
# The cup product on the fundamental class and automorphisms

Let the free group on the sides `aᵢ`, `bᵢ` act on `V` by maps that preserve a symmetric pairing
`β`, the relator `∏ [aᵢ, bᵢ]` trivially, and let `c`, `c'` be two cocycles that vanish at the
relator.  The function `(x, y) ↦ β (c x) (x c' y)` has a primitive on the free group, whose values
depend only on the class of a word in the central extension of the surface group by the relator.
The cup product of `c` and `c'` on the fundamental class is the value of the primitive at the
relator, so an automorphism of the extension that fixes its centre preserves it, and one that
inverts the centre changes its sign.

## Main results

* `FurtherNotions.SymplecticAction.exists_primitive`: the primitive.
* `FurtherNotions.SymplecticAction.cupSum_comp`: invariance of the cup product.
* `FurtherNotions.SymplecticAction.cupSum_comp_eq_neg`: the change of sign.
-/

open FlatConnection

namespace FurtherNotions.SymplecticAction

section Free

variable {X V A : Type*} [AddCommGroup V] [AddCommGroup A] {S : FreeGroup X →* AddMonoid.End V}
  {c c' : FreeGroup X → V}

/-- A product of words acts by one after the other. -/
theorem apply_mul (x y : FreeGroup X) (v : V) : S (x * y) v = S x (S y v) := by
  rw [map_mul, AddMonoid.End.coe_mul, Function.comp_apply]

/-- The empty word acts as the identity. -/
theorem apply_one (v : V) : S 1 v = v := by
  rw [map_one, AddMonoid.End.coe_one, id]

/-- A word undoes the action of its inverse. -/
theorem apply_apply_inv (x : FreeGroup X) (v : V) : S x (S x⁻¹ v) = v := by
  rw [← apply_mul, mul_inv_cancel, apply_one]

/-- The inverse of a word undoes the action of the word. -/
theorem apply_inv_apply (x : FreeGroup X) (v : V) : S x⁻¹ (S x v) = v := by
  rw [← apply_mul, inv_mul_cancel, apply_one]

/-- A cocycle vanishes at the empty word. -/
theorem cocycle_one (hc : ∀ x y, c (x * y) = c x + S x (c y)) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, apply_one] at h
  exact left_eq_add.1 h

/-- The value of a cocycle at an inverse. -/
theorem cocycle_inv (hc : ∀ x y, c (x * y) = c x + S x (c y)) (x : FreeGroup X) :
    c x⁻¹ = -S x⁻¹ (c x) := by
  have h := hc x⁻¹ x
  rw [inv_mul_cancel, cocycle_one hc] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Two cocycles and an invariant pairing give an action of the free group and a function `b`, the
primitive of the cup product. -/
theorem exists_action {β : V →+ V →+ A} (hβ : ∀ x u v, β (S x u) (S x v) = β u v)
    (hc : ∀ x y, c (x * y) = c x + S x (c y)) (hc' : ∀ x y, c' (x * y) = c' x + S x (c' y)) :
    ∃ (T : FreeGroup X →* Equiv.Perm (V × A)) (b : FreeGroup X → A),
      ∀ x p, T x p = (c' x + S x p.1, p.2 + b x + β (c x) (S x p.1)) := by
  let E : X → Equiv.Perm (V × A) := fun a =>
    { toFun := fun p => (c' (.of a) + S (.of a) p.1, p.2 + β (c (.of a)) (S (.of a) p.1))
      invFun := fun p => (S (.of a)⁻¹ (p.1 - c' (.of a)), p.2 - β (c (.of a)) (p.1 - c' (.of a)))
      left_inv := fun p => by simp [apply_inv_apply]
      right_inv := fun p => by simp [apply_apply_inv] }
  obtain ⟨b, hb⟩ : ∃ b : FreeGroup X → A, ∀ x, b x = (FreeGroup.lift E x (0, 0)).2 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨FreeGroup.lift E, b, fun x => ?_⟩
  induction x using FreeGroup.induction_on with
  | C1 => intro p; simp [hb, cocycle_one hc, cocycle_one hc']
  | of a => intro p; simp [hb, E]
  | inv_of a _ =>
    intro p
    have h : FreeGroup.lift E (.of a)⁻¹ = (E a).symm := by simp; rfl
    rw [hb, h, cocycle_inv hc, cocycle_inv hc']
    refine Prod.ext ?_ ?_
    · show S (.of a)⁻¹ (p.1 - c' (.of a)) = _
      rw [map_sub, sub_eq_neg_add]
    · show p.2 - β (c (.of a)) (p.1 - c' (.of a)) = p.2 + (0 - β (c (.of a)) (0 - c' (.of a))) + _
      simp only [map_neg, AddMonoidHom.neg_apply, hβ, map_sub, map_zero]
      abel
  | mul x y hx hy =>
    intro p
    have h : ∀ q, FreeGroup.lift E (x * y) q = FreeGroup.lift E x (FreeGroup.lift E y q) :=
      fun q => by rw [map_mul, Equiv.Perm.mul_apply]
    simp only [hb (x * y), h, hx, hy, hc, hc', apply_mul, map_add, map_zero, add_zero,
      AddMonoidHom.add_apply, hβ]
    exact Prod.ext (by dsimp only; abel) (by dsimp only; abel)

end Free

section Surface

variable {g : ℕ} {V A : Type*} [AddCommGroup V] [AddCommGroup A]
  {S : FreeGroup (Fin g × Fin 2) →* AddMonoid.End V} {c c' : FreeGroup (Fin g × Fin 2) → V}
  {β : V →+ V →+ A}

/-- The relator is the central generator of the extension. -/
theorem mk_relator (g : ℕ) : PresentedGroup.mk (surfaceExtensionRels g)
    (FreeGroup.map some (.mk (surfaceWord g))) = SurfaceGroupExtension.centre g := by
  have h := PresentedGroup.one_of_mem (rels := surfaceExtensionRels g) (Set.mem_insert _ _)
  rwa [map_mul, map_inv, mul_inv_eq_one] at h

/-- A homomorphism from the free group that sends the relator to a central element of its image
depends only on the class of a word in the extended surface group. -/
theorem hom_eq_of_mk_eq {P : Type*} [Group P] {T : FreeGroup (Fin g × Fin 2) →* P}
    (hT : ∀ x, T (.mk (surfaceWord g)) * T x = T x * T (.mk (surfaceWord g)))
    {v w : FreeGroup (Fin g × Fin 2)} (h : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some v) = PresentedGroup.mk _ (FreeGroup.map some w)) : T v = T w := by
  let f : Option (Fin g × Fin 2) → P := fun o =>
    o.elim (T (.mk (surfaceWord g))) fun x => T (FreeGroup.of x)
  have hf : (FreeGroup.lift f).comp (FreeGroup.map some) = T :=
    FreeGroup.ext_hom _ _ fun x => by simp [f]
  have hrel : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift f r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, ← MonoidHom.comp_apply, hf]
      simp [f]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f, Option.elim_none, Option.elim_some]
      rw [hT, mul_inv_cancel_right, mul_inv_cancel]
  rw [← hf]
  exact congrArg (PresentedGroup.toGroup hrel) h

/-- **The primitive of the cup product** of two cocycles that vanish at the relator: its values
depend only on the class of a word in the extended surface group. -/
theorem exists_primitive (hβ : ∀ x u v, β (S x u) (S x v) = β u v)
    (hc : ∀ x y, c (x * y) = c x + S x (c y)) (hc' : ∀ x y, c' (x * y) = c' x + S x (c' y))
    (hr : c (.mk (surfaceWord g)) = 0) (hr' : c' (.mk (surfaceWord g)) = 0)
    (hS : S (.mk (surfaceWord g)) = 1) :
    ∃ b : FreeGroup (Fin g × Fin 2) → A,
      (∀ x y, b (x * y) = b x + b y + β (c x) (S x (c' y))) ∧
      ∀ v w, PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some v) =
        PresentedGroup.mk _ (FreeGroup.map some w) → b v = b w ∧ c' v = c' w := by
  obtain ⟨T, b, hT⟩ := exists_action hβ hc hc'
  have h0 : ∀ x, T x (0, 0) = (c' x, b x) := fun x => by simp [hT]
  refine ⟨b, fun x y => ?_, fun v w h => ?_⟩
  · have h := congrArg Prod.snd (h0 (x * y))
    rw [map_mul, Equiv.Perm.mul_apply, h0, hT] at h
    exact h.symm.trans (by dsimp only; abel)
  · have e : (c' v, b v) = (c' w, b w) := by
      rw [← h0, ← h0, hom_eq_of_mk_eq (fun x => Equiv.ext fun p => ?_) h]
      simp only [Equiv.Perm.mul_apply, hT, hr, hr', hS, AddMonoid.End.coe_one, id, map_zero,
        AddMonoidHom.zero_apply, add_zero, zero_add]
      exact Prod.ext rfl (by dsimp only; abel)
    exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩

/-- A cocycle that vanishes at the relator depends only on the class of a word in the extended
surface group. -/
theorem cocycle_eq_of_mk_eq (hc : ∀ x y, c (x * y) = c x + S x (c y))
    (hr : c (.mk (surfaceWord g)) = 0) (hS : S (.mk (surfaceWord g)) = 1)
    {v w : FreeGroup (Fin g × Fin 2)} (h : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some v) = PresentedGroup.mk _ (FreeGroup.map some w)) : c v = c w := by
  obtain ⟨b, hb⟩ := exists_primitive (β := (0 : V →+ V →+ V)) (fun _ _ _ => rfl) hc hc hr hr hS
  exact (hb.2 v w h).2

/-- The alternating cup product of two functions on words on the fundamental class: the sum over the
triangles of the polygon whose sides spell the relator. -/
def cupSum (β : V →+ V →+ A) (c c' : FreeGroup (Fin g × Fin 2) → V) : A :=
  ∑ l ∈ Finset.range (surfaceWord g).length,
    (β (c (.mk ((surfaceWord g).take l))) (c' (.mk ((surfaceWord g).take (l + 1)))) -
      β (c' (.mk ((surfaceWord g).take l))) (c (.mk ((surfaceWord g).take (l + 1)))))

/-- The alternating sum of two cocycles along the initial subwords of any word. -/
theorem sum_take_eq {d : FreeGroup (Fin g × Fin 2) → A}
    (hc : ∀ x y, c (x * y) = c x + S x (c y)) (hc' : ∀ x y, c' (x * y) = c' x + S x (c' y))
    (hs : ∀ u v, β u v = β v u)
    (hd : ∀ x y, d (x * y) = d x + d y + (β (c x) (S x (c' y)) - β (c' x) (S x (c y))))
    (L : List ((Fin g × Fin 2) × Bool)) :
    ∑ l ∈ Finset.range L.length,
      (β (c (.mk (L.take l))) (c' (.mk (L.take (l + 1)))) -
        β (c' (.mk (L.take l))) (c (.mk (L.take (l + 1))))) =
      d (.mk L) - (L.map fun s => d (.mk [s])).sum := by
  have d1 : d 1 = 0 := by
    have h := hd 1 1
    rw [mul_one, cocycle_one hc, cocycle_one hc', map_zero, AddMonoidHom.zero_apply, sub_self,
      add_zero] at h
    exact left_eq_add.1 h
  induction L using List.reverseRecOn with
  | nil => simpa [← FreeGroup.one_eq_mk] using d1.symm
  | append_singleton L s ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
      Finset.sum_congr rfl fun l hl => by
        rw [List.take_append_of_le_length (Finset.mem_range.1 hl).le,
          List.take_append_of_le_length (Nat.succ_le_of_lt (Finset.mem_range.1 hl))], ih,
      List.take_append_of_le_length le_rfl, List.take_length,
      List.take_of_length_le (by simp), ← FreeGroup.mul_mk, hd, hc, hc', List.map_append,
      List.sum_append, map_add, map_add, hs (c (.mk L)) (c' (.mk L))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    abel

/-- The cup product of two cocycles on the fundamental class is the value at the relator of the
primitives. -/
theorem cupSum_eq {b b' : FreeGroup (Fin g × Fin 2) → A} (hs : ∀ u v, β u v = β v u)
    (hc : ∀ x y, c (x * y) = c x + S x (c y)) (hc' : ∀ x y, c' (x * y) = c' x + S x (c' y))
    (hb : ∀ x y, b (x * y) = b x + b y + β (c x) (S x (c' y)))
    (hb' : ∀ x y, b' (x * y) = b' x + b' y + β (c' x) (S x (c y))) :
    cupSum β c c' = b (.mk (surfaceWord g)) - b' (.mk (surfaceWord g)) := by
  have hd : ∀ x y, b (x * y) - b' (x * y) = b x - b' x + (b y - b' y) +
      (β (c x) (S x (c' y)) - β (c' x) (S x (c y))) := fun x y => by
    rw [hb, hb']
    abel
  have hinv : ∀ x, b x⁻¹ - b' x⁻¹ = -(b x - b' x) := fun x => by
    have h := hd x x⁻¹
    have h1 := hd 1 1
    rw [cocycle_inv hc, cocycle_inv hc', map_neg, map_neg, map_neg, map_neg, apply_apply_inv,
      apply_apply_inv, hs (c' x), sub_self, add_zero, mul_inv_cancel] at h
    rw [mul_one, cocycle_one hc, cocycle_one hc', map_zero, AddMonoidHom.zero_apply, sub_self,
      add_zero] at h1
    rw [left_eq_add.1 h1] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  rw [cupSum, sum_take_eq (d := fun x => b x - b' x) hc hc' hs hd]
  refine sub_eq_self.2 ?_
  rw [surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
    have h : ∀ x : Fin g × Fin 2, b (.mk [(x, false)]) - b' (.mk [(x, false)]) =
        -(b (.mk [(x, true)]) - b' (.mk [(x, true)])) := fun x => hinv (FreeGroup.of x)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h]
    abel

/-- **Invariance of the cup product** on the fundamental class under the endomorphisms of the free
group that send the relator to the central generator of the extended surface group. -/
theorem cupSum_comp (hβ : ∀ x u v, β (S x u) (S x v) = β u v) (hs : ∀ u v, β u v = β v u)
    (hc : ∀ x y, c (x * y) = c x + S x (c y)) (hc' : ∀ x y, c' (x * y) = c' x + S x (c' y))
    (hr : c (.mk (surfaceWord g)) = 0) (hr' : c' (.mk (surfaceWord g)) = 0)
    (hS : S (.mk (surfaceWord g)) = 1) {a : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2)}
    (ha : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some (a (.mk (surfaceWord g)))) = SurfaceGroupExtension.centre g) :
    cupSum β (c ∘ a) (c' ∘ a) = cupSum β c c' := by
  obtain ⟨b, hb, hb1⟩ := exists_primitive hβ hc hc' hr hr' hS
  obtain ⟨b', hb', hb1'⟩ := exists_primitive hβ hc' hc hr' hr hS
  rw [cupSum_eq hs hc hc' hb hb', ← (hb1 _ _ (ha.trans (mk_relator g).symm)).1,
    ← (hb1' _ _ (ha.trans (mk_relator g).symm)).1]
  exact cupSum_eq (S := S.comp a) (b := b ∘ a) (b' := b' ∘ a) hs (fun x y => by simp [hc])
    (fun x y => by simp [hc']) (fun x y => by simp [hb]) fun x y => by simp [hb']

/-- **Change of sign** under the endomorphisms that send the relator to the inverse of the central
generator, as those of the maps that reverse the orientation of the surface. -/
theorem cupSum_comp_eq_neg (hβ : ∀ x u v, β (S x u) (S x v) = β u v) (hs : ∀ u v, β u v = β v u)
    (hc : ∀ x y, c (x * y) = c x + S x (c y)) (hc' : ∀ x y, c' (x * y) = c' x + S x (c' y))
    (hr : c (.mk (surfaceWord g)) = 0) (hr' : c' (.mk (surfaceWord g)) = 0)
    (hS : S (.mk (surfaceWord g)) = 1) {a : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2)}
    (ha : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some (a (.mk (surfaceWord g)))) = (SurfaceGroupExtension.centre g)⁻¹) :
    cupSum β (c ∘ a) (c' ∘ a) = -cupSum β c c' := by
  have key : ∀ {c c' : FreeGroup (Fin g × Fin 2) → V} {b : FreeGroup (Fin g × Fin 2) → A},
      (∀ x y, b (x * y) = b x + b y + β (c x) (S x (c' y))) → c (.mk (surfaceWord g)) = 0 →
      c 1 = 0 → b (.mk (surfaceWord g))⁻¹ = -b (.mk (surfaceWord g)) := fun hb h0 h1 => by
    have e := hb 1 1
    have e2 := hb (.mk (surfaceWord g)) (.mk (surfaceWord g))⁻¹
    rw [mul_one, h1, map_zero, AddMonoidHom.zero_apply, add_zero] at e
    rw [mul_inv_cancel, h0, map_zero, AddMonoidHom.zero_apply, add_zero, left_eq_add.1 e] at e2
    exact eq_neg_of_add_eq_zero_right e2.symm
  have ha' : PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some (a (.mk (surfaceWord g)))) =
        PresentedGroup.mk _ (FreeGroup.map some (.mk (surfaceWord g))⁻¹) := by
    rw [ha, map_inv, map_inv, mk_relator]
  obtain ⟨b, hb, hb1⟩ := exists_primitive hβ hc hc' hr hr' hS
  obtain ⟨b', hb', hb1'⟩ := exists_primitive hβ hc' hc hr' hr hS
  rw [cupSum_eq hs hc hc' hb hb', neg_sub', ← key hb hr (cocycle_one hc), ← (hb1 _ _ ha').1,
    sub_neg_eq_add, ← sub_neg_eq_add, ← key hb' hr' (cocycle_one hc'), ← (hb1' _ _ ha').1]
  exact cupSum_eq (S := S.comp a) (b := b ∘ a) (b' := b' ∘ a) hs (fun x y => by simp [hc])
    (fun x y => by simp [hc']) (fun x y => by simp [hb]) fun x y => by simp [hb']

end Surface

end FurtherNotions.SymplecticAction
