import Canon.Lemmas.CombinatorialMap.PlanarityCriterion
import Canon.Lemmas.CombinatorialMap.OrbitCount

/-!
# Euler characteristic of a surface made of oriented triangles

A family `p : T → Fin 3 → V` of oriented triangles, each written by its three vertices in the
cyclic order of its orientation, is a compact oriented surface, with or without boundary, when no
directed edge occurs in two triangles, at most one boundary edge starts and at most one ends at
each vertex, and the triangles around a vertex are connected through the edges at that vertex.
Facets of a foam that are kept by a colouring (monochrome, bichrome and Kempe surfaces) are such
families.

* `IsTriangleSurface.even_euler_add_boundary`: `V - E + T` plus the number of boundary circles is
  even.
* `IsTriangleSurface.even_euler`: without boundary, `V - E + T` is even.
* `IsTriangleSurface.euler_le_two_mul_components`, `IsTriangleSurface.euler_le_two`: without
  boundary it is at most twice the number of components, so at most two for a connected surface.

The triangles are turned into a combinatorial map: its darts are the sides of the triangles and
one further dart for each boundary edge, running backwards; its faces are the triangles and the
boundary circles.
-/

namespace LinkPoly.FoamEvaluation

open Equiv Equiv.Perm CombinatorialMapB

universe u

variable {T : Type u} {V : Type*}

/-- The directed side of a triangle that starts at its `k`-th vertex. -/
def triSide (p : T → Fin 3 → V) (x : T × Fin 3) : V × V :=
  (p x.1 x.2, p x.1 (x.2 + 1))

/-- A side of a triangle is on the boundary when no triangle runs along it backwards. -/
def IsBoundarySide (p : T → Fin 3 → V) (x : T × Fin 3) : Prop :=
  ∀ y, triSide p y ≠ (triSide p x).swap

/-- Two corners at one vertex are adjacent when their triangles share an edge at that vertex. -/
def CornerAdj (p : T → Fin 3 → V) (a b : T × Fin 3) : Prop :=
  p a.1 a.2 = p b.1 b.2 ∧
    (p a.1 (a.2 + 1) = p b.1 (b.2 + 1) ∨ p a.1 (a.2 + 1) = p b.1 (b.2 + 2) ∨
      p a.1 (a.2 + 2) = p b.1 (b.2 + 1) ∨ p a.1 (a.2 + 2) = p b.1 (b.2 + 2))

/-- Two triangles meet when they have a common vertex. -/
def TrianglesMeet (p : T → Fin 3 → V) (s t : T) : Prop :=
  ∃ k l, p s k = p t l

/-- Two boundary sides meet when they have a common end. -/
def BoundarySidesMeet (p : T → Fin 3 → V) (x y : {x // IsBoundarySide p x}) : Prop :=
  ∃ v, (v = (triSide p x.1).1 ∨ v = (triSide p x.1).2) ∧
    (v = (triSide p y.1).1 ∨ v = (triSide p y.1).2)

/-- The oriented triangles `p` form a compact oriented surface: no loop and no repeated directed
edge, at most one boundary edge in and one out at each vertex, and connected vertex links. -/
structure IsTriangleSurface (p : T → Fin 3 → V) : Prop where
  side_ne : ∀ x, (triSide p x).1 ≠ (triSide p x).2
  side_injective : Function.Injective (triSide p)
  boundary_out : ∀ x y, IsBoundarySide p x → IsBoundarySide p y →
    (triSide p x).1 = (triSide p y).1 → x = y
  boundary_in : ∀ x y, IsBoundarySide p x → IsBoundarySide p y →
    (triSide p x).2 = (triSide p y).2 → x = y
  link_connected : ∀ a b : T × Fin 3, p a.1 a.2 = p b.1 b.2 →
    Relation.EqvGen (CornerAdj p) a b

/-- A function that is invariant under two permutations, is onto, and separates the classes of
the join of their cycle relations counts the orbits of the group that they generate. -/
theorem numOrbits_pair_eq_card_of_classifier {D K : Type*} (σ α : Perm D) (c : D → K)
    (hσ : ∀ d, c (σ d) = c d) (hα : ∀ d, c (α d) = c d) (hsurj : Function.Surjective c)
    (hconn : ∀ d e, c d = c e → (SameCycle.setoid σ ⊔ SameCycle.setoid α) d e) :
    numOrbits ({σ, α} : Set (Perm D)) = Nat.card K := by
  refine numOrbits_eq_card_of_classifier c ?_ hsurj fun d e hde => ?_
  · rintro g (rfl | hg) d
    · exact hσ d
    · rw [Set.mem_singleton_iff.1 hg]; exact hα d
  · rw [orbitRel_closure_pair]; exact hconn d e hde

namespace IsTriangleSurface

variable {p : T → Fin 3 → V}

/-- Where a boundary side ends, another one starts. -/
theorem exists_next [Finite T] (h : IsTriangleSurface p) {x : T × Fin 3}
    (hx : IsBoundarySide p x) :
    ∃ y, IsBoundarySide p y ∧ (triSide p y).1 = (triSide p x).2 := by
  classical
  by_contra hno
  push Not at hno
  let S := {a : T × Fin 3 // (triSide p a).1 = (triSide p x).2}
  have hopp : ∀ a : S, ∃ b, triSide p b = (triSide p a.1).swap := by
    intro a
    by_contra hb
    push Not at hb
    exact hno a.1 hb a.2
  choose o ho using hopp
  let f : S → S := fun a => ⟨((o a).1, (o a).2 + 1), by
    have := congrArg Prod.snd (ho a)
    simp only [triSide, Prod.snd_swap] at this ⊢
    exact this.trans a.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : ((o a).1, (o a).2 + 1) = ((o b).1, (o b).2 + 1) := congrArg Subtype.val hab
    have h2 : o a = o b := by
      simp only [Prod.mk.injEq, add_left_inj] at h1
      exact Prod.ext h1.1 h1.2
    exact Subtype.ext (h.side_injective (Prod.swap_injective
      ((ho a).symm.trans ((congrArg (triSide p) h2).trans (ho b)))))
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.1 hf) ⟨(x.1, x.2 + 1), rfl⟩
  have h1 : ((o a).1, (o a).2 + 1) = (x.1, x.2 + 1) := congrArg Subtype.val ha
  have h2 : o a = x := by
    simp only [Prod.mk.injEq, add_left_inj] at h1
    exact Prod.ext h1.1 h1.2
  refine hx a.1 ?_
  have h3 := congrArg Prod.swap (ho a)
  rw [Prod.swap_swap, h2] at h3
  exact h3.symm

/-- The combinatorial map of a triangle surface: a rotation and an edge flip whose vertices,
edges, faces and components are those of the surface, with one face for each boundary circle. -/
theorem exists_map [Finite T] (h : IsTriangleSurface p) :
    ∃ (D : Type u) (_ : Fintype D) (ρ α : Perm D), (∀ d, α (α d) = d) ∧ (∀ d, α d ≠ d) ∧
      numOrbits ({ρ} : Set (Perm D)) = Nat.card (Set.range fun x : T × Fin 3 => p x.1 x.2) ∧
      numOrbits ({α} : Set (Perm D)) =
        Nat.card (Set.range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) ∧
      numOrbits ({ρ * α} : Set (Perm D)) =
        Nat.card T + Nat.card (Quot (BoundarySidesMeet p)) ∧
      numOrbits ({ρ, α} : Set (Perm D)) = Nat.card (Quot (TrianglesMeet p)) := by
  classical
  cases nonempty_fintype T
  let B := {x : T × Fin 3 // IsBoundarySide p x}
  -- the boundary successor
  have hnx : ∀ x : B, ∃ y : B, (triSide p y.1).1 = (triSide p x.1).2 := fun x => by
    obtain ⟨y, hy, he⟩ := h.exists_next x.2
    exact ⟨⟨y, hy⟩, he⟩
  choose nxt hnxt using hnx
  have hinj : Function.Injective nxt := fun x y hxy =>
    Subtype.ext (h.boundary_in _ _ x.2 y.2 (by rw [← hnxt x, ← hnxt y, hxy]))
  let ν : Perm B := Equiv.ofBijective nxt ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hprev : ∀ x : B, (triSide p (ν.symm x).1).2 = (triSide p x.1).1 := fun x => by
    have h1 : nxt (ν.symm x) = x := ν.apply_symm_apply x
    rw [← hnxt, h1]
  -- the flip
  have hop : ∀ x, ¬IsBoundarySide p x → ∃ y, triSide p y = (triSide p x).swap := fun x hx => by
    simpa [IsBoundarySide] using hx
  choose op hop using hop
  let flip : (T × Fin 3) ⊕ B → (T × Fin 3) ⊕ B :=
    Sum.elim (fun x => if hx : IsBoundarySide p x then Sum.inr ⟨x, hx⟩
      else Sum.inl (op x hx))
      fun x => Sum.inl x.1
  let dir : (T × Fin 3) ⊕ B → V × V :=
    Sum.elim (triSide p) fun x => (triSide p x.1).swap
  have dir_inl : ∀ x, dir (Sum.inl x) = triSide p x := fun _ => rfl
  have dir_inj : Function.Injective dir := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (h.side_injective hxy)
    · exact absurd hxy (y.2 x)
    · exact absurd hxy.symm (x.2 y)
    · exact congrArg Sum.inr (Subtype.ext (h.side_injective (Prod.swap_injective hxy)))
  have dir_flip : ∀ d, dir (flip d) = (dir d).swap := by
    rintro (x | x)
    · by_cases hx : IsBoundarySide p x
      · simp [flip, dir, hx]
      · simp only [flip, dir, Sum.elim_inl, dif_neg hx]
        exact hop x hx
    · simp [flip, dir]
  have flip_flip : ∀ d, flip (flip d) = d := fun d =>
    dir_inj (by rw [dir_flip, dir_flip, Prod.swap_swap])
  have dir_ne : ∀ d, (dir d).1 ≠ (dir d).2 := by
    rintro (x | x)
    · exact h.side_ne x
    · exact (h.side_ne x.1).symm
  have flip_ne : ∀ d, flip d ≠ d := fun d hd =>
    dir_ne d (by conv_lhs => rw [← hd, dir_flip, Prod.fst_swap])
  let α : Perm ((T × Fin 3) ⊕ B) := Function.Involutive.toPerm flip flip_flip
  let φ : Perm ((T × Fin 3) ⊕ B) :=
    Equiv.sumCongr ((Equiv.refl T).prodCongr (Equiv.addRight 1)) ν.symm
  let ρ := φ * α
  have hρα : ρ * α = φ := by
    ext d
    show φ (flip (flip d)) = φ d
    rw [flip_flip]
  have dir_φ : ∀ d, (dir (φ d)).1 = (dir d).2 := by
    rintro (x | x)
    · simp [φ, dir, triSide]
    · simp [φ, dir, hprev x]
  have dir_ρ : ∀ d, (dir (ρ d)).1 = (dir d).1 := fun d => by
    show (dir (φ (flip d))).1 = (dir d).1
    rw [dir_φ, dir_flip, Prod.snd_swap]
  have dir_α : ∀ d, dir (α d) = (dir d).swap := dir_flip
  -- every dart is next to a side
  have toInl : ∀ d, ∃ a, ρ.SameCycle d (Sum.inl a) := by
    rintro (x | x)
    · exact ⟨x, SameCycle.refl _ _⟩
    · exact ⟨(x.1.1, x.1.2 + 1), 1, by rw [zpow_one]; rfl⟩
  -- a rotation step between adjacent corners
  have step : ∀ a b : T × Fin 3, p a.1 a.2 = p b.1 b.2 → p a.1 (a.2 + 1) = p b.1 (b.2 + 2) →
      ρ (Sum.inl a) = Sum.inl b := by
    intro a b he ht
    have hα' : α (Sum.inl a) = Sum.inl (b.1, b.2 + 2) := by
      apply dir_inj
      rw [dir_α, dir_inl, dir_inl]
      simp [triSide, he, ht, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl]
    simp only [ρ, Perm.mul_apply, hα']
    simp [φ, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl]
  have cornerSame : ∀ a b, CornerAdj p a b → ρ.SameCycle (Sum.inl a) (Sum.inl b) := by
    rintro a b ⟨he, h1 | h1 | h1 | h1⟩
    · rw [h.side_injective (Prod.ext he h1 : triSide p a = triSide p b)]
    · exact ⟨1, by rw [zpow_one]; exact step a b he h1⟩
    · exact SameCycle.symm ⟨1, by rw [zpow_one]; exact step b a he.symm h1.symm⟩
    · have h2 : ((a.1, a.2 + 2) : T × Fin 3) = (b.1, b.2 + 2) := h.side_injective (by
        simp [triSide, he, h1, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl])
      simp only [Prod.mk.injEq, add_left_inj] at h2
      rw [Prod.ext h2.1 h2.2]
  have sameStart : ∀ a b : T × Fin 3, p a.1 a.2 = p b.1 b.2 →
      ρ.SameCycle (Sum.inl a) (Sum.inl b) := by
    intro a b hab
    have hl := h.link_connected a b hab
    clear hab
    induction hl with
    | rel a b hab => exact cornerSame a b hab
    | refl a => exact SameCycle.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c h1 h2 ih1 ih2 => exact ih1.trans ih2
  have dir_cycle : ∀ {d e}, ρ.SameCycle d e → (dir d).1 = (dir e).1 := fun {d e} hde => by
    obtain ⟨i, rfl⟩ := hde
    exact (apply_closure_eq (S := {ρ}) (f := fun d => (dir d).1)
      (by rintro g rfl d; exact dir_ρ d)
      (zpow_mem (Subgroup.subset_closure (Set.mem_singleton ρ)) i) d).symm
  have vConn : ∀ d e, (dir d).1 = (dir e).1 → ρ.SameCycle d e := fun d e hde => by
    obtain ⟨a, ha⟩ := toInl d
    obtain ⟨b, hb⟩ := toInl e
    refine ha.trans (SameCycle.trans (sameStart a b ?_) hb.symm)
    exact ((dir_cycle ha).symm.trans hde).trans (dir_cycle hb)
  have srcVert : ∀ d, ∃ x : T × Fin 3, p x.1 x.2 = (dir d).1 := fun d => by
    obtain ⟨a, ha⟩ := toInl d
    exact ⟨a, (dir_cycle ha).symm⟩
  refine ⟨(T × Fin 3) ⊕ B, inferInstance, ρ, α, flip_flip, flip_ne, ?_, ?_, ?_, ?_⟩
  · refine numOrbits_singleton_eq_card_of_classifier ρ
      (fun d => (⟨(dir d).1, srcVert d⟩ : Set.range fun x : T × Fin 3 => p x.1 x.2))
      (fun d => Subtype.ext (dir_ρ d)) ?_ fun d e hde => vConn d e (congrArg Subtype.val hde)
    rintro ⟨_, x, rfl⟩
    exact ⟨Sum.inl x, rfl⟩
  · have hmem : ∀ d, s((dir d).1, (dir d).2) ∈
        Set.range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1)) := by
      rintro (x | x)
      · exact ⟨x, rfl⟩
      · exact ⟨x.1, Sym2.eq_swap⟩
    refine numOrbits_singleton_eq_card_of_classifier α
      (fun d => (⟨_, hmem d⟩ : Set.range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))))
      (fun d => Subtype.ext (by simp only [dir_α]; exact Sym2.eq_swap)) ?_ fun d e hde => ?_
    · rintro ⟨_, x, rfl⟩
      exact ⟨Sum.inl x, rfl⟩
    · rcases Sym2.eq_iff.1 (congrArg Subtype.val hde) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [dir_inj (Prod.ext h1 h2)]
      · have h3 : α d = e := dir_inj (by rw [dir_α]; exact Prod.ext h2 h1)
        exact ⟨1, by rw [zpow_one, h3]⟩
  · rw [hρα, ← Nat.card_sum]
    refine numOrbits_singleton_eq_card_of_classifier φ
      (Sum.map (fun x => x.1) (Quot.mk (BoundarySidesMeet p))) ?_ ?_ ?_
    · rintro (x | x)
      · simp [φ]
      · exact congrArg Sum.inr (Quot.sound (r := BoundarySidesMeet p)
          (a := ν.symm x) (b := x) ⟨(triSide p x.1).1, Or.inr (hprev x).symm, Or.inl rfl⟩)
    · rintro (t | c)
      · exact ⟨Sum.inl (t, 0), rfl⟩
      · obtain ⟨x, rfl⟩ := Quot.exists_rep c
        exact ⟨Sum.inr x, rfl⟩
    · have meet : ∀ x y : B, BoundarySidesMeet p x y →
          φ.SameCycle (Sum.inr x) (Sum.inr y) := by
        rintro x y ⟨v, rfl | rfl, h1 | h1⟩
        · rw [Subtype.ext (h.boundary_out _ _ x.2 y.2 h1)]
        · refine ⟨1, ?_⟩
          rw [zpow_one]
          simp only [φ, Equiv.sumCongr_apply, Sum.map_inr]
          exact congrArg Sum.inr (Subtype.ext (h.boundary_in _ _ (ν.symm x).2 y.2
            ((hprev x).trans h1)))
        · refine SameCycle.symm ⟨1, ?_⟩
          rw [zpow_one]
          simp only [φ, Equiv.sumCongr_apply, Sum.map_inr]
          exact congrArg Sum.inr (Subtype.ext (h.boundary_in _ _ (ν.symm y).2 x.2
            ((hprev y).trans h1.symm)))
        · rw [Subtype.ext (h.boundary_in _ _ x.2 y.2 h1)]
      rintro (⟨t, k⟩ | x) (⟨t', k'⟩ | y) hxy <;>
        simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hxy
      · subst hxy
        rcases (show k' = k ∨ k' = k + 1 ∨ k' = k + 2 by omega) with rfl | rfl | rfl
        · exact SameCycle.refl _ _
        · exact ⟨1, by simp [φ]⟩
        · exact ⟨2, by simp [φ, pow_two, add_assoc]⟩
      · have hg := Quot.eqvGen_exact hxy
        clear hxy
        induction hg with
        | rel a b hab => exact meet a b hab
        | refl a => exact SameCycle.refl _ _
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · let tri : (T × Fin 3) ⊕ B → T := Sum.elim (fun x => x.1) fun x => x.1.1
    have hvert : ∀ d, ∃ k, p (tri d) k = (dir d).1 := by
      rintro (x | x)
      · exact ⟨x.2, rfl⟩
      · exact ⟨x.1.2 + 1, rfl⟩
    have hvert' : ∀ d, ∃ k, p (tri d) k = (dir d).2 := by
      rintro (x | x)
      · exact ⟨x.2 + 1, rfl⟩
      · exact ⟨x.1.2, rfl⟩
    refine numOrbits_pair_eq_card_of_classifier ρ α (fun d => Quot.mk (TrianglesMeet p) (tri d))
      (fun d => ?_) (fun d => ?_) ?_ ?_
    · obtain ⟨k, hk⟩ := hvert (ρ d)
      obtain ⟨l, hl⟩ := hvert d
      exact Quot.sound ⟨k, l, by rw [hk, hl, dir_ρ]⟩
    · obtain ⟨k, hk⟩ := hvert (α d)
      obtain ⟨l, hl⟩ := hvert' d
      exact Quot.sound ⟨k, l, by rw [hk, hl, dir_α, Prod.fst_swap]⟩
    · intro c
      obtain ⟨t, rfl⟩ := Quot.exists_rep c
      exact ⟨Sum.inl (t, 0), rfl⟩
    · generalize hR : SameCycle.setoid ρ ⊔ SameCycle.setoid α = R
      have ofρ : ∀ {d e}, ρ.SameCycle d e → R d e := fun {d e} hde => by
        rw [← hR]; exact (le_sup_left : SameCycle.setoid ρ ≤ _) hde
      have ofα : ∀ d, R (α d) d := fun d => by
        rw [← hR]; exact (le_sup_right : SameCycle.setoid α ≤ _) ⟨1, by rw [zpow_one]; exact flip_flip d⟩
      have ofφ : ∀ d, R (φ d) d := fun d => by
        rw [← hρα, Perm.mul_apply]
        exact R.trans' (ofρ (SameCycle.symm ⟨1, by rw [zpow_one]⟩)) (ofα d)
      have corner : ∀ t k, R (Sum.inl (t, k)) (Sum.inl (t, 0)) := by
        intro t k
        have h1 : R (Sum.inl (t, 1)) (Sum.inl (t, 0)) := ofφ (Sum.inl (t, 0))
        have h2 : R (Sum.inl (t, 2)) (Sum.inl (t, 1)) := ofφ (Sum.inl (t, 1))
        fin_cases k
        · exact R.refl' _
        · exact h1
        · exact R.trans' h2 h1
      have base : ∀ s t, Relation.EqvGen (TrianglesMeet p) s t →
          R (Sum.inl (s, 0)) (Sum.inl (t, 0)) := by
        intro s t hst
        induction hst with
        | rel a b hab =>
          obtain ⟨k, l, hkl⟩ := hab
          exact R.trans' (R.symm' (corner a k))
            (R.trans' (ofρ (sameStart (a, k) (b, l) hkl)) (corner b l))
        | refl a => exact R.refl' _
        | symm a b _ ih => exact R.symm' ih
        | trans a b c _ _ ih1 ih2 => exact R.trans' ih1 ih2
      have toBase : ∀ d, R d (Sum.inl (tri d, 0)) := by
        rintro (x | x)
        · exact corner x.1 x.2
        · exact R.trans' (R.symm' (ofα (Sum.inr x))) (corner x.1.1 x.1.2)
      exact fun d e hde => R.trans' (toBase d)
        (R.trans' (base _ _ (Quot.eqvGen_exact hde)) (R.symm' (toBase e)))

/-- The Euler characteristic of a triangle surface plus its number of boundary circles is even. -/
theorem even_euler_add_boundary [Finite T] (h : IsTriangleSurface p) :
    Even ((Nat.card (Set.range fun x : T × Fin 3 => p x.1 x.2) : ℤ) -
      Nat.card (Set.range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) + Nat.card T +
      Nat.card (Quot (BoundarySidesMeet p))) := by
  classical
  obtain ⟨D, hD, ρ, α, hα, hα', hV, hE, hF, -⟩ := h.exists_map
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_genus ρ α
  rw [← numOrbits_singleton, ← numOrbits_singleton, ← numOrbits_singleton, ← numOrbits_pair,
    hV, hE, hF, Nat.card_eq_fintype_card (α := D)] at hg
  have hcard := card_eq_two_mul_numOrbits hα hα'
  rw [hE] at hcard
  exact ⟨(numOrbits ({ρ, α} : Set (Perm D)) : ℤ) - g, by omega⟩

/-- The Euler characteristic of a closed oriented triangle surface is even. -/
theorem even_euler [Finite T] (h : IsTriangleSurface p) (hc : ∀ x, ¬IsBoundarySide p x) :
    Even ((Nat.card (Set.range fun x : T × Fin 3 => p x.1 x.2) : ℤ) -
      Nat.card (Set.range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) + Nat.card T) := by
  have : IsEmpty (Quot (BoundarySidesMeet p)) :=
    ⟨fun c => Quot.ind (β := fun _ => False) (fun x => hc x.1 x.2) c⟩
  simpa [Nat.card_of_isEmpty] using h.even_euler_add_boundary

/-- The Euler characteristic of a closed oriented triangle surface is at most twice its number
of components. -/
theorem euler_le_two_mul_components [Finite T] (h : IsTriangleSurface p) :
    (Nat.card (Set.range fun x : T × Fin 3 => p x.1 x.2) : ℤ) -
      Nat.card (Set.range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) + Nat.card T +
      Nat.card (Quot (BoundarySidesMeet p)) ≤ 2 * Nat.card (Quot (TrianglesMeet p)) := by
  classical
  obtain ⟨D, hD, ρ, α, hα, hα', hV, hE, hF, hC⟩ := h.exists_map
  have := euler_le ρ α hα hα'
  rw [hV, hE, hF, hC] at this
  omega

/-- The Euler characteristic of a connected triangle surface is at most two. -/
theorem euler_le_two [Finite T] (h : IsTriangleSurface p)
    (hconn : ∀ s t, Relation.EqvGen (TrianglesMeet p) s t) :
    (Nat.card (Set.range fun x : T × Fin 3 => p x.1 x.2) : ℤ) -
      Nat.card (Set.range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) + Nat.card T ≤ 2 := by
  have h1 := h.euler_le_two_mul_components
  have : Subsingleton (Quot (TrianglesMeet p)) :=
    ⟨fun a b => Quot.induction_on₂ a b fun s t => Quot.eqvGen_sound (hconn s t)⟩
  have h2 : Nat.card (Quot (TrianglesMeet p)) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 this
  omega

end IsTriangleSurface

end LinkPoly.FoamEvaluation
