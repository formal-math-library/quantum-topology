/-
Chains of a preorder, as decreasing lists; monotone maps that are joined by a zigzag are homologous.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Logic.Relation
import Mathlib.Order.Hom.Order
import Mathlib.Tactic.Abel

/-!
# Chains of a preorder

The augmented chain complex of a preorder `P`, with the decreasing lists of elements of `P` as a
basis; the differential `boundary` forgets one member of a list.  Writing an element in front of all
lists is a cone, and two monotone maps `f ≤ g` are homotopic by `prism f g`.

* `OrderChains.exists_boundary_eq`: if the inclusions of the finite parts of `P` that occur in a
  cycle are joined to constant maps by zigzags of monotone maps, then the cycle bounds.
-/

open Finsupp

namespace OrderChains

variable {P Q R : Type*}

/-- Writing `a` in front of all lists. -/
noncomputable def cone (a : P) : (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ :=
  lmapDomain ℤ ℤ (List.cons a)

/-- The lists obtained from a list by forgetting one member, with alternating signs. -/
noncomputable def faces : List P → List P →₀ ℤ
  | [] => 0
  | a :: l => single l 1 - cone a (faces l)

/-- The alternating sum of forgetting one member of a list. -/
noncomputable def boundary : (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ :=
  linearCombination ℤ faces

/-- The map of chains induced by a map. -/
noncomputable def map (f : P → Q) : (List P →₀ ℤ) →ₗ[ℤ] List Q →₀ ℤ :=
  lmapDomain ℤ ℤ (List.map f)

@[simp] theorem cone_single (a : P) (l : List P) (m : ℤ) :
    cone a (single l m) = single (a :: l) m :=
  mapDomain_single

@[simp] theorem map_single (f : P → Q) (l : List P) (m : ℤ) :
    map f (single l m) = single (l.map f) m :=
  mapDomain_single

theorem boundary_single (l : List P) : boundary (single l 1) = faces l := by
  rw [boundary, linearCombination_single, one_smul]

/-- Two linear maps on chains agree if they do on all lists. -/
theorem hom_ext {M : Type*} [AddCommGroup M] {f g : (List P →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ l, f (single l 1) = g (single l 1)) : f = g :=
  lhom_ext' fun l => LinearMap.ext_ring (h l)

theorem boundary_cone (a : P) (z : List P →₀ ℤ) :
    boundary (cone a z) = z - cone a (boundary z) := by
  refine LinearMap.congr_fun (f := boundary ∘ₗ cone a) (g := LinearMap.id - cone a ∘ₗ boundary)
    (hom_ext fun l => ?_) z
  simp [boundary_single, faces]

theorem boundary_boundary (z : List P →₀ ℤ) : boundary (boundary z) = 0 := by
  refine LinearMap.congr_fun (f := boundary ∘ₗ boundary) (g := 0) (hom_ext fun l => ?_) z
  induction l with
  | nil => simp [boundary_single, faces]
  | cons a l ih =>
    rw [LinearMap.comp_apply, LinearMap.zero_apply, boundary_single] at ih ⊢
    rw [faces, map_sub, boundary_single, boundary_cone, ih, map_zero, sub_zero, sub_self]

theorem map_cone (f : P → Q) (a : P) (z : List P →₀ ℤ) : map f (cone a z) = cone (f a) (map f z) :=
  LinearMap.congr_fun (f := map f ∘ₗ cone a) (g := cone (f a) ∘ₗ map f)
    (hom_ext fun l => by simp) z

theorem map_map (f : P → Q) (g : Q → R) (z : List P →₀ ℤ) : map g (map f z) = map (g ∘ f) z :=
  LinearMap.congr_fun (f := map g ∘ₗ map f) (g := map (g ∘ f)) (hom_ext fun l => by simp) z

theorem boundary_map (f : P → Q) (z : List P →₀ ℤ) : boundary (map f z) = map f (boundary z) := by
  refine LinearMap.congr_fun (f := boundary ∘ₗ map f) (g := map f ∘ₗ boundary)
    (hom_ext fun l => ?_) z
  induction l with
  | nil => simp [boundary_single, faces]
  | cons a l ih =>
    simp only [LinearMap.comp_apply, map_single, boundary_single] at ih ⊢
    rw [List.map_cons, faces, faces, map_sub, map_single, map_cone, ih]

/-- The prism between the images of a list under `f` and `g`. -/
noncomputable def prismList (f g : P → Q) : List P → List Q →₀ ℤ
  | [] => 0
  | a :: l => -cone (g a) (single ((a :: l).map f) 1 + prismList f g l)

/-- The homotopy between the maps of chains induced by `f ≤ g`. -/
noncomputable def prism (f g : P → Q) : (List P →₀ ℤ) →ₗ[ℤ] List Q →₀ ℤ :=
  linearCombination ℤ (prismList f g)

theorem prism_single (f g : P → Q) (l : List P) : prism f g (single l 1) = prismList f g l := by
  rw [prism, linearCombination_single, one_smul]

theorem prism_cone (f g : P → Q) (a : P) (z : List P →₀ ℤ) :
    prism f g (cone a z) = -cone (g a) (cone (f a) (map f z) + prism f g z) := by
  refine LinearMap.congr_fun (f := prism f g ∘ₗ cone a)
    (g := -(cone (g a) ∘ₗ (cone (f a) ∘ₗ map f + prism f g))) (hom_ext fun l => ?_) z
  simp [prism_single, prismList]

theorem boundary_prism (f g : P → Q) (z : List P →₀ ℤ) :
    boundary (prism f g z) + prism f g (boundary z) = map g z - map f z := by
  refine LinearMap.congr_fun (f := boundary ∘ₗ prism f g + prism f g ∘ₗ boundary)
    (g := map g - map f) (hom_ext fun l => ?_) z
  induction l with
  | nil => simp [boundary_single, faces, prism_single, prismList]
  | cons a l ih =>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at ih ⊢
    rw [← cone_single, prism_cone, boundary_cone, map_neg, boundary_cone, map_sub, prism_cone,
      map_add boundary, boundary_cone, boundary_map, eq_sub_of_add_eq ih, map_cone, map_cone]
    simp only [map_add, map_sub]
    abel

/-- A linear map sends the chains on a set of lists to a submodule if it does so for these lists. -/
theorem apply_mem {M : Type*} [AddCommGroup M] {N : Submodule ℤ M} {f : (List P →₀ ℤ) →ₗ[ℤ] M}
    {S : Set (List P)} (h : ∀ l ∈ S, f (single l 1) ∈ N) {z : List P →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ S) : f z ∈ N := by
  have : supported ℤ ℤ S ≤ N.comap f := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact h l hl
  exact this hz

/-- Two linear maps agree on the chains on a set of lists if they do on these lists. -/
theorem apply_eq {M : Type*} [AddCommGroup M] {f g : (List P →₀ ℤ) →ₗ[ℤ] M} {S : Set (List P)}
    (h : ∀ l ∈ S, f (single l 1) = g (single l 1)) {z : List P →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ S) : f z = g z :=
  sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 (apply_mem (f := f - g) (N := ⊥)
    (fun l hl => (Submodule.mem_bot ℤ).2 (sub_eq_zero.2 (h l hl))) hz))

/-- The members of the lists of a cone. -/
theorem cone_mem_supported {a : P} {S S' : Set (List P)} {z : List P →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ S) (h : ∀ l ∈ S, a :: l ∈ S') : cone a z ∈ supported ℤ ℤ S' :=
  supported_mono (Set.image_subset_iff.2 h)
    (lmapDomain_supported (M := ℤ) (R := ℤ) (List.cons a) S ▸ Submodule.mem_map_of_mem hz)

theorem faces_mem_supported (l : List P) :
    faces l ∈ supported ℤ ℤ {l' | l'.Sublist l ∧ l'.length + 1 = l.length} := by
  induction l with
  | nil => exact zero_mem _
  | cons a l ih =>
    exact sub_mem (single_mem_supported ℤ 1 ⟨List.sublist_cons_self a l, rfl⟩)
      (cone_mem_supported ih fun _ h => ⟨h.1.cons_cons a, congrArg (· + 1) h.2⟩)

/-- A chain with a given boundary may be replaced by its part of the right length. -/
theorem exists_boundary_eq_of_length {S : Set (List P)} {m : ℕ} {y : List P →₀ ℤ}
    (hy : y ∈ supported ℤ ℤ S) (hm : boundary y ∈ supported ℤ ℤ {l : List P | l.length = m}) :
    ∃ y' ∈ supported ℤ ℤ {l | l ∈ S ∧ l.length = m + 1}, boundary y' = boundary y := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ, ∀ n l,
      t n (single l 1) = if l.length = n then single l 1 else 0 :=
    ⟨fun n => linearCombination ℤ fun l => if l.length = n then single l 1 else 0, fun n l => by
      rw [linearCombination_single, one_smul]⟩
  refine ⟨t (m + 1) y, apply_mem (fun l hl => ?_) hy, ?_⟩
  · rw [ht]
    split_ifs with h
    · exact single_mem_supported ℤ 1 ⟨hl, h⟩
    · exact zero_mem _
  · have h1 : boundary (t (m + 1) y) = t m (boundary y) :=
      LinearMap.congr_fun (f := boundary ∘ₗ t (m + 1)) (g := t m ∘ₗ boundary)
        (hom_ext fun l => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, ht, boundary_single]
          split_ifs with h
          · rw [boundary_single]
            refine (apply_eq (f := t m) (g := LinearMap.id) (fun l' hl' => ?_)
              (faces_mem_supported l)).symm
            rw [ht, if_pos (by have := hl'.2; omega)]
            rfl
          · refine (map_zero _).trans (apply_eq (f := t m) (g := 0) (fun l' hl' => ?_)
              (faces_mem_supported l)).symm
            rw [ht, if_neg (by have := hl'.2; omega)]
            rfl) y
    exact h1.trans (apply_eq (g := LinearMap.id) (fun l hl => (ht m l).trans (if_pos hl)) hm)

section Decreasing

variable [Preorder P] [Preorder Q] [Preorder R]

variable (P) in
/-- The chains on decreasing lists: the chains of the preorder `P`. -/
noncomputable def decreasing : Submodule ℤ (List P →₀ ℤ) :=
  supported ℤ ℤ {l | l.Pairwise (· ≥ ·)}

theorem boundary_mem {z : List P →₀ ℤ} (hz : z ∈ decreasing P) : boundary z ∈ decreasing P :=
  apply_mem (fun l hl => by
    rw [boundary_single]
    exact supported_mono (fun l' hl' => hl.sublist hl'.1) (faces_mem_supported l)) hz

theorem map_mem (f : P →o Q) {z : List P →₀ ℤ} (hz : z ∈ decreasing P) :
    map f z ∈ decreasing Q :=
  apply_mem (fun l hl => by
    rw [map_single]
    exact single_mem_supported ℤ 1 (hl.map f fun _ _ h => f.monotone h)) hz

theorem prism_mem {f g : P →o Q} (hfg : f ≤ g) {z : List P →₀ ℤ} (hz : z ∈ decreasing P) :
    prism f g z ∈ decreasing Q := by
  have key : ∀ l : List P, l.Pairwise (· ≥ ·) →
      prismList f g l ∈ supported ℤ ℤ {l' | l'.Pairwise (· ≥ ·) ∧ ∀ x ∈ l', ∃ b ∈ l, x ≤ g b} := by
    intro l hl
    induction l with
    | nil => exact zero_mem _
    | cons a l ih =>
      obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
      have h1 : single ((a :: l).map f) (1 : ℤ) ∈
          supported ℤ ℤ {l' | l'.Pairwise (· ≥ ·) ∧ ∀ x ∈ l', x ≤ g a} := by
        refine single_mem_supported ℤ 1 ⟨hl.map f fun _ _ h => f.monotone h, fun x hx => ?_⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hfg b
        · exact (hfg b).trans (g.monotone (ha b hb))
      have h2 : prismList f g l ∈
          supported ℤ ℤ {l' | l'.Pairwise (· ≥ ·) ∧ ∀ x ∈ l', x ≤ g a} := by
        refine supported_mono ?_ (ih hl')
        rintro l' ⟨h1, h2⟩
        refine ⟨h1, fun x hx => ?_⟩
        obtain ⟨b, hb, hxb⟩ := h2 x hx
        exact hxb.trans (g.monotone (ha b hb))
      refine neg_mem ?_
      refine cone_mem_supported (add_mem h1 h2) fun l' h => ?_
      have h' : (g a :: l').Pairwise (· ≥ ·) := List.pairwise_cons.2 ⟨h.2, h.1⟩
      refine ⟨h', fun x hx => ⟨a, List.mem_cons_self, ?_⟩⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact h.2 x hx
  exact apply_mem (fun l hl => by
    rw [prism_single]
    exact supported_mono (fun l' h => h.1) (key l hl)) hz

/-- Monotone maps joined by a zigzag induce homologous maps on cycles. -/
theorem exists_boundary_eq_sub {f g : P →o Q} (hfg : Relation.EqvGen (· ≤ ·) f g)
    {z : List P →₀ ℤ} (hz : z ∈ decreasing P) (hdz : boundary z = 0) :
    ∃ y ∈ decreasing Q, boundary y = map g z - map f z := by
  induction hfg with
  | rel f g h =>
    refine ⟨prism f g z, prism_mem h hz, ?_⟩
    have := boundary_prism f g z
    rwa [hdz, map_zero, add_zero] at this
  | refl f => exact ⟨0, zero_mem _, by simp⟩
  | symm f g _ ih =>
    obtain ⟨y, hy, hdy⟩ := ih
    exact ⟨-y, neg_mem hy, by rw [map_neg, hdy, neg_sub]⟩
  | trans f g h _ _ ih₁ ih₂ =>
    obtain ⟨y₁, hy₁, hdy₁⟩ := ih₁
    obtain ⟨y₂, hy₂, hdy₂⟩ := ih₂
    exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, hdy₁, hdy₂]; abel⟩

/-- **Filling of cycles.**  Let the inclusion into `T` of each finite part of `T` that occurs in a
cycle of `P` be joined to a constant map by a zigzag of monotone maps.  Then the cycle bounds in
`T`. -/
theorem exists_boundary_eq {T : Set P} {z : List P →₀ ℤ} (hz : z ∈ decreasing P)
    (hdz : boundary z = 0) (h : ∀ s : Finset P, (∀ a ∈ s, ∃ l ∈ z.support, a ∈ l) →
      ∃ j : {a // a ∈ s} →o T, (∀ a, (j a : P) = a) ∧
        ∃ r, Relation.EqvGen (· ≤ ·) j (OrderHom.const _ r)) :
    ∃ y ∈ decreasing T, boundary (map Subtype.val y) = z := by
  classical
  -- the elements that occur in the chain
  let s : Finset P := z.support.biUnion fun l => l.toFinset
  have hs : ∀ a, a ∈ s ↔ ∃ l ∈ z.support, a ∈ l := fun a => by
    simp only [s, Finset.mem_biUnion, List.mem_toFinset]
  obtain ⟨j, hj, r, hr⟩ := h s fun a => (hs a).1
  have hinj : Function.Injective (List.map (Subtype.val : {a // a ∈ s} → P)) :=
    List.map_injective_iff.2 Subtype.val_injective
  obtain ⟨z', hz', hzz'⟩ : ∃ z' ∈ decreasing {a // a ∈ s}, map Subtype.val z' = z := by
    refine ⟨z.comapDomain _ hinj.injOn, fun l hl => ?_, mapDomain_comapDomain _ hinj z
      fun l hl => ?_⟩
    · have h : (l.map Subtype.val).Pairwise (· ≥ ·) := hz (by simpa using hl)
      exact (List.pairwise_map (f := Subtype.val)).1 h
    · exact ⟨l.attach.map fun a : {a // a ∈ l} => (⟨a.1, (hs a.1).2 ⟨l, hl, a.2⟩⟩ : {a // a ∈ s}),
        by simp⟩
  have hdz' : boundary z' = 0 := by
    refine mapDomain_injective hinj ?_
    rw [← hzz', boundary_map] at hdz
    exact hdz.trans mapDomain_zero.symm
  obtain ⟨y, hy, hdy⟩ := exists_boundary_eq_sub hr hz' hdz'
  have hcone : cone r (map (OrderHom.const _ r) z') ∈ decreasing T := by
    refine apply_mem (f := cone r ∘ₗ map (OrderHom.const _ r)) (fun l _ => ?_) hz'
    rw [LinearMap.comp_apply, map_single, cone_single]
    refine single_mem_supported ℤ 1 (List.pairwise_cons.2 ⟨fun x hx => ?_, ?_⟩)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact le_rfl
    · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl)
  refine ⟨cone r (map (OrderHom.const _ r) z') - y, sub_mem hcone hy, ?_⟩
  rw [boundary_map, map_sub boundary, hdy, boundary_cone, boundary_map, hdz', map_zero, map_zero,
    sub_zero, sub_sub_cancel, map_map, ← hzz']
  exact congrArg (map · z') (funext hj)

end Decreasing

end OrderChains
