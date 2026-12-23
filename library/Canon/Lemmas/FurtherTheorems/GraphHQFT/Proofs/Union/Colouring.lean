/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue

/-!
# Colourings of disjoint unions of families of triangles

Families of triangles on two spaces form one on the disjoint union, and so do their colourings.  The
factor of a colouring in a gluing is the product of the factors of its two parts, and it is frozen
when its parts are.

## Main definitions

* `FurtherTheorems.GraphHQFT.Colouring.Match`: equal triangles with equal labels and states.
* `FurtherTheorems.GraphHQFT.Colouring.IsUnion`: colourings made of two others.

## Main results

* `FurtherTheorems.GraphHQFT.Colouring.IsUnion.norm_eq`: the factor in a gluing.
* `FurtherTheorems.GraphHQFT.Colouring.IsUnion.frozen_eq`: the weight that freezes the colouring.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
  FieldTheoryResults.DeltaSurface
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {G : Type w'} [Group G] {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {Y Y₀ Y₁ I I₀ I₁ : Type} [TopologicalSpace Y] [TopologicalSpace Y₀]
  [TopologicalSpace Y₁] {tri : I → C(stdSimplex ℝ (Fin 3), Y)} {d : I → Fin 3 → G}
  {tri₀ : I₀ → C(stdSimplex ℝ (Fin 3), Y₀)} {d₀ : I₀ → Fin 3 → G}
  {tri₁ : I₁ → C(stdSimplex ℝ (Fin 3), Y₁)} {d₁ : I₁ → Fin 3 → G}

/-- The image of a map made of two others. -/
theorem image_eq_union {α α₀ α₁ J J₀ J₁ : Type*} [Fintype J] [Fintype J₀] [Fintype J₁] {f : J → α}
    {f₀ : J₀ → α₀} {f₁ : J₁ → α₁} {i : α₀ → α} {j : α₁ → α} (h₀ : ∀ p, ∃ q, f q = i (f₀ p))
    (h₁ : ∀ p, ∃ q, f q = j (f₁ p)) (h : ∀ q, (∃ p, f q = i (f₀ p)) ∨ ∃ p, f q = j (f₁ p)) :
    Finset.univ.image f =
      (Finset.univ.image f₀).image i ∪ (Finset.univ.image f₁).image j := by
  ext y
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨q, rfl⟩
    exact (h q).imp (fun ⟨p, e⟩ => ⟨p, e.symm⟩) fun ⟨p, e⟩ => ⟨p, e.symm⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [h₀ p, h₁ p]

/-- Freezing a colouring is a weight. -/
theorem Region.isWeight_frozen {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)
    (ι : I → P.Index) (c : Colouring tri d R) : P.IsWeight R fun χ s => (P.frozen ι c χ s : k) :=
  fun χ χ' s s' hχ hs => if_congr (and_congr (forall₂_congr fun i m => by rw [hχ])
    (forall_congr' fun i => by rw [hs])) rfl rfl

namespace Colouring

/-- The triangle `t` is the image of the triangle `t₀` and has the same labels and state. -/
def Match (i : Y₀ → Y) (c₀ : Colouring tri₀ d₀ R) (c : Colouring tri d R) (t₀ : I₀) (t : I) :
    Prop :=
  (∀ q, tri t q = i (tri₀ t₀ q)) ∧ c.label t = c₀.label t₀ ∧ c.state t = c₀.state t₀

/-- **The colouring `c` is made of the colourings `c₀` and `c₁`** of the triangles on two parts of
the space. -/
structure IsUnion (i : Y₀ → Y) (j : Y₁ → Y) (c₀ : Colouring tri₀ d₀ R) (c₁ : Colouring tri₁ d₁ R)
    (c : Colouring tri d R) : Prop where
  exists_left : ∀ t₀, ∃ t, Match i c₀ c t₀ t
  exists_right : ∀ t₁, ∃ t, Match j c₁ c t₁ t
  match_or : ∀ t, (∃ t₀, Match i c₀ c t₀ t) ∨ ∃ t₁, Match j c₁ c t₁ t

theorem extend_side (c : Colouring tri d R) (l : Y → R.Label) (t : I) (m : Fin 3) :
    extend (side tri) (uncurry c.label) l (tri t (sideMiddlePoint m)) = c.label t m :=
  (show (uncurry c.label).FactorsThrough (side tri) from fun _ _ => c.label_eq _ _ _ _).extend_apply
    l (t, m)

namespace IsUnion

variable {i : Y₀ → Y} {j : Y₁ → Y} {c₀ : Colouring tri₀ d₀ R} {c₁ : Colouring tri₁ d₁ R}
  {c : Colouring tri d R} (H : IsUnion i j c₀ c₁ c)

include H

/-- **The factor in a gluing** is the product of the factors of the parts. -/
theorem norm_eq [Fintype I] [Fintype I₀] [Fintype I₁] [Nonempty R.Label] (hi : Injective i)
    (hj : Injective j) (hd : Disjoint (range i) (range j)) : c.norm = c₀.norm * c₁.norm := by
  have hd' : ∀ (A : Finset Y₀) (B : Finset Y₁), Disjoint (A.image i) (B.image j) := fun A B =>
    Finset.disjoint_left.2 fun y hA hB => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hB
      exact hd.ne_of_mem (mem_range_self a) (mem_range_self b) hb.symm
  have key : ∀ v : Fin 3 → stdSimplex ℝ (Fin 3),
      (Finset.univ.image fun p : I × Fin 3 => tri p.1 (v p.2)) =
        (Finset.univ.image fun p : I₀ × Fin 3 => tri₀ p.1 (v p.2)).image i ∪
          (Finset.univ.image fun p : I₁ × Fin 3 => tri₁ p.1 (v p.2)).image j := fun v =>
    image_eq_union (fun p => (H.exists_left p.1).elim fun t h => ⟨(t, p.2), h.1 _⟩)
      (fun p => (H.exists_right p.1).elim fun t h => ⟨(t, p.2), h.1 _⟩)
      fun p => (H.match_or p.1).imp (fun ⟨t, h⟩ => ⟨(t, p.2), h.1 _⟩) fun ⟨t, h⟩ =>
        ⟨(t, p.2), h.1 _⟩
  have hs : Finset.univ.image (side tri) = (Finset.univ.image (side tri₀)).image i ∪
      (Finset.univ.image (side tri₁)).image j := key sideMiddlePoint
  rw [norm, norm, norm, key, hs, Finset.card_union_of_disjoint (hd' _ _),
    Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hj,
    Finset.prod_union (hd' _ _), Finset.prod_image fun _ _ _ _ e => hi e,
    Finset.prod_image fun _ _ _ _ e => hj e, pow_add, mul_inv]
  have h₀ : ∀ y ∈ Finset.univ.image (side tri₀),
      extend (side tri) (uncurry c.label) (fun _ => Classical.arbitrary R.Label) (i y) =
        extend (side tri₀) (uncurry c₀.label) (fun _ => Classical.arbitrary R.Label) y := by
    intro y hy
    obtain ⟨⟨t₀, m⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨t, h, hl, -⟩ := H.exists_left t₀
    rw [side, ← h, extend_side, extend_side, hl]
  have h₁ : ∀ y ∈ Finset.univ.image (side tri₁),
      extend (side tri) (uncurry c.label) (fun _ => Classical.arbitrary R.Label) (j y) =
        extend (side tri₁) (uncurry c₁.label) (fun _ => Classical.arbitrary R.Label) y := by
    intro y hy
    obtain ⟨⟨t₁, m⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨t, h, hl, -⟩ := H.exists_right t₁
    rw [side, ← h, extend_side, extend_side, hl]
  rw [Finset.prod_congr rfl fun y hy => congrArg R.weight (h₀ y hy),
    Finset.prod_congr rfl fun y hy => congrArg R.weight (h₁ y hy), mul_mul_mul_comm]

/-- **The colouring is frozen** if and only if its parts are. -/
theorem frozen_eq {X : Type v'} [TopologicalSpace X] {x : X} {P P₀ P₁ : Region X x}
    {ι : I → P.Index} {ι₀ : I₀ → P₀.Index} {ι₁ : I₁ → P₁.Index} {e₀ : P₀.around.W → P.around.W}
    {e₁ : P₁.around.W → P.around.W} (h₀ : ∀ t₀ t, (∀ q, tri t q = i (tri₀ t₀ q)) →
      ∀ q, P.face (ι t) q = e₀ (P₀.face (ι₀ t₀) q))
    (h₁ : ∀ t₁ t, (∀ q, tri t q = j (tri₁ t₁ q)) → ∀ q, P.face (ι t) q = e₁ (P₁.face (ι₁ t₁) q))
    (χ : P.around.W → R.Label) (s : P.around.W → ℕ) : (P.frozen ι c χ s : k) =
      P₀.frozen ι₀ c₀ (χ ∘ e₀) (s ∘ e₀) * P₁.frozen ι₁ c₁ (χ ∘ e₁) (s ∘ e₁) := by
  have key : ((∀ t m, χ (P.face (ι t) (sideMiddlePoint m)) = c.label t m) ∧
      ∀ t, s (P.face (ι t) stdSimplex.barycenter) = c.state t) ↔
      ((∀ t m, χ (e₀ (P₀.face (ι₀ t) (sideMiddlePoint m))) = c₀.label t m) ∧
        ∀ t, s (e₀ (P₀.face (ι₀ t) stdSimplex.barycenter)) = c₀.state t) ∧
      (∀ t m, χ (e₁ (P₁.face (ι₁ t) (sideMiddlePoint m))) = c₁.label t m) ∧
        ∀ t, s (e₁ (P₁.face (ι₁ t) stdSimplex.barycenter)) = c₁.state t := by
    constructor
    · rintro ⟨hχ, hs⟩
      refine ⟨⟨fun t₀ m => ?_, fun t₀ => ?_⟩, fun t₁ m => ?_, fun t₁ => ?_⟩
      · obtain ⟨t, h, hl, -⟩ := H.exists_left t₀
        rw [← h₀ t₀ t h, hχ, hl]
      · obtain ⟨t, h, -, hl⟩ := H.exists_left t₀
        rw [← h₀ t₀ t h, hs, hl]
      · obtain ⟨t, h, hl, -⟩ := H.exists_right t₁
        rw [← h₁ t₁ t h, hχ, hl]
      · obtain ⟨t, h, -, hl⟩ := H.exists_right t₁
        rw [← h₁ t₁ t h, hs, hl]
    · rintro ⟨⟨hχ, hs⟩, hχ', hs'⟩
      refine ⟨fun t m => ?_, fun t => ?_⟩ <;>
        rcases H.match_or t with ⟨t', h, hl, hl'⟩ | ⟨t', h, hl, hl'⟩
      exacts [by rw [h₀ t' t h, hχ, hl], by rw [h₁ t' t h, hχ', hl], by rw [h₀ t' t h, hs, hl'],
        by rw [h₁ t' t h, hs', hl']]
  exact (if_congr key rfl rfl).trans (by rw [ite_and]; split_ifs <;> simp_all [Region.frozen])

end IsUnion

section Copy

/-- **The colouring `c` is a copy of the colouring `c₀`**, with other names of the triangles. -/
def IsCopy (i : Y₀ → Y) (c₀ : Colouring tri₀ d₀ R) (c : Colouring tri d R) : Prop :=
  (∀ t₀, ∃ t, Match i c₀ c t₀ t) ∧ ∀ t, ∃ t₀, Match i c₀ c t₀ t

/-- The colouring of no triangles. -/
def empty : Colouring (fun i : Empty => i.elim : Empty → C(stdSimplex ℝ (Fin 3), Empty))
    (fun i => i.elim) R :=
  ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

variable {i : Y₀ → Y} {c₀ : Colouring tri₀ d₀ R} {c : Colouring tri d R} (H : IsCopy i c₀ c)

include H

theorem IsCopy.isUnion : IsUnion i (Empty.elim : Empty → Y) c₀ empty c :=
  ⟨H.1, fun t => t.elim, fun t => .inl (H.2 t)⟩

theorem IsCopy.norm_eq [Fintype I] [Fintype I₀] [Nonempty R.Label] (hi : Injective i) :
    c.norm = c₀.norm :=
  (H.isUnion.norm_eq hi (fun y => y.elim) (disjoint_range_iff.2 fun _ y => y.elim)).trans <| by
    simp [norm]

theorem IsCopy.frozen_eq {X : Type v'} [TopologicalSpace X] {x : X} {P P₀ : Region X x}
    {ι : I → P.Index} {ι₀ : I₀ → P₀.Index} {e : P₀.around.W → P.around.W}
    (h : ∀ t₀ t, (∀ q, tri t q = i (tri₀ t₀ q)) → ∀ q, P.face (ι t) q = e (P₀.face (ι₀ t₀) q))
    (χ : P.around.W → R.Label) (s : P.around.W → ℕ) :
    (P.frozen ι c χ s : k) = P₀.frozen ι₀ c₀ (χ ∘ e) (s ∘ e) :=
  (H.isUnion.frozen_eq (P₁ := P) (ι₁ := Empty.elim) (e₁ := id) h (fun t => t.elim) χ s).trans <| by
    simp [Region.frozen]

end Copy

section Sum

variable {f : I₀ ⊕ I₁ → C(stdSimplex ℝ (Fin 3), Y)} {e : I₀ ⊕ I₁ → Fin 3 → G} {i : Y₀ → Y}
  {j : Y₁ → Y} (hi : Injective i) (hj : Injective j) (hd : Disjoint (range i) (range j))
  (h₀ : ∀ t q, f (.inl t) q = i (tri₀ t q)) (h₁ : ∀ t q, f (.inr t) q = j (tri₁ t q))
  (he₀ : ∀ t m, e (.inl t) m = d₀ t m) (he₁ : ∀ t m, e (.inr t) m = d₁ t m)

/-- **The colourings of a disjoint union** of two families of triangles are the pairs of
colourings. -/
def sumEquiv : Colouring f e R ≃ Colouring tri₀ d₀ R × Colouring tri₁ d₁ R where
  toFun c :=
    ({ label := fun t => c.label (.inl t)
       state := fun t => c.state (.inl t)
       label_mem := fun t m => he₀ t m ▸ c.label_mem _ m
       label_eq := fun _ _ _ _ h => c.label_eq _ _ _ _ (by rw [h₀, h₀, h])
       state_lt := fun _ => c.state_lt _ },
     { label := fun t => c.label (.inr t)
       state := fun t => c.state (.inr t)
       label_mem := fun t m => he₁ t m ▸ c.label_mem _ m
       label_eq := fun _ _ _ _ h => c.label_eq _ _ _ _ (by rw [h₁, h₁, h])
       state_lt := fun _ => c.state_lt _ })
  invFun c :=
    { label := Sum.elim c.1.label c.2.label
      state := Sum.elim c.1.state c.2.state
      label_mem := by
        rintro (t | t) m
        exacts [(he₀ t m).symm ▸ c.1.label_mem t m, (he₁ t m).symm ▸ c.2.label_mem t m]
      label_eq := by
        rintro (t | t) m (t' | t') n h <;> simp only [h₀, h₁] at h
        exacts [c.1.label_eq _ _ _ _ (hi h), (disjoint_range_iff.1 hd _ _ h).elim,
          (disjoint_range_iff.1 hd _ _ h.symm).elim, c.2.label_eq _ _ _ _ (hj h)]
      state_lt := by
        rintro (t | t)
        exacts [c.1.state_lt t, c.2.state_lt t] }
  left_inv c := Colouring.ext (by ext (t | t) <;> rfl) (by ext (t | t) <;> rfl)
  right_inv c := rfl

theorem isUnion_sumEquiv (c : Colouring f e R) :
    IsUnion i j (sumEquiv hi hj hd h₀ h₁ he₀ he₁ c).1 (sumEquiv hi hj hd h₀ h₁ he₀ he₁ c).2 c where
  exists_left t := ⟨.inl t, h₀ t, rfl, rfl⟩
  exists_right t := ⟨.inr t, h₁ t, rfl, rfl⟩
  match_or := by
    rintro (t | t)
    exacts [.inl ⟨t, h₀ t, rfl, rfl⟩, .inr ⟨t, h₁ t, rfl, rfl⟩]

end Sum

end Colouring

end FurtherTheorems.GraphHQFT

end
