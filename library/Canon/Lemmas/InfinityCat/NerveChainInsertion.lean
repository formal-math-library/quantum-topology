import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Inserting an object into a chain of composable arrows

A simplex of the nerve of a category is a chain of composable arrows.  We record how faces act
on the arrows of a chain, that a chain is degenerate exactly when one of its arrows is an
identity, and that the chains with a given inner face are the factorisations of one arrow of
that face.

These are the elementary steps in pairing the simplices of a nerve by inserting or deleting a
distinguished object.

## Main results

* `InfinityCat.NerveChain.mem_degenerate_iff`
* `InfinityCat.NerveChain.exists_insert`
* `InfinityCat.NerveChain.eq_of_face_eq`
-/

universe v u

open CategoryTheory Simplicial SimplexCategory SSet Opposite

namespace InfinityCat.NerveChain

variable {E : Type u} [Category.{v} E] {m : ℕ}

/-- The arrow of a chain between two positions. -/
def arr (x : ComposableArrows E m) (a b : Fin (m + 1)) (h : a ≤ b) : Arrow E :=
  Arrow.mk (x.map (homOfLE h))

/-- The arrow of a chain depends only on the two positions. -/
theorem arr_congr (x : ComposableArrows E m) {a b a' b' : Fin (m + 1)} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : arr x a b h = arr x a' b' h' := by
  subst ha hb; rfl

/-- The arrow of a chain from a position to itself is an identity. -/
theorem arr_self (x : ComposableArrows E m) (a : Fin (m + 1)) :
    arr x a a le_rfl = Arrow.mk (𝟙 (x.obj a)) :=
  congrArg Arrow.mk (x.map_id a)

/-- The arrows of a face are arrows of the chain. -/
theorem arr_δ (x : ComposableArrows E (m + 1)) (i : Fin (m + 2)) (a b : Fin (m + 1)) (h : a ≤ b) :
    arr ((nerve E).δ i x : ComposableArrows E m) a b h =
      arr x (i.succAbove a) (i.succAbove b) (i.strictMono_succAbove.monotone h) :=
  rfl

/-- The arrows of a degeneracy are arrows of the chain. -/
theorem arr_σ (x : ComposableArrows E m) (i : Fin (m + 1)) (a b : Fin (m + 2)) (h : a ≤ b) :
    arr ((nerve E).σ i x : ComposableArrows E (m + 1)) a b h =
      arr x (i.predAbove a) (i.predAbove b) (Fin.predAbove_right_monotone i h) :=
  rfl

/-- Composites of equal composable arrows are equal. -/
theorem arrow_comp_congr {a b c a' b' c' : E} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'}
    {g' : b' ⟶ c'} (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain rfl : a = a' := congrArg Comma.left hf
  obtain rfl : b = b' := congrArg Comma.right hf
  obtain rfl : c = c' := congrArg Comma.right hg
  rw [Arrow.mk_injective a b hf, Arrow.mk_injective b c hg]

/-- An arrow of a chain is the composite through any position between. -/
theorem arr_eq_comp (x : ComposableArrows E m) {a b c : Fin (m + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    arr x a c (hab.trans hbc) = Arrow.mk (x.map (homOfLE hab) ≫ x.map (homOfLE hbc)) :=
  congrArg Arrow.mk ((congrArg x.map (Subsingleton.elim _ _)).trans (x.map_comp _ _))

/-- An edge of the nerve as an arrow of the chain. -/
theorem arrowEquiv_map_mkOfSucc (x : ComposableArrows E m) (k : Fin m) :
    ComposableArrows.arrowEquiv
        ((nerve E).map (mkOfSucc k).op x : ComposableArrows E 1) =
      arr x k.castSucc k.succ k.castSucc_le_succ :=
  rfl

/-- Chains with the same arrows are equal. -/
theorem ext_arr {x y : ComposableArrows E (m + 1)}
    (h : ∀ k : Fin (m + 1), arr x k.castSucc k.succ k.castSucc_le_succ =
      arr y k.castSucc k.succ k.castSucc_le_succ) : x = y :=
  (StrictSegal.ofIsStrictSegal (nerve E)).spineInjective
    (SSet.Path.ext' fun k ↦ ComposableArrows.arrowEquiv.injective
      ((arrowEquiv_map_mkOfSucc x k).trans ((h k).trans (arrowEquiv_map_mkOfSucc y k).symm)))

/-- If the arrow into a position is an identity, the arrow to it is the arrow to the one
before. -/
theorem arr_comp_of_right_eq_id (x : ComposableArrows E m) {a b c : Fin (m + 1)} (hab : a ≤ b)
    (hbc : b ≤ c) (h : arr x b c hbc = Arrow.mk (𝟙 (x.obj b))) :
    arr x a c (hab.trans hbc) = arr x a b hab := by
  rw [arr_eq_comp x hab hbc, arrow_comp_congr (f' := x.map (homOfLE hab)) rfl h, Category.comp_id]
  rfl

/-- A chain with an identity arrow is a degeneracy of its face at the source of that arrow. -/
theorem σ_δ_eq_self (x : ComposableArrows E (m + 1)) (k : Fin (m + 1))
    (hk : arr x k.castSucc k.succ k.castSucc_le_succ = Arrow.mk (𝟙 (x.obj k.castSucc))) :
    (nerve E).σ k ((nerve E).δ k.castSucc x) = x := by
  refine ext_arr fun a ↦ ?_
  have hf : ∀ j : Fin (m + 2), j ≠ k.castSucc → k.castSucc.succAbove (k.predAbove j) = j :=
    fun j hj ↦ Fin.succAbove_predAbove hj
  have hf' : k.castSucc.succAbove (k.predAbove k.castSucc) = k.succ := by
    rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
  change arr (x : ComposableArrows E (m + 1)) (k.castSucc.succAbove (k.predAbove a.castSucc))
    (k.castSucc.succAbove (k.predAbove a.succ)) _ = _
  by_cases ha : a.castSucc = k.castSucc
  · obtain rfl : a = k := Fin.castSucc_injective _ ha
    refine ((arr_congr x hf' (hf _ (Fin.castSucc_lt_succ (i := a)).ne') _ le_rfl).trans
      (arr_self x _)).trans ?_
    rw [hk]
    have := congrArg Comma.right hk
    change x.obj a.succ = x.obj a.castSucc at this
    rw [this]
  · by_cases hb : a.succ = k.castSucc
    · have hle : k.castSucc ≤ k.succ := k.castSucc_le_succ
      exact ((arr_congr x (hf _ ha) ((congrArg _ (congrArg _ hb)).trans hf') _
        (((Fin.castSucc_le_succ a).trans hb.le).trans hle)).trans
          (arr_comp_of_right_eq_id x ((Fin.castSucc_le_succ a).trans hb.le) hle hk)).trans
            (arr_congr x rfl hb.symm _ a.castSucc_le_succ)
    · exact arr_congr x (hf _ ha) (hf _ hb) _ _

/-- A chain is degenerate exactly when one of its arrows is an identity. -/
theorem mem_degenerate_iff (x : (nerve E) _⦋m + 1⦌) :
    x ∈ (nerve E).degenerate (m + 1) ↔ ∃ k : Fin (m + 1),
      arr x k.castSucc k.succ k.castSucc_le_succ =
        Arrow.mk (𝟙 ((x : ComposableArrows E (m + 1)).obj k.castSucc)) := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  constructor
  · rintro ⟨k, z, rfl⟩
    refine ⟨k, ?_⟩
    exact ((arr_congr (z : ComposableArrows E m) (Fin.predAbove_castSucc_self k)
      (Fin.predAbove_succ_self k) _ le_rfl).trans (arr_self (z : ComposableArrows E m) k)).trans
        (congrArg (fun a ↦ Arrow.mk (𝟙 ((z : ComposableArrows E m).obj a)))
          (Fin.predAbove_castSucc_self k).symm)
  · rintro ⟨k, hk⟩
    exact ⟨k, (nerve E).δ k.castSucc x,
      σ_δ_eq_self (x : ComposableArrows E (m + 1)) k hk⟩

/-- Two chains with the same inner face and the same two arrows around the removed position are
equal. -/
theorem eq_of_face_eq {x y : ComposableArrows E (m + 2)} (t : Fin (m + 1))
    (h : (nerve E).δ t.succ.castSucc x = (nerve E).δ t.succ.castSucc y)
    (h₁ : arr x t.castSucc.castSucc t.castSucc.succ (Fin.castSucc_le_succ _) =
      arr y t.castSucc.castSucc t.castSucc.succ (Fin.castSucc_le_succ _))
    (h₂ : arr x t.succ.castSucc t.succ.succ (Fin.castSucc_le_succ _) =
      arr y t.succ.castSucc t.succ.succ (Fin.castSucc_le_succ _)) : x = y := by
  refine ext_arr fun k ↦ ?_
  have key := fun (a b : Fin (m + 2)) (hab : a ≤ b) ↦
    congrArg (fun z : ComposableArrows E (m + 1) ↦ arr z a b hab) h
  rcases lt_trichotomy (k : ℕ) t with hk | hk | hk
  · have e₁ : k.castSucc = t.succ.castSucc.succAbove ⟨k, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega))]
    have e₂ : k.succ = t.succ.castSucc.succAbove ⟨k + 1, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega))]
      rfl
    have := key ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Fin.le_def.2 (by simp))
    rw [arr_δ, arr_δ] at this
    exact ((arr_congr x e₁ e₂ _ _).trans this).trans (arr_congr y e₁ e₂ _ _).symm
  · obtain rfl : k = t.castSucc := Fin.ext hk
    exact h₁
  · by_cases hk' : (k : ℕ) = t + 1
    · obtain rfl : k = t.succ := Fin.ext (by simpa using hk')
      exact h₂
    · have e₁ : k.castSucc = t.succ.castSucc.succAbove ⟨k - 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega))]
        ext; simp; omega
      have e₂ : k.succ = t.succ.castSucc.succAbove ⟨k, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega))]
      have := key ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (Fin.le_def.2 (by simp))
      rw [arr_δ, arr_δ] at this
      exact ((arr_congr x e₁ e₂ _ _).trans this).trans (arr_congr y e₁ e₂ _ _).symm

/-- The object at a position of a chain with one object inserted. -/
def insertObj (x : ComposableArrows E (m + 1)) (t : Fin (m + 1)) (P : E) (j : Fin (m + 3)) : E :=
  if h₁ : (j : ℕ) ≤ t then x.obj ⟨j, by omega⟩
  else if (j : ℕ) = t + 1 then P
  else x.obj ⟨j - 1, by omega⟩

/-- A factorisation of an arrow of a chain is realised by a chain with that inner face. -/
theorem exists_insert (x : ComposableArrows E (m + 1)) (t : Fin (m + 1)) {P : E}
    (u : x.obj t.castSucc ⟶ P) (w : P ⟶ x.obj t.succ)
    (h : u ≫ w = x.map (homOfLE t.castSucc_le_succ)) :
    ∃ y : ComposableArrows E (m + 2), (nerve E).δ t.succ.castSucc y = x ∧
      arr y t.castSucc.castSucc t.castSucc.succ (Fin.castSucc_le_succ _) = Arrow.mk u ∧
      arr y t.succ.castSucc t.succ.succ (Fin.castSucc_le_succ _) = Arrow.mk w := by
  let a : Fin (m + 2) → Arrow E := fun k ↦
    if h₁ : (k : ℕ) < t then arr x ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Fin.le_def.2 (by simp))
    else if (k : ℕ) = t then Arrow.mk u
    else if (k : ℕ) = t + 1 then Arrow.mk w
    else arr x ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (Fin.le_def.2 (by simp))
  have hl : ∀ k, (a k).left = insertObj x t P k.castSucc := fun k ↦ by
    simp only [a, insertObj, Fin.val_castSucc]
    split_ifs with h₁ h₂ h₃ h₄ <;> try (exfalso; omega)
    all_goals first
      | rfl
      | exact congrArg x.obj (Fin.ext (by simp; omega))
  have hr : ∀ k, (a k).right = insertObj x t P k.succ := fun k ↦ by
    simp only [a, insertObj, Fin.val_succ]
    split_ifs with h₁ h₂ h₃ h₄ <;> try (exfalso; omega)
    all_goals first
      | rfl
      | exact congrArg x.obj (Fin.ext (by simp; omega))
  let p : (nerve E).Path (m + 2) :=
    { vertex := fun j ↦ ComposableArrows.mk₀ (insertObj x t P j)
      arrow := fun k ↦ ComposableArrows.arrowEquiv.symm (a k)
      arrow_src := fun k ↦ ComposableArrows.ext₀ (hl k)
      arrow_tgt := fun k ↦ ComposableArrows.ext₀ (hr k) }
  let y : ComposableArrows E (m + 2) :=
    (StrictSegal.ofIsStrictSegal (nerve E)).spineToSimplex p
  have hy : ∀ k : Fin (m + 2), arr y k.castSucc k.succ k.castSucc_le_succ = a k := fun k ↦
    (arrowEquiv_map_mkOfSucc y k).symm.trans
      ((congrArg _ (StrictSegal.spineToSimplex_arrow _ k p)).trans (Equiv.apply_symm_apply _ _))
  have hu : arr y t.castSucc.castSucc t.castSucc.succ (Fin.castSucc_le_succ _) = Arrow.mk u :=
    (hy _).trans (by simp [a])
  have hw : arr y t.succ.castSucc t.succ.succ (Fin.castSucc_le_succ _) = Arrow.mk w :=
    (hy _).trans (by simp [a])
  refine ⟨y, ext_arr fun k ↦ ?_, hu, hw⟩
  rw [arr_δ]
  rcases lt_trichotomy (k : ℕ) t with hk | hk | hk
  · rw [arr_congr y (a' := k.castSucc.castSucc) (b' := k.castSucc.succ)
        (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega)))
        ((Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega))).trans
          (Fin.succ_castSucc k).symm) _ (Fin.castSucc_le_succ _), hy]
    simp only [a, Fin.val_castSucc, dif_pos hk]
    exact arr_congr x (Fin.ext rfl) (Fin.ext rfl) _ _
  · obtain rfl : k = t := Fin.ext hk
    have h₁ : k.castSucc.castSucc ≤ k.castSucc.succ := Fin.castSucc_le_succ _
    have h₂ : k.castSucc.succ ≤ k.succ.succ := Fin.succ_le_succ_iff.2 (Fin.castSucc_le_succ _)
    rw [arr_congr y (a' := k.castSucc.castSucc) (b' := k.succ.succ)
        (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp)))
        (Fin.succAbove_of_le_castSucc _ _ le_rfl) _ (h₁.trans h₂), arr_eq_comp y h₁ h₂,
      arrow_comp_congr hu ((arr_congr y (Fin.succ_castSucc k) rfl _ _).trans hw), h]
    rfl
  · rw [arr_congr y (a' := k.succ.castSucc) (b' := k.succ.succ)
        ((Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega))).trans
          (Fin.succ_castSucc k))
        (Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega))) _
        (Fin.castSucc_le_succ _), hy]
    simp only [a, Fin.val_succ, dif_neg (show ¬ ((k : ℕ) + 1 < t) by omega),
      if_neg (show ¬ ((k : ℕ) + 1 = t) by omega),
      if_neg (show ¬ ((k : ℕ) + 1 = t + 1) by omega)]
    exact arr_congr x (Fin.ext (by simp)) (Fin.ext rfl) _ _

end InfinityCat.NerveChain
