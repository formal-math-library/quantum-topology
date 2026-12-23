import Canon.Lemmas.LatticeConjectures.Modular.MatchingCopies
import Canon.Lemmas.LatticeConjectures.Modular.ParallelPoints

/-!
# Channels of a word of parallel points

Two nested cups between parallel points of labels `s` and `t`, seen in channels, are the cup of
the channel when the two channels agree and vanish otherwise; morphisms at the points of a word
compose and add point by point.

## Main definitions and results

* `LatticeConjectures.Modular.pairCup`, `LatticeConjectures.Modular.pairCup_comp_fuse`: the nested
  pair of cups and its channels.
* `LatticeConjectures.Modular.mapWord_sum`, `LatticeConjectures.Modular.mapWord_comp`: sums and
  composites at the points of a word.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe w v u

namespace LatticeConjectures.Modular

section MapWord

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {obj obj' obj'' : α → C}

/-- Morphisms that agree at the points of a word agree on the word. -/
theorem mapWord_congr {f g : ∀ a, obj a ⟶ obj' a} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → mapWord f l = mapWord g l
  | [], _ => rfl
  | a :: _, h => congrArg₂ (· ⊗ₘ ·) (h a List.mem_cons_self)
      (mapWord_congr fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Identities at the points are the identity of the word. -/
theorem mapWord_id : ∀ l : List α, mapWord (fun a => 𝟙 (obj a)) l = 𝟙 (wordObj obj l)
  | [] => rfl
  | _ :: l => (congrArg (_ ⊗ₘ ·) (mapWord_id l)).trans (id_tensorHom_id _ _)

/-- Composites at the points are composites on the word. -/
theorem mapWord_comp (f : ∀ a, obj a ⟶ obj' a) (g : ∀ a, obj' a ⟶ obj'' a) :
    ∀ l : List α, mapWord f l ≫ mapWord g l = mapWord (fun a => f a ≫ g a) l
  | [] => Category.id_comp _
  | _ :: l => (tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg (_ ⊗ₘ ·) (mapWord_comp f g l))

variable [Preadditive C] [MonoidalPreadditive C]

/-- Sums at the points are the sum over the choices of a term at every point. -/
theorem mapWord_sum [Fintype α] [DecidableEq α] {K : α → Type*} [∀ a, Fintype (K a)]
    [∀ a, DecidableEq (K a)] (q : ∀ a, K a → (obj a ⟶ obj' a)) (c₀ : ∀ a, K a) :
    ∀ {l : List α}, l.Nodup → mapWord (fun a => ∑ k, q a k) l =
      ∑ c ∈ Fintype.piFinset (fun a => if a ∈ l then Finset.univ else {c₀ a}),
        mapWord (fun a => q a (c a)) l
  | [], _ => by
    have h : Fintype.piFinset (fun a => ({c₀ a} : Finset (K a))) = {c₀} :=
      Fintype.piFinset_singleton c₀
    simp only [List.not_mem_nil, if_false, h, Finset.sum_singleton]
    rfl
  | a :: l, hl => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    change (∑ k, q a k) ⊗ₘ mapWord (fun a => ∑ k, q a k) l = _
    rw [mapWord_sum q c₀ hl, sum_tensor]
    simp only [tensor_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun x => Function.update x.2 a x.1)
      (fun c => (c a, Function.update c a (c₀ a))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, true_and] at hx
      refine Fintype.mem_piFinset.2 fun b => ?_
      rcases eq_or_ne b a with rfl | hb
      · simp
      · simpa [List.mem_cons, hb] using hx b
    · intro c hc
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, true_and]
      intro b
      rcases eq_or_ne b a with rfl | hb
      · simp [ha]
      · simpa [List.mem_cons, hb] using Fintype.mem_piFinset.1 hc b
    · intro x hx
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, true_and] at hx
      have hxa : x.2 a = c₀ a := by simpa [ha] using hx a
      simp [← hxa]
    · intro c _
      simp
    · intro x _
      change _ = q a (Function.update x.2 a x.1 a) ⊗ₘ
        mapWord (fun b => q b (Function.update x.2 a x.1 b)) l
      rw [Function.update_self, mapWord_congr fun b hb => congrArg (q b)
        (Function.update_of_ne (fun h : b = a => ha (h ▸ hb)) _ _)]

end MapWord

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}

/-- A nested cup at exits seen in one channel is the cup of the channel. -/
theorem nestedCup_comp_fuse_exit {s t u : M} (i j : T.V s t u) :
    nestedCup (T := T) (s, true) (t, true) ≫
        (adjointHom (pointFuse i true) ⊗ₘ adjointHom (pointFuse j false)) =
      (if i = j then (1 : ℂ) else 0) • cup (u, true) := by
  have h := congrArg adjointHom (pointFuse_tensor_adjointHom_nestedCup_exit i j)
  simp only [adjointHom_comp, adjointHom_tensorHom, adjointHom_adjointHom, adjointHom_smul] at h
  rw [apply_ite star, star_one, star_zero] at h
  exact h

/-- A nested cup at entries seen in one channel is the cup of the channel. -/
theorem nestedCup_comp_fuse_entry {s t u : M} (i j : T.V s t u) :
    nestedCup (T := T) (t, false) (s, false) ≫
        (adjointHom (pointFuse i false) ⊗ₘ adjointHom (pointFuse j true)) =
      (if j = i then (1 : ℂ) else 0) • cup (u, false) := by
  have h := congrArg adjointHom (pointFuse_tensor_adjointHom_nestedCup_entry i j)
  simp only [adjointHom_comp, adjointHom_tensorHom, adjointHom_adjointHom, adjointHom_smul] at h
  rw [apply_ite star, star_one, star_zero] at h
  exact h

/-- A nested cup at exits seen in two channels vanishes. -/
theorem nestedCup_comp_fuse_exit_of_ne {s t u v : M} (h : u ≠ v) (i : T.V s t u) (j : T.V s t v) :
    nestedCup (T := T) (s, true) (t, true) ≫
        (adjointHom (pointFuse i true) ⊗ₘ adjointHom (pointFuse j false)) = 0 := by
  rw [nestedCup_eq_sum_exit]
  simp only [Preadditive.sum_comp, Category.assoc, tensorHom_comp_tensorHom]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hx : x = u
  · subst hx
    rw [hom_simpleObj_eq_zero (fun e => h (by simpa [dual_dual] using congrArg T.dual e))
      (pointFuse k false ≫ adjointHom (pointFuse j false))]
    simp
  · rw [hom_simpleObj_eq_zero hx (pointFuse k true ≫ adjointHom (pointFuse i true))]
    simp

/-- A nested cup at entries seen in two channels vanishes. -/
theorem nestedCup_comp_fuse_entry_of_ne {s t u v : M} (h : u ≠ v) (i : T.V s t u) (j : T.V s t v) :
    nestedCup (T := T) (t, false) (s, false) ≫
        (adjointHom (pointFuse i false) ⊗ₘ adjointHom (pointFuse j true)) = 0 := by
  rw [nestedCup_eq_sum_entry]
  simp only [Preadditive.sum_comp, Category.assoc, tensorHom_comp_tensorHom]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hx : x = u
  · subst hx
    rw [hom_simpleObj_eq_zero h (pointFuse k true ≫ adjointHom (pointFuse j true))]
    simp
  · rw [hom_simpleObj_eq_zero (fun e => hx (by simpa [dual_dual] using congrArg T.dual e))
      (pointFuse k false ≫ adjointHom (pointFuse i false))]
    simp

variable (T) in
/-- The two nested cups between parallel points of directions `e` and `e'`. -/
noncomputable def pairCup (s t : M) (e e' : Bool) (h : e' = !e) :
    𝟙_ T.Obj ⟶ (pointObj T (parallelLeft s t e) ⊗ pointObj T (parallelRight s t e)) ⊗
      (pointObj T (parallelLeft s t e') ⊗ pointObj T (parallelRight s t e')) :=
  nestedCup (parallelLeft s t e) (parallelRight s t e) ≫
    _ ◁ eqToHom (by subst h; cases e <;> rfl)

/-- Nested cups seen in one channel are the cup of the channel, in two channels nothing. -/
theorem pairCup_comp_fuse {s t : M} {e e' : Bool} (h : e' = !e) (k k' : Σ u, T.V s t u) :
    pairCup T s t e e' h ≫
        (adjointHom (pointFuse k.2 e) ⊗ₘ adjointHom (pointFuse k'.2 e')) =
      if hk : k' = k then cup (k.1, e) ≫
        _ ◁ eqToHom (congrArg (pointObj T) (by rw [hk, h] : opposite (k.1, e) = (k'.1, e')))
            else 0 := by
  subst h
  obtain ⟨u, i⟩ := k
  obtain ⟨v, j⟩ := k'
  by_cases huv : u = v
  · subst huv
    cases e
    · simp only [pairCup, eqToHom_refl, whiskerLeft_id, Category.comp_id]
      refine (nestedCup_comp_fuse_entry i j).trans ?_
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij]
    · simp only [pairCup, eqToHom_refl, whiskerLeft_id, Category.comp_id]
      refine (nestedCup_comp_fuse_exit i j).trans ?_
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
  · rw [dif_neg fun hk => huv (congrArg Sigma.fst hk).symm]
    cases e
    · simp only [pairCup, eqToHom_refl, whiskerLeft_id, Category.comp_id]
      exact nestedCup_comp_fuse_entry_of_ne huv i j
    · simp only [pairCup, eqToHom_refl, whiskerLeft_id, Category.comp_id]
      exact nestedCup_comp_fuse_exit_of_ne huv i j

end LatticeConjectures.Modular
