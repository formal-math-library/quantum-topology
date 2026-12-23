import Canon.InfinityCat.BeckChevalleyDescent

/-!
# The squares of first and last cofaces

Ordinal sum with `[0]` on the left sends the last coface to the last coface, and the coface
`[n] ⟶ [0] ⋆ [n]` is the first coface.  So a property of the squares of bottom cofaces holds of
the squares with sides the first and last cofaces, and of the one that starts at `[-1]`.  These
are the squares that paste to those from `[-1] ⟶ [n]` to `[0] ⟶ [n + 1]` (compare Lurie, *Higher
algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.AugDelta.firstSquare_of_forall`, `InfinityCat.AugDelta.square_of_forall`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory AugmentedSimplexCategory

namespace InfinityCat.AugDelta

/-- The object `[n]`. -/
abbrev ofLen (n : ℕ) : AugDelta.{u} := AsSmall.up.obj (WithInitial.of ⦋n⦌)

/-- The morphism of a map of the simplex category. -/
abbrev ofHom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : ofLen.{u} m ⟶ ofLen n :=
  AsSmall.up.map (AugmentedSimplexCategory.inclusion.map f)

/-- The values of a morphism between nonempty orders. -/
def value {m n : ℕ} (f : ofLen.{u} m ⟶ ofLen n) (i : Fin (m + 1)) : ℕ :=
  ((WithInitial.down (AsSmall.down.map f) : ⦋m⦌ ⟶ ⦋n⦌).toOrderHom i).val

/-- A morphism between nonempty orders is determined by its values. -/
theorem hom_ext {m n : ℕ} {f g : ofLen.{u} m ⟶ ofLen n} (h : ∀ i, value f i = value g i) :
    f = g :=
  ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => Fin.ext (h i))) : AsSmall.down.map f = AsSmall.down.map g)

/-- A morphism with corners renamed, given by its values. -/
theorem eqToHom_comp_eq {m m' n n' : ℕ} (e : m' = m) (e' : n = n') (f : ofLen.{u} m ⟶ ofLen n)
    (g : ofLen m' ⟶ ofLen n') (h : ∀ i, value f (i.cast (congrArg (· + 1) e)) = value g i) :
    eqToHom (congrArg ofLen e) ≫ f ≫ eqToHom (congrArg ofLen e') = g := by
  subst e e'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hom_ext h

/-- The values of the bottom coface. -/
theorem value_bottomCoface (n : ℕ) (i : Fin (n + 1)) :
    value (bottomCoface.{u} (ofLen n)) i = i.val + 1 := by
  show ((inr' ⦋0⦌ ⦋n⦌).toOrderHom i).val = _
  rw [inr'_eval]
  simp
  omega

/-- The values of the shift of a morphism. -/
theorem value_bottomShift_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (0 + m + 1 + 1)) :
    value (bottomShift.{u}.map (ofHom α)) i =
      if h : i.val = 0 then 0
      else (α.toOrderHom ⟨i.val - 1, by have := i.isLt; show _ < m + 1; omega⟩).val + 1 := by
  let s : ⦋0 + m + 1⦌ ⟶ ⦋0 + n + 1⦌ :=
    WithInitial.down (AsSmall.down.map (bottomShift.{u}.map (ofHom α)))
  change (s.toOrderHom i).val = _
  have hl : inl' ⦋0⦌ ⦋m⦌ ≫ s = inl' ⦋0⦌ ⦋n⦌ :=
    congrArg WithInitial.down ((inl_comp_tensorHom
      (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory))
      (AugmentedSimplexCategory.inclusion.map α)).trans (Category.id_comp _))
  have hr : inr' ⦋0⦌ ⦋m⦌ ≫ s = α ≫ inr' ⦋0⦌ ⦋n⦌ :=
    congrArg WithInitial.down (inr_comp_tensorHom
      (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory))
      (AugmentedSimplexCategory.inclusion.map α))
  have hl' := congrArg (fun f => SimplexCategory.Hom.toOrderHom f 0) hl
  split_ifs with h
  · have e : (inl' ⦋0⦌ ⦋m⦌).toOrderHom 0 = i := Fin.ext (by rw [inl'_eval]; simp [h])
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at hl'
    rw [e] at hl'
    rw [hl', inl'_eval]
    simp
  · let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
    have e : (inr' ⦋0⦌ ⦋m⦌).toOrderHom j = i := Fin.ext (by rw [inr'_eval]; simp [j]; omega)
    have hr' := congrArg (fun f => SimplexCategory.Hom.toOrderHom f j) hr
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at hr'
    rw [e] at hr'
    rw [hr', inr'_eval]
    simp [j]
    omega

theorem value_δ_zero (n : ℕ) (i : Fin (n + 1)) :
    value (ofHom.{u} (SimplexCategory.δ (0 : Fin (n + 2)))) i = i.val + 1 :=
  rfl

theorem value_δ_last (n : ℕ) (i : Fin (n + 1)) :
    value (ofHom.{u} (SimplexCategory.δ (Fin.last (n + 1)))) i = i.val :=
  congrArg Fin.val (Fin.succAbove_last_apply i)

/-- The shift of `[n]` is `[n + 1]`. -/
theorem bottomShift_ofLen (n : ℕ) : bottomShift.{u}.obj (ofLen n) = ofLen (n + 1) :=
  congrArg ofLen (congrArg (· + 1) (Nat.zero_add n) : 0 + n + 1 = n + 1)

/-- The bottom coface of `[n]` is the first coface. -/
theorem bottomCoface_ofLen (n : ℕ) :
    bottomCoface.{u} (ofLen n) ≫ eqToHom (bottomShift_ofLen n) =
      ofHom (SimplexCategory.δ (0 : Fin (n + 2))) :=
  (Category.id_comp _).symm.trans (eqToHom_comp_eq rfl (congrArg (· + 1) (Nat.zero_add n))
    (bottomCoface (ofLen n)) (ofHom (SimplexCategory.δ (0 : Fin (n + 2))))
    fun i => (value_bottomCoface n i).trans (value_δ_zero n i).symm)

/-- The shift of the last coface is the last coface. -/
theorem bottomShift_map_δ_last (n : ℕ) :
    eqToHom (bottomShift_ofLen n).symm ≫
        bottomShift.{u}.map (ofHom (SimplexCategory.δ (Fin.last (n + 1)))) ≫
        eqToHom (bottomShift_ofLen (n + 1)) =
      ofHom (SimplexCategory.δ (Fin.last (n + 1 + 1))) := by
  have e₁ : n + 1 = 0 + n + 1 := by omega
  have e₂ : 0 + (n + 1) + 1 = n + 1 + 1 := by omega
  refine eqToHom_comp_eq e₁ e₂ (bottomShift.map (ofHom (SimplexCategory.δ (Fin.last (n + 1))))) _
    fun i => ?_
  rw [value_bottomShift_map, value_δ_last]
  split_ifs with h
  · exact (Fin.val_cast _ i ▸ h : i.val = 0).symm
  · have h' : i.val ≠ 0 := h
    have := congrArg Fin.val (Fin.succAbove_last_apply
      (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n + 1)))
    change ((Fin.last (n + 1)).succAbove ⟨i.val - 1, _⟩).val + 1 = _
    simp only [Fin.val_castSucc] at this
    omega

/-- The shift of `[-1] ⟶ [0]` is the last coface. -/
theorem bottomShift_map_bottomCoface_point :
    bottomShift.{u}.map (bottomCoface point) =
      ofHom.{u} (SimplexCategory.δ (Fin.last 1)) := by
  refine hom_ext (m := 0) (n := 1) fun i => ?_
  rw [value_δ_last 0 i]
  obtain rfl := Fin.fin_one_eq_zero i
  show ((inl' ⦋0⦌ ⦋0⦌).toOrderHom 0).val = 0
  rw [inl'_eval]
  simp

variable {Q : ∀ {i j k l : AugDelta.{u}}, (i ⟶ j) → (i ⟶ k) → (j ⟶ l) → (k ⟶ l) → Prop}

/-- Squares with equal corners and sides have the same properties. -/
theorem square_congr {i j j' k l l' : AugDelta.{u}} (hj : j = j') (hl : l = l') {f : i ⟶ j}
    {u : i ⟶ k} {v : j ⟶ l} {g : k ⟶ l} (h : Q f u v g) :
    Q (f ≫ eqToHom hj) u (eqToHom hj.symm ≫ v ≫ eqToHom hl) (g ≫ eqToHom hl) := by
  subst hj hl
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

/-- A property of the squares of bottom cofaces holds of the square at `[-1]`. -/
theorem firstSquare_of_forall
    (h : ∀ ⦃m n : AugDelta.{u}⦄ (α : m ⟶ n),
      Q (bottomCoface m) α (bottomShift.map α) (bottomCoface n)) :
    Q (bottomCoface point.{u}) (bottomCoface point) (ofHom (SimplexCategory.δ (Fin.last 1)))
      (ofHom (SimplexCategory.δ (0 : Fin 2))) := by
  have h' := h (bottomCoface point.{u})
  rw [bottomShift_map_bottomCoface_point] at h'
  have e : bottomCoface.{u} (bottomShift.obj point) = ofHom (SimplexCategory.δ (0 : Fin 2)) :=
    hom_ext (m := 0) (n := 1) fun i => (value_bottomCoface 0 i).trans (value_δ_zero 0 i).symm
  rwa [e] at h'

/-- A property of the squares of bottom cofaces holds of the squares of first and last cofaces. -/
theorem square_of_forall
    (h : ∀ ⦃m n : AugDelta.{u}⦄ (α : m ⟶ n),
      Q (bottomCoface m) α (bottomShift.map α) (bottomCoface n)) (n : ℕ) :
    Q (ofHom.{u} (SimplexCategory.δ (0 : Fin (n + 2))))
      (ofHom (SimplexCategory.δ (Fin.last (n + 1))))
      (ofHom (SimplexCategory.δ (Fin.last (n + 1 + 1))))
      (ofHom (SimplexCategory.δ (0 : Fin (n + 1 + 2)))) := by
  have h' := square_congr (Q := Q) (bottomShift_ofLen n) (bottomShift_ofLen (n + 1))
    (h (ofHom (SimplexCategory.δ (Fin.last (n + 1)))))
  rwa [bottomCoface_ofLen, bottomShift_map_δ_last, bottomCoface_ofLen] at h'

end InfinityCat.AugDelta
