import Canon.Lemmas.HigherCat.LoopCriterion

/-!
# Maps of spaces of loops on their loops

A map of spaces of loops induced by a map of Kan complexes is a weak equivalence on the loops at
one loop exactly when it is one on the loops at any other.  So a map of fibre products of weakly
contractible Kan complexes along fibrations is a weak equivalence on the loops at all points as
soon as it is one on those at a single point.

## Main results

* `HigherCat.isWeakEquivalence_pathsMap_iff_of_comm`: loops along a square of weak equivalences.
* `HigherCat.isWeakEquivalence_pathsMap_pathsMap`: homogeneity of maps of spaces of loops.
* `HigherCat.isWeakEquivalence_pathsMap_fibreProduct`: the same for maps of fibre products.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {A B X Y : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex X]
  [SSet.KanComplex Y]

/-- Along a square with weak equivalences between the sources and between the targets, loops are
compared at the same time. -/
theorem isWeakEquivalence_pathsMap_iff_of_comm {g : A ⟶ B} {f : X ⟶ Y} {w : A ⟶ X} {w' : B ⟶ Y}
    (hw : IsWeakEquivalence w) (hw' : IsWeakEquivalence w') (e : w ≫ f = g ≫ w')
    (s : Δ[0] ⟶ A) :
    IsWeakEquivalence (pathsMap g s s) ↔ IsWeakEquivalence (pathsMap f (s ≫ w) (s ≫ w)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have h : (s ≫ g) ≫ w' = 𝟙 _ ≫ (s ≫ w) ≫ f := by simp [e]
  have hA := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
    (isWeakEquivalence_id Δ[0]) hw (f := s) (g := s) (f' := s ≫ w) (g' := s ≫ w)
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hB := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
    (isWeakEquivalence_id Δ[0]) hw' (f := s ≫ g) (g := s ≫ g) (f' := (s ≫ w) ≫ f)
    (g' := (s ≫ w) ≫ f) h h
  have sq : hoPullback.map (f := s) (g := s) (f' := s ≫ w) (g' := s ≫ w) (𝟙 _) (𝟙 _) w
        (Category.id_comp _).symm (Category.id_comp _).symm ≫ pathsMap f (s ≫ w) (s ≫ w) =
      pathsMap g s s ≫ hoPullback.map (f := s ≫ g) (g := s ≫ g) (f' := (s ≫ w) ≫ f)
        (g' := (s ≫ w) ≫ f) (𝟙 _) (𝟙 _) w' h h := by
    apply hoPullback.hom_ext <;> simp [pathsMap, ← Functor.map_comp, e]
  exact ⟨fun hh => hA.of_comp_left (sq ▸ hh.comp hB),
    fun hh => hB.of_comp_right (sq ▸ hA.comp hh)⟩

omit [SSet.KanComplex A] [SSet.KanComplex B] in
/-- A loop deforms to the constant loop: a map of spaces of loops is a weak equivalence on the
loops at a loop exactly when it is one on those at the constant loop. -/
theorem isWeakEquivalence_pathsMap_pathsMap_iff_const (f : X ⟶ Y) {x : Δ[0] ⟶ X}
    (ℓ : Δ[0] ⟶ hoPullback x x) :
    IsWeakEquivalence (pathsMap (pathsMap f x x) ℓ ℓ) ↔
      IsWeakEquivalence (pathsMap (pathsMap f x x)
        (hoPullback.lift (f := x) (g := x) (rfl : 𝟙 _ ≫ x = 𝟙 _ ≫ x))
        (hoPullback.lift (f := x) (g := x) (rfl : 𝟙 _ ≫ x = 𝟙 _ ≫ x))) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_pathSpace X
  have := kanComplex_pathSpace Y
  have := kanComplex_hoPullback x x
  have := kanComplex_hoPullback (x ≫ f) (x ≫ f)
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (ℓ ≫ hoPullback.path x x)
  have hid : ∀ t : Δ[0] ⟶ (Δ[0] : SSet.{u}), t = 𝟙 _ := fun t =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hends : ∀ i : Fin 2, intervalVertex i ≫ γ = x := fun i => by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
    · rw [← hoPullback.condition₀, ← Category.assoc, hid (ℓ ≫ _), Category.id_comp]
    · rw [← hoPullback.condition₁, ← Category.assoc, hid (ℓ ≫ _), Category.id_comp]
  let Γ : Δ[1] ⟶ pathSpace X := curry (InfinityCat.supSquare ≫ γ)
  have hΓ : ∀ i : Fin 2, Γ ≫ pathSpace.ev X i =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ InfinityCat.supSquare ≫ γ :=
    fun i => by rw [pathSpace.comp_ev, uncurry_curry]; rfl
  have hΓ₀ : Γ ≫ pathSpace.ev X 0 = γ := by
    rw [hΓ, ← Category.assoc, InfinityCat.lift_zero_const_supSquare, Category.id_comp]
  have hΓ₁ : Γ ≫ pathSpace.ev X 1 = SSet.stdSimplex.isTerminalObj₀.from _ ≫ x := by
    rw [hΓ, ← Category.assoc, InfinityCat.lift_one_const_supSquare]
    rw [← hends 1, ← Category.assoc, SSet.comp_const]
  let η : Fin 2 → (Δ[0] ⟶ pathSpace X) := fun i => intervalVertex i ≫ Γ
  have hη : ∀ i j : Fin 2, η i ≫ pathSpace.ev X j = x := fun i j => by
    simp only [η, Category.assoc]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by revert j; decide
    · rw [hΓ₀]; exact hends i
    · rw [hΓ₁, ← Category.assoc, hid (intervalVertex i ≫ _), Category.id_comp]
  let F : pathSpace X ⟶ pathSpace Y := (ihom Δ[1]).map f
  have hηF : ∀ i j : Fin 2, (η i ≫ F) ≫ pathSpace.ev Y j = x ≫ f := fun i j => by
    rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, hη]
  let s : Δ[0] ⟶ hoPullback (η 0) (η 1) :=
    hoPullback.mk (𝟙 _) (𝟙 _) (pathSpace.ofHom Γ)
      (by rw [Category.id_comp, pathSpace.ofHom_ev]) (by rw [Category.id_comp, pathSpace.ofHom_ev])
  have := kanComplex_hoPullback (η 0) (η 1)
  have := kanComplex_hoPullback (η 0 ≫ F) (η 1 ≫ F)
  have key : ∀ (j : Fin 2) (m : Δ[0] ⟶ hoPullback x x),
      m ≫ hoPullback.path x x = pathSpace.ofHom (Γ ≫ pathSpace.ev X j) →
      (IsWeakEquivalence (pathsMap (pathsMap F (η 0) (η 1)) s s) ↔
        IsWeakEquivalence (pathsMap (pathsMap f x x) m m)) := fun j m hm => by
    have hev : IsWeakEquivalence (hoPullback.map (f := η 0) (g := η 1) (f' := x) (g' := x)
        (𝟙 _) (𝟙 _) (pathSpace.ev X j) (by rw [hη, Category.id_comp])
        (by rw [hη, Category.id_comp])) :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
        (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev X j) _ _
    have hev' : IsWeakEquivalence (hoPullback.map (f := η 0 ≫ F) (g := η 1 ≫ F) (f' := x ≫ f)
        (g' := x ≫ f) (𝟙 _) (𝟙 _) (pathSpace.ev Y j) (by rw [hηF, Category.id_comp])
        (by rw [hηF, Category.id_comp])) :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
        (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Y j) _ _
    have sq : hoPullback.map (f := η 0) (g := η 1) (f' := x) (g' := x)
          (𝟙 _) (𝟙 _) (pathSpace.ev X j) (by rw [hη, Category.id_comp])
          (by rw [hη, Category.id_comp]) ≫ pathsMap f x x =
        pathsMap F (η 0) (η 1) ≫ hoPullback.map (f := η 0 ≫ F) (g := η 1 ≫ F) (f' := x ≫ f)
          (g' := x ≫ f) (𝟙 _) (𝟙 _) (pathSpace.ev Y j) (by rw [hηF, Category.id_comp])
          (by rw [hηF, Category.id_comp]) := by
      apply hoPullback.hom_ext <;> simp [pathsMap, F, ← Functor.map_comp, pathSpace.map_ev]
    generalize hwdef : hoPullback.map (f := η 0) (g := η 1) (f' := x) (g' := x) (𝟙 _) (𝟙 _)
      (pathSpace.ev X j) (by rw [hη, Category.id_comp]) (by rw [hη, Category.id_comp]) = w
      at hev sq
    have hs : m = s ≫ w := by
      subst hwdef
      refine hoPullback.hom_ext ((hid _).trans (hid _).symm) ((hid _).trans (hid _).symm) ?_
      rw [hm, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc]
      simp only [pathSpace.ofHom]
      rw [← curry_natural_right, Category.assoc]
    subst hs
    exact isWeakEquivalence_pathsMap_iff_of_comm hev hev' sq s
  refine (key 0 ℓ (by rw [hΓ₀, hγ])).symm.trans (key 1 _ ?_)
  rw [hoPullback.lift_path, Category.id_comp, hΓ₁]
  apply uncurry_injective
  rw [uncurry_natural_left, pathSpace.const, uncurry_curry, pathSpace.ofHom, uncurry_curry]
  simp only [whiskerLeft_snd, ← Category.assoc]
  exact congrArg (· ≫ x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

omit [SSet.KanComplex A] [SSet.KanComplex B] in
/-- **Maps of spaces of loops are homogeneous.** If one is a weak equivalence on the loops at one
loop, so is it on those at every loop. -/
theorem isWeakEquivalence_pathsMap_pathsMap (f : X ⟶ Y) {x : Δ[0] ⟶ X}
    {ℓ : Δ[0] ⟶ hoPullback x x} (h : IsWeakEquivalence (pathsMap (pathsMap f x x) ℓ ℓ))
    (ℓ' : Δ[0] ⟶ hoPullback x x) : IsWeakEquivalence (pathsMap (pathsMap f x x) ℓ' ℓ') :=
  (isWeakEquivalence_pathsMap_pathsMap_iff_const f ℓ').2
    ((isWeakEquivalence_pathsMap_pathsMap_iff_const f ℓ).1 h)

section FibreProduct

variable {T E₁ E₂ C : SSet.{u}} [SSet.KanComplex T] [SSet.KanComplex E₁] [SSet.KanComplex E₂]
  [SSet.KanComplex C] {a : T ⟶ E₁} {b : T ⟶ E₂} {p₁ : E₁ ⟶ C} {p₂ : E₂ ⟶ C} [Fibration p₁]
  (sq : IsPullback a b p₁ p₂) (h₁ : IsWeakEquivalence (toUnit E₁))
  (h₂ : IsWeakEquivalence (toUnit E₂))
  {T' E₁' E₂' C' : SSet.{u}} [SSet.KanComplex T'] [SSet.KanComplex E₁'] [SSet.KanComplex E₂']
  [SSet.KanComplex C'] {a' : T' ⟶ E₁'} {b' : T' ⟶ E₂'} {p₁' : E₁' ⟶ C'} {p₂' : E₂' ⟶ C'}
  [Fibration p₁'] (sq' : IsPullback a' b' p₁' p₂') (h₁' : IsWeakEquivalence (toUnit E₁'))
  (h₂' : IsWeakEquivalence (toUnit E₂')) {ω : T ⟶ T'} {α : E₁ ⟶ E₁'} {β : E₂ ⟶ E₂'}
  {γ : C ⟶ C'} (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β) (hp₁ : p₁ ≫ γ = α ≫ p₁')
  (hp₂ : p₂ ≫ γ = β ≫ p₂')

omit [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex X] [SSet.KanComplex Y]
include sq h₁ h₂ sq' h₁' h₂' ha hb hp₁ hp₂

/-- **Maps of fibre products of contractible spaces are homogeneous.** If one is a weak
equivalence on the loops at one point, so is it on those at every point. -/
theorem isWeakEquivalence_pathsMap_fibreProduct {t : Δ[0] ⟶ T}
    (h : IsWeakEquivalence (pathsMap ω t t)) (t' : Δ[0] ⟶ T) :
    IsWeakEquivalence (pathsMap ω t' t') := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback p₁ p₂
  have := kanComplex_hoPullback p₁' p₂'
  let x := t ≫ a ≫ p₁
  have := kanComplex_hoPullback x x
  have := kanComplex_hoPullback (x ≫ γ) (x ≫ γ)
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have hl' := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq'
  have hm := isWeakEquivalence_loops_toHoPullback (p₁ := p₁) (p₂ := p₂) h₁ h₂
    (x := x) (e₁ := t ≫ a) (e₂ := t ≫ b) (by simp [x]) (by simp [x, sq.w])
  have hm' := isWeakEquivalence_loops_toHoPullback (p₁ := p₁') (p₂ := p₂') h₁' h₂' (x := x ≫ γ)
    (e₁ := t ≫ a ≫ α) (e₂ := t ≫ b ≫ β) (by simp [x, hp₁])
    (by simp [x, reassoc_of% sq.w, hp₂])
  have e₁ : hoPullback.lift sq.w ≫ hoPullback.map α β γ hp₁ hp₂ =
      ω ≫ hoPullback.lift sq'.w := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact (hoPullback.lift_congr _ ha hb).symm
  have e₂ : hoPullback.map (f := x) (g := x) (t ≫ a) (t ≫ b) (𝟙 C) (by simp [x])
        (by simp [x, sq.w]) ≫ hoPullback.map α β γ hp₁ hp₂ =
      pathsMap γ x x ≫ hoPullback.map (f := x ≫ γ) (g := x ≫ γ) (t ≫ a ≫ α) (t ≫ b ≫ β) (𝟙 C')
        (by simp [x, hp₁]) (by simp [x, reassoc_of% sq.w, hp₂]) := by
    apply hoPullback.hom_ext <;> simp [pathsMap]
  have toLoops : ∀ u : Δ[0] ⟶ T, ∃ ℓ : Δ[0] ⟶ hoPullback x x,
      IsWeakEquivalence (pathsMap ω u u) ↔
        IsWeakEquivalence (pathsMap (pathsMap γ x x) ℓ ℓ) := fun u => by
    obtain ⟨z, hz⟩ := hm.bijective_mapπ₀.2
      (SSet.π₀.mk (SSet.yonedaEquiv (u ≫ hoPullback.lift sq.w)))
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective z
    refine ⟨SSet.const v, ?_⟩
    rw [isWeakEquivalence_pathsMap_iff_of_comm hl hl' e₁ u,
      isWeakEquivalence_pathsMap_iff_of_comm hm hm' e₂ (SSet.const v)]
    refine isWeakEquivalence_pathsMap_self_iff _ ?_
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact hz.symm
  obtain ⟨ℓ, hℓ⟩ := toLoops t
  obtain ⟨ℓ', hℓ'⟩ := toLoops t'
  exact hℓ'.2 (isWeakEquivalence_pathsMap_pathsMap γ (hℓ.1 h) ℓ')

end FibreProduct

end HigherCat

end
