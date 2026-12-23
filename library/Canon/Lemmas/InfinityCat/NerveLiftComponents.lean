import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.RelativeFibreMaps

/-!
# Components of the relative fibres of nerves

For a functor `r` whose nerve is a left fibration, an arrow `φ : a₁ ⟶ a₀` and an object `y₀` over
`a₀`, the arrows over `φ` into `y₀` are the points of the relative fibre over the edge `φ`, and two
of them give one component exactly when an arrow over the identity of `a₁` carries one to the
other.

## Main definitions and results

* `InfinityCat.arrowMap`: an arrow as a map out of the interval.
* `InfinityCat.fibrePointOfObj`: an object over another, as a point of the fibre of nerves.
* `InfinityCat.exists_arrowPoint_eq`: every point is an arrow over `φ` into `y₀`.
* `InfinityCat.arrowPoint_eq_iff`: when two of them give one component.
* `InfinityCat.exists_imagePoint_eq`, `InfinityCat.imagePoint_eq_iff`: the same classification for
  the relative fibres of a left fibration to which the nerve maps by weak equivalences on fibres.
* `InfinityCat.map_imagePoint`: naturality in the left fibration.
-/

universe v u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.mapOver

noncomputable section

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- An arrow as a map out of the interval. -/
def arrowMap {x y : C} (h : x ⟶ y) : (Δ[1] : SSet.{max u v}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ h)

/-- Equal maps out of the interval come from equal arrows. -/
theorem arrow_eq_of_arrowMap_eq {x y x' y' : C} {h : x ⟶ y} {h' : x' ⟶ y'}
    (e : arrowMap h = arrowMap h') : Arrow.mk h = Arrow.mk h' :=
  congrArg ComposableArrows.arrowEquiv (SSet.yonedaEquiv.symm.injective e)

/-- An arrow through a functor. -/
theorem arrowMap_nerveMap {x y : C} (h : x ⟶ y) (r : C ⥤ D) :
    arrowMap h ≫ nerveMap r = arrowMap (r.map h) := by
  exact (SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ r h))

/-- The source of an arrow. -/
theorem arrowMap_app_zero {x y : C} (h : x ⟶ y) :
    (arrowMap h).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm x :=
  ComposableArrows.ext₀ rfl

/-- The target of an arrow. -/
theorem arrowMap_app_one {x y : C} (h : x ⟶ y) :
    (arrowMap h).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = nerveEquiv.symm y :=
  ComposableArrows.ext₀ rfl

/-- An identity is a constant map. -/
theorem arrowMap_id (x : C) : arrowMap (𝟙 x) = SSet.const (nerveEquiv.symm x) := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans ?_)
  exact (nerve.σ_zero_nerveEquiv_symm x).symm

/-- A map out of the square of a functor on it. -/
private def squareMap (G : Fin 2 × Fin 2 ⥤ C) :
    (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ nerve C where
  app _ := ↾fun st =>
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv st.1)).toFunctor.prod'
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv st.2)).toFunctor ⋙ G
  naturality _ _ _ := rfl

variable (r : C ⥤ D) {a₁ a₀ : D} (φ : a₁ ⟶ a₀)

/-- An object over another, as a point of the fibre of nerves. -/
def fibrePointOfObj {y₀ : C} (hy₀ : r.obj y₀ = a₀) :
    Δ[0] ⟶ pullback (nerveMap r) (SSet.const (X := Δ[0]) (nerveEquiv.symm a₀)) :=
  pullback.lift (SSet.const (nerveEquiv.symm y₀)) (𝟙 _) (by
    refine ((SSet.const_comp _ _).trans ?_).trans (Category.id_comp _).symm
    exact congrArg SSet.const (ComposableArrows.ext₀ hy₀))

variable {y₀ : C} (hy₀ : r.obj y₀ = a₀)

/-- The point is the object. -/
theorem fibrePointOfObj_fst :
    fibrePointOfObj r hy₀ ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm y₀) :=
  pullback.lift_fst _ _ _

variable {r φ}

/-- An arrow over `φ`, on nerves. -/
theorem arrowMap_comp_eq_of_isHomLift {y₁ y : C} (h : y₁ ⟶ y) (hh : r.IsHomLift φ h) :
    arrowMap h ≫ nerveMap r = arrowMap φ := by
  rw [arrowMap_nerveMap]
  obtain rfl := IsHomLift.domain_eq r φ h
  obtain rfl := IsHomLift.codomain_eq r φ h
  rw [IsHomLift.eq_of_isHomLift r φ h]

/-- An arrow into `y₀`, at the end of the interval. -/
theorem const_one_comp_arrowMap {y₁ : C} (h : y₁ ⟶ y₀) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ arrowMap h =
      fibrePointOfObj r hy₀ ≫ pullback.fst _ _ := by
  rw [fibrePointOfObj_fst, SSet.const_comp, arrowMap_app_one]

/-- An arrow over `φ` into `y₀`, as a point of the relative fibre. -/
abbrev arrowPoint {y₁ : C} (h : y₁ ⟶ y₀) (hh : r.IsHomLift φ h) :
    (relFibre (arrowMap_app_one φ) (Over.mk (nerveMap r)) (fibrePointOfObj r hy₀)) _⦋0⦌ :=
  relativePoint (F := Over.mk (nerveMap r)) (arrowMap_app_one φ) (fibrePointOfObj r hy₀)
    (arrowMap h)
    (arrowMap_comp_eq_of_isHomLift h hh) (const_one_comp_arrowMap hy₀ h)

/-- **Every point of the relative fibre is an arrow over `φ` into `y₀`.** -/
theorem exists_arrowPoint_eq
    (z : (relFibre (arrowMap_app_one φ) (Over.mk (nerveMap r)) (fibrePointOfObj r hy₀)) _⦋0⦌) :
    ∃ (y₁ : C) (h : y₁ ⟶ y₀) (hh : r.IsHomLift φ h), arrowPoint hy₀ h hh = z := by
  obtain ⟨σ, hσ, hx, rfl⟩ := exists_relativePoint_eq _ _ z
  obtain ⟨y₁, y, h, hh⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv σ)
  obtain rfl : σ = arrowMap h := by rw [arrowMap, ← hh, Equiv.symm_apply_apply]
  have hy : y = y₀ := by
    replace hx := hx.trans (fibrePointOfObj_fst r hy₀)
    rw [SSet.const_comp, arrowMap_app_one] at hx
    exact nerveEquiv.symm.injective (congrArg (fun z : (Δ[0] : SSet.{max u v}) ⟶ nerve C =>
      z.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hx)
  subst hy
  have e := arrow_eq_of_arrowMap_eq ((arrowMap_nerveMap h r).symm.trans hσ)
  have hlift : r.IsHomLift φ h :=
    IsHomLift.of_fac' _ _ _ (congrArg Comma.left e) (congrArg Comma.right e) (by
      simpa using Arrow.mk_eq_mk_iff .. |>.1 e |>.2.2)
  exact ⟨y₁, h, hlift, rfl⟩

/-- **Arrows over `φ` into `y₀` give one component exactly when an arrow over the identity
carries one to the other.** -/
theorem arrowPoint_eq_iff (hr : SSet.leftFibrations (nerveMap r)) {y₁ y₁' : C} {h : y₁ ⟶ y₀}
    {h' : y₁' ⟶ y₀} (hh : r.IsHomLift φ h) (hh' : r.IsHomLift φ h') :
    SSet.π₀.mk (arrowPoint hy₀ h hh) = SSet.π₀.mk (arrowPoint hy₀ h' hh') ↔
      ∃ g : y₁ ⟶ y₁', r.IsHomLift (𝟙 a₁) g ∧ g ≫ h' = h := by
  constructor
  · intro e
    obtain ⟨H, hH, h₀, h₁, hend⟩ := exists_homotopy_of_relativePoint_eq (F := Over.mk (nerveMap r))
      (arrowMap_app_one φ) (fibrePointOfObj r hy₀) hr e
    erw [fibrePointOfObj_fst, SSet.comp_const, ← arrowMap_id] at hend
    obtain ⟨x₀, x₁, x₂, f, g, hc⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv
      (lift (SSet.stdSimplex.σ (0 : Fin 2)) (SSet.stdSimplex.σ (1 : Fin 2)) ≫ H))
    obtain ⟨x₀', x₁', x₂', f', g', hc'⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv
      (lift (SSet.stdSimplex.σ (1 : Fin 2)) (SSet.stdSimplex.σ (0 : Fin 2)) ≫ H))
    have face : ∀ {i j : Fin 2} {k : Fin 3} {c : ComposableArrows C 2}
        {p q : (Δ[1] : SSet.{max u v}) ⟶ Δ[1]} {x y : C} {t : x ⟶ y},
        SSet.yonedaEquiv (lift (SSet.stdSimplex.σ i) (SSet.stdSimplex.σ j) ≫ H) = c →
        (nerve C).δ k c = ComposableArrows.mk₁ t →
        SSet.stdSimplex.δ k ≫ SSet.stdSimplex.σ i = p →
        SSet.stdSimplex.δ k ≫ SSet.stdSimplex.σ j = q → arrowMap t = lift p q ≫ H := by
      intro i j k c p q x y t hc ht hp hq
      apply SSet.yonedaEquiv.injective
      refine (SSet.yonedaEquiv.apply_symm_apply _).trans (ht.symm.trans ?_)
      rw [← hc, ← SSet.stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc, hp, hq]
    have d₀₁ : SSet.stdSimplex.{max u v}.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :=
      SSet.yonedaEquiv.injective (by ext i; fin_cases i <;> rfl)
    have d₂₀ : SSet.stdSimplex.{max u v}.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
      SSet.yonedaEquiv.injective (by ext i; fin_cases i <;> rfl)
    have did : ∀ (k : Fin 3) (i : Fin 2), k = i.castSucc ∨ k = i.succ →
        SSet.stdSimplex.{max u v}.δ k ≫ SSet.stdSimplex.σ i = 𝟙 _ := by
      rintro k i (rfl | rfl)
      exacts [SSet.stdSimplex.δ_comp_σ_self, SSet.stdSimplex.δ_comp_σ_succ]
    have v₁ := face hc (nerve.δ₂_mk₂_eq f g) d₂₀ (did _ _ (.inr rfl))
    have e₁ := face hc (nerve.δ₀_mk₂_eq f g) (did _ _ (.inl rfl)) d₀₁
    have c₁ := face hc (nerve.δ₁_mk₂_eq f g) (did _ _ (.inr rfl)) (did _ _ (.inl rfl))
    have e₂ := face hc' (nerve.δ₂_mk₂_eq f' g') (did _ _ (.inr rfl)) d₂₀
    have v₂ := face hc' (nerve.δ₀_mk₂_eq f' g') d₀₁ (did _ _ (.inl rfl))
    have c₂ := face hc' (nerve.δ₁_mk₂_eq f' g') (did _ _ (.inl rfl)) (did _ _ (.inr rfl))
    have a₁' : Arrow.mk g = Arrow.mk h' := arrow_eq_of_arrowMap_eq (e₁.trans h₁)
    have a₂ : Arrow.mk f' = Arrow.mk h := arrow_eq_of_arrowMap_eq (e₂.trans h₀)
    have a₂' : Arrow.mk g' = Arrow.mk (𝟙 y₀) := arrow_eq_of_arrowMap_eq (v₂.trans hend)
    have a₃ : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := arrow_eq_of_arrowMap_eq (c₁.trans c₂.symm)
    obtain rfl : x₁ = y₁' := congrArg Comma.left a₁'
    obtain rfl : x₂ = y₀ := congrArg Comma.right a₁'
    obtain rfl : g = h' := eq_of_heq (congr_arg_heq Comma.hom a₁')
    obtain rfl : x₀' = y₁ := congrArg Comma.left a₂
    obtain rfl : x₁' = x₂ := congrArg Comma.right a₂
    obtain rfl : f' = h := eq_of_heq (congr_arg_heq Comma.hom a₂)
    obtain rfl : x₂' = x₁' := congrArg Comma.right a₂'
    obtain rfl : g' = 𝟙 x₂' := eq_of_heq (congr_arg_heq Comma.hom a₂')
    obtain rfl : x₀ = x₀' := congrArg Comma.left a₃
    refine ⟨f, ?_, ?_⟩
    swap
    · have a₄ : f ≫ g = f' ≫ 𝟙 x₂' := by simpa [Arrow.mk_inj] using a₃
      exact a₄.trans (Category.comp_id _)
    have key : arrowMap (r.map f) = arrowMap (𝟙 a₁) := by
      rw [← arrowMap_nerveMap, v₁, Category.assoc,
        show H ≫ nerveMap r = fst _ _ ≫ arrowMap φ from hH, lift_fst_assoc, SSet.const_comp,
        arrowMap_app_zero, arrowMap_id]
    have := arrow_eq_of_arrowMap_eq key
    exact IsHomLift.of_fac' _ _ _ (congrArg Comma.left this) (congrArg Comma.right this)
      (by simpa using Arrow.mk_eq_mk_iff .. |>.1 this |>.2.2)
  · rintro ⟨g, hg, rfl⟩
    have := hh
    have := hh'
    let α : ComposableArrows.mk₁ g ⟶ ComposableArrows.mk₁ (𝟙 y₀) :=
      ComposableArrows.homMk₁ (g ≫ h') h' (Category.comp_id _).symm
    let G : Fin 2 × Fin 2 ⥤ C := Functor.uncurry.obj (ComposableArrows.mk₁ α)
    refine relativePoint_eq_of_homotopy (F := Over.mk (nerveMap r)) (arrowMap_app_one φ) _
      (squareMap G) ?_ ?_ ?_ ?_
    · have hg₁ : r.map g = eqToHom (IsHomLift.domain_eq r (𝟙 a₁) g) ≫
          eqToHom (IsHomLift.codomain_eq r (𝟙 a₁) g).symm := by
        simpa using IsHomLift.fac' r (𝟙 a₁) g
      have hφ := IsHomLift.fac' r φ h'
      have key : G ⋙ r = CategoryTheory.Prod.fst (Fin 2) (Fin 2) ⋙ ComposableArrows.mk₁ φ := by
        have edge : ∀ {i i' : Fin 2} (s : i ⟶ i'), (∃ e : i = i', s = eqToHom e) ∨
            ∃ (e : i = 0) (e' : i' = 1),
              s = eqToHom e ≫ homOfLE (show (0 : Fin 2) ≤ 1 by decide) ≫ eqToHom e'.symm := by
          intro i i' s
          fin_cases i <;> fin_cases i'
          exacts [.inl ⟨rfl, Subsingleton.elim _ _⟩, .inr ⟨rfl, rfl, Subsingleton.elim _ _⟩,
            absurd (leOfHom s) (by decide), .inl ⟨rfl, Subsingleton.elim _ _⟩]
        refine CategoryTheory.Functor.ext ?_ ?_
        · rintro ⟨i, j⟩
          fin_cases i <;> fin_cases j
          exacts [(IsHomLift.domain_eq r φ (g ≫ h') :), (IsHomLift.domain_eq r φ h' :), hy₀, hy₀]
        · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨s, t⟩
          change i ⟶ i' at s
          change j ⟶ j' at t
          rcases edge s with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            rcases edge t with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · fin_cases i <;> fin_cases j <;> simp [G, α] <;>
              exact (congrArg r.map (Category.id_comp _)).trans ((r.map_id _).trans (by erw [Category.id_comp, eqToHom_trans]; rfl))
          · fin_cases i <;> simp [G, α]
            · exact (congrArg r.map (Category.id_comp g)).trans (hg₁.trans (by erw [Category.id_comp]; rfl))
            · exact (congrArg r.map (Category.id_comp (𝟙 y₀))).trans ((r.map_id _).trans (by erw [Category.id_comp, eqToHom_trans]; rfl))
          · fin_cases j <;> simp [G, α]
            · exact (IsHomLift.fac' r φ (g ≫ h') :)
            · exact hφ
          · simp [G, α]
            exact (r.map_comp (g ≫ h') (𝟙 y₀)).symm.trans
              ((congrArg r.map (Category.comp_id (g ≫ h'))).trans (IsHomLift.fac' r φ (g ≫ h') :))
      change squareMap (G ⋙ r) = _
      rw [key]
      rfl
    · refine SSet.yonedaEquiv.injective
        (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
      refine ComposableArrows.ext₁ rfl rfl ?_
      change G.map ((homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 (0 : Fin 2)) : ((0 : Fin 2), (0 : Fin 2)) ⟶ (1, 0)) = _
      simp [G, α]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine SSet.yonedaEquiv.injective
        (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
      refine ComposableArrows.ext₁ rfl rfl ?_
      change G.map ((homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 (1 : Fin 2)) : ((0 : Fin 2), (1 : Fin 2)) ⟶ (1, 1)) = _
      simp [G, α]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · erw [fibrePointOfObj_fst, SSet.comp_const, ← arrowMap_id]
      refine SSet.yonedaEquiv.injective
        (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
      refine ComposableArrows.ext₁ rfl rfl ?_
      change G.map ((𝟙 (1 : Fin 2), homOfLE (show (0 : Fin 2) ≤ 1 by decide)) : ((1 : Fin 2), (0 : Fin 2)) ⟶ (1, 1)) = _
      simp [G, α]
      exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

section Classified

variable {B : SSet.{max u v}} {F : Over B} {w : nerve D ⟶ B} (f : nerve C ⟶ F.left)
  (hf : f ≫ F.hom = nerveMap r ≫ w) {b : B _⦋0⦌}
  (hb : (arrowMap φ ≫ w).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = b)
  {x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)}
  (hx : x ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm y₀) ≫ f)

/-- An arrow over `φ` into `y₀`, as a point of the relative fibre downstairs at the image of
`y₀`. -/
def imagePoint {y₁ : C} (h : y₁ ⟶ y₀) (hh : r.IsHomLift φ h) : (relFibre hb F x) _⦋0⦌ :=
  relativePoint hb x (arrowMap h ≫ f)
    (by rw [Category.assoc, hf, ← Category.assoc, arrowMap_comp_eq_of_isHomLift h hh])
    (by rw [← Category.assoc, SSet.const_comp, arrowMap_app_one, hx])

/-- The images are natural in the left fibration. -/
theorem map_imagePoint {y₁ : C} (h : y₁ ⟶ y₀) (hh : r.IsHomLift φ h) {F' : Over B} (m : F ⟶ F') :
    (relFibre.map hb x m).app _ (imagePoint f hf hb hx h hh) =
      imagePoint (x := x ≫ SSet.overFibreMap m b) (f ≫ m.left)
        (by rw [Category.assoc, Over.w m, hf]) hb
        (by rw [Category.assoc, pullback.lift_fst, reassoc_of% hx]) h hh := by
  rw [imagePoint, imagePoint, relativePoint, relativePoint]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  rw [Category.assoc, relFibre.map_fst, ← Category.assoc]
  simp only [relativeLift, pullback.lift_fst]
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_postcomp_ev]
  erw [reassoc_of% (whiskerLeft_curry_ev (arrowMap φ ≫ w) F.hom)]

variable (hr : SSet.leftFibrations (nerveMap r)) (hF : SSet.leftFibrations F.hom)
  (hfib : ∀ c, HigherCat.IsWeakEquivalence
    (fibrePushforward (P := Over.mk (nerveMap r)) f hf (rfl : w.app _ c = _)))

include hy₀ in
/-- The image of `y₀` is the image of the point of the fibre of nerves. -/
theorem eq_fibrePointOfObj_fibrePushforward (hx : x ≫ pullback.fst _ _ =
    SSet.const (nerveEquiv.symm y₀) ≫ f) (hb₀ : w.app (op ⦋0⦌) (nerveEquiv.symm a₀) = b) :
    x = fibrePointOfObj r hy₀ ≫ fibrePushforward (P := Over.mk (nerveMap r)) f hf hb₀ := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hx, Category.assoc, pullback.lift_fst]
  exact (congrArg (· ≫ f) (fibrePointOfObj_fst r hy₀).symm).trans (Category.assoc _ _ _)

include hy₀ hr hF hfib in
/-- **Every component of the relative fibre downstairs comes from an arrow over `φ` into
`y₀`.** -/
theorem exists_imagePoint_eq (z : (relFibre hb F x) _⦋0⦌) :
    ∃ (y₁ : C) (h : y₁ ⟶ y₀) (hh : r.IsHomLift φ h),
      SSet.π₀.mk (imagePoint f hf hb hx h hh) = SSet.π₀.mk z := by
  have hb₀ : w.app (op ⦋0⦌) (nerveEquiv.symm a₀) = b := by
    rw [← arrowMap_app_one φ]; exact hb
  obtain rfl := eq_fibrePointOfObj_fibrePushforward hy₀ f hf hx hb₀
  obtain ⟨σ, hσ, hσy, hz⟩ := exists_relativePoint_of_pushforward (P := Over.mk (nerveMap r))
    (arrowMap_app_one φ) hb (fibrePointOfObj r hy₀) f hf rfl hb₀ hr hF hfib z
  obtain ⟨y₁, h, hh, e⟩ := exists_arrowPoint_eq hy₀
    (relativePoint (arrowMap_app_one φ) (fibrePointOfObj r hy₀) σ hσ hσy)
  refine ⟨y₁, h, hh, Eq.trans ?_ hz⟩
  exact (relativePoint_pushforward_eq_iff (P := Over.mk (nerveMap r)) (arrowMap_app_one φ) hb
    (fibrePointOfObj r hy₀) f hf rfl hb₀ hr hF hfib _ hσ _ hσy).2 (congrArg SSet.π₀.mk e)

include hy₀ hr hF hfib in
/-- **Arrows over `φ` into `y₀` give one component downstairs exactly when an arrow over the
identity carries one to the other.** -/
theorem imagePoint_eq_iff {y₁ y₁' : C} {h : y₁ ⟶ y₀} {h' : y₁' ⟶ y₀}
    (hh : r.IsHomLift φ h) (hh' : r.IsHomLift φ h') :
    SSet.π₀.mk (imagePoint f hf hb hx h hh) = SSet.π₀.mk (imagePoint f hf hb hx h' hh') ↔
      ∃ g : y₁ ⟶ y₁', r.IsHomLift (𝟙 a₁) g ∧ g ≫ h' = h := by
  have hb₀ : w.app (op ⦋0⦌) (nerveEquiv.symm a₀) = b := by
    rw [← arrowMap_app_one φ]; exact hb
  obtain rfl := eq_fibrePointOfObj_fibrePushforward hy₀ f hf hx hb₀
  exact (relativePoint_pushforward_eq_iff (P := Over.mk (nerveMap r)) (arrowMap_app_one φ) hb
    (fibrePointOfObj r hy₀) f hf rfl hb₀ hr hF hfib
    (arrowMap_comp_eq_of_isHomLift h hh) (arrowMap_comp_eq_of_isHomLift h' hh')
    (const_one_comp_arrowMap hy₀ h) (const_one_comp_arrowMap hy₀ h')).trans
    (arrowPoint_eq_iff hy₀ hr hh hh')

end Classified

end InfinityCat
