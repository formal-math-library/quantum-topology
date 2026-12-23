import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift

/-!
# Semi-inert maps out of one pointed finite set

The semi-inert maps out of the pointed set `{*, 1, …, n}` form the domain of modules over this
set.  An inert map `f` out of it acts by precomposition, and the semi-inert maps over the step
`f` collapse onto those out of its source.

## Main definitions

* `InfinityCat.SemiInertFrom`: the category, with `precomp`, `collapse` and the two inclusions.
* `InfinityCat.SemiInertFrom.fromPairs`, `InfinityCat.SemiInertFrom.toPairs`

## Main results

* `InfinityCat.SemiInertFrom.eq_of_arrows_eq`: a chain is determined by its semi-inert maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The semi-inert maps out of `{*, 1, …, n}`. -/
abbrev SemiInertFrom (n : ℕ) : Type u :=
  SemiInertOver (ComposableArrows.mk₀ (FinPtd.of.{u} n))

namespace SemiInertFrom

variable {n m : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of.{u} m}

/-- A semi-inert map out of the set, as an object. -/
abbrev mk {T : FinPtd.{u}} (β : FinPtd.of.{u} n ⟶ T) (h : FinPtd.IsSemiInert β) :
    SemiInertFrom.{u} n :=
  ⟨{ left := 0, right := T, hom := β }, h⟩

/-- An arrow between semi-inert maps out of the set, from its map of targets. -/
abbrev homMk {a b : SemiInertFrom.{u} n} (g : a.obj.right ⟶ b.obj.right)
    (h : a.obj.hom ≫ g = b.obj.hom) : a ⟶ b :=
  ObjectProperty.homMk
    { left := homOfLE (Subsingleton.elim (α := Fin 1) _ _).le
      right := g
      w := ((congrArg (· ≫ b.obj.hom) ((ComposableArrows.mk₀ _).map_id _)).trans
        (Category.id_comp _)).trans h.symm }

/-- An arrow commutes with the maps out of the set. -/
theorem w {a b : SemiInertFrom.{u} n} (g : a ⟶ b) : a.obj.hom ≫ g.hom.right = b.obj.hom :=
  g.hom.w.symm.trans ((congrArg (· ≫ b.obj.hom) (((ComposableArrows.mk₀ _).map_id _))).trans
    (Category.id_comp _))

/-- Arrows are determined by their maps of targets. -/
theorem hom_ext {a b : SemiInertFrom.{u} n} {g g' : a ⟶ b} (h : g.hom.right = g'.hom.right) :
    g = g' :=
  ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) h)

/-- Two chains with the same semi-inert maps are equal. -/
theorem eq_of_arrows_eq {d : SimplexCategoryᵒᵖ} {z z' : (nerve (SemiInertFrom.{u} n)).obj d}
    (h : (nerveMap (SemiInertOver.toArrows _)).app d z =
      (nerveMap (SemiInertOver.toArrows (ComposableArrows.mk₀ (FinPtd.of.{u} n)))).app d z') :
    z = z' := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (SemiInertOver.toDomain_ofDomain (ComposableArrows.mk₀ (FinPtd.of.{u} n))) d)
  refine (e z).symm.trans ((congrArg ((SemiInertOver.ofDomain _).app d) ?_).trans (e z'))
  exact Subtype.ext (Prod.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) h)

/-- A chain of one arrow with degenerate target is degenerate. -/
theorem eq_σ_of_target (z : (nerve (SemiInertFrom.{u} n)) _⦋1⦌) {T : NFin.{u} _⦋0⦌}
    (h : (SemiInertOver.target _).app _ z = NFin.{u}.σ 0 T) :
    z = (nerve (SemiInertFrom.{u} n)).σ 0 ((nerve (SemiInertFrom.{u} n)).δ 1 z) := by
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective z
  obtain ⟨T, rfl⟩ : ∃ T' : FinPtd.{u}, nerveEquiv.symm T' = T :=
    ⟨nerveEquiv T, Equiv.symm_apply_apply _ _⟩
  have h₀ : a.obj.right = T := congrArg (fun F : ComposableArrows FinPtd.{u} 1 ↦ F.obj 0) h
  have h₁ : b.obj.right = T := congrArg (fun F : ComposableArrows FinPtd.{u} 1 ↦ F.obj 1) h
  have hg : g.hom.right = eqToHom (h₀.trans h₁.symm) := by
    have h' := CategoryTheory.Functor.congr_hom
      (h : (_ : ComposableArrows FinPtd.{u} 1) = _) (homOfLE (Fin.zero_le (1 : Fin 2)))
    change g.hom.right = eqToHom _ ≫ 𝟙 T ≫ eqToHom _ at h'
    exact h'.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  have hab : a = b := by
    have hw := w g
    rw [hg] at hw
    obtain ⟨⟨la, ra, ha⟩, pa⟩ := a
    obtain ⟨⟨lb, rb, hb⟩, pb⟩ := b
    obtain rfl : la = lb := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : ra = rb := h₀.trans h₁.symm
    rw [eqToHom_refl] at hw
    change ha ≫ 𝟙 ra = hb at hw
    obtain rfl : ha = hb := (Category.comp_id ha).symm.trans hw
    rfl
  subst hab
  have : g = 𝟙 a := hom_ext (hg.trans (eqToHom_refl _ _))
  subst this
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- An inert map acts by precomposition. -/
def precomp (hf : FinPtd.IsInert f) : SemiInertFrom.{u} m ⥤ SemiInertFrom.{u} n where
  obj a := mk (f ≫ a.obj.hom : FinPtd.of n ⟶ a.obj.right) (hf.isSemiInert_comp a.property)
  map g := homMk g.hom.right ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (w g)))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- Precomposition keeps the targets. -/
theorem precomp_target (hf : FinPtd.IsInert f) :
    nerveMap (precomp hf) ≫ SemiInertOver.target _ = SemiInertOver.target _ := rfl

/-- The semi-inert maps out of the start, over the step. -/
def inclStart : SemiInertFrom.{u} n ⥤ SemiInertOver (ComposableArrows.mk₁ f) where
  obj a := ⟨{ left := 0, right := a.obj.right, hom := a.obj.hom }, a.property⟩
  map {a b} g := ObjectProperty.homMk { left := 𝟙 _, right := g.hom.right, w := g.hom.w }

/-- The semi-inert maps out of the end, over the step. -/
def inclEnd : SemiInertFrom.{u} m ⥤ SemiInertOver (ComposableArrows.mk₁ f) where
  obj a := ⟨{ left := 1, right := a.obj.right, hom := a.obj.hom }, a.property⟩
  map {a b} g := ObjectProperty.homMk { left := 𝟙 _, right := g.hom.right, w := g.hom.w }

theorem isSemiInert_map_zero (hf : FinPtd.IsInert f)
    (a : SemiInertOver (ComposableArrows.mk₁ f)) :
    FinPtd.IsSemiInert
      ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le a.obj.left)) ≫ a.obj.hom) := by
  have key : ∀ (l : Fin 2) {T : FinPtd.{u}} (β : (ComposableArrows.mk₁ f).obj l ⟶ T),
      FinPtd.IsSemiInert β →
        FinPtd.IsSemiInert ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le l)) ≫ β) := by
    intro l T β hβ
    match l with
    | 0 =>
      rw [Subsingleton.elim (homOfLE (Fin.zero_le (0 : Fin 2))) (𝟙 0),
        CategoryTheory.Functor.map_id, Category.id_comp]
      exact hβ
    | 1 => exact hf.isSemiInert_comp hβ
  exact key _ _ a.property

/-- The semi-inert maps over the step, precomposed to the start. -/
def collapse (hf : FinPtd.IsInert f) :
    SemiInertOver (ComposableArrows.mk₁ f) ⥤ SemiInertFrom.{u} n where
  obj a := mk ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le a.obj.left)) ≫ a.obj.hom :)
    (isSemiInert_map_zero hf a)
  map {a b} g := homMk g.hom.right (by
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) g.hom.w.symm).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact congrArg (· ≫ b.obj.hom) ((ComposableArrows.mk₁ f).map_comp _ _).symm)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- At the start the collapse changes nothing. -/
theorem inclStart_collapse (hf : FinPtd.IsInert f) : inclStart ⋙ collapse hf = 𝟭 _ := by
  have h : ∀ a, (inclStart ⋙ collapse hf).obj a = a := fun a ↦ by
    obtain ⟨⟨l, r, β⟩, p⟩ := a
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ObjectProperty.FullSubcategory.ext (congrArg (Comma.mk _ _) ?_)
    change (ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le (0 : Fin 2))) ≫ β = β
    rw [Subsingleton.elim (homOfLE (Fin.zero_le (0 : Fin 2))) (𝟙 0),
      CategoryTheory.Functor.map_id]
    exact Category.id_comp β
  refine CategoryTheory.Functor.ext h fun a b g ↦ ?_
  refine (ObjectProperty.ι _).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  refine CommaMorphism.ext (Subsingleton.elim _ _) ?_
  rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

section Pairs

variable {K : SSet.{u}}

/-- The pairs over a constant set, as semi-inert maps out of it. -/
noncomputable def fromPairs :
    (matchedPairs (SSet.const (NFin.pt.{u} n) : K ⟶ NFin.{u}) semiInertArrows.source : SSet.{u}) ⟶
      nerve (SemiInertFrom.{u} n) :=
  Subcomplex.homOfLE (le_of_eq (congrArg (matchedPairs · semiInertArrows.source)
      (comp_const (stdSimplex.isTerminalObj₀.from K) (NFin.pt.{u} n)).symm)) ≫
    matchedPairs.map _ (SSet.const (NFin.pt.{u} n)) semiInertArrows.source ≫
    Subcomplex.homOfLE (le_of_eq (congrArg (matchedPairs · semiInertArrows.source) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [yonedaEquiv_const]
      exact (SSet.yonedaEquiv.apply_symm_apply _).symm))) ≫
    SemiInertOver.ofDomain (ComposableArrows.mk₀ (FinPtd.of.{u} n))

/-- The semi-inert maps of pairs. -/
theorem fromPairs_arrows :
    fromPairs ≫ nerveMap (SemiInertOver.toArrows _) =
      (matchedPairs (SSet.const (NFin.pt.{u} n) : K ⟶ NFin.{u}) semiInertArrows.source).ι ≫
        snd _ semiInertArrows.{u} := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toArrows
    (ComposableArrows.mk₀ (FinPtd.of.{u} n))) d) _ :)

/-- The semi-inert maps of a pair. -/
theorem arrows_fromPairs {d : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (SSet.const (NFin.pt.{u} n) : K ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj d) :
    (nerveMap (SemiInertOver.toArrows (ComposableArrows.mk₀ (FinPtd.of.{u} n)))).app d
      ((fromPairs (n := n) (K := K)).app d p) = p.1.2 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toArrows
    (ComposableArrows.mk₀ (FinPtd.of.{u} n))) d) _ :)

variable (n K) in
/-- Semi-inert maps out of the set with parameters, as pairs over it. -/
noncomputable def toPairs : nerve (SemiInertFrom.{u} n) ⊗ K ⟶
    (matchedPairs (SSet.const (NFin.pt.{u} n) : K ⟶ NFin.{u}) semiInertArrows.source : SSet.{u}) :=
  Subcomplex.lift (lift (snd _ _) (fst _ _ ≫ nerveMap (SemiInertOver.toArrows _))) (by
    rintro d - ⟨⟨z, k⟩, rfl⟩
    refine CategoryTheory.Functor.hext (fun _ ↦ ?_) fun i j g ↦ ?_
    · rfl
    · rfl)

/-- The semi-inert maps of a pair give it back. -/
theorem toPairs_fromPairs : toPairs n K ≫ fromPairs = fst _ _ :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    eq_of_arrows_eq (ConcreteCategory.congr_hom (NatTrans.congr_app fromPairs_arrows d)
      ((toPairs n K).app d z))

end Pairs

end SemiInertFrom

end InfinityCat
