import Canon.AlgebraicTopology.Quasicategory.Enriched.Lurie.Module
import Canon.Lemmas.FoundationalLemmas.PlanarModules.RightModules

/-!
# Morphisms of right modules in an ordered monoid

For right modules `(a, m)` and `(a', m')` in an ordered monoid with `a ≤ a'` and `m ≤ m'` the
inequalities are a homotopy over `N(Δᵒᵖ)` from the one to the other, and hence an edge of the
space of functors from `RM` between them. The algebra changes along it when `a ≠ a'`, and there
is an edge back only when the inequalities are equalities.

## Main results

* `FoundationalLemmas.PlanarModules.exists_edge_of_homotopy`
* `FoundationalLemmas.PlanarModules.exists_rightModule_edge`
* `FoundationalLemmas.PlanarModules.le_of_rightModule_edge`
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

open InfinityCat (OrderedElements)
open InfinityCat.MonoidBar (barMap stepFam barMap_stepFam_le)

/-- A homotopy over the base is the homotopy of an edge of the space of functors, whose ends
name the ends of the homotopy. -/
theorem exists_edge_of_homotopy {A C S : SSet.{0}} {f : A ⟶ S} {q : C ⟶ S}
    (H : A ⊗ Δ[1] ⟶ C) (hH : H ≫ q = fst A Δ[1] ≫ f) :
    ∃ e : (SSet.relativeFunctorSpace f q) _⦋1⦌,
      SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace f q).δ 1 e) = SSet.ι₀ ≫ H ∧
      SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace f q).δ 0 e) = SSet.ι₁ ≫ H := by
  have hc : curry H ≫ (ihom A).map q = SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫
      SSet.const (X := Δ[0]) (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
    rw [← curry_natural_right, hH, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      ← curry_natural_left, whiskerLeft_fst_assoc]
  let φ := pullback.lift (curry H) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) hc
  have key : ∀ i : Fin 2, SSet.relativeFunctorSpace.toHom
      ((SSet.relativeFunctorSpace f q).δ i (SSet.yonedaEquiv φ)) =
        lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A ≫ SSet.stdSimplex.δ i) ≫ H := by
    intro i
    have h : (SSet.relativeFunctorSpace f q).δ i (SSet.yonedaEquiv φ) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ φ) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    rw [h, SSet.relativeFunctorSpace.toHom, SSet.homOfVertex, ← SSet.yonedaEquiv_comp,
      Equiv.symm_apply_apply, Category.assoc, pullback.lift_fst, uncurry_natural_left,
      uncurry_curry, lift_whiskerLeft_assoc]
  have hδ : ∀ i : Fin 2, SSet.stdSimplex.isTerminalObj₀.from A ≫ SSet.stdSimplex.δ i =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{0}.symm (i.succAbove 0)) := by
    intro i
    rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from A), ← SSet.yonedaEquiv_symm_zero]
    refine congrArg _ ((Equiv.eq_symm_apply _).2 (SSet.stdSimplex.obj₀Equiv.injective ?_))
    rfl
  exact ⟨SSet.yonedaEquiv φ, by rw [key, hδ]; rfl, by rw [key, hδ]; rfl⟩

variable {P : Type} [Monoid P] [PartialOrder P] [MulLeftMono P] [MulRightMono P]

omit [MulLeftMono P] [MulRightMono P] in
/-- The entries of a right module grow with the algebra and the module. -/
theorem chain_mono {a a' m m' : P} (ha : a ≤ a') (hm : m ≤ m') (i j : Fin 2) :
    chain a m i j ≤ chain a' m' i j := by
  unfold chain
  split_ifs <;> first
    | exact ha
    | exact hm
    | exact le_rfl

variable {a a' m m' : P}

/-- The two right modules with the inequalities between them, as a functor. -/
def moduleStepFunctor (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m) (ha' : 1 ≤ a')
    (haa' : a' * a' ≤ a') (hma' : m' * a' ≤ m') (hal : a ≤ a') (hml : m ≤ m') :
    SSet.PlanarRM × Fin 2 ⥤ OrderedElements (operatorsFunctor P) where
  obj p := ⟨p.1.obj.1, stepFam (chain (![a, a'] p.2) (![m, m'] p.2)) (places p.1.obj)⟩
  map {p q} f := ⟨f.1.hom.1, by
    have hmono : ∀ {x y : P}, x ≤ y → ∀ {s t : Fin 2}, s ≤ t → ![x, y] s ≤ ![x, y] t := by
      intro x y hxy s t hst
      fin_cases s <;> fin_cases t <;> first
        | exact le_rfl
        | exact hxy
        | simp at hst
    have hunit : ∀ t, 1 ≤ ![a, a'] t := Fin.forall_fin_two.2 ⟨ha, ha'⟩
    have halg : ∀ t, ![a, a'] t * ![a, a'] t ≤ ![a, a'] t := Fin.forall_fin_two.2 ⟨haa, haa'⟩
    have hact : ∀ t, ![m, m'] t * ![a, a'] t ≤ ![m, m'] t := Fin.forall_fin_two.2 ⟨hma, hma'⟩
    refine ((barMap_stepFam_le (one_le_chain (m := ![m, m'] p.2) (hunit p.2))
      (chain_mul_le (halg p.2) (hact p.2)) _ (places p.1.obj)).trans
        (le_of_eq (congrArg (stepFam (chain (![a, a'] p.2) (![m, m'] p.2)))
          (places_comp f.1.hom)))).trans ?_
    intro j
    exact chain_mono (hmono hal (leOfHom f.2)) (hmono hml (leOfHom f.2)) _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Right modules with `a ≤ a'` and `m ≤ m'` are the ends of an edge. -/
theorem exists_rightModule_edge (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m) (ha' : 1 ≤ a')
    (haa' : a' * a' ≤ a') (hma' : m' * a' ≤ m') (hal : a ≤ a') (hml : m ≤ m') :
    ∃ e : (SSet.relativeFunctorSpace SSet.planarRMProj.{0} (operatorsProj P)) _⦋1⦌,
      SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace SSet.planarRMProj.{0}
          (operatorsProj P)).δ 1 e) = rightModuleMap a m ha haa hma ∧
      SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace SSet.planarRMProj.{0}
          (operatorsProj P)).δ 0 e) = rightModuleMap a' m' ha' haa' hma' := by
  let Φ := moduleStepFunctor ha haa hma ha' haa' hma' hal hml
  let H : liftedNerve SSet.PlanarRM ⊗ Δ[1] ⟶ liftedNerve (OrderedElements (operatorsFunctor P)) :=
    { app := fun _ => TypeCat.ofHom fun p => ULift.up
        ((p.1.down.prod' (SSet.stdSimplex.asOrderHom p.2).monotone.functor) ⋙ Φ)
      naturality := fun _ _ _ => rfl }
  obtain ⟨e, h₀, h₁⟩ := exists_edge_of_homotopy (q := operatorsProj P)
    (f := SSet.planarRMProj.{0}) H rfl
  exact ⟨e, h₀.trans (hom_ext_of_faithful (OrderedElements.π (operatorsFunctor P)) rfl fun _ =>
    rfl), h₁.trans (hom_ext_of_faithful (OrderedElements.π (operatorsFunctor P)) rfl fun _ =>
    rfl)⟩

/-- An edge between right modules goes up in the algebra and in the module. -/
theorem le_of_rightModule_edge (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m) (ha' : 1 ≤ a')
    (haa' : a' * a' ≤ a') (hma' : m' * a' ≤ m')
    (e : (SSet.relativeFunctorSpace SSet.planarRMProj.{0} (operatorsProj P)) _⦋1⦌)
    (h₀ : SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace SSet.planarRMProj.{0}
        (operatorsProj P)).δ 1 e) = rightModuleMap a m ha haa hma)
    (h₁ : SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace SSet.planarRMProj.{0}
        (operatorsProj P)).δ 0 e) = rightModuleMap a' m' ha' haa' hma') :
    a ≤ a' ∧ m ≤ m' := by
  have hc := congrArg (fun φ => SSet.yonedaEquiv.symm e ≫ φ) (pullback.condition
    (f := (ihom (liftedNerve SSet.PlanarRM)).map (operatorsProj P))
    (g := SSet.const (X := Δ[0]) (SSet.yonedaEquiv
      (curry (fst (liftedNerve SSet.PlanarRM) Δ[0] ≫ SSet.planarRMProj.{0})))))
  obtain ⟨H, hH⟩ : ∃ H, H = uncurry (SSet.yonedaEquiv.symm e ≫ pullback.fst _ _) := ⟨_, rfl⟩
  have hq : H ≫ operatorsProj P = fst _ Δ[1] ≫ SSet.planarRMProj.{0} := by
    rw [hH, ← uncurry_natural_right, Category.assoc]
    refine (congrArg uncurry hc).trans ?_
    rw [SSet.comp_const, SSet.comp_const,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]), ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]
  have hend : ∀ i : Fin 2, SSet.relativeFunctorSpace.toHom
      ((SSet.relativeFunctorSpace SSet.planarRMProj.{0} (operatorsProj P)).δ i e) =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ i) ≫ H := by
    intro i
    rw [hH, SSet.relativeFunctorSpace.toHom, SSet.homOfVertex, ← SSet.yonedaEquiv_symm_comp,
      ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Category.assoc, uncurry_natural_left,
      lift_whiskerLeft_assoc]
  have hval : ∀ (X : SSet.PlanarRM) (x x' : Fin X.obj.1.unop.len → P),
      (SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace SSet.planarRMProj.{0}
        (operatorsProj P)).δ 1 e)).app _ (vertex X) = vertex ⟨X.obj.1, x⟩ →
      (SSet.relativeFunctorSpace.toHom ((SSet.relativeFunctorSpace SSet.planarRMProj.{0}
        (operatorsProj P)).δ 0 e)).app _ (vertex X) = vertex ⟨X.obj.1, x'⟩ →
      x ≤ x' := by
    intro X x x' hx hx'
    rw [hend] at hx hx'
    let p : (liftedNerve SSet.PlanarRM ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
      ((liftedNerve SSet.PlanarRM).σ 0 (vertex X), SSet.stdSimplex.objEquiv.symm (𝟙 _))
    have h0 : (liftedNerve (OrderedElements (operatorsFunctor P))).δ 1 (H.app _ p) =
        vertex ⟨X.obj.1, x⟩ := by
      refine ((NatTrans.naturality_apply H (SimplexCategory.δ 1).op p).symm.trans ?_).trans hx
      exact congrArg (fun z => H.app _ z)
        (Prod.ext (SSet.δ_comp_σ_succ_apply (0 : Fin 1) (vertex X))
          (SSet.stdSimplex.obj₀Equiv.injective rfl))
    have h1 : (liftedNerve (OrderedElements (operatorsFunctor P))).δ 0 (H.app _ p) =
        vertex ⟨X.obj.1, x'⟩ := by
      refine ((NatTrans.naturality_apply H (SimplexCategory.δ 0).op p).symm.trans ?_).trans hx'
      exact congrArg (fun z => H.app _ z)
        (Prod.ext (SSet.δ_comp_σ_self_apply (0 : Fin 1) (vertex X))
          (SSet.stdSimplex.obj₀Equiv.injective rfl))
    obtain ⟨s, t, g, hg⟩ := exists_eq_edge (H.app _ p)
    rw [hg] at h0 h1
    obtain rfl : s = ⟨X.obj.1, x⟩ :=
      congrArg (fun z : (liftedNerve (OrderedElements (operatorsFunctor P))) _⦋0⦌ => z.down.obj 0)
        h0
    obtain rfl : t = ⟨X.obj.1, x'⟩ :=
      congrArg (fun z : (liftedNerve (OrderedElements (operatorsFunctor P))) _⦋0⦌ => z.down.obj 0)
        h1
    have hover := congrArg (fun φ => (φ.app _ p).down) hq
    change ((operatorsProj P).app _ (H.app _ p)).down = _ at hover
    rw [hg, liftedNerveMap_app_edge] at hover
    have hid := Functor.congr_hom hover (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    change g.1 = eqToHom rfl ≫ 𝟙 X.obj.1 ≫ eqToHom rfl at hid
    simp only [eqToHom_refl, Category.id_comp] at hid
    have hle := g.2
    rw [hid, CategoryTheory.Functor.map_id] at hle
    exact hle
  obtain ⟨hm₀, ha₀⟩ := rightModuleMap_values ha haa hma
  obtain ⟨hm₁, ha₁⟩ := rightModuleMap_values ha' haa' hma'
  have he₀ := fun z => congrArg (fun φ : liftedNerve SSet.PlanarRM ⟶ _ => φ.app (op ⦋0⦌) z) h₀
  have he₁ := fun z => congrArg (fun φ : liftedNerve SSet.PlanarRM ⟶ _ => φ.app (op ⦋0⦌) z) h₁
  exact ⟨hval algebraObj (fun _ => a) (fun _ => a') ((he₀ _).trans ha₀) ((he₁ _).trans ha₁)
      (0 : Fin 1),
    hval moduleObj (fun _ => m) (fun _ => m') ((he₀ _).trans hm₀) ((he₁ _).trans hm₁)
      (0 : Fin 1)⟩

end FoundationalLemmas.PlanarModules
