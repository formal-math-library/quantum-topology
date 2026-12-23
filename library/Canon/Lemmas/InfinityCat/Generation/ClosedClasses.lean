import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Classes of objects closed under colimits

A class of objects of a quasicategory that contains the colimits of its small diagrams contains with
an object every object isomorphic to it in the homotopy category, and the pushouts of its objects.

## Main results

* `InfinityCat.StableGeneration.prop_of_iso`: isomorphic objects.
* `InfinityCat.StableGeneration.prop_of_isPushoutSquare`: pushouts.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.StableGeneration

variable {C : SSet.{u}} [SSet.Quasicategory C]

variable {P : C _⦋0⦌ → Prop}
  (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
    IsColimitCocone h x → (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x)

include hP

/-- A class closed under colimits contains with an object every object isomorphic to it in the
homotopy category. -/
theorem prop_of_iso {x x' : C _⦋0⦌}
    (e : (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x) ≅
      Truncated.HomotopyCategory.mk x') (hx : P x) : P x' := by
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq e.hom
  have hu' : IsInvertibleEdge u :=
    (isInvertibleEdge_iff_isIso_class u).2 (hu ▸ inferInstance)
  have hh := isColimitCocone_const_stdSimplex_zero (X := C) x
  have h₀ : ι₀ ≫ (SSet.const x : Δ[0] ⊗ Δ[1] ⟶ C) = SSet.const x := comp_const _ _
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls (SSet.const x : Δ[0] ⊗ Δ[1] ⟶ C) h₀ hh.1 ≫ constCls (Δ[0] : SSet.{u}) u)
  refine hP Δ[0] (fun n =>
    have : Subsingleton ((Δ[0] : SSet.{u}).obj n) := ⟨fun a b =>
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
    small_subsingleton _) c x'
    (hh.of_cls_comp_constCls_eq h₀ hh.1 c₀ c₁ u hu' hc.symm) fun k => ?_
  rw [c₀, SSet.const_app_vertex]
  exact hx

/-- A class closed under colimits contains the pushout of three of its objects. -/
theorem prop_of_isPushoutSquare {x'' x y'' y : C _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
    {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y} {τ₁ : Edge.CompStruct f'' g h}
    {τ₂ : Edge.CompStruct g'' f h} (hsq : IsPushoutSquare τ₁ τ₂)
    (h₁ : P x'') (h₂ : P x) (h₃ : P y'') : P y := by
  obtain ⟨c, e₁, -, -, -, hc⟩ := hsq
  have hy : coconeApex c = y := by
    rw [coconeSquare_eq_cylinder] at e₁
    have hv : C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τ₂.simplex = y := by
      refine Eq.trans ?_ ((congrArg (C.δ 0) τ₂.d₀).trans f.tgt_eq)
      refine Eq.trans ?_ (Functor.map_comp_apply C _ _ _)
      exact congrArg (C.map · τ₂.simplex) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext_zero_left _ _ rfl))
    have hk := congrArg (fun φ : (Λ[2, 0] : SSet.{u}) ⟶ C => φ.app (op ⦋0⦌)
      (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1))) (ι₁_coconeCylinder c)
    refine Eq.trans ?_ hv
    rw [← e₁]
    refine (SSet.const_app_vertex _ _).symm.trans (hk.symm.trans ?_)
    rw [squareTriangle_comp_square]
    refine Eq.trans ?_ (NatTrans.naturality_apply (horn₂₀.ι₀₁ ▷ Δ[1] ≫ coconeCylinder c) _ _)
    refine congrArg ((horn₂₀.ι₀₁ ▷ Δ[1] ≫ coconeCylinder c).app (op ⦋0⦌))
      (a₁ := ((stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌),
        (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌))) ?_
    refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun _ => rfl
  rw [← hy]
  refine hP _ (fun n => inferInstance) (coconeCylinder c) (coconeApex c)
    (isColimitCocone_of_sset hc) fun k => ?_
  rw [ι₀_coconeCylinder]
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective k.1
  have hk : ∀ {j : Fin 2} (e : Δ[1] ⟶ (Λ[2, 0] : SSet.{u})) {v v' : C _⦋0⦌} (a : Edge v v'),
      e ≫ hornSpan g'' f'' = SSet.yonedaEquiv.symm a.edge →
      (e.app _ (stdSimplex.obj₀Equiv.symm j)).1 = k.1 →
      (j = 0 → P v) → (j = 1 → P v') → P ((hornSpan g'' f'').app _ k) := by
    intro j e v v' a he hk h h'
    rw [← Subtype.ext hk]
    have := congrArg (fun φ : Δ[1] ⟶ C => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) he
    refine (congrArg P this).mpr ?_
    fin_cases j
    · refine (congrArg P (Eq.trans ?_ a.src_eq)).mpr (h rfl)
      exact congrArg (C.map · a.edge) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext_zero_left _ _ rfl))
    · refine (congrArg P (Eq.trans ?_ a.tgt_eq)).mpr (h' rfl)
      exact congrArg (C.map · a.edge) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext_zero_left _ _ rfl))
  fin_cases i
  · exact hk (j := 0) horn₂₀.ι₀₁ g'' (horn₂₀.isPushout.inl_desc _ _ _)
      (Eq.trans (SSet.stdSimplex.ext _ _ fun _ => rfl) hi)
      (fun _ => h₁) (fun h => absurd h (by decide))
  · exact hk (j := 1) horn₂₀.ι₀₁ g'' (horn₂₀.isPushout.inl_desc _ _ _)
      (Eq.trans (SSet.stdSimplex.ext _ _ fun _ => rfl) hi)
      (fun h => absurd h (by decide)) (fun _ => h₂)
  · exact hk (j := 1) horn₂₀.ι₀₂ f'' (horn₂₀.isPushout.inr_desc _ _ _)
      (Eq.trans (SSet.stdSimplex.ext _ _ fun _ => rfl) hi)
      (fun h => absurd h (by decide)) (fun _ => h₃)

end InfinityCat.StableGeneration
