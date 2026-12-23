import Canon.Lemmas.HigherCat.UnderlyingSegalObjects

/-!
# The cells of the underlying n-fold Segal space

A cell of an n-uple simplicial space `X` comes from the underlying n-fold Segal space if it is as
degenerate as the cells of an n-fold Segal space are: once a component of a multi-index is constant,
the later components do not matter.

## Main results

* `HigherCat.exists_underlyingSegalCounit_app_eq_of_degenerate`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- Constant paths in a levelwise homotopy fibre product have the same image under two morphisms if
their two components have. -/
theorem lift_comp_hoPullbackFunctor_map {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}}
    {f : F ⟶ H} {g : G ⟶ H} {j j' : J} {φ ψ : j ⟶ j'} {W : SSet.{u}} {a : W ⟶ F.obj j}
    {b : W ⟶ G.obj j} (w : a ≫ f.app j = b ≫ g.app j) (h₁ : a ≫ F.map φ = a ≫ F.map ψ)
    (h₂ : b ≫ G.map φ = b ≫ G.map ψ) :
    hoPullback.lift w ≫ (hoPullbackFunctor f g).map φ =
      hoPullback.lift w ≫ (hoPullbackFunctor f g).map ψ := by
  simp only [hoPullbackFunctor, hoPullback.lift_map, h₁, h₂]

/-- A family of cells of an n-uple simplicial space comes from the underlying n-fold Segal space if
its restriction along a morphism depends only on the components as far as the first constant one. -/
theorem exists_comp_underlyingSegalCounit_eq {N : ℕ} (X : NUpleSimplicialSpace.{u} N)
    {K : Fin N → SimplexCategory} {W : SSet.{u}} (x : W ⟶ X.obj (op K))
    (hx : ∀ (L : Fin N → SimplexCategory) (f g : L ⟶ K) (d : Fin N), (∀ i ≤ d, f i = g i) →
      (∃ v, f d = SimplexCategory.const _ _ v) → x ≫ X.map f.op = x ≫ X.map g.op) :
    ∃ z, z ≫ ((underlyingSegalCounit N).app X).app (op K) = x := by
  induction N with
  | zero => exact ⟨x, Category.comp_id x⟩
  | succ n ih =>
    obtain _ | n := n
    · exact ⟨x, Category.comp_id x⟩
    obtain ⟨⟨a, K'⟩, rfl⟩ : ∃ p, (consFunctor (n + 1)).obj p = K :=
      ⟨(K 0, fun j => K j.succ), funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
    let S := (splitFirst (n + 1)).obj X
    let T := ((restrictObjects (n + 1)).obj S).obj (op a)
    let f₀ : (S.obj (op a)).obj (op K') ⟶
        (vertexPower.obj (op a)).obj ((S.obj (op ⦋0⦌)).obj (op K')) :=
      (((vertexMaps (n + 1)).app S).app (op a)).app (op K')
    let g₀ : (vertexPower.obj (op a)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) ⟶
        (vertexPower.obj (op a)).obj ((S.obj (op ⦋0⦌)).obj (op K')) :=
      (vertexPower.obj (op a)).map ((S.obj (op ⦋0⦌)).map (toZero K').op)
    let e (v : Fin (a.len + 1)) : (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) ⟶
        (consFunctor (n + 1)).obj (a, K') :=
      (consFunctor (n + 1)).map (SimplexCategory.const _ _ v, fun _ => SimplexCategory.const _ _ 0)
    let b : W ⟶ (vertexPower.obj (op a)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
      { app := fun d => ↾fun w v => (x ≫ X.map (e v).op).app d w
        naturality := fun d d' θ => by
          refine ConcreteCategory.hom_ext _ _ fun w => funext fun v => ?_
          exact congrArg (fun t => (ConcreteCategory.hom t) w) ((x ≫ X.map (e v).op).naturality θ) }
    have hv (v : Fin (a.len + 1)) :
        x ≫ X.map ((consFunctor (n + 1)).map ((SimplexCategory.const ⦋0⦌ a v, 𝟙 K') :
          (⦋0⦌, K') ⟶ (a, K'))).op = (x ≫ X.map (e v).op) ≫
            X.map ((consFunctor (n + 1)).map ((𝟙 ⦋0⦌, toZero K') :
              (⦋0⦌, K') ⟶ (⦋0⦌, zeroIndex (n + 1)))).op := by
      rw [Category.assoc, ← X.map_comp, ← op_comp]
      refine hx _ _ _ 0 (fun i hi => ?_) ⟨v, rfl⟩
      obtain rfl := Fin.le_zero_iff.1 hi
      rfl
    have w : x ≫ f₀ = b ≫ g₀ := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s =>
      funext fun v => congrArg (fun t => (ConcreteCategory.hom (t.app d)) s) (hv v))
    obtain ⟨z, hz⟩ := ih T (K := K') (hoPullback.lift w) (by
      intro L f g d hfg hd
      have h : x ≫ X.map ((consFunctor (n + 1)).map ((𝟙 a, f) : (a, L) ⟶ (a, K'))).op =
          x ≫ X.map ((consFunctor (n + 1)).map ((𝟙 a, g) : (a, L) ⟶ (a, K'))).op :=
        hx _ _ _ d.succ (Fin.cases (fun _ => rfl) fun j hj => hfg j (Fin.succ_le_succ_iff.1 hj)) hd
      have hS (f : L ⟶ K') : (simplicialLevels.{u} (n + 1)).map
          ((𝟙 (S, op a), f.op) : ((S, op a), op K') ⟶ ((S, op a), op L)) =
            X.map ((consFunctor (n + 1)).map ((𝟙 a, f) : (a, L) ⟶ (a, K'))).op :=
        (congrArg (fun t => NatTrans.app t (op K') ≫ (S.obj (op a)).map f.op)
          ((Functor.uncurry.obj (𝟭 (SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))))).map_id
            (S, op a))).trans (Category.id_comp _)
      exact lift_comp_hoPullbackFunctor_map w
        ((congrArg (x ≫ ·) (hS f)).trans (h.trans (congrArg (x ≫ ·) (hS g)).symm)) rfl)
    have hτ : X.map (relabelFirst (n + 1) ((consFunctor (n + 1)).obj (a, K'))).op = 𝟙 _ := by
      rw [← X.map_id]
      exact congrArg (fun f => X.map (Quiver.Hom.op f))
        (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    have h : ∀ {B C D : SSet.{u}} (l : W ⟶ C) (z : W ⟶ D) (ε : D ⟶ C) (p : C ⟶ B) (ρ : B ⟶ B)
        (x : W ⟶ B), z ≫ ε = l → l ≫ p = x → ρ = 𝟙 B → z ≫ (ε ≫ (p ≫ 𝟙 B) ≫ 𝟙 B) ≫ ρ = x := by
      rintro B C D _ z ε p _ _ rfl rfl rfl
      simp
    refine ⟨z, Eq.trans (b := z ≫ (((underlyingSegalCounit (n + 1)).app T).app (op K') ≫
      (hoPullback.fst f₀ g₀ ≫ 𝟙 _) ≫ 𝟙 _) ≫
        X.map (relabelFirst (n + 1) ((consFunctor (n + 1)).obj (a, K'))).op) ?_
          (h _ _ _ (hoPullback.fst f₀ g₀) _ _ hz (hoPullback.lift_fst w) hτ)⟩
    rfl

/-- A cell of an n-uple simplicial space comes from the underlying n-fold Segal space if its
restriction along a morphism depends only on the components as far as the first constant one. -/
theorem exists_underlyingSegalCounit_app_eq_of_degenerate {N : ℕ} (X : NUpleSimplicialSpace.{u} N)
    {K : Fin N → SimplexCategory} {x : (X.obj (op K)) _⦋0⦌}
    (hx : ∀ (L : Fin N → SimplexCategory) (f g : L ⟶ K) (d : Fin N), (∀ i ≤ d, f i = g i) →
      (∃ v, f d = SimplexCategory.const _ _ v) →
        (X.map f.op).app (op ⦋0⦌) x = (X.map g.op).app (op ⦋0⦌) x) :
    ∃ z, (((underlyingSegalCounit N).app X).app (op K)).app (op ⦋0⦌) z = x := by
  obtain ⟨z, hz⟩ := exists_comp_underlyingSegalCounit_eq X (SSet.yonedaEquiv.symm x)
    fun L f g d h h' => SSet.yonedaEquiv.injective (by
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx L f g d h h')
  exact ⟨SSet.yonedaEquiv z, by rw [← SSet.yonedaEquiv_comp, hz, Equiv.apply_symm_apply]⟩

end HigherCat
