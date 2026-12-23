import Canon.Lemmas.HigherCat.CoherentBar

/-!
# Coherent families as natural transformations out of the bar resolution

A coherent family from `F` to `G` with parameter object `K` is the same as a natural
transformation from the product of the bar resolution of `F` with `K` to `G`.

## Main definitions

* `HigherCat.coherentBar.familyEquiv F G K`: the bijection.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}}

/-- The generic simplex of a representable simplicial set. -/
abbrev genericSimplex (Δ : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{u}.obj Δ.unop).obj Δ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 Δ.unop)

/-- The coherence of a family, read on one simplex. -/
theorem CoherentFamily.IsCoherent.app_apply {φ : CoherentFamily F G K} (h : φ.IsCoherent)
    {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n) {Δ : SimplexCategoryᵒᵖ}
    (x : (F.obj σ.left).obj Δ) (t : (Δ[k] : SSet.{u}).obj Δ) (κ : K.obj Δ) :
    (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ
        ((φ k ((nerve D).map θ.op σ)).app Δ
          ⟨(F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ x, t, κ⟩) =
      (φ n σ).app Δ ⟨x, (SSet.stdSimplex.map θ).app Δ t, κ⟩ :=
  congrArg (fun g => g (⟨x, t, κ⟩ : (F.obj σ.left ⊗ Δ[k] ⊗ K).obj Δ))
    (congrArg (fun g => ConcreteCategory.hom (NatTrans.app g Δ)) (h k n θ σ))

namespace coherentBar

/-- The simplex of the bar resolution cut out of a chain by a simplex of its base. -/
def Simplex.ofChain {n : ℕ} (σ : ComposableArrows D n) {Δ : SimplexCategoryᵒᵖ}
    (x : (F.obj σ.left).obj Δ) (t : (Δ[n] : SSet.{u}).obj Δ) : Simplex F σ.right Δ where
  chain := (SSet.stdSimplex.objEquiv t).toOrderHom.monotone.functor ⋙ σ
  val := (F.map (σ.map (homOfLE (Fin.zero_le
    ((SSet.stdSimplex.objEquiv t).toOrderHom 0))))).app Δ x
  arrow := σ.map (homOfLE (Fin.le_last ((SSet.stdSimplex.objEquiv t).toOrderHom (Fin.last _))))

theorem Simplex.pullback_ofChain {n : ℕ} (σ : ComposableArrows D n) {Δ Δ' : SimplexCategoryᵒᵖ}
    (θ : Δ ⟶ Δ') (x : (F.obj σ.left).obj Δ) (t : (Δ[n] : SSet.{u}).obj Δ) :
    (Simplex.ofChain σ x t).pullback θ =
      Simplex.ofChain σ ((F.obj σ.left).map θ x) ((Δ[n] : SSet.{u}).map θ t) := by
  refine Simplex.ext' rfl ?_ ?_
  · refine (congrArg _ (congrArg _ (NatTrans.naturality_apply (F.map _) θ _).symm)).trans ?_
    refine ((congrArg _ (map_app_map_app F _ _ _)).trans (map_app_map_app F _ _ _)).trans ?_
    refine congrArg (fun f => (F.map f).app Δ' ((F.obj σ.left).map θ x)) ?_
    exact (Category.comp_id _).trans (map_comp_map σ _ _ _)
  · exact (map_comp_map σ _ _ _).trans (Category.id_comp _).symm

theorem Simplex.ofChain_pullback {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n)
    {Δ : SimplexCategoryᵒᵖ} (x : (F.obj σ.left).obj Δ) (t : (Δ[k] : SSet.{u}).obj Δ) :
    Simplex.push (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))
        (Simplex.ofChain ((nerve D).map θ.op σ)
          ((F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ x) t) =
      Simplex.ofChain σ x ((SSet.stdSimplex.map θ).app Δ t) := by
  refine Simplex.ext' rfl ?_ ?_
  · refine ((congrArg _ (map_app_map_app F _ _ _)).trans (map_app_map_app F _ _ _)).trans ?_
    refine congrArg (fun f => (F.map f).app Δ x) ?_
    exact (Category.comp_id _).trans (map_comp_map σ _ _ _)
  · exact (map_comp_map σ _ _ _).trans (Category.id_comp _).symm

theorem Simplex.ofChain_genericSimplex {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ) :
    Simplex.push a.arrow (Simplex.ofChain a.chain a.val (genericSimplex Δ)) = a := by
  refine Simplex.ext' rfl ?_ ?_
  · show (F.map (𝟙 _)).app Δ ((F.map (a.chain.map (𝟙 _))).app Δ a.val) = a.val
    rw [a.chain.map_id, F.map_id]
    rfl
  · show a.chain.map (𝟙 _) ≫ a.arrow = 𝟙 _ ≫ a.arrow
    rw [a.chain.map_id]

/-- The natural transformation of a coherent family. -/
def toNatTrans {φ : CoherentFamily F G K} (h : φ.IsCoherent) :
    coherentBar F ⊗ (Functor.const D).obj K ⟶ G where
  app d :=
    { app := fun Δ => ↾fun p => (G.map p.1.arrow).app Δ
        ((φ _ p.1.chain).app Δ ⟨p.1.val, genericSimplex Δ, p.2⟩)
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨a, κ⟩ => ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (G.map (a : Simplex F d Δ).arrow) θ _)
        refine Eq.trans ?_ (congrArg _
          (NatTrans.naturality_apply (φ _ (a : Simplex F d Δ).chain) θ _))
        refine (map_app_map_app G _ _ _).symm.trans (congrArg _ ?_)
        refine (h.app_apply θ.unop _ ((F.obj _).map θ (a : Simplex F d Δ).val)
          (genericSimplex Δ') (K.map θ κ)).trans ?_
        rfl }
  naturality d d' g := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_
    exact (map_app_map_app G _ _ _).symm

/-- The family of a natural transformation out of the bar resolution. -/
def toFamily (ψ : coherentBar F ⊗ (Functor.const D).obj K ⟶ G) : CoherentFamily F G K := fun n σ =>
  { app := fun Δ => ↾fun p => (ψ.app σ.right).app Δ ⟨Simplex.ofChain σ p.1 p.2.1, p.2.2⟩
    naturality := fun Δ Δ' θ => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply (ψ.app σ.right) θ
        (⟨Simplex.ofChain σ x t, κ⟩ : (((coherentBar F).obj σ.right) ⊗ K).obj Δ))
      exact congrArg (fun a => (ψ.app σ.right).app Δ' ⟨a, K.map θ κ⟩)
        (Simplex.pullback_ofChain σ θ x t).symm }

theorem toFamily_isCoherent (ψ : coherentBar F ⊗ (Functor.const D).obj K ⟶ G) :
    (toFamily ψ).IsCoherent := fun k n θ σ => by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => ?_
  refine Eq.trans ?_ (congrArg (fun a => (ψ.app σ.right).app Δ ⟨a, κ⟩)
    (Simplex.ofChain_pullback θ σ x t))
  exact (congrArg (fun g => g.app Δ ⟨Simplex.ofChain ((nerve D).map θ.op σ)
    ((F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ x) t, κ⟩)
      (ψ.naturality (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))))).symm

/-- Coherent families out of `F` are natural transformations out of its bar resolution. -/
def familyEquiv (F G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    {φ : CoherentFamily F G K // φ.IsCoherent} ≃
      (coherentBar F ⊗ (Functor.const D).obj K ⟶ G) where
  toFun φ := toNatTrans φ.2
  invFun ψ := ⟨toFamily ψ, toFamily_isCoherent ψ⟩
  left_inv φ := Subtype.ext <| funext fun n => funext fun σ => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => by
      refine (φ.2.app_apply (SSet.stdSimplex.objEquiv t) σ x (genericSimplex Δ) κ).trans ?_
      refine congrArg (fun t => (φ.1 n σ).app Δ ⟨x, t, κ⟩) ?_
      exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 _) _).symm.trans ((congrArg _ (Category.id_comp _)).trans (Equiv.symm_apply_apply _ t))
  right_inv ψ := NatTrans.ext <| funext fun d => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨a, κ⟩ => by
      refine (congrArg (fun g => g.app Δ ⟨Simplex.ofChain (a : Simplex F d Δ).chain
        (a : Simplex F d Δ).val (genericSimplex Δ), κ⟩)
          (ψ.naturality (a : Simplex F d Δ).arrow)).symm.trans ?_
      exact congrArg (fun b => (ψ.app d).app Δ ⟨b, κ⟩)
        (Simplex.ofChain_genericSimplex (a : Simplex F d Δ))

end coherentBar

end HigherCat
