import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.CoherentBox
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.FreeLinear.FillSquare
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Existence
import Canon.Lemmas.SSet.EdgeExtension.Prism
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Right adjoints from Cartesian edges

Let `p : X ⟶ S` be an inner fibration, `e : s ⟶ t` an edge of `S`, and `F` a functor between the
fibres over `s` and `t` with a coCartesian transformation `h` over `e`.  If every object `d` of
the fibre over `t` is the target of a Cartesian edge `q d` over `e`, then `F` has a right adjoint
`G`, and there is a transformation over `e` from `G` to the identity with components the edges
`q d` (compare Lurie, *Higher topos theory*, Proposition 5.2.1.4).

The objects over `d` of `F` and the arrows over `e` to `d` are compared through triangles: an
arrow `F c ⟶ d` composes with `h c`, and an arrow `c ⟶ d` over `e` factors through `h c`.

## Main results

* `InfinityCat.exists_triangle_family`: families of inner triangles lift, relative to a
  simplicial subset.
* `InfinityCat.exists_extension_of_isCartesianEdge`: arrows over an edge extend towards a
  Cartesian one.
* `InfinityCat.exists_adjunction_of_isCartesianEdge`: the right adjoint and its transformation.
* `InfinityCat.nonempty_adjunction_of_isCartesianEdge`: a functor with a transformation with
  Cartesian components is the right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open HomInitial (endMap)

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- A family of inner triangles with two prescribed sides lifts over an inner fibration,
relative to a simplicial subset. -/
theorem exists_triangle_family [InnerFibration p] (A : K.Subcomplex) (a b : K ⊗ Δ[1] ⟶ X)
    (hab : ι₁ ≫ a = ι₀ ≫ b) (τ : K ⊗ Δ[2] ⟶ S) (ha : K ◁ stdSimplex.δ 2 ≫ τ = a ≫ p)
    (hb : K ◁ stdSimplex.δ 0 ≫ τ = b ≫ p) (σA : (A : SSet.{u}) ⊗ Δ[2] ⟶ X)
    (hA : σA ≫ p = A.ι ▷ Δ[2] ≫ τ)
    (hAa : (A : SSet.{u}) ◁ stdSimplex.δ 2 ≫ σA = A.ι ▷ Δ[1] ≫ a)
    (hAb : (A : SSet.{u}) ◁ stdSimplex.δ 0 ≫ σA = A.ι ▷ Δ[1] ≫ b) :
    ∃ σ : K ⊗ Δ[2] ⟶ X, A.ι ▷ Δ[2] ≫ σ = σA ∧ K ◁ stdSimplex.δ 2 ≫ σ = a ∧
      K ◁ stdSimplex.δ 0 ≫ σ = b ∧ σ ≫ p = τ := by
  have hcompat : stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry a =
      stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry b := by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_δ_zero_eq, whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, hab]
  let f : K ⊗ (Λ[2, 1] : SSet.{u}) ⟶ X :=
    MonoidalClosed.uncurry (horn₂₁.isPushout.desc _ _ hcompat)
  have hf₂ : K ◁ horn₂₁.ι₀₁ ≫ f = a := by
    rw [← MonoidalClosed.uncurry_natural_left, horn₂₁.isPushout.inl_desc,
      MonoidalClosed.uncurry_curry]
  have hf₀ : K ◁ horn₂₁.ι₁₂ ≫ f = b := by
    rw [← MonoidalClosed.uncurry_natural_left, horn₂₁.isPushout.inr_desc,
      MonoidalClosed.uncurry_curry]
  have hw : A.ι ▷ (Λ[2, 1] : SSet.{u}) ≫ f = (A : SSet.{u}) ◁ Λ[2, 1].ι ≫ σA := by
    apply MonoidalClosed.curry_injective
    refine horn₂₁.isPushout.hom_ext ?_ ?_
    · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        whisker_exchange_assoc, hf₂, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι, hAa]
    · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        whisker_exchange_assoc, hf₀, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι, hAb]
  let σ₀ := (Subcomplex.unionProd.isPushout A Λ[2, 1]).desc f σA hw
  have hl : Subcomplex.unionProd.ι₁ A Λ[2, 1] ≫ σ₀ = f := IsPushout.inl_desc _ _ _ _
  have hr : Subcomplex.unionProd.ι₂ A Λ[2, 1] ≫ σ₀ = σA := IsPushout.inr_desc _ _ _ _
  have : HasLiftingProperty (A.unionProd Λ[2, 1]).ι p :=
    innerAnodyneExtensions_unionProd_ι A _
      (innerAnodyneExtensions.horn_ι (by decide) (by decide)) _
      ((innerFibration_iff p).1 inferInstance)
  have sq : CommSq σ₀ (A.unionProd Λ[2, 1]).ι p τ := by
    refine ⟨(Subcomplex.unionProd.isPushout A Λ[2, 1]).hom_ext ?_ ?_⟩
    · rw [reassoc_of% hl, Subcomplex.unionProd.ι₁_ι_assoc]
      apply MonoidalClosed.curry_injective
      refine horn₂₁.isPushout.hom_ext ?_ ?_
      · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
          reassoc_of% hf₂, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι, ha]
      · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
          reassoc_of% hf₀, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι, hb]
    · rw [reassoc_of% hr, Subcomplex.unionProd.ι₂_ι_assoc, hA]
  refine ⟨sq.lift, ?_, ?_, ?_, sq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₂_ι_assoc, sq.fac_left, hr]
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), MonoidalCategory.whiskerLeft_comp_assoc,
      ← Subcomplex.unionProd.ι₁_ι_assoc A, sq.fac_left, hl, hf₂]
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), MonoidalCategory.whiskerLeft_comp_assoc,
      ← Subcomplex.unionProd.ι₁_ι_assoc A, sq.fac_left, hl, hf₀]

/-- A family of arrows over an edge `e` towards a constant object, given on the boundary of a
simplex with a Cartesian edge at the last vertex, extends to the simplex. -/
theorem exists_extension_of_isCartesianEdge [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ S)
    {n : ℕ} (x : X _⦋0⦌) (R : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hR : R ≫ p = snd _ _ ≫ e) (hR₁ : ι₁ ≫ R = SSet.const x)
    (hq : SSet.IsCartesianEdge p (SSet.yonedaEquiv
      (lift (SSet.const (boundaryVertex n (Fin.last (n + 1)))) (𝟙 Δ[1]) ≫ R))) :
    ∃ R' : Δ[n + 1] ⊗ Δ[1] ⟶ X, ∂Δ[n + 1].ι ▷ Δ[1] ≫ R' = R ∧ R' ≫ p = snd _ _ ≫ e ∧
      ι₁ ≫ R' = SSet.const x := by
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hone : (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι = SSet.const z := by
    ext d ⟨t, ht⟩
    exact SSet.stdSimplex.ext _ _ (fun l => (CoherentNerve.Chains.mem_horn_one_iff 1 t).1 ht l)
  have hx : p.app _ x = e.app _ z := by
    have h := (congrArg (p.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app hR₁ (op ⦋0⦌))
      (boundaryVertex n 0)).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌))
        ((boundaryVertex n 0, z) : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌))
    rw [const_app_zero] at h
    exact h
  let gA : Δ[1] ⊗ (A : SSet.{u}) ⟶ X := lift (snd _ _) (fst _ _) ≫ R
  have hw : (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (A : SSet.{u}) ≫ gA =
      (Λ[1, 1] : SSet.{u}) ◁ A.ι ≫ SSet.const x := by
    rw [comp_const, ← Category.assoc, comp_lift, whiskerRight_snd, whiskerRight_fst, hone,
      comp_const, ← comp_const (snd (Λ[1, 1] : SSet.{u}) (A : SSet.{u})) x, ← hR₁,
      ← Category.assoc]
    congr 1
  obtain ⟨g, hg₂, hg₁⟩ : ∃ g : (EdgeExtension.start (n + 1) : SSet.{u}) ⟶ X,
      Subcomplex.unionProd.ι₂ _ _ ≫ g = SSet.const x ∧ Subcomplex.unionProd.ι₁ _ _ ≫ g = gA :=
    ⟨(Subcomplex.unionProd.isPushout Λ[1, 1] A).desc gA (SSet.const x) hw,
      IsPushout.inr_desc _ _ _ _, IsPushout.inl_desc _ _ _ _⟩
  obtain ⟨φ, hφ, hφp⟩ := EdgeExtension.exists_lift_prism_of_fills (p := p) g
    (fst _ _ ≫ e) (by
      refine (Subcomplex.unionProd.isPushout Λ[1, 1] A).hom_ext ?_ ?_
      · erw [reassoc_of% hg₁, Subcomplex.unionProd.ι₁_ι_assoc]
        rw [Category.assoc, hR, ← Category.assoc, lift_snd, whiskerLeft_fst_assoc]
      · erw [reassoc_of% hg₂, Subcomplex.unionProd.ι₂_ι_assoc]
        rw [const_comp, whiskerRight_fst_assoc, hone, const_comp, comp_const, hx])
    (by
      rintro ⟨⟨t, v⟩, hm⟩ h₀ h₁ hlast k c rfl σ w hσ e' e₀ e₁ he'
      have hv : v ∈ A.obj _ := ((Subcomplex.mem_unionProd_iff _ _ _).1 hm).resolve_right
        fun ht => by
          have := (CoherentNerve.Chains.mem_horn_one_iff 1 t).1 ht 0
          rw [h₀] at this
          exact absurd this (by decide)
      have hedge : g.app (op ⦋1⦌) ⟨(t, v), hm⟩ = SSet.yonedaEquiv
          (lift (SSet.const (boundaryVertex n (Fin.last (n + 1)))) (𝟙 Δ[1]) ≫ R) := by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ _)
          ((t, ⟨v, hv⟩) : (Δ[1] ⊗ (A : SSet.{u}) : SSet.{u}) _⦋1⦌)).trans ?_
        refine congrArg (R.app _) (Prod.ext (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => hlast l))
          (SSet.stdSimplex.ext _ _ fun l => ?_))
        fin_cases l
        · exact h₀
        · exact h₁
      have he : e' = horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
          (Fin.last (k + 2)) (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (by omega)) := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_)
        fin_cases l
        · exact e₀
        · exact e₁
      obtain ⟨⟨l⟩⟩ := hq k σ w ((congrArg (σ.app _) he.symm).trans (he'.trans hedge)) ⟨hσ⟩
      exact ⟨l.l, l.fac_left, l.fac_right⟩)
  refine ⟨lift (snd _ _) (fst _ _) ≫ φ, ?_, ?_, ?_⟩
  · have h := congrArg (fun ψ => lift (snd (A : SSet.{u}) Δ[1]) (fst _ _) ≫
      Subcomplex.unionProd.ι₁ Λ[1, 1] A ≫ ψ) hφ
    erw [hg₁, Subcomplex.unionProd.ι₁_ι_assoc] at h
    rw [lift_whiskerLeft_assoc] at h
    rw [← Category.assoc, comp_lift, whiskerRight_snd, whiskerRight_fst]
    refine h.trans ?_
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp]
  · rw [Category.assoc, hφp, lift_fst_assoc]
  · let y : Δ[n + 1] ⟶ (Λ[1, 1] : SSet.{u}) := SSet.const ⟨z, by
      rw [CoherentNerve.Chains.mem_horn_one_iff]
      exact fun _ => rfl⟩
    have h := congrArg (fun ψ => lift y (𝟙 Δ[n + 1]) ≫
      Subcomplex.unionProd.ι₂ Λ[1, 1] A ≫ ψ) hφ
    erw [hg₂, Subcomplex.unionProd.ι₂_ι_assoc] at h
    rw [lift_whiskerRight_assoc, comp_const] at h
    rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst, ← h]
    rfl

section Adjunction

/-- The square of the triangles: the retraction of the square onto the triangle. -/
def squareOntoTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun l => if stdSimplex.asOrderHom x.2 l = 1 then 2
      else (stdSimplex.asOrderHom x.1 l).castSucc,
      fun a b hab => by
        have h₁ := (stdSimplex.asOrderHom x.1).monotone hab
        have h₂ := (stdSimplex.asOrderHom x.2).monotone hab
        dsimp only
        revert h₁ h₂
        generalize stdSimplex.asOrderHom x.1 a = p, stdSimplex.asOrderHom x.1 b = q,
          stdSimplex.asOrderHom x.2 a = r, stdSimplex.asOrderHom x.2 b = s
        revert p q r s
        decide⟩)
  naturality _ _ _ := rfl

/-- The second degeneracy keeps the first side of the triangle. -/
theorem edge_δ_two_σ_one :
    (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (1 : Fin 2))

/-- The second degeneracy keeps the long side of the triangle. -/
theorem edge_δ_one_σ_one :
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (1 : Fin 2))

/-- The second degeneracy collapses the last side of the triangle. -/
theorem edge_δ_zero_σ_one :
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.yonedaEquiv.injective
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((0 : Fin 3).succAbove r) = 1) l

/-- The base of the triangles over an edge `e`: the edge followed by a degenerate one. -/
noncomputable abbrev triangleBase (e : (Δ[1] : SSet.{u}) ⟶ S) (K : SSet.{u}) :
    K ⊗ Δ[2] ⟶ S :=
  snd _ _ ≫ stdSimplex.σ 1 ≫ e

/-- The first sides of the triangles lie over the edge. -/
theorem whiskerLeft_δ_two_triangleBase (e : (Δ[1] : SSet.{u}) ⟶ S) (K : SSet.{u}) :
    K ◁ stdSimplex.δ 2 ≫ triangleBase e K = snd _ _ ≫ e := by
  rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 2)]
  erw [CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (1 : Fin 2))]
  rfl

/-- The long sides of the triangles lie over the edge. -/
theorem whiskerLeft_δ_one_triangleBase (e : (Δ[1] : SSet.{u}) ⟶ S) (K : SSet.{u}) :
    K ◁ stdSimplex.δ 1 ≫ triangleBase e K = snd _ _ ≫ e := by
  rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 1)]
  erw [CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (1 : Fin 2))]
  rfl

/-- The last sides of the triangles lie over the target of the edge. -/
theorem whiskerLeft_δ_zero_triangleBase (e : (Δ[1] : SSet.{u}) ⟶ S) (K : SSet.{u}) :
    K ◁ stdSimplex.δ 0 ≫ triangleBase e K =
      SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [whiskerLeft_snd_assoc, reassoc_of% edge_δ_zero_σ_one, const_comp, comp_const]

/-- The side of the square at the start of the first coordinate goes to the long side. -/
@[reassoc]
theorem ι₀_squareOntoTriangle {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) g ≫ squareOntoTriangle =
      g ≫ stdSimplex.δ 1 := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ r : Fin 2,
    (if r = 1 then (2 : Fin 3) else (0 : Fin 2).castSucc) = (1 : Fin 3).succAbove r) (g.app _ y l)

/-- The side of the square at the end of the first coordinate goes to the last side. -/
@[reassoc]
theorem ι₁_squareOntoTriangle {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) g ≫ squareOntoTriangle =
      g ≫ stdSimplex.δ 0 := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ r : Fin 2,
    (if r = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) = (0 : Fin 3).succAbove r) (g.app _ y l)

/-- The side of the square at the start of the second coordinate goes to the first side. -/
@[reassoc]
theorem squareOntoTriangle_ι₀ {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ squareOntoTriangle =
      g ≫ stdSimplex.δ 2 := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ r : Fin 2,
    (if (0 : Fin 2) = 1 then (2 : Fin 3) else r.castSucc) = (2 : Fin 3).succAbove r) (g.app _ y l)

/-- The side of the square at the end of the second coordinate goes to the last vertex. -/
@[reassoc]
theorem squareOntoTriangle_ι₁ {Y : SSet.{u}} (g : Y ⟶ Δ[1]) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ squareOntoTriangle =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ stdSimplex.δ 0 := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  exact SSet.stdSimplex.ext _ _ fun l => rfl

/-- A family of arrows at a vertex, as a map out of the arrow. -/
theorem whiskerRight_const_eq_snd {K L W Z : SSet.{u}} (v : K _⦋0⦌) (f : K ⊗ W ⟶ Z) :
    (SSet.const v : L ⟶ K) ▷ W ≫ f = snd L W ≫ lift (SSet.const v) (𝟙 W) ≫ f := by
  rw [← Category.assoc (snd L W), comp_lift, comp_const, Category.comp_id]
  congr 1

/-- Maps out of the vertices of a simplicial set times `W` agree when they agree at every
vertex. -/
theorem hom_ext_vertexSubcomplex_tensor {K W Z : SSet.{u}}
    {f g : (vertexSubcomplex K : SSet.{u}) ⊗ W ⟶ Z}
    (h : ∀ k : K _⦋0⦌, lift (SSet.const
        (⟨k, mem_vertexSubcomplex k⟩ : (vertexSubcomplex K : SSet.{u}) _⦋0⦌)) (𝟙 W) ≫ f =
      lift (SSet.const
        (⟨k, mem_vertexSubcomplex k⟩ : (vertexSubcomplex K : SSet.{u}) _⦋0⦌)) (𝟙 W) ≫ g) :
    f = g := by
  ext d ⟨y, w⟩
  obtain ⟨v, rfl⟩ := exists_eq_map_const y
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h v) d) w

variable [InnerFibration p] {C D : SSet.QCat.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S)
  (i : C.obj ⟶ X) [Mono i]
  (hi : ∀ {K : SSet.{u}} (f : K ⟶ X),
    f ≫ p = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) → ∃ g, g ≫ i = f)
  (j : D.obj ⟶ X) [Mono j] (hjp : j ≫ p = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)))
  (hj : ∀ {K : SSet.{u}} (f : K ⟶ X),
    f ≫ p = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) → ∃ g, g ≫ j = f)
  (F : C ⟶ D) (h : C.obj ⊗ Δ[1] ⟶ X)
  (hh : IsCoCartesianTransformation p (SSet.yonedaEquiv e) h)
  (hh₀ : ι₀ ≫ h = i) (hh₁ : ι₁ ≫ h = F.hom ≫ j)
  (q : D.obj _⦋0⦌ → X _⦋1⦌) (hqp : ∀ d, p.app _ (q d) = SSet.yonedaEquiv e)
  (hq₁ : ∀ d, X.δ 0 (q d) = j.app _ d) (hq : ∀ d, SSet.IsCartesianEdge p (q d))

include hi hjp hj hh hh₀ hh₁

omit [InnerFibration p] [Mono i] hjp in
/-- An arrow over `e` to a value of `j` factors through the transformation by a triangle. -/
theorem exists_triangle_of_arrow (d : D.obj _⦋0⦌) (g : X _⦋1⦌)
    (hgp : p.app _ g = SSet.yonedaEquiv e) (hg₁ : X.δ 0 g = j.app _ d) :
    ∃ (c : C.obj _⦋0⦌) (σ : Δ[2] ⟶ X) (r : Δ[1] ⟶ D.obj),
      σ ≫ p = stdSimplex.σ 1 ≫ e ∧
      stdSimplex.δ 2 ≫ σ = lift (SSet.const c) (𝟙 _) ≫ h ∧
      stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm g ∧
      stdSimplex.δ 0 ≫ σ = r ≫ j ∧
      stdSimplex.δ 1 ≫ r = SSet.const (F.hom.app _ c) ∧
      stdSimplex.δ 0 ≫ r = SSet.const d := by
  have hδ : ∀ {Y : SSet.{u}} {m : ℕ} (x : Y _⦋m + 1⦌) (k : Fin (m + 2)),
      stdSimplex.δ k ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm (Y.δ k x) :=
    fun x k => (SSet.yonedaEquiv_symm_naturality_left _ _).trans rfl
  obtain ⟨g₀, hg₀⟩ := hi (SSet.yonedaEquiv.symm (X.δ 1 g)) (by
    have : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.δ_one_eq_const
    rw [← hδ, Category.assoc, SSet.yonedaEquiv_symm_comp, hgp, Equiv.symm_apply_apply, this,
      const_comp])
  obtain ⟨c, rfl⟩ := SSet.yonedaEquiv.symm.surjective g₀
  rw [SSet.yonedaEquiv_symm_comp] at hg₀
  have hc : i.app _ c = X.δ 1 g := SSet.yonedaEquiv.symm.injective hg₀
  obtain ⟨hhp, hedge⟩ := hh
  rw [Equiv.symm_apply_apply] at hhp
  let η : X _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ h)
  have hη : SSet.yonedaEquiv.symm η = lift (SSet.const c) (𝟙 Δ[1]) ≫ h :=
    Equiv.symm_apply_apply _ _
  have hηp : p.app _ η = SSet.yonedaEquiv e := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hhp, lift_snd_assoc, Category.id_comp]
  have hη₁ : X.δ 1 η = i.app _ c := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hδ, hη, ← SSet.yonedaEquiv_symm_comp, ← hh₀, SSet.yonedaEquiv_symm_zero,
      ← Category.assoc, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      stdSimplex.δ_one_eq_const]
    congr 1
  have hη₀ : X.δ 0 η = j.app _ (F.hom.app _ c) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hδ, hη, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ← hh₁, SSet.yonedaEquiv_symm_zero, ← Category.assoc, ← Category.assoc, comp_lift,
      comp_const, Category.comp_id, stdSimplex.δ_zero_eq_const]
    congr 1
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := (hedge c).exists_two_simplex g (hc.symm.trans hη₁.symm)
    (S.σ 1 (SSet.yonedaEquiv e))
    ((δ_comp_σ_succ_apply (n := 1) 1 _).trans hηp.symm)
    ((δ_comp_σ_self_apply (n := 1) 1 _).trans hgp.symm)
  have hσ : SSet.yonedaEquiv.symm σ ≫ p = stdSimplex.σ 1 ≫ e := by
    rw [SSet.yonedaEquiv_symm_comp, hσp]
    exact (SSet.yonedaEquiv_symm_naturality_left _ _).symm.trans
      (congrArg (stdSimplex.σ 1 ≫ ·) (Equiv.symm_apply_apply _ e))
  obtain ⟨r, hr⟩ := hj (stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm σ) (by
    rw [Category.assoc, hσ, reassoc_of% edge_δ_zero_σ_one, const_comp])
  refine ⟨c, _, r, hσ, ?_, ?_, hr.symm, ?_, ?_⟩
  · rw [hδ, hσ₂, hη]
  · rw [hδ, hσ₁]
  · rw [← cancel_mono j, Category.assoc, hr, hδ, hδ, ← SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_symm_comp, ← hη₀, show η = X.δ 2 σ from hσ₂.symm]
    exact congrArg _ (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm
  · rw [← cancel_mono j, Category.assoc, hr, hδ, hδ, ← SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_symm_comp, ← hg₁, ← hσ₁]
    exact congrArg _ (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ)

omit [Mono i] hi in
/-- A boundary of objects over `d` whose last vertex is given by a Cartesian edge fills, if objects
over the start of the edge given on a boundary extend. -/
theorem exists_extension_of_triangle {n : ℕ} {d : D.obj _⦋0⦌} {c : C.obj _⦋0⦌}
    {σ : (Δ[2] : SSet.{u}) ⟶ X} {r : (Δ[1] : SSet.{u}) ⟶ D.obj}
    (hσp : σ ≫ p = stdSimplex.σ 1 ≫ e) (hσ₂ : stdSimplex.δ 2 ≫ σ = lift (SSet.const c) (𝟙 _) ≫ h)
    (hσ₀ : stdSimplex.δ 0 ≫ σ = r ≫ j)
    (hq : SSet.IsCartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ)))
    (b : (∂Δ[n + 1] : SSet.{u}) ⟶ C.obj) (R : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ D.obj)
    (hR₀ : ι₀ ≫ R = b ≫ F.hom) (hR₁ : ι₁ ≫ R = SSet.const d)
    (hb : b.app _ (boundaryVertex n (Fin.last (n + 1))) = c)
    (hr : lift (SSet.const (boundaryVertex n (Fin.last (n + 1)))) (𝟙 _) ≫ R = r)
    (hlift : ∀ f : (Δ[n + 1] : SSet.{u}) ⟶ X,
      f ≫ p = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) → ∂Δ[n + 1].ι ≫ f = b ≫ i →
      ∃ b', ∂Δ[n + 1].ι ≫ b' = b ∧ b' ≫ i = f) :
    ∃ (b' : Δ[n + 1] ⟶ C.obj) (R' : Δ[n + 1] ⊗ Δ[1] ⟶ D.obj),
      ∂Δ[n + 1].ι ≫ b' = b ∧ ∂Δ[n + 1].ι ▷ Δ[1] ≫ R' = R ∧ ι₀ ≫ R' = b' ≫ F.hom ∧
        ι₁ ≫ R' = SSet.const d := by
  obtain ⟨hhp, hedge⟩ := hh
  rw [Equiv.symm_apply_apply] at hhp
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let pm : (A : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let V : (A : SSet.{u}).Subcomplex := (stdSimplex.face {Fin.last (n + 1)}).preimage A.ι
  have hV : V.ι = SSet.const pm := by
    ext ⟨⟨m⟩⟩ ⟨a, ha⟩
    exact boundary_eq_const a fun l =>
      Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ a.1).1 ha l)
  -- the triangles over the boundary
  obtain ⟨T, hTV, hT₂, hT₀, hTp⟩ := exists_triangle_family (p := p) V
    (b ▷ Δ[1] ≫ h) (R ≫ j)
    (by rw [ι₁_comp_assoc, hh₁, reassoc_of% hR₀])
    (triangleBase e (A : SSet.{u}))
    (by rw [whiskerLeft_δ_two_triangleBase, Category.assoc, hhp, whiskerRight_snd_assoc])
    (by rw [whiskerLeft_δ_zero_triangleBase, Category.assoc, hjp, comp_const])
    (snd _ _ ≫ σ)
    (by rw [Category.assoc, hσp, whiskerRight_snd_assoc])
    (by
      rw [whiskerLeft_snd_assoc, hσ₂, hV, whiskerRight_const_eq_snd,
        ← Category.assoc (lift (SSet.const pm) (𝟙 Δ[1])), lift_whiskerRight, const_comp, hb])
    (by rw [whiskerLeft_snd_assoc, hσ₀, hV, whiskerRight_const_eq_snd, reassoc_of% hr])
  -- the arrows over `e`, extended
  obtain ⟨R'', hR''A, hR''p, hR''₁⟩ := exists_extension_of_isCartesianEdge (p := p) e
    (j.app _ d) ((A : SSet.{u}) ◁ stdSimplex.δ 1 ≫ T)
    (by rw [Category.assoc, hTp, whiskerLeft_δ_one_triangleBase])
    (by rw [reassoc_of% ι₁_whiskerLeft_δ_one, hT₀, reassoc_of% hR₁, const_comp])
    (by
      have hv := congrArg (fun f => lift (SSet.const (⟨pm, by
        change _ ∈ (stdSimplex.face {Fin.last (n + 1)} : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _
        rw [stdSimplex.mem_face_iff]
        exact fun _ => Finset.mem_singleton_self _⟩ : (V : SSet.{u}) _⦋0⦌)) (𝟙 Δ[2]) ≫ f) hTV
      rw [lift_whiskerRight_assoc, hV, comp_const, lift_snd_assoc, Category.id_comp] at hv
      rw [← hv, ← Category.assoc (stdSimplex.δ 1), comp_lift, comp_const, Category.comp_id] at hq
      rw [lift_whiskerLeft_assoc, Category.id_comp]
      exact hq)
  obtain ⟨b', hb'A, hb'⟩ := hlift (ι₀ ≫ R'')
    (by rw [Category.assoc, hR''p, ι₀_snd_assoc, const_comp])
    (by rw [← ι₀_comp_assoc, hR''A, reassoc_of% ι₀_whiskerLeft_δ_one, hT₂, ι₀_comp_assoc, hh₀])
  -- back through the transformation
  let K : SSet.{u} := Δ[n + 1]
  obtain ⟨l, hlp, hl₀, hlg, hla⟩ := exists_fill_square (r := p) A
    (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ squareOntoTriangle ≫ stdSimplex.σ 1 ≫ e)
    (lift (snd Δ[1] K) (fst _ _) ≫ R'')
    ![lift (snd Δ[1] K) (fst _ _) ≫ b' ▷ Δ[1] ≫ h, SSet.const (j.app _ d)]
    (lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ squareOntoTriangle) ≫ T)
    (by
      rw [Category.assoc, hR''p, lift_snd_assoc, endMap, comp_lift_assoc, lift_fst, lift_snd_assoc,
        Category.id_comp, ι₀_squareOntoTriangle_assoc, reassoc_of% edge_δ_one_σ_one])
    (Fin.forall_fin_two.2 ⟨by
      rw [Matrix.cons_val_zero, Category.assoc, Category.assoc, hhp, whiskerRight_snd_assoc,
        lift_snd_assoc, endMap, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst,
        comp_const, squareOntoTriangle_ι₀_assoc, reassoc_of% edge_δ_two_σ_one], by
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, endMap, comp_lift_assoc, whiskerLeft_fst,
        whiskerLeft_snd_assoc, lift_fst, comp_const, squareOntoTriangle_ι₁_assoc,
        reassoc_of% edge_δ_zero_σ_one]
      simp only [const_comp, comp_const]
      exact (const_comp d (j ≫ p)).symm.trans ((congrArg (_ ≫ ·) hjp).trans (comp_const _ _))⟩)
    (Fin.forall_fin_two.2 ⟨by
      rw [Matrix.cons_val_zero, endMap, comp_lift_assoc, lift_snd, lift_fst, comp_lift_assoc,
        lift_snd, lift_fst]
      change ι₀ ≫ b' ▷ Δ[1] ≫ h = ι₀ ≫ R''
      rw [← hb', ι₀_comp_assoc, hh₀], by
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, endMap, comp_const, endMap,
        comp_lift_assoc, lift_snd, lift_fst]
      exact hR''₁.symm⟩)
    (by
      rw [Category.assoc, hTp, lift_snd_assoc, Category.assoc]
      simp [comp_lift_assoc])
    (by
      rw [endMap, comp_lift_assoc, lift_snd_assoc, Category.id_comp, comp_lift_assoc, lift_fst,
        lift_snd_assoc, Category.id_comp, ι₀_squareOntoTriangle, comp_lift_assoc, whiskerLeft_fst,
        whiskerLeft_snd, ← lift_whiskerRight_assoc, hR''A, lift_whiskerLeft_assoc])
    (Fin.forall_fin_two.2 ⟨by
      rw [Matrix.cons_val_zero, endMap, comp_lift_assoc, whiskerLeft_snd_assoc, lift_snd,
        Category.comp_id, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst,
        comp_const, squareOntoTriangle_ι₀, ← lift_whiskerLeft_assoc, hT₂, lift_whiskerRight_assoc,
        comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd, lift_whiskerRight_assoc,
        Category.assoc, hb'A], by
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, endMap, comp_lift_assoc,
        whiskerLeft_snd_assoc, lift_snd, Category.comp_id, comp_lift_assoc, whiskerLeft_fst,
        whiskerLeft_snd_assoc, lift_fst, comp_const, squareOntoTriangle_ι₁,
        ← lift_whiskerLeft_assoc,
        hT₀, show lift (snd Δ[1] (A : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
          snd _ _ ≫ ι₁ from by ext1 <;> simp, Category.assoc, reassoc_of% hR₁, const_comp,
        comp_const, comp_const]⟩)
    (fun k => by
      rw [Matrix.cons_val_zero, comp_lift_assoc, lift_snd, lift_fst, lift_whiskerRight_assoc,
        const_comp]
      exact hedge _)
  -- the end of the squares
  obtain ⟨R', hR'⟩ := hj (lift (snd K Δ[1]) (fst _ _) ≫ endMap 1 _ ≫ l) (by
    rw [Category.assoc, Category.assoc, hlp, endMap, comp_lift_assoc, comp_const, Category.comp_id,
      comp_lift_assoc, lift_fst, lift_snd_assoc, ι₁_squareOntoTriangle_assoc,
      reassoc_of% edge_δ_zero_σ_one, const_comp, comp_const])
  have hend : ∀ k, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫
      lift (snd K Δ[1]) (fst _ _) ≫ endMap 1 _ ≫ l = endMap 1 K ≫
        ![lift (snd Δ[1] K) (fst _ _) ≫ b' ▷ Δ[1] ≫ h, SSet.const (j.app _ d)] k := fun k => by
    rw [← hlg k, reassoc_of% (endMap_comp 1 (endMap k K)), comp_lift_assoc, lift_snd, lift_fst,
      show endMap k K = lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 K) from rfl]
  refine ⟨b', R', hb'A, ?_, ?_, ?_⟩
  · rw [← cancel_mono j, Category.assoc, hR', comp_lift_assoc, whiskerRight_snd, whiskerRight_fst,
      ← lift_whiskerLeft_assoc, ← reassoc_of% (endMap_comp 1 (Δ[1] ◁ A.ι)), hla, endMap,
      comp_lift_assoc, comp_const, Category.comp_id, comp_lift_assoc, lift_snd_assoc, lift_snd,
      comp_lift_assoc, lift_fst, lift_snd_assoc, lift_fst, ι₁_squareOntoTriangle, ← hT₀]
    congr 1
  · rw [← cancel_mono j, Category.assoc, hR', Category.assoc, ← hh₁, ← ι₁_comp_assoc]
    refine (hend 0).trans ?_
    rw [Matrix.cons_val_zero, endMap, comp_lift_assoc, lift_snd, lift_fst]
    rfl
  · rw [← cancel_mono j, Category.assoc, hR', const_comp]
    refine (hend 1).trans ?_
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, comp_const]

/-- An arrow `F c ⟶ d` that composes with the transformation to a Cartesian edge is final over
`D` among the arrows out of the values of `F`. -/
theorem isFinalOver_of_triangle {d : D.obj _⦋0⦌} {c : C.obj _⦋0⦌}
    {σ : (Δ[2] : SSet.{u}) ⟶ X} {r : (Δ[1] : SSet.{u}) ⟶ D.obj}
    (hσp : σ ≫ p = stdSimplex.σ 1 ≫ e) (hσ₂ : stdSimplex.δ 2 ≫ σ = lift (SSet.const c) (𝟙 _) ≫ h)
    (hσ₀ : stdSimplex.δ 0 ≫ σ = r ≫ j)
    (hq : SSet.IsCartesianEdge p (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ)))
    (hr₁ : stdSimplex.δ 1 ≫ r = SSet.const (F.hom.app _ c))
    (hr₀ : stdSimplex.δ 0 ≫ r = SSet.const d) (m : (arrowsFrom F.hom) _⦋0⦌)
    (hm : SSet.yonedaEquiv.symm m ≫ arrowsFrom.base F.hom = SSet.const c)
    (hmh : arrowsFrom.homotopy (SSet.yonedaEquiv.symm m) = snd _ _ ≫ r) :
    IsFinalOver (arrowsFrom.π F.hom) m := by
  have : Quasicategory D.obj := D.property
  have h₀ : ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ r = SSet.const c ≫ F.hom := by
    rw [ι₀_snd_assoc, ← stdSimplex.δ_one_eq_const, hr₁, const_comp]
  have h₁ : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ r = SSet.const d := by
    rw [ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const, hr₀]
  let w : (overObjects F.hom d) _⦋0⦌ :=
    SSet.yonedaEquiv (overObjects.mk (SSet.const c) (snd _ _ ≫ r) h₀ h₁)
  have hw : IsStronglyFinal w := fun n τ hlast => by
    have hl : SSet.const (boundaryVertex n (Fin.last (n + 1))) ≫ τ =
        overObjects.mk (SSet.const c) (snd _ _ ≫ r) h₀ h₁ := by
      rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp, hlast, Equiv.symm_apply_apply]
    have hb : (τ ≫ overObjects.base F.hom d).app _ (boundaryVertex n (Fin.last (n + 1))) = c := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, reassoc_of% hl,
        overObjects.mk_base, SSet.yonedaEquiv_symm_zero]
    have hr : lift (SSet.const (boundaryVertex n (Fin.last (n + 1)))) (𝟙 _) ≫
        overObjects.homotopy τ = r := by
      have hH := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 Δ[1]) ≫ ·)
        ((congrArg overObjects.homotopy hl).trans (overObjects.homotopy_mk _ _ _ _))
      simp only [overObjects.homotopy_comp, whiskerRight_const_eq_snd, lift_snd_assoc,
        Category.id_comp] at hH
      exact hH
    obtain ⟨b', R', hb', hR', hR'₀, hR'₁⟩ := exists_extension_of_triangle e i j hjp hj F h
      hh hh₀ hh₁ hσp hσ₂ hσ₀ hq
      (τ ≫ overObjects.base F.hom d) (overObjects.homotopy τ) (overObjects.ι₀_homotopy τ)
      (overObjects.ι₁_homotopy τ) hb hr
      fun f hf hfA => (hi f hf).imp fun b' hb' =>
        ⟨(cancel_mono i).1 (by rw [Category.assoc, hb', hfA]), hb'⟩
    exact ⟨overObjects.mk b' R' hR'₀ hR'₁, overObjects.hom_ext
      (by rw [Category.assoc, overObjects.mk_base, hb'])
      (by rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hR'])⟩
  refine arrowsFrom.isFinalOver_of_isStronglyFinal w m ?_ hw ?_ ?_
  · rw [← SSet.yonedaEquiv.apply_symm_apply m, ← SSet.yonedaEquiv_comp, ← arrowsFrom.ι₁_homotopy,
      hmh, h₁, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  · rw [Equiv.symm_apply_apply, hm, overObjects.mk_base]
  · rw [Equiv.symm_apply_apply, hmh, overObjects.homotopy_mk]

/-- **A functor with a transformation over `e` to the identity with Cartesian components is a
right adjoint** of a functor with a coCartesian transformation over `e`. -/
theorem nonempty_adjunction_of_isCartesianEdge [Quasicategory S] (G : D ⟶ C)
    (h' : D.obj ⊗ Δ[1] ⟶ X) (hh' : h' ≫ p = snd _ _ ≫ e) (hh'₀ : ι₀ ≫ h' = G.hom ≫ i)
    (hh'₁ : ι₁ ≫ h' = j)
    (hc : ∀ d, SSet.IsCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h'))) :
    Nonempty (Adjunction F G) := by
  have : Quasicategory D.obj := D.property
  obtain ⟨hhp, hedge⟩ := id hh
  rw [Equiv.symm_apply_apply] at hhp
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := exists_prism_of_coCartesian (q := p) inferInstance
    (G.hom ▷ Δ[1] ≫ h) h' (by rw [ι₀_comp_assoc, hh₀, hh'₀])
    (fun d => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hedge _)
    (triangleBase e D.obj)
    (by rw [whiskerLeft_δ_two_triangleBase, Category.assoc, hhp, whiskerRight_snd_assoc])
    (by rw [whiskerLeft_δ_one_triangleBase, hh'])
  obtain ⟨r, hr⟩ := hj (D.obj ◁ stdSimplex.δ 0 ≫ σ) (by
    rw [Category.assoc, hσp, whiskerLeft_δ_zero_triangleBase])
  have hr₀ : ι₀ ≫ r = G.hom ≫ F.hom := by
    rw [← cancel_mono j, Category.assoc, hr, reassoc_of% (ι₀_whiskerLeft_δ_zero D.obj), hσ₂,
      ι₁_comp_assoc, hh₁, Category.assoc]
  have hr₁ : ι₁ ≫ r = 𝟙 D.obj := by
    rw [← cancel_mono j, Category.assoc, hr, ← reassoc_of% (ι₁_whiskerLeft_δ_one D.obj), hσ₁,
      hh'₁, Category.id_comp]
  have hsπ : arrowsFrom.mk G.hom r hr₀ ≫ arrowsFrom.π F.hom = 𝟙 D.obj := by
    rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, hr₁]
  refine nonempty_adjunction_of_section hsπ (fun d => ?_) (arrowsFrom.mk_base _ _ _).symm
  refine isFinalOver_of_triangle e i hi j hjp hj F h hh hh₀ hh₁ (c := G.hom.app _ d)
    (σ := lift (SSet.const d) (𝟙 _) ≫ σ) (r := lift (SSet.const d) (𝟙 _) ≫ r) (d := d)
    ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ ?_
  · rw [Category.assoc, hσp, lift_snd_assoc, Category.id_comp]
  · rw [← reassoc_of% (lift_const_comp_whiskerLeft_δ d (2 : Fin 3)), hσ₂, lift_whiskerRight_assoc,
      const_comp]
  · rw [← reassoc_of% (lift_const_comp_whiskerLeft_δ d (0 : Fin 3)), Category.assoc, hr]
  · rw [← reassoc_of% (lift_const_comp_whiskerLeft_δ d (1 : Fin 3)), hσ₁]
    exact hc d
  · rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, stdSimplex.δ_one_eq_const,
      show lift (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D.obj)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        SSet.const d ≫ ι₀ from CartesianMonoidalCategory.hom_ext _ _
          (by rw [lift_fst, Category.assoc, ι₀_fst, Category.comp_id])
          (by rw [lift_snd, Category.assoc, ι₀_snd, comp_const]), Category.assoc, hr₀, const_comp]
    rfl
  · rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, stdSimplex.δ_zero_eq_const,
      show lift (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D.obj)
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        SSet.const d ≫ ι₁ from CartesianMonoidalCategory.hom_ext _ _
          (by rw [lift_fst, Category.assoc, ι₁_fst, Category.comp_id])
          (by rw [lift_snd, Category.assoc, ι₁_snd, comp_const]), Category.assoc, hr₁,
      Category.comp_id]
  · rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, Category.assoc,
      arrowsFrom.mk_base, const_comp]
  · rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, arrowsFrom.homotopy_comp,
      arrowsFrom.homotopy_mk, whiskerRight_const_eq_snd]

include hqp hq₁ hq


/-- A functor with a coCartesian transformation over `e`, all of whose values are reached by
Cartesian edges over `e`, has a right adjoint, with a transformation over `e` whose components
are the chosen Cartesian edges. -/
theorem exists_adjunction_of_isCartesianEdge :
    ∃ (G : D ⟶ C) (h' : D.obj ⊗ Δ[1] ⟶ X), Nonempty (Adjunction F G) ∧
      h' ≫ p = snd _ _ ≫ e ∧ ι₀ ≫ h' = G.hom ≫ i ∧ ι₁ ≫ h' = j ∧
      ∀ d, SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h') = q d := by
  have : Quasicategory D.obj := D.property
  choose c σ r hσp hσ₂ hσ₁ hσ₀ hr₁ hr₀ using fun d =>
    exists_triangle_of_arrow e i hi j hj F h hh hh₀ hh₁ d (q d) (hqp d) (hq₁ d)
  have h₀ : ∀ d, ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ r d = SSet.const (c d) ≫ F.hom := fun d => by
    rw [ι₀_snd_assoc, ← stdSimplex.δ_one_eq_const, hr₁, const_comp]
  have h₁ : ∀ d, ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ r d = SSet.const d := fun d => by
    rw [ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const, hr₀]
  -- the section
  let m : D.obj _⦋0⦌ → (arrowsFrom F.hom) _⦋0⦌ := fun d =>
    SSet.yonedaEquiv (arrowsFrom.mk (SSet.const (c d)) (snd _ _ ≫ r d) (h₀ d))
  have hmπ : ∀ d, (arrowsFrom.π F.hom).app _ (m d) = d := fun d => by
    rw [← SSet.yonedaEquiv_comp, ← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, h₁,
      ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  have hfin : ∀ d, IsFinalOver (arrowsFrom.π F.hom) (m d) := fun d =>
    isFinalOver_of_triangle e i hi j hjp hj F h hh hh₀ hh₁ (hσp d) (hσ₂ d) (hσ₀ d)
      (by rw [hσ₁, Equiv.apply_symm_apply]; exact hq d) (hr₁ d) (hr₀ d) _
      (by rw [Equiv.symm_apply_apply, arrowsFrom.mk_base])
      (by rw [Equiv.symm_apply_apply, arrowsFrom.homotopy_mk])
  obtain ⟨s, hs, hsπ⟩ := IsFinalOver.exists_extension_vertices m (𝟙 D.obj) hmπ
    fun _ _ _ => hfin _
  let G : D ⟶ C := ObjectProperty.homMk (s ≫ arrowsFrom.base F.hom)
  have hG : G.hom = s ≫ arrowsFrom.base F.hom := rfl
  -- the values at the objects
  have hGd : ∀ d, G.hom.app _ d = c d := fun d => by
    apply SSet.yonedaEquiv.symm.injective
    rw [hG, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc, SSet.yonedaEquiv_symm_comp, hs,
      Equiv.symm_apply_apply, arrowsFrom.mk_base, SSet.yonedaEquiv_symm_zero]
  have hHd : ∀ d, lift (SSet.const d) (𝟙 Δ[1]) ≫ arrowsFrom.homotopy s = r d := fun d => by
    have h' : SSet.const d ≫ s = arrowsFrom.mk (SSet.const (c d)) (snd _ _ ≫ r d) (h₀ d) := by
      rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp, hs, Equiv.symm_apply_apply]
    have hH := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 Δ[1]) ≫ ·)
      ((congrArg arrowsFrom.homotopy h').trans (arrowsFrom.homotopy_mk _ _ _))
    simp only [arrowsFrom.homotopy_comp, whiskerRight_const_eq_snd, lift_snd_assoc,
      Category.id_comp] at hH
    exact hH
  -- the triangles at the objects
  obtain ⟨φ, hφ⟩ := exists_hom_vertexSubcomplex (K := D.obj) (Z := (ihom Δ[2]).obj X)
    fun d => SSet.yonedaEquiv (MonoidalClosed.curry (fst _ _ ≫ σ d))
  let σV : (vertexSubcomplex D.obj : SSet.{u}) ⊗ Δ[2] ⟶ X :=
    lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry φ
  have hσV : ∀ d, lift (SSet.const
      (⟨d, mem_vertexSubcomplex d⟩ : (vertexSubcomplex D.obj : SSet.{u}) _⦋0⦌)) (𝟙 Δ[2]) ≫ σV =
        σ d := fun d => by
    have hd : SSet.const
        (⟨d, mem_vertexSubcomplex d⟩ : (vertexSubcomplex D.obj : SSet.{u}) _⦋0⦌) ≫ φ =
        MonoidalClosed.curry (fst (Δ[2] : SSet.{u}) Δ[0] ≫ σ d) := by
      refine (congrArg (· ≫ φ) (SSet.yonedaEquiv_symm_zero _).symm).trans ?_
      exact (SSet.yonedaEquiv_symm_comp _ _).trans
        ((congrArg SSet.yonedaEquiv.symm (hφ d)).trans (Equiv.symm_apply_apply _ _))
    have hd' := congrArg (fun ψ => lift (𝟙 Δ[2]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      MonoidalClosed.uncurry ψ) hd
    simp only [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      lift_whiskerLeft_assoc, lift_fst_assoc, Category.id_comp] at hd'
    rw [comp_lift_assoc, lift_snd, lift_fst]
    exact (congrArg (fun z => lift (𝟙 Δ[2]) z ≫ MonoidalClosed.uncurry φ)
      (comp_const _ _).symm).trans hd'
  obtain ⟨hhp, -⟩ := hh
  rw [Equiv.symm_apply_apply] at hhp
  have hV : ∀ {W : SSet.{u}} (d : D.obj _⦋0⦌),
      SSet.const (⟨d, mem_vertexSubcomplex d⟩ : (vertexSubcomplex D.obj : SSet.{u}) _⦋0⦌) ≫
        (vertexSubcomplex D.obj).ι = (SSet.const d : W ⟶ D.obj) := fun d => const_comp _ _
  obtain ⟨T, hTV, hT₂, hT₀, hTp⟩ := exists_triangle_family (p := p) (vertexSubcomplex D.obj)
    (G.hom ▷ Δ[1] ≫ h) (arrowsFrom.homotopy s ≫ j)
    (by
      rw [ι₁_comp_assoc, hh₁, ← Category.assoc ι₀, arrowsFrom.ι₀_homotopy, hG]
      simp only [Category.assoc])
    (triangleBase e D.obj)
    (by rw [whiskerLeft_δ_two_triangleBase, Category.assoc, hhp, whiskerRight_snd_assoc])
    (by rw [whiskerLeft_δ_zero_triangleBase, Category.assoc, hjp, comp_const])
    σV
    (hom_ext_vertexSubcomplex_tensor fun d => by
      rw [reassoc_of% hσV, hσp, lift_whiskerRight_assoc, lift_snd_assoc, Category.id_comp])
    (hom_ext_vertexSubcomplex_tensor fun d => by
      rw [lift_whiskerLeft_assoc, Category.id_comp, lift_whiskerRight_assoc, hV,
        lift_whiskerRight_assoc, const_comp, hGd, ← hσ₂, ← hσV d,
        ← Category.assoc (stdSimplex.δ 2), comp_lift]
      exact congrArg₂ (fun x y => lift x y ≫ σV) (comp_const _ _).symm (Category.comp_id _).symm)
    (hom_ext_vertexSubcomplex_tensor fun d => by
      rw [lift_whiskerLeft_assoc, Category.id_comp, lift_whiskerRight_assoc, hV,
        reassoc_of% hHd, ← hσ₀, ← hσV d, ← Category.assoc (stdSimplex.δ 0), comp_lift]
      exact congrArg₂ (fun x y => lift x y ≫ σV) (comp_const _ _).symm (Category.comp_id _).symm)
  refine ⟨G, D.obj ◁ stdSimplex.δ 1 ≫ T, nonempty_adjunction_of_section hsπ
    (fun d => (hs d).symm ▸ hfin d) hG, ?_, ?_, ?_, fun d => ?_⟩
  · rw [Category.assoc, hTp, whiskerLeft_δ_one_triangleBase]
  · rw [reassoc_of% ι₀_whiskerLeft_δ_one, hT₂, ι₀_comp_assoc, hh₀]
  · rw [reassoc_of% ι₁_whiskerLeft_δ_one, hT₀, ← Category.assoc, arrowsFrom.ι₁_homotopy, hsπ,
      Category.id_comp]
  · rw [lift_whiskerLeft_assoc, Category.id_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv (q d),
      ← hσ₁ d, ← hσV d]
    refine congrArg _ ?_
    rw [← hTV, lift_whiskerRight_assoc, hV, ← Category.assoc (stdSimplex.δ 1), comp_lift]
    exact congrArg₂ (fun x y => lift x y ≫ T) (comp_const _ _).symm (Category.comp_id _).symm

end Adjunction

end InfinityCat
