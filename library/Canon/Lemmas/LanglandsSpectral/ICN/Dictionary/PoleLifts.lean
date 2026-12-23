import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleLiftLegs

/-!
# Deformations lift from the second copy of the second chart

The diagram of connections with poles is covered by the vertices other than the second copy of the
second chart and the vertices under that one.  A diagram of torsors on the first part has, over a
surjection of algebras with nilpotent kernel and a section, every deformation of its restriction
to the common part as the restriction of a deformation, up to an isomorphism, as soon as the
scaled Čech map of adjoint rows of the bundle is surjective.

## Main results

* `LanglandsSpectral.PoleChart.exists_twists`: the twists of a deformation.
* `LanglandsSpectral.PoleChart.exists_lift_deformation`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry
open HopfAlgebra (PointDerivation adjointCoact antipode)
open LanglandsSpectral.LocallyTrivialTorsor (hom_ext_of_comp exists_hom_comp_eq isIso_of_isIso_base)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped TensorProduct

namespace LanglandsSpectral

open DiagramPoint in
/-- **A deformation from isomorphisms**: a diagram over a deformed algebra whose restriction maps
isomorphically to a deformation of a restriction, over the maps down, lifts that deformation. -/
theorem DiagramPoint.exists_lift_of_isos {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J'] [Small.{u} J] [Small.{u} J']
    {q : J ⥤ CommAlgCat.{u} k} (G : J' ⥤ J) {a : DiagramPoint H q} {R₁ : CommAlgCat.{u} k}
    (π : R₁ ⟶ a.base) (T : J ⥤ LocallyTrivialTorsor k H)
    (i : T ⋙ LocallyTrivialTorsor.forget k H ≅ valuesAt q R₁)
    (ρ : T ⟶ (Functor.curry.obj (values H q)).obj a)
    (hρ : ∀ v, (ρ.app v).base = i.hom.app v ≫ (tensor (CommAlgCat.{u} k)).map
      ((π, 𝟙 (q.obj v)) : (R₁, q.obj v) ⟶ (a.base, q.obj v)))
    {t' : J' ⥤ LocallyTrivialTorsor k H}
    {i' : t' ⋙ LocallyTrivialTorsor.forget k H ≅ valuesAt (G ⋙ q) R₁}
    (h : (⟨R₁, t', i'⟩ : DiagramPoint H (G ⋙ q)) ⟶ (restrict H q G).obj a)
    (hh : (toMap h).base = π)
    (θ : G ⋙ T ⟶ (Functor.curry.obj (values H (G ⋙ q))).obj ⟨R₁, t', i'⟩)
    (hθ : ∀ v, (θ.app v).base = i.hom.app (G.obj v))
    (hθρ : ∀ v, θ.app v ≫ ((Functor.curry.obj (values H (G ⋙ q))).map h).app v =
      ρ.app (G.obj v)) :
    ∃ (b : DiagramPoint H q) (β : b ⟶ a) (g : (restrict H q G).obj b ⟶ ⟨R₁, t', i'⟩),
      (algebra H q).IsHomLift π β ∧ (algebra H (G ⋙ q)).IsHomLift (𝟙 R₁) g ∧
        g ≫ h = (restrict H q G).map β := by
  let b'' : DiagramPoint H (G ⋙ q) := ⟨R₁, t', i'⟩
  let b : DiagramPoint H q := ⟨R₁, T, i⟩
  let β : b ⟶ a := homMk
    ⟨π,
      { app := fun v ↦ ρ.app v ≫ CategoryTheory.inv (a.toValue v)
        naturality := fun v w f ↦ by
          refine (cancel_mono (a.toValue w)).1 ?_
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, toValues_naturality_id,
            IsIso.inv_hom_id_assoc]
          exact ρ.naturality f },
      fun v ↦ (congrArg LocallyTrivialTorsor.Hom.base (show
        (ρ.app v ≫ CategoryTheory.inv (a.toValue v)) ≫ a.toValue v = ρ.app v by simp)).trans
          (hρ v)⟩
  let g : (restrict H q G).obj b ⟶ b'' := homMk
    ⟨𝟙 R₁,
      { app := fun v ↦ θ.app v ≫ CategoryTheory.inv (b''.toValue v)
        naturality := fun v w f ↦ by
          refine (cancel_mono (b''.toValue w)).1 ?_
          change ((G ⋙ T).map f ≫ θ.app w ≫ CategoryTheory.inv (b''.toValue w)) ≫ b''.toValue w =
            ((θ.app v ≫ CategoryTheory.inv (b''.toValue v)) ≫ b''.torsors.map f) ≫ b''.toValue w
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, toValues_naturality_id,
            IsIso.inv_hom_id_assoc]
          exact θ.naturality f },
      fun v ↦ by
        refine (congrArg LocallyTrivialTorsor.Hom.base (show
          (θ.app v ≫ CategoryTheory.inv (b''.toValue v)) ≫ b''.toValue v =
            θ.app v by simp)).trans ?_
        exact (hθ v).trans (((Category.comp_id _).symm).trans (congrArg (i.hom.app (G.obj v) ≫ ·)
          ((tensor (CommAlgCat.{u} k)).map_id (R₁, _)).symm))⟩
  have hgb : (toMap g).base = 𝟙 R₁ := congrArg Map.base (toMap_homMk _)
  have hβb : (toMap β).base = π := congrArg Map.base (toMap_homMk _)
  refine ⟨b, β, g, IsHomLift.of_fac' _ _ _ rfl rfl
      (hβb.trans ((Category.id_comp _).trans (Category.comp_id _)).symm),
    IsHomLift.of_fac' _ _ _ rfl rfl
      (hgb.trans ((Category.id_comp _).trans (Category.comp_id _)).symm), hom_ext ?_ ?_⟩
  · refine (toMap_comp g h).1.trans ?_
    rw [hgb, hh]
    exact (Category.id_comp _).trans
      (hβb.symm.trans (congrArg Map.base (toMap_homMk (restrictMap G β))).symm)
  · refine (toMap_comp g h).2.trans (NatTrans.ext (funext fun v ↦ ?_))
    refine (cancel_mono (a.toValue (G.obj v))).1 ?_
    have e₁ : (toMap g).app.app v = θ.app v ≫ CategoryTheory.inv (b''.toValue v) :=
      congrArg (fun t : Map ((restrict H q G).obj b) b'' ↦ t.app.app v) (toMap_homMk _)
    have e₂ : (toMap ((restrict H q G).map β)).app.app v =
        ρ.app _ ≫ CategoryTheory.inv (a.toValue _) :=
      (congrArg (fun t ↦ t.app.app v) (toMap_homMk (restrictMap G β))).trans
        (congrArg (fun t : Map b a ↦ t.app.app (G.obj v)) (toMap_homMk _))
    refine Eq.trans ?_ ((congrArg (· ≫ a.toValue (G.obj v)) e₂).trans
      ((Category.assoc _ _ _).trans ((congrArg (ρ.app (G.obj v) ≫ ·)
        (IsIso.inv_hom_id (a.toValue (G.obj v)))).trans (Category.comp_id _)))).symm
    change ((toMap g).app.app v ≫ (toMap h).app.app v) ≫
      ((restrict H q G).obj a).toValue v = _
    rw [Category.assoc, toMap_app_toValues, e₁]
    exact (Category.assoc _ _ _).trans ((congrArg (θ.app v ≫ ·)
      (IsIso.inv_hom_id_assoc (b''.toValue v) _)).trans (hθρ v))

namespace PoleChart

/-- Is the vertex a second copy of a chart with twisted arrows? -/
abbrev IsTwistedVertex (v : IsLiftedVertex.{u}.FullSubcategory) : Prop :=
  v.obj = .chart₀' ∨ v.obj = .overlap'

/-- An arrow into a twisted vertex starts at one. -/
theorem isTwistedVertex_of_arrow {x y : IsLiftedVertex.{u}.FullSubcategory} (f : x ⟶ y)
    (h : IsTwistedVertex y) : IsTwistedVertex x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨f⟩ := f
  change PoleArrow x y at f
  cases f <;> simp [IsTwistedVertex, IsLiftedVertex] at hx h ⊢

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

open DiagramPoint

variable {a b₀ : DiagramPoint H (liftedAlgebras P)}

omit [CharZero k] in
/-- **A deformation of the restriction is isomorphic to the trivial one at each vertex.** -/
theorem exists_vertexLift (β₀ : b₀ ⟶ a) (hs : Function.Surjective (toMap β₀).base.hom)
    (hn : IsNilpotent (RingHom.ker (toMap β₀).base.hom.toRingHom))
    {t' : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      LocallyTrivialTorsor k H}
    {i' : t' ⋙ LocallyTrivialTorsor.forget k H ≅ valuesAt (commonAlgebras P) b₀.base}
    (h : (⟨b₀.base, t', i'⟩ : DiagramPoint H (commonAlgebras P)) ⟶
      (restrict H (liftedAlgebras P) secondToLifted).obj a)
    (hh : (toMap h).base = (toMap β₀).base)
    (v : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory) :
    ∃ θ : (liftedValues.obj b₀).obj (secondToLifted.obj v) ⟶
        (commonValues.obj ⟨b₀.base, t', i'⟩).obj v,
      θ.base = 𝟙 _ ∧
        θ ≫ (commonValues.map h).app v = (liftedValues.map β₀).app (secondToLifted.obj v) := by
  refine exists_hom_of_smooth (u := (liftedValues.obj b₀).obj (secondToLifted.obj v))
    ((commonValues.map h).app v) _ ?_ ?_ ?_
  · rw [liftedValues_map_base]
    exact congrArg (tensor (CommAlgCat.{u} k)).map
      (Prod.ext hh ((commonAlgebras P).map_id v))
  · rw [liftedValues_map_base]
    exact TensorProduct.map_surjective hs Function.surjective_id
  · rw [liftedValues_map_base]
    exact isNilpotent_ker_map hs hn

include hb in
/-- **The twists of a deformation**: a second arrow from the overlap becomes the first one after
automorphisms that come from the charts and reduce to the identity. -/
theorem exists_twists (β₀ : b₀ ⟶ a) (σd : a ⟶ b₀) (hσd : σd ≫ β₀ = 𝟙 a)
    (hs : Function.Surjective (toMap β₀).base.hom)
    (c₀ : ChartFamily H P.C) (χ₀ : c₀.base ⟶ a.base)
    (θ₀ : bundleDiagramTorsors P c₀ ⟶ bundleValues P a)
    (hθ₀ : ∀ v, (θ₀.app v).base = (tensor (CommAlgCat.{u} k)).map
      ((χ₀, 𝟙 ((P.bundleDiagram ⋙ ReductionPoint.forget X).obj v)) :
        (c₀.base, _) ⟶ (a.base, _)))
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hsurj : Function.Surjective (c₀.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g))
    {vo' vd₀ vd₁ vd vp : IsLiftedVertex.{u}.FullSubcategory}
    (ho' : vo'.obj = .overlap') (hd₀ : vd₀.obj = .dual₀) (hd₁ : vd₁.obj = .dual₁)
    (hd : vd.obj = .dual) (hvp : vp.obj = .polar)
    (e : vo' ⟶ vd) (j₀ : vd₀ ⟶ vd) (j₁ : vd₁ ⟶ vd) (jp : vd₀ ⟶ vp)
    (ψ : (liftedValues.obj b₀).obj vo' ⟶ (liftedValues.obj b₀).obj vd)
    (hψb : ψ.base = ((liftedValues.obj b₀).map e).base)
    (hψ : ψ ≫ (liftedValues.map β₀).app vd =
      (liftedValues.obj b₀).map e ≫ (liftedValues.map β₀).app vd) :
    ∃ (c : (liftedValues.obj b₀).obj vo' ⟶ (liftedValues.obj b₀).obj vo')
      (η₀ : (liftedValues.obj b₀).obj vd₀ ⟶ (liftedValues.obj b₀).obj vd₀)
      (μ₁ : (liftedValues.obj b₀).obj vd₁ ⟶ (liftedValues.obj b₀).obj vd₁)
      (η μ : (liftedValues.obj b₀).obj vd ⟶ (liftedValues.obj b₀).obj vd)
      (ηp : (liftedValues.obj b₀).obj vp ⟶ (liftedValues.obj b₀).obj vp),
      (c.base = 𝟙 _ ∧ η₀.base = 𝟙 _ ∧ μ₁.base = 𝟙 _ ∧ η.base = 𝟙 _ ∧ μ.base = 𝟙 _ ∧
        ηp.base = 𝟙 _) ∧
      (c ≫ (liftedValues.map β₀).app vo' = (liftedValues.map β₀).app vo' ∧
        η₀ ≫ (liftedValues.map β₀).app vd₀ = (liftedValues.map β₀).app vd₀ ∧
        μ₁ ≫ (liftedValues.map β₀).app vd₁ = (liftedValues.map β₀).app vd₁ ∧
        η ≫ (liftedValues.map β₀).app vd = (liftedValues.map β₀).app vd ∧
        μ ≫ (liftedValues.map β₀).app vd = (liftedValues.map β₀).app vd ∧
        ηp ≫ (liftedValues.map β₀).app vp = (liftedValues.map β₀).app vp) ∧
      (liftedValues.obj b₀).map j₀ ≫ η = η₀ ≫ (liftedValues.obj b₀).map j₀ ∧
      (liftedValues.obj b₀).map jp ≫ ηp = η₀ ≫ (liftedValues.obj b₀).map jp ∧
      (liftedValues.obj b₀).map j₁ ≫ μ = μ₁ ≫ (liftedValues.obj b₀).map j₁ ∧
      (liftedValues.obj b₀).map e ≫ η ≫ μ = c ≫ ψ := by
  obtain ⟨_, ho'l⟩ := vo'
  obtain ⟨_, hd₀l⟩ := vd₀
  obtain ⟨_, hd₁l⟩ := vd₁
  obtain ⟨_, hdl⟩ := vd
  obtain ⟨_, hvpl⟩ := vp
  subst ho' hd₀ hd₁ hd hvp
  obtain ⟨T₁, T₀, p, σ, hp, hσp, hT₁, e₁, eA, he₁, heA, hnat⟩ :=
    exists_chartMaps P β₀ σd hσd c₀ χ₀ θ₀ hθ₀ hc hsurj
  let G₀ := liftedValues.obj b₀
  let A₀ := liftedValues.obj a
  let ρ : G₀ ⟶ A₀ := liftedValues.map β₀
  let S := (spanTorsors H P.C).map p
  have hS : ∀ z, e₁.app z ≫ ρ.app (bundleToLifted.obj (spanVertices.obj z)) =
      S.app z ≫ eA.app z := congr_app hnat
  let a₀ : (bundleToLifted.obj (spanVertices.obj .left)) ⟶ ⟨.dual₀, hd₀l⟩ :=
    ObjectProperty.homMk PoleArrow.chart₀_dual₀
  let a₁ : (bundleToLifted.obj (spanVertices.obj .right)) ⟶ ⟨.dual₁, hd₁l⟩ :=
    ObjectProperty.homMk PoleArrow.chart₁_dual₁
  let ao : (bundleToLifted.obj (spanVertices.obj .one)) ⟶ ⟨.dual, hdl⟩ :=
    ObjectProperty.homMk PoleArrow.overlap_dual
  have hL : (e₁.app .one ≫ G₀.map ao) ≫ ρ.app ⟨.dual, hdl⟩ =
      S.app .one ≫ eA.app .one ≫ A₀.map ao := by
    rw [Category.assoc, ρ.naturality, reassoc_of% hS]
  obtain ⟨Q, hQb, hQ, hQi⟩ := exists_leg_retraction he₁ hdl ho'l ao e
  obtain ⟨Q₀, hQ₀b, hQ₀, hQ₀i⟩ := exists_leg_retraction heA hdl ho'l ao e
  have hQp : Q ≫ S.app .one = ρ.app ⟨.dual, hdl⟩ ≫ Q₀ := by
    refine hom_ext_of_comp (e₁.app .one ≫ G₀.map ao) (CommAlgCat.hom_ext ?_) ?_
    · have h₁ : (ρ.app ⟨.dual, hdl⟩).base.hom = Algebra.TensorProduct.map p.base.hom
          (AlgHom.id k (DualNumber P.C.A)) := by
        rw [hp, liftedValues_map_base]
        exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl
      refine (congrArg (fun m ↦ (S.app .one).base.hom.comp m) hQb).trans
        (Eq.trans ?_ (congrArg₂ AlgHom.comp hQ₀b h₁).symm)
      exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    · exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.app .one) hQ)).trans
        (Category.id_comp _)).trans (((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Q₀) hL).trans ((Category.assoc _ _ _).trans
            ((congrArg (S.app .one ≫ ·) hQ₀).trans (Category.comp_id _))))).symm)
  have : IsIso (G₀.map e ≫ Q).base := hQi
  have : IsIso (A₀.map e ≫ Q₀).base := hQ₀i
  obtain ⟨c, γ, hcb, hγb, hcρ, hγQ, hγρ, hγ⟩ := exists_normalised_endomorphism (G₀.map e)
    (A₀.map e) (ρ.app _) (ρ.app _) (ρ.naturality e) Q Q₀ (S.app .one) hQp ψ hψb hψ
  obtain ⟨η₀, μ₁, η, μ, ⟨hb₀, hb₁, hbη, hbμ⟩, ⟨hρ₀, hρ₁, hρη, hρμ⟩, hj₀, hj₁, hημ⟩ :=
    exists_chart_endomorphisms hb hs p σ hp hσp hT₁ he₁ heA hS hd₀l hd₁l hdl a₀ a₁ ao j₀ j₁
      hQb hQ hγb hγQ hγρ
  obtain ⟨ηp, hηpb, hηp⟩ := exists_hom_comp_eq (G₀.map jp) (η₀ ≫ G₀.map jp) (𝟙 _)
    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ (G₀.map jp).base) hb₀.symm)))
  refine ⟨c, η₀, μ₁, η, μ, ηp, ⟨hcb, hb₀, hb₁, hbη, hbμ, hηpb⟩,
    ⟨hcρ, hρ₀, hρ₁, hρη, hρμ, ?_⟩, hj₀, hηp, hj₁, by rw [hημ]; exact hγ⟩
  refine hom_ext_of_comp (G₀.map jp) ((congrArg (· ≫ (ρ.app _).base) hηpb).trans
    (Category.id_comp _)) ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ.app _) hηp)).trans
    ((Category.assoc _ _ _).trans ((congrArg (η₀ ≫ ·) (ρ.naturality jp)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A₀.map jp) hρ₀)).trans
        (ρ.naturality jp).symm)))

omit [CharZero k] [Algebra.Smooth k H] in
/-- The arrows of values on the common vertices lie over those of the diagram. -/
theorem commonValues_obj_map_base (x : DiagramPoint H (commonAlgebras P))
    {v w : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory}
    (f : v ⟶ w) :
    ((commonValues.obj x).map f).base = (tensor (CommAlgCat.{u} k)).map
      ((𝟙 x.base, (commonAlgebras P).map f) :
        (x.base, (commonAlgebras P).obj v) ⟶ (x.base, (commonAlgebras P).obj w)) :=
  congrArg (tensor (CommAlgCat.{u} k)).map
    (Prod.ext ((algebra H (commonAlgebras P)).map_id x) rfl)

omit [CharZero k] [Algebra.Smooth k H] in
/-- On the common vertices the values of a restriction are those of the diagram. -/
theorem commonValues_restrict_map
    {v w : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory}
    (f : v ⟶ w) :
    (commonValues.obj ((restrict H (liftedAlgebras P) secondToLifted).obj a)).map f =
      (liftedValues.obj a).map (secondToLifted.map f) :=
by
  refine Eq.trans ?_ ((Functor.congr_hom (values_restrict H (liftedAlgebras P) secondToLifted)
    ((𝟙 a, f) : (a, v) ⟶ (a, w))).trans ((Category.id_comp _).trans (Category.comp_id _)))
  exact congrArg (values H (commonAlgebras P)).map (Prod.ext
    ((restrict H (liftedAlgebras P) secondToLifted).map_id a).symm rfl)

omit [CharZero k] in
/-- **A deformation of a restriction at a common target**: isomorphisms at two vertices and their
target carrying one arrow to that of the trivial deformation, and the other arrow. -/
theorem exists_secondArrow (β₀ : b₀ ⟶ a) (hs : Function.Surjective (toMap β₀).base.hom)
    (hn : IsNilpotent (RingHom.ker (toMap β₀).base.hom.toRingHom))
    {t' : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      LocallyTrivialTorsor k H}
    {i' : t' ⋙ LocallyTrivialTorsor.forget k H ≅ valuesAt (commonAlgebras P) b₀.base}
    (h : (⟨b₀.base, t', i'⟩ : DiagramPoint H (commonAlgebras P)) ⟶
      (restrict H (liftedAlgebras P) secondToLifted).obj a)
    (hh : (toMap h).base = (toMap β₀).base)
    {x y z : (IsLiftedVertex ⊓ IsSecondPrimedVertex :
      ObjectProperty PoleVertex.{u}).FullSubcategory}
    (f : x ⟶ z) (g : y ⟶ z) :
    ∃ (θx : (liftedValues.obj b₀).obj (secondToLifted.obj x) ⟶
        (commonValues.obj ⟨b₀.base, t', i'⟩).obj x)
      (θy : (liftedValues.obj b₀).obj (secondToLifted.obj y) ⟶
        (commonValues.obj ⟨b₀.base, t', i'⟩).obj y)
      (θz : (liftedValues.obj b₀).obj (secondToLifted.obj z) ⟶
        (commonValues.obj ⟨b₀.base, t', i'⟩).obj z)
      (ψ : (liftedValues.obj b₀).obj (secondToLifted.obj x) ⟶
        (liftedValues.obj b₀).obj (secondToLifted.obj z)),
      (θx.base = 𝟙 _ ∧ θy.base = 𝟙 _ ∧ θz.base = 𝟙 _) ∧
      (θx ≫ (commonValues.map h).app x = (liftedValues.map β₀).app _ ∧
        θy ≫ (commonValues.map h).app y = (liftedValues.map β₀).app _ ∧
        θz ≫ (commonValues.map h).app z = (liftedValues.map β₀).app _) ∧
      ψ.base = ((liftedValues.obj b₀).map (secondToLifted.map f)).base ∧
      ψ ≫ (liftedValues.map β₀).app _ =
        (liftedValues.obj b₀).map (secondToLifted.map f) ≫ (liftedValues.map β₀).app _ ∧
      θx ≫ (commonValues.obj ⟨b₀.base, t', i'⟩).map f = ψ ≫ θz ∧
      θy ≫ (commonValues.obj ⟨b₀.base, t', i'⟩).map g =
        (liftedValues.obj b₀).map (secondToLifted.map g) ≫ θz := by
  let G := liftedValues.obj b₀
  let V := commonValues.obj (⟨b₀.base, t', i'⟩ : DiagramPoint H (commonAlgebras P))
  let H' := commonValues.map h
  let ρ := liftedValues.map β₀
  have hV : ∀ {v w} (f : v ⟶ w), (V.map f).base = (G.map (secondToLifted.map f)).base :=
    fun {v w} f ↦ (commonValues_obj_map_base _ f).trans (liftedValues_obj_map_base b₀ _).symm
  obtain ⟨θx, hxb, hx⟩ := exists_vertexLift β₀ hs hn h hh x
  obtain ⟨θy, hyb, hy⟩ := exists_vertexLift β₀ hs hn h hh y
  obtain ⟨θz, hzb, hz⟩ := exists_hom_comp_eq (G.map (secondToLifted.map g))
    (θy ≫ V.map g) (𝟙 _) ((Category.comp_id _).trans ((hV g).symm.trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ (V.map g).base) hyb.symm))))
  have hzρ : θz ≫ H'.app z = ρ.app (secondToLifted.obj z) := by
    refine hom_ext_of_comp (G.map (secondToLifted.map g)) ?_ ?_
    · refine (congrArg (· ≫ (H'.app z).base) hzb).trans ((Category.id_comp _).trans ?_)
      exact (congrArg (tensor (CommAlgCat.{u} k)).map
        (Prod.ext hh ((commonAlgebras P).map_id z))).trans (liftedValues_map_base β₀ _).symm
    · rw [reassoc_of% hz, H'.naturality, commonValues_restrict_map]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (liftedValues.obj a).map (secondToLifted.map g)) hy)).trans
          (ρ.naturality _).symm
  have : IsIso θz.base := by rw [hzb]; exact inferInstanceAs (IsIso (𝟙 _))
  have := isIso_of_isIso_base θz
  refine ⟨θx, θy, θz, θx ≫ V.map f ≫ CategoryTheory.inv θz, ⟨hxb, hyb, hzb⟩, ⟨hx, hy, hzρ⟩,
    ?_, ?_, by simp [V], hz.symm⟩
  · have e := congrArg LocallyTrivialTorsor.Hom.base (IsIso.hom_inv_id θz)
    change θz.base ≫ (CategoryTheory.inv θz).base = 𝟙 _ at e
    rw [hzb] at e
    change θx.base ≫ (V.map f).base ≫ (CategoryTheory.inv θz).base = _
    rw [hxb, (Category.id_comp _).symm.trans e, hV]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · refine ((Category.assoc _ _ _).trans (congrArg (θx ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (V.map f ≫ ·) ((IsIso.inv_comp_eq θz).2 hzρ.symm))))).trans ?_
    exact (congrArg (θx ≫ ·) ((H'.naturality f).trans
      (congrArg (H'.app x ≫ ·) (commonValues_restrict_map f)))).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (liftedValues.obj a).map (secondToLifted.map f)) hx)).trans
            (ρ.naturality _).symm)

/-- The twists at the vertices of the lifted part. -/
def twistAt (G : IsLiftedVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H)
    {h₀ : IsLiftedVertex.{u} .dual₀} {hd : IsLiftedVertex.{u} .dual}
    {hp : IsLiftedVertex.{u} .polar} (η₀ : G.obj ⟨.dual₀, h₀⟩ ⟶ G.obj ⟨.dual₀, h₀⟩)
    (η : G.obj ⟨.dual, hd⟩ ⟶ G.obj ⟨.dual, hd⟩) (ηp : G.obj ⟨.polar, hp⟩ ⟶ G.obj ⟨.polar, hp⟩) :
    ∀ v, G.obj v ⟶ G.obj v
  | ⟨.dual₀, _⟩ => η₀
  | ⟨.dual, _⟩ => η
  | ⟨.polar, _⟩ => ηp
  | ⟨.chart₀, _⟩ => 𝟙 _
  | ⟨.chart₀', _⟩ => 𝟙 _
  | ⟨.chart₁, _⟩ => 𝟙 _
  | ⟨.chart₁', _⟩ => 𝟙 _
  | ⟨.overlap, _⟩ => 𝟙 _
  | ⟨.overlap', _⟩ => 𝟙 _
  | ⟨.dual₁, _⟩ => 𝟙 _

/-- An arrow between common vertices is an identity or one of the two into the dual numbers. -/
theorem commonArrow_cases
    {v w : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory}
    (f : v ⟶ w) :
    (∃ e : v = w, f = eqToHom e) ∨ (v.obj = .overlap' ∧ w.obj = .dual) ∨
      (v.obj = .dual₁ ∧ w.obj = .dual) := by
  obtain ⟨v, hv, hv'⟩ := v
  obtain ⟨w, hw, hw'⟩ := w
  obtain ⟨f⟩ := f
  change PoleArrow v w at f
  rcases hv' with rfl | rfl | rfl | rfl
  · exact absurd rfl hv
  all_goals
    cases f <;> first
      | exact Or.inl ⟨rfl, ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The second copy of the overlap, as a common vertex. -/
abbrev commonOverlap :
    (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory :=
  ⟨.overlap', by simp, Or.inr (Or.inl rfl)⟩

/-- The dual numbers of the second chart, as a common vertex. -/
abbrev commonDual₁ :
    (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory :=
  ⟨.dual₁, by simp, Or.inr (Or.inr (Or.inl rfl))⟩

/-- The dual numbers of the overlap, as a common vertex. -/
abbrev commonDual :
    (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory :=
  ⟨.dual, by simp, Or.inr (Or.inr (Or.inr rfl))⟩

/-- A family over the common vertices with named values at the three of them. -/
def atCommon
    {F : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory →
      Sort*}
    (fo : F commonOverlap) (f₁ : F commonDual₁) (fd : F commonDual) : ∀ v, F v
  | ⟨.overlap', _⟩ => fo
  | ⟨.dual₁, _⟩ => f₁
  | ⟨.dual, _⟩ => fd
  | ⟨.chart₀, h⟩ => absurd h.2 (by simp)
  | ⟨.chart₀', h⟩ => absurd h.2 (by simp)
  | ⟨.chart₁, h⟩ => absurd h.2 (by simp)
  | ⟨.chart₁', h⟩ => absurd h.1 (by simp)
  | ⟨.overlap, h⟩ => absurd h.2 (by simp)
  | ⟨.dual₀, h⟩ => absurd h.2 (by simp)
  | ⟨.polar, h⟩ => absurd h.2 (by simp)

omit [CharZero k] [Algebra.Smooth k H] in
/-- A property of the twists holds at all vertices if it does at the three and for identities. -/
theorem twistAt_induction {G : IsLiftedVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H}
    {h₀ : IsLiftedVertex.{u} .dual₀} {hd : IsLiftedVertex.{u} .dual}
    {hp : IsLiftedVertex.{u} .polar} {η₀ : G.obj ⟨.dual₀, h₀⟩ ⟶ G.obj ⟨.dual₀, h₀⟩}
    {η : G.obj ⟨.dual, hd⟩ ⟶ G.obj ⟨.dual, hd⟩} {ηp : G.obj ⟨.polar, hp⟩ ⟶ G.obj ⟨.polar, hp⟩}
    (Q : ∀ v, (G.obj v ⟶ G.obj v) → Prop) (e₀ : Q _ η₀) (ed : Q _ η) (ep : Q _ ηp)
    (e₁ : ∀ v, Q v (𝟙 _)) : ∀ v, Q v (twistAt G η₀ η ηp v) := by
  rintro ⟨v, hv⟩
  cases v <;> first | exact e₀ | exact ed | exact ep | exact e₁ _

omit [CharZero k] [Algebra.Smooth k H] in
/-- The twists are natural under the arrows out of a twisted vertex. -/
theorem twistAt_naturality {G : IsLiftedVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H}
    {h₀ : IsLiftedVertex.{u} .dual₀} {hd : IsLiftedVertex.{u} .dual}
    {hp : IsLiftedVertex.{u} .polar} {η₀ : G.obj ⟨.dual₀, h₀⟩ ⟶ G.obj ⟨.dual₀, h₀⟩}
    {η : G.obj ⟨.dual, hd⟩ ⟶ G.obj ⟨.dual, hd⟩} {ηp : G.obj ⟨.polar, hp⟩ ⟶ G.obj ⟨.polar, hp⟩}
    (j₀ : (⟨.dual₀, h₀⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.dual, hd⟩)
    (jp : (⟨.dual₀, h₀⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.polar, hp⟩)
    (e₀ : G.map j₀ ≫ η = η₀ ≫ G.map j₀) (ep : G.map jp ≫ ηp = η₀ ≫ G.map jp)
    {x y z : IsLiftedVertex.{u}.FullSubcategory} (f : x ⟶ y) (g : y ⟶ z)
    (hx : IsTwistedVertex x) (hy : ¬ IsTwistedVertex y) :
    G.map g ≫ twistAt G η₀ η ηp z = twistAt G η₀ η ηp y ≫ G.map g := by
  obtain rfl : j₀ = ObjectProperty.homMk PoleArrow.dual₀_dual :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  obtain rfl : jp = ObjectProperty.homMk PoleArrow.dual₀_polar :=
    ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
  obtain ⟨x, _⟩ := x
  obtain ⟨y, _⟩ := y
  obtain ⟨z, _⟩ := z
  obtain ⟨f⟩ := f
  change PoleArrow x y at f
  rcases hx with rfl | rfl <;> cases f <;> simp [IsTwistedVertex] at hy
  all_goals
    obtain ⟨g₀⟩ := g
    change PoleArrow _ z at g₀
    cases g₀ <;> first
      | exact e₀
      | exact ep
      | exact ((congrArg (· ≫ _) (G.map_id _)).trans (Category.id_comp _)).trans
          ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).symm

omit [CharZero k] [Algebra.Smooth k H] in
/-- A property holds at all common vertices if it does at the three. -/
theorem atCommon_induction
    {F : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory →
      Sort*}
    {fo : F commonOverlap} {f₁ : F commonDual₁} {fd : F commonDual} (Q : ∀ v, F v → Prop)
    (eo : Q _ fo) (e₁ : Q _ f₁) (ed : Q _ fd) : ∀ v, Q v (atCommon fo f₁ fd v) := by
  rintro ⟨v, hv, rfl | rfl | rfl | rfl⟩
  exacts [absurd rfl hv, eo, e₁, ed]

omit [CharZero k] [Algebra.Smooth k H] in
/-- Maps at the common vertices are natural if they are for the two arrows. -/
theorem atCommon_naturality {G : IsLiftedVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H}
    {V : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      LocallyTrivialTorsor k H}
    {θo : G.obj (secondToLifted.obj commonOverlap) ⟶ V.obj commonOverlap}
    {θ₁ : G.obj (secondToLifted.obj commonDual₁) ⟶ V.obj commonDual₁}
    {θd : G.obj (secondToLifted.obj commonDual) ⟶ V.obj commonDual}
    (fo : commonOverlap.{u} ⟶ commonDual) (f₁ : commonDual₁.{u} ⟶ commonDual)
    (eo : G.map (secondToLifted.map fo) ≫ θd = θo ≫ V.map fo)
    (e₁ : G.map (secondToLifted.map f₁) ≫ θd = θ₁ ≫ V.map f₁)
    {v w : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory}
    (f : v ⟶ w) :
    G.map (secondToLifted.map f) ≫
        atCommon (F := fun v ↦ G.obj (secondToLifted.obj v) ⟶ V.obj v) θo θ₁ θd w =
      atCommon (F := fun v ↦ G.obj (secondToLifted.obj v) ⟶ V.obj v) θo θ₁ θd v ≫ V.map f := by
  rcases commonArrow_cases f with ⟨e, rfl⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩
  · subst e
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  all_goals
    obtain ⟨_, hv'⟩ := v
    obtain ⟨_, hw'⟩ := w
    subst hv hw
  · obtain rfl : f = fo := ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
    exact eo
  · obtain rfl : f = f₁ := ObjectProperty.hom_ext _ (Subsingleton.elim (α := PoleArrow _ _) _ _)
    exact e₁

omit [CharZero k] [Algebra.Smooth k H] in
/-- **A twisted diagram lifts a deformation** to which its restriction maps isomorphically. -/
theorem exists_twisted_lift {β₀ : b₀ ⟶ a}
    {t' : (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      LocallyTrivialTorsor k H}
    {i' : t' ⋙ LocallyTrivialTorsor.forget k H ≅ valuesAt (commonAlgebras P) b₀.base}
    (h : (⟨b₀.base, t', i'⟩ : DiagramPoint H (commonAlgebras P)) ⟶
      (restrict H (liftedAlgebras P) secondToLifted).obj a)
    (hh : (toMap h).base = (toMap β₀).base)
    (tw : ∀ v, (liftedValues.obj b₀).obj v ⟶ (liftedValues.obj b₀).obj v)
    (htwb : ∀ v, (tw v).base = 𝟙 _)
    (htwρ : ∀ v, tw v ≫ (liftedValues.map β₀).app v = (liftedValues.map β₀).app v)
    (hη : ∀ {x y z : IsLiftedVertex.{u}.FullSubcategory}, (x ⟶ y) → ∀ g : y ⟶ z,
      IsTwistedVertex x → ¬ IsTwistedVertex y →
        (liftedValues.obj b₀).map g ≫ tw z = tw y ≫ (liftedValues.obj b₀).map g)
    (θ : ∀ v, (liftedValues.obj b₀).obj (secondToLifted.obj v) ⟶
      (commonValues.obj ⟨b₀.base, t', i'⟩).obj v)
    (hθb : ∀ v, (θ v).base = 𝟙 _)
    (hθρ : ∀ v, θ v ≫ (commonValues.map h).app v = (liftedValues.map β₀).app _)
    (hθn : ∀ {v w} (f : v ⟶ w),
      (twistedDiagram (liftedValues.obj b₀) IsTwistedVertex tw
          (fun f ↦ isTwistedVertex_of_arrow f) hη).map (secondToLifted.map f) ≫ θ w =
        θ v ≫ (commonValues.obj ⟨b₀.base, t', i'⟩).map f) :
    ∃ (b : DiagramPoint H (liftedAlgebras P)) (β : b ⟶ a)
      (g : (restrict H (liftedAlgebras P) secondToLifted).obj b ⟶ ⟨b₀.base, t', i'⟩),
      (algebra H (liftedAlgebras P)).IsHomLift (toMap β₀).base β ∧
        (algebra H (commonAlgebras P)).IsHomLift (𝟙 b₀.base) g ∧
        g ≫ h = (restrict H (liftedAlgebras P) secondToLifted).map β := by
  let G := liftedValues.obj b₀
  let GT := twistedDiagram G IsTwistedVertex tw (fun f ↦ isTwistedVertex_of_arrow f) hη
  have hGT : ∀ {v w} (f : v ⟶ w), (GT.map f).base = (G.map f).base := fun {v w} f ↦ by
    by_cases hf : IsTwistedVertex v ∧ ¬ IsTwistedVertex w
    · exact (congrArg LocallyTrivialTorsor.Hom.base
        (twistedDiagram_map_of_leaves _ _ _ _ _ f hf.1 hf.2)).trans
          ((congrArg ((G.map f).base ≫ ·) (htwb w)).trans (Category.comp_id _))
    · exact congrArg LocallyTrivialTorsor.Hom.base (twistedDiagram_map_of_not _ _ _ _ _ f hf)
  refine DiagramPoint.exists_lift_of_isos secondToLifted (toMap β₀).base GT
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {v w} f ↦ (Category.comp_id _).trans
      (((hGT f).trans (liftedValues_obj_map_base b₀ f)).trans (Category.id_comp _).symm))
    { app := fun v ↦ (liftedValues.map β₀).app v
      naturality := fun v w f ↦ twistedDiagram_naturality G _ tw _ _ _ htwρ f }
    (fun v ↦ (liftedValues_map_base β₀ v).trans (Category.id_comp _).symm) h hh
    { app := θ
      naturality := fun v w f ↦ hθn f }
    (fun v ↦ hθb v) hθρ

include hb in
/-- **Deformations lift from the common part to the lifted vertices.** -/
theorem exists_lift_deformation (a : DiagramPoint H (liftedAlgebras P)) {R₁ : CommAlgCat.{u} k}
    (φ : R₁ ⟶ a.base) (ι : a.base ⟶ R₁) (hι : ι ≫ φ = 𝟙 _)
    (hφ : IsNilpotent (RingHom.ker φ.hom.toRingHom))
    (c₀ : ChartFamily H P.C) (χ₀ : c₀.base ⟶ a.base)
    (θ₀ : bundleDiagramTorsors P c₀ ⟶ bundleValues P a)
    (hθ₀ : ∀ v, (θ₀.app v).base = (tensor (CommAlgCat.{u} k)).map
      ((χ₀, 𝟙 ((P.bundleDiagram ⋙ ReductionPoint.forget X).obj v)) :
        (c₀.base, _) ⟶ (a.base, _)))
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hsurj : Function.Surjective (c₀.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g))
    (b' : DiagramPoint H (commonAlgebras P))
    (h : b' ⟶ (restrict H (liftedAlgebras P) secondToLifted).obj a)
    (hh : (algebra H (commonAlgebras P)).IsHomLift φ h) :
    ∃ (b : DiagramPoint H (liftedAlgebras P)) (β : b ⟶ a)
      (g : (restrict H (liftedAlgebras P) secondToLifted).obj b ⟶ b'),
      (algebra H (liftedAlgebras P)).IsHomLift φ β ∧
        (algebra H (commonAlgebras P)).IsHomLift (𝟙 R₁) g ∧
        g ≫ h = (restrict H (liftedAlgebras P) secondToLifted).map β := by
  obtain ⟨b₀, rfl, σd, hσd⟩ := exists_push a ι
  rw [eqToHom_refl, Category.comp_id] at hσd
  obtain ⟨β₀, ⟨rfl, hσβ⟩, -⟩ := existsUnique_factor σd (𝟙 a) φ
    (by rw [hσd, hι, (toMap_id a).1])
  obtain ⟨B', t', i'⟩ := b'
  have hB : B' = b₀.base :=
    @IsHomLift.domain_eq _ _ _ _ (algebra H (commonAlgebras P)) _ _ _ _ _ h hh
  subst hB
  have hhb : (toMap h).base = (toMap β₀).base :=
    (@IsHomLift.fac' _ _ _ _ (algebra H (commonAlgebras P)) _ _ _ _ _ h hh).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hs : Function.Surjective (toMap β₀).base.hom := fun x ↦
    ⟨ι.hom x, congrArg (fun m : a.base ⟶ a.base ↦ m.hom x) hι⟩
  let fo : commonOverlap.{u} ⟶ commonDual := ObjectProperty.homMk PoleArrow.overlap'_dual
  let f₁ : commonDual₁.{u} ⟶ commonDual := ObjectProperty.homMk PoleArrow.dual₁_dual
  let j₀ : (⟨.dual₀, by simp⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶
      secondToLifted.obj commonDual := ObjectProperty.homMk PoleArrow.dual₀_dual
  let jp : (⟨.dual₀, by simp⟩ : IsLiftedVertex.{u}.FullSubcategory) ⟶ ⟨.polar, by simp⟩ :=
    ObjectProperty.homMk PoleArrow.dual₀_polar
  obtain ⟨θo, θ₁, θd, ψ, ⟨hob, h₁b, hdb⟩, ⟨hoρ, h₁ρ, hdρ⟩, hψb, hψρ, hθo, hθ₁⟩ :=
    exists_secondArrow β₀ hs hφ h hhb fo f₁
  obtain ⟨c, η₀, μ₁, η, μ, ηp, ⟨hcb, hb₀, hb₁, hbη, hbμ, hbp⟩,
    ⟨hcρ, hρ₀, hρ₁, hρη, hρμ, hρp⟩, hj₀, hjp, hj₁, hj⟩ :=
    exists_twists hb β₀ σd hσβ hs c₀ χ₀ θ₀ hθ₀ hc hsurj rfl rfl rfl rfl rfl
      (secondToLifted.map fo) j₀ (secondToLifted.map f₁) jp ψ hψb hψρ
  have hη : ∀ {x y z : IsLiftedVertex.{u}.FullSubcategory}, (x ⟶ y) → ∀ g : y ⟶ z,
      IsTwistedVertex x → ¬ IsTwistedVertex y →
        (liftedValues.obj b₀).map g ≫ twistAt (liftedValues.obj b₀) η₀ η ηp z =
          twistAt (liftedValues.obj b₀) η₀ η ηp y ≫ (liftedValues.obj b₀).map g :=
    fun f g hx hy ↦ twistAt_naturality j₀ jp hj₀ hjp f g hx hy
  refine exists_twisted_lift h hhb (twistAt (liftedValues.obj b₀) η₀ η ηp) ?_ ?_ hη
    (atCommon (c ≫ θo) (μ₁ ≫ θ₁) (μ ≫ θd)) ?_ ?_ ?_
  · exact twistAt_induction (fun _ m ↦ m.base = 𝟙 _) hb₀ hbη hbp fun _ ↦ rfl
  · exact twistAt_induction
      (fun v m ↦ m ≫ (liftedValues.map β₀).app v = (liftedValues.map β₀).app v)
      hρ₀ hρη hρp fun _ ↦ Category.id_comp _
  · refine atCommon_induction (F := fun v ↦ (liftedValues.obj b₀).obj (secondToLifted.obj v) ⟶
      (commonValues.obj ⟨b₀.base, t', i'⟩).obj v)
      (fun _ m ↦ m.base = 𝟙 _) ?_ ?_ ?_
    · exact (congrArg₂ (· ≫ ·) hcb hob).trans (Category.id_comp _)
    · exact (congrArg₂ (· ≫ ·) hb₁ h₁b).trans (Category.id_comp _)
    · exact (congrArg₂ (· ≫ ·) hbμ hdb).trans (Category.id_comp _)
  · refine atCommon_induction (F := fun v ↦ (liftedValues.obj b₀).obj (secondToLifted.obj v) ⟶
      (commonValues.obj ⟨b₀.base, t', i'⟩).obj v)
      (fun v m ↦ m ≫ (commonValues.map h).app v =
      (liftedValues.map β₀).app (secondToLifted.obj v)) ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) hoρ).trans hcρ)
    · exact (Category.assoc _ _ _).trans ((congrArg (μ₁ ≫ ·) h₁ρ).trans hρ₁)
    · exact (Category.assoc _ _ _).trans ((congrArg (μ ≫ ·) hdρ).trans hρμ)
  · intro v w f
    refine atCommon_naturality (V := commonValues.obj ⟨b₀.base, t', i'⟩) fo f₁ ?_ ?_ f
    · have h₁ : IsTwistedVertex (secondToLifted.obj commonOverlap.{u}) := Or.inr rfl
      have h₂ : ¬ IsTwistedVertex (secondToLifted.obj commonDual.{u}) := by
        simp [IsTwistedVertex]
      refine (congrArg (· ≫ μ ≫ θd)
        (twistedDiagram_map_of_leaves (liftedValues.obj b₀) IsTwistedVertex _
          (fun f ↦ isTwistedVertex_of_arrow f) hη _ h₁ h₂)).trans ?_
      change ((liftedValues.obj b₀).map (secondToLifted.map fo) ≫ η) ≫ μ ≫ θd = _
      exact (Category.assoc _ _ _).trans
        ((congrArg ((liftedValues.obj b₀).map (secondToLifted.map fo) ≫ ·)
          (Category.assoc η μ θd).symm).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θd) hj)).trans
            (((Category.assoc c ψ θd).trans (congrArg (c ≫ ·) hθo.symm)).trans
              (Category.assoc c θo _).symm)))
    · have h₁ : ¬ IsTwistedVertex (secondToLifted.obj commonDual₁.{u}) := by
        simp [IsTwistedVertex]
      refine (congrArg (· ≫ μ ≫ θd)
        (twistedDiagram_map_of_not (liftedValues.obj b₀) IsTwistedVertex _
          (fun f ↦ isTwistedVertex_of_arrow f) hη _ (fun h ↦ h₁ h.1))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θd) hj₁).trans
        ((Category.assoc μ₁ _ θd).trans ((congrArg (μ₁ ≫ ·) hθ₁.symm).trans
          (Category.assoc μ₁ θ₁ _).symm)))

end PoleChart

end LanglandsSpectral

end
