import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.CoherentSlicePushout
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Morphisms as vertices of slices of coherent nerves

The vertices of the slice of a coherent nerve under an object `s` are the morphisms out of `s`;
restriction along a morphism precomposes, the identity is strongly initial and has an edge to
every vertex over its morphism.

## Main definitions and results

* `CoherentNerve.sliceVertex g`: the vertex of a morphism.
* `CoherentNerve.exists_sliceVertex_eq`: every vertex is one.
* `CoherentNerve.restrictSlice_sliceVertex`: restriction precomposes.
* `CoherentNerve.exists_edge_sliceVertex`: the edge from the identity.
* `CoherentNerve.sliceVertex_injective`: a morphism is determined by its vertex.
* `CoherentNerve.imageClass_forget_eq`: the classes out of the identity lie over the morphisms.
* `CoherentNerve.exists_weakCoproduct_of_square`: weak coproducts in slices from strict squares.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (edgeClass)

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of the slice under `s` of a morphism out of `s`. -/
abbrev sliceVertex {s w : C} (g : s ⟶ w) : (underSlice.{v, u} s) _⦋0⦌ :=
  altSlice.edgeVertex (vertexOf s) (morphismEdge g)

/-- The vertex of a morphism lies over its target. -/
theorem forget_sliceVertex {s w : C} (g : s ⟶ w) :
    (altSlice.forget (SSet.const (vertexOf s) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)).app
      (op ⦋0⦌) (sliceVertex g) = vertexOf w :=
  SSet.yonedaEquiv_const _

/-- Every vertex of the slice is that of a morphism. -/
theorem exists_sliceVertex_eq {s : C} (v : (underSlice.{v, u} s) _⦋0⦌) :
    ∃ (w : C) (g : s ⟶ w), v = sliceVertex g := by
  have hsub : ∀ (d : SimplexCategoryᵒᵖ) (a b : (Δ[0] : SSet.{max u v}).obj d), a = b := fun d a b =>
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  let e : (SimplicialNerve C) _⦋1⦌ := SSet.yonedaEquiv
    (lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ v.1.1)
  obtain ⟨X, W, g, hg⟩ : ∃ (X W : C) (g : X ⟶ W),
      e = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    ⟨_, _, _, eq_ofOrderFunctor_mk₁ e⟩
  have he : v.1.1 = snd _ _ ≫ SSet.yonedaEquiv.symm e := by
    rw [Equiv.symm_apply_apply, ← Category.assoc]
    refine (Category.id_comp _).symm.trans (congrArg (· ≫ v.1.1) ?_)
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Prod.ext (Prod.ext (hsub _ _ _) (hsub _ _ _)) rfl
  have h0 : (SimplicialNerve C).δ 1 e = vertexOf s := by
    have := congrArg (fun φ => φ.app (op ⦋0⦌)
      ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
        ((Δ[0] : SSet.{max u v}) ⊗ Δ[0]) _⦋0⦌)) v.2.1
    refine (InfinityCat.δ_one_yonedaEquiv _).trans (Eq.trans ?_
      (this.trans (InfinityCat.const_app_zero _ _)))
    exact congrArg (v.1.1.app _) (Prod.ext (Prod.ext (hsub _ _ _)
      (hsub _ _ _)) rfl)
  have hX : X = s := by
    have h : vertexOf.{v, u} X = vertexOf s := by
      rw [← h0, hg]
      exact (morphismEdge g).src_eq.symm
    exact congrArg (fun c : (SimplicialNerve C) _⦋0⦌ =>
      (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C from c).obj
        ⟨⟨0⟩⟩) h
  subst hX
  refine ⟨W, g, Subtype.ext (Prod.ext ?_ ?_)⟩
  · refine he.trans ?_
    change _ = (fst _ _ ▷ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (morphismEdge g).edge
    rw [whiskerRight_snd_assoc]
    exact congrArg (fun t => snd _ _ ≫ SSet.yonedaEquiv.symm t) hg
  · apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    have h1 := congrArg (fun φ => φ.app (op ⦋0⦌)
      ((SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
        ((Δ[0] : SSet.{max u v}) ⊗ Δ[0]) _⦋0⦌)) v.2.2
    refine Eq.trans ?_ ((congrArg ((SimplicialNerve C).δ 0) hg).trans (morphismEdge g).tgt_eq)
    refine Eq.trans ?_ (InfinityCat.δ_zero_yonedaEquiv _).symm
    refine Eq.trans ?_ (h1.symm.trans ?_)
    · exact congrArg (v.1.2.app _) (hsub _ _ _)
    · exact congrArg (v.1.1.app _) (Prod.ext (Prod.ext (hsub _ _ _)
        (hsub _ _ _)) rfl)

/-- **Restriction precomposes.** -/
theorem restrictSlice_sliceVertex {r s w : C} (f : r ⟶ s) (g : s ⟶ w) :
    (restrictSlice f).app (op ⦋0⦌) (sliceVertex g) = sliceVertex (f ≫ g) := by
  let η : (Functor.const (Discrete PUnit.{max u v + 1})).obj s ⟶ (Functor.const _).obj w :=
    (Functor.const _).map g
  let a : Discrete PUnit.{max u v + 1} := ⟨PUnit.unit⟩
  have h := congrArg (fun φ : nerve (Discrete PUnit.{max u v + 1}) ⟶ underSlice r =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm a)) (toUnderSlice_restrictSlice η f)
  exact ((congrArg ((restrictSlice f).app (op ⦋0⦌)) (toUnderSlice_app_vertex η a)).symm.trans h).trans
    (toUnderSlice_app_vertex (precompFamily η f) a)

/-- A morphism is determined by its vertex. -/
theorem sliceVertex_injective {s w : C} {g g' : s ⟶ w} (h : sliceVertex g = sliceVertex g') :
    g = g' := by
  have h₁ := congrArg (fun v : (underSlice.{v, u} s) _⦋0⦌ => SSet.yonedaEquiv
    (lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ v.1.1)) h
  have h₂ : (morphismEdge g).edge = (morphismEdge g').edge :=
    ((Equiv.apply_symm_apply _ _).symm.trans h₁).trans (Equiv.apply_symm_apply _ _)
  exact (Arrow.mk_inj _ _).1
    (congrArg ComposableArrows.arrowEquiv (ofNerve_app_injective C _ h₂))

/-- The vertices of two morphisms that agree have the same target. -/
theorem target_eq_of_sliceVertex_eq {s w w' : C} {g : s ⟶ w} {g' : s ⟶ w'}
    (h : sliceVertex g = sliceVertex g') : w = w' :=
  congrArg (fun c : (SimplicialNerve C) _⦋0⦌ =>
    (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C from c).obj
      ⟨⟨0⟩⟩) (((forget_sliceVertex g).symm.trans (congrArg _ h)).trans (forget_sliceVertex g'))

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)]

/-- The vertex of an identity is strongly initial. -/
theorem isStronglyInitial_sliceVertex_id (s : C) : IsStronglyInitial (sliceVertex (𝟙 s)) := by
  let G : Discrete PUnit.{max u v + 1} ⥤ C := (Functor.const _).obj s
  let a : Discrete PUnit.{max u v + 1} := ⟨PUnit.unit⟩
  have h := isStronglyInitial_underFamily (G := G) a
  rw [toUnderSlice_underFamily_app] at h
  exact h

omit [∀ X Y : C, SSet.KanComplex (sHom X Y)] in
/-- **The edge from the identity to the vertex of a morphism** lies over that morphism. -/
theorem exists_edge_sliceVertex {s w : C} (g : s ⟶ w) :
    ∃ e : SSet.Edge (sliceVertex (𝟙 s)) (sliceVertex g),
      (altSlice.forget (SSet.const (vertexOf s) :
        (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)).app (op ⦋1⦌) e.edge =
        (morphismEdge g).edge := by
  let G : AsSmall.{max u v} (Fin 2) ⥤ C := AsSmall.down ⋙ ComposableArrows.mk₁ g
  let a : AsSmall.{max u v} (Fin 2) := AsSmall.up.obj 0
  let b : AsSmall.{max u v} (Fin 2) := AsSmall.up.obj 1
  let h01 : a ⟶ b := AsSmall.up.map (homOfLE (Fin.zero_le 1))
  let T := toUnderSlice (underFamily G a)
  let ε : SSet.Edge (X := nerve (Under a)) (nerveEquiv.symm (Under.mk (𝟙 a)))
      (nerveEquiv.symm (Under.mk h01)) :=
    nerve.edgeMk (Under.homMk (U := Under.mk (𝟙 a)) (V := Under.mk h01) h01 (Category.id_comp _))
  have h₀ : T.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 a))) = sliceVertex (𝟙 s) :=
    (toUnderSlice_underFamily_app a _).trans
      (congrArg (fun t => sliceVertex (s := G.obj a) (w := G.obj a) t) (G.map_id a))
  have h₁ : T.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk h01)) = sliceVertex g :=
    toUnderSlice_underFamily_app a _
  refine ⟨(ε.map T).ofEq h₀ h₁, ?_⟩
  have hT : T ≫ altSlice.forget _ = nerveFunctor (Under.forget a ⋙ G) :=
    altSlice.lift_forget' _ _ _ _
  refine (congrArg (fun φ : nerve (Under a) ⟶ SimplicialNerve C =>
    φ.app (op ⦋1⦌) ε.edge) hT).trans ?_
  exact congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **Classes out of the identity lie over the morphisms of their ends.** -/
theorem imageClass_forget_eq [SSet.Quasicategory (SimplicialNerve C)] {s w : C} (g : s ⟶ w)
    {u : (underSlice.{v, u} s) _⦋0⦌} (hu : u = sliceVertex g)
    (k : SSet.hoObj (sliceVertex (𝟙 s)) ⟶ SSet.hoObj u)
    (hw : (altSlice.forget (SSet.const (vertexOf s) :
        (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)).app _ u = vertexOf w) :
    imageClass (altSlice.forget (SSet.const (vertexOf s) :
        (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)) k ≫ eqToHom (congrArg SSet.hoObj hw) =
      eqToHom (congrArg SSet.hoObj (forget_sliceVertex (𝟙 s))) ≫ edgeClass (morphismEdge g) := by
  subst hu
  obtain ⟨e, he⟩ := exists_edge_sliceVertex g
  rw [(isStronglyInitial_sliceVertex_id s).hom_eq k (edgeClass e), imageClass_edgeClass]
  exact edgeClass_comp_eqToHom (e.map (altSlice.forget (SSet.const (vertexOf s) :
    (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))) (morphismEdge g) he (forget_sliceVertex (𝟙 s)) hw

/-- **Weak coproducts in a slice from a square.**  A square out of `X` through which the
squares of morphisms under `X` factor gives a weak coproduct in the slice under `X`, when
precomposition with its first two sides consists of fibrations. -/
theorem exists_weakCoproduct_of_square [SSet.Quasicategory (SimplicialNerve C)] {X A₁ A₂ M : C}
    (f₁ : X ⟶ A₁) (f₂ : X ⟶ A₂) (g₁ : A₁ ⟶ M) (g₂ : A₂ ⟶ M)
    [∀ y : C, Fibration (sPrecomp f₁ y)] [∀ y : C, Fibration (sPrecomp f₂ y)]
    (hfg : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hp : ∀ (W : C) (γ₁ : A₁ ⟶ W) (γ₂ : A₂ ⟶ W), f₁ ≫ γ₁ = f₂ ≫ γ₂ →
      ∃ γ : M ⟶ W, g₁ ≫ γ = γ₁ ∧ g₂ ≫ γ = γ₂) :
    ∃ (U : SSet.{max u v}) (r : U ⟶ SimplicialNerve C) (ι₀ u₁ u₂ m : U _⦋0⦌)
      (i₁ : SSet.hoObj u₁ ⟶ SSet.hoObj m) (i₂ : SSet.hoObj u₂ ⟶ SSet.hoObj m)
      (k₁ : SSet.hoObj ι₀ ⟶ SSet.hoObj u₁) (k₂ : SSet.hoObj ι₀ ⟶ SSet.hoObj u₂)
      (σ₁ : SSet.hoObj (r.app _ u₁) ⟶ SSet.hoObj (vertexOf A₁))
      (σ₂ : SSet.hoObj (r.app _ u₂) ⟶ SSet.hoObj (vertexOf A₂))
      (σ₃ : SSet.hoObj (r.app _ m) ⟶ SSet.hoObj (vertexOf M)) (h₀ : r.app _ ι₀ = vertexOf X),
      SSet.Quasicategory U ∧ SSet.leftFibrations r ∧ IsStronglyInitial ι₀ ∧
      IsIso σ₁ ∧ IsIso σ₂ ∧ IsIso σ₃ ∧
      (∀ (w : U _⦋0⦌) (p₁ : SSet.hoObj u₁ ⟶ SSet.hoObj w) (p₂ : SSet.hoObj u₂ ⟶ SSet.hoObj w),
        ∃ t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂) ∧
      imageClass r k₁ ≫ σ₁ = eqToHom (congrArg SSet.hoObj h₀) ≫ edgeClass (morphismEdge f₁) ∧
      imageClass r k₂ ≫ σ₂ = eqToHom (congrArg SSet.hoObj h₀) ≫ edgeClass (morphismEdge f₂) ∧
      imageClass r i₂ ≫ σ₃ = σ₂ ≫ edgeClass (morphismEdge g₂) := by
  let r := altSlice.forget (SSet.const (vertexOf X) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
  have hid : ∀ {s w : C} (g : s ⟶ w),
      (restrictSlice g).app _ (sliceVertex (𝟙 w)) = sliceVertex g := fun g =>
    (restrictSlice_sliceVertex g _).trans (congrArg sliceVertex (Category.comp_id g))
  have hu : ∀ {w : C} (g : X ⟶ w),
      r.app _ ((restrictSlice g).app _ (sliceVertex (𝟙 w))) = vertexOf w := fun g =>
    (congrArg (r.app _) (hid g)).trans (forget_sliceVertex g)
  have hπ : restrictSlice g₁ ≫ restrictSlice f₁ = restrictSlice g₂ ≫ restrictSlice f₂ := by
    rw [restrictSlice_comp, restrictSlice_comp, hfg]
  have hpair : ∀ (x₁ : (underSlice A₁) _⦋0⦌) (x₂ : (underSlice A₂) _⦋0⦌),
      (restrictSlice f₁).app _ x₁ = (restrictSlice f₂).app _ x₂ →
      ∃ τ : (underSlice M) _⦋0⦌,
        (restrictSlice g₁).app _ τ = x₁ ∧ (restrictSlice g₂).app _ τ = x₂ := by
    intro x₁ x₂ h
    obtain ⟨W, γ₁, rfl⟩ := exists_sliceVertex_eq x₁
    obtain ⟨W', γ₂, rfl⟩ := exists_sliceVertex_eq x₂
    rw [restrictSlice_sliceVertex, restrictSlice_sliceVertex] at h
    obtain rfl := target_eq_of_sliceVertex_eq h
    obtain ⟨γ, rfl, rfl⟩ := hp W γ₁ γ₂ (sliceVertex_injective h)
    exact ⟨sliceVertex γ, restrictSlice_sliceVertex _ _, restrictSlice_sliceVertex _ _⟩
  let μ := sliceVertex (𝟙 M)
  have hv : (restrictSlice f₂).app _ ((restrictSlice g₂).app _ μ) =
      (restrictSlice f₁).app _ ((restrictSlice g₁).app _ μ) :=
    (congrArg (fun φ : underSlice M ⟶ underSlice X => φ.app _ μ) hπ).symm
  have hm : r.app _ ((restrictSlice f₁).app _ ((restrictSlice g₁).app _ μ)) = vertexOf M :=
    (congrArg (r.app _) ((congrArg ((restrictSlice f₁).app _) (hid g₁)).trans
      (restrictSlice_sliceVertex f₁ g₁))).trans (forget_sliceVertex _)
  let c₁ := edgeClass ((isStronglyInitial_sliceVertex_id A₁).nonempty_edge
    ((restrictSlice g₁).app _ μ)).some
  let c₂ := edgeClass ((isStronglyInitial_sliceVertex_id A₂).nonempty_edge
    ((restrictSlice g₂).app _ μ)).some
  let k₁ := edgeClass ((isStronglyInitial_sliceVertex_id X).nonempty_edge
    ((restrictSlice f₁).app _ (sliceVertex (𝟙 A₁)))).some
  let k₂ := edgeClass ((isStronglyInitial_sliceVertex_id X).nonempty_edge
    ((restrictSlice f₂).app _ (sliceVertex (𝟙 A₂)))).some
  refine ⟨underSlice X, r, sliceVertex (𝟙 X), _, _, _, imageClass (restrictSlice f₁) c₁,
    imageClass (restrictSlice f₂) c₂ ≫ eqToHom (congrArg SSet.hoObj hv), k₁, k₂,
    eqToHom (congrArg SSet.hoObj (hu f₁)), eqToHom (congrArg SSet.hoObj (hu f₂)),
    eqToHom (congrArg SSet.hoObj hm), forget_sliceVertex _, inferInstance,
    altSlice.leftFibrations_forget _, isStronglyInitial_sliceVertex_id X, inferInstance,
    inferInstance, inferInstance, exists_weakCoproduct (leftFibrations_restrictSlice (f := f₁))
      (leftFibrations_restrictSlice (f := f₂)) hπ hpair (isStronglyInitial_sliceVertex_id A₁)
      (isStronglyInitial_sliceVertex_id A₂) (isStronglyInitial_sliceVertex_id M) c₁ c₂ hv,
    ?_, ?_, ?_⟩
  · exact imageClass_forget_eq f₁ (hid f₁) k₁ (hu f₁)
  · exact imageClass_forget_eq f₂ (hid f₂) k₂ (hu f₂)
  · exact imageClass_comp_eqToHom (restrictSlice_forget f₂) c₂ hv (hu f₂)
      (forget_sliceVertex (𝟙 A₂)) hm (edgeClass (morphismEdge g₂))
      ((congrArg ((altSlice.forget _).app _) (hid g₂)).trans (forget_sliceVertex g₂))
      (imageClass_forget_eq g₂ (hid g₂) c₂
        ((congrArg ((altSlice.forget _).app _) (hid g₂)).trans (forget_sliceVertex g₂)))

end CoherentNerve

end
