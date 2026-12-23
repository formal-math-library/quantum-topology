import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration

/-!
# Constant maps over a map to a nerve

Over a map `b : K ⟶ N(I)` a family of maps from `B` to the values of a diagram at the last objects
of the simplices of `K`, compatible with the transitions, gives a map from `B` to the maps over
`N(I)` from `b` to the relative nerve of the diagram. Over an object this identifies the value
there with the maps from a point, so the constants are a weak equivalence when `K` has an initial
vertex at which they are an isomorphism.

## Main definitions

* `InfinityCat.RelativeNerve.constantsOn`, `InfinityCat.RelativeNerve.pointConstants`

## Main results

* `InfinityCat.RelativeNerve.constantsOn_precomp_vertex`
* `InfinityCat.RelativeNerve.isWeakEquivalence_constantsOn_of_vertex`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {K L B : SSet.{u}}

section

variable (b : K ⟶ nerve I) (c : ∀ (k : SimplexCategory) (a : K.obj (op k)), B ⟶ F.obj (lastObj b a))

/-- Maps at equal simplices. -/
theorem constants_congr {k : SimplexCategory} {a a' : K.obj (op k)} (h : a = a') :
    c k a ≫ F.map (eqToHom (congrArg (lastObj b) h)) = c k a' := by
  subst h
  rw [eqToHom_refl, F.map_id, Category.comp_id]

variable (hc : ∀ {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)),
  c l (K.map ψ.op a) ≫ F.map (lastTransition b ψ a) = c k a)

/-- The family of compatible maps to the values. -/
def constantsFamily : Family (fst K B ≫ b) F where
  val k p := (c k p.1).app (op k) p.2
  compat {k l} ψ p :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hc ψ p.1) (op l)) (B.map ψ.op p.2)).trans
      (NatTrans.naturality_apply (c k p.1) ψ.op p.2)

/-- The constants of compatible maps to the values. -/
def constantsOn : B ⟶ mapOver b (Export.relativeNerve.proj F) :=
  mapOver.curry b _ (constantsFamily b c hc).toHom (Family.toHom_proj _)

/-- The evaluation of constants. -/
theorem whiskerLeft_constantsOn_ev :
    (K ◁ constantsOn b c hc) ≫ mapOver.ev b (Export.relativeNerve.proj F) =
      (constantsFamily b c hc).toHom :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

/-- A map to the maps over `b` is given by constants when its family is. -/
theorem eq_constantsOn (z : B ⟶ mapOver b (Export.relativeNerve.proj F))
    (h : ∀ (k : SimplexCategory) (p : (K ⊗ B).obj (op k)),
      (Family.ofHom ((K ◁ z) ≫ mapOver.ev b _)
        (show _ = fst K B ≫ b by
          rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc])).val k p =
        (c k p.1).app (op k) p.2) :
    z = constantsOn b c hc := by
  refine mapOver.hom_ext _ _ ?_
  rw [whiskerLeft_constantsOn_ev]
  refine hom_ext (b := fst K B ≫ b) _ (Family.toHom_proj _) fun k p => (h k p).trans ?_
  exact (congrArg (fun φ : Family _ F => φ.val k p) (constantsFamily b c hc).ofHom_toHom).symm

include hc in
/-- Maps at simplices are compatible along a map of sources. -/
theorem constants_comp_compat (g : L ⟶ K) {k l : SimplexCategory} (ψ : l ⟶ k)
    (a : L.obj (op k)) :
    c l (g.app _ (L.map ψ.op a)) ≫ F.map (lastTransition (g ≫ b) ψ a) = c k (g.app _ a) := by
  have e : K.map ψ.op (g.app _ a) = g.app _ (L.map ψ.op a) :=
    (NatTrans.naturality_apply g ψ.op a).symm
  refine Eq.trans ?_ (hc ψ (g.app _ a))
  refine (congrArg (· ≫ F.map (lastTransition (g ≫ b) ψ a)) (constants_congr b c e).symm).trans ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg (c l _ ≫ ·) (F.map_comp _ _).symm)).trans ?_
  refine congrArg (fun f => c l _ ≫ F.map f) ?_
  unfold lastTransition
  exact eqToHom_trans_assoc _ _ _

/-- Constants restrict along a map of sources. -/
theorem constantsOn_precomp (g : L ⟶ K) :
    constantsOn b c hc ≫ mapOver.precomp g rfl (Export.relativeNerve.proj F) =
      constantsOn (g ≫ b) (fun k a => c k (g.app _ a)) (constants_comp_compat b c hc g) := by
  refine eq_constantsOn _ _ _ _ fun k p => ?_
  have h : (L ◁ (constantsOn b c hc ≫ mapOver.precomp g rfl (Export.relativeNerve.proj F))) ≫
      mapOver.ev (g ≫ b) _ = (g ▷ B) ≫ (constantsFamily b c hc).toHom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, whiskerLeft_constantsOn_ev]
  simp only [h]
  refine (Family.ofHom_comp (constantsFamily b c hc).toHom (Family.toHom_proj _) (g ▷ B) k p).trans ?_
  exact congrArg (fun φ : Family _ F => φ.val k ((g ▷ B).app (op k) p))
    (constantsFamily b c hc).ofHom_toHom

/-- Constants with the same maps are equal. -/
theorem constantsOn_congr
    (c' : ∀ (k : SimplexCategory) (a : K.obj (op k)), B ⟶ F.obj (lastObj b a))
    (hc' : ∀ {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)),
      c' l (K.map ψ.op a) ≫ F.map (lastTransition b ψ a) = c' k a)
    (h : ∀ k a, c k a = c' k a) : constantsOn b c hc = constantsOn b c' hc' := by
  obtain rfl : c = c' := funext fun k => funext (h k)
  rfl

include hc in
/-- Maps composed with compatible maps are compatible. -/
theorem constants_map_compat {B' : SSet.{u}} (f : B' ⟶ B) {k l : SimplexCategory} (ψ : l ⟶ k)
    (a : K.obj (op k)) :
    (f ≫ c l (K.map ψ.op a)) ≫ F.map (lastTransition b ψ a) = f ≫ c k a :=
  (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (hc ψ a))

/-- A map followed by constants is constants. -/
theorem comp_constantsOn {B' : SSet.{u}} (f : B' ⟶ B) :
    f ≫ constantsOn b c hc =
      constantsOn b (fun k a => f ≫ c k a) (constants_map_compat b c hc f) := by
  refine eq_constantsOn _ _ _ _ fun k p => ?_
  have h : (K ◁ (f ≫ constantsOn b c hc)) ≫ mapOver.ev b _ =
      (K ◁ f) ≫ (constantsFamily b c hc).toHom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_constantsOn_ev]
  simp only [h]
  refine (Family.ofHom_congr _ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Family.toHom_proj _))) _ k p).trans ?_
  refine (eq_of_heq (map_eqToHom_heq F _ _)).trans ?_
  exact (Family.ofHom_comp (constantsFamily b c hc).toHom (Family.toHom_proj _) (K ◁ f) k p).trans
    (congrArg (fun φ : Family _ F => φ.val k ((K ◁ f).app (op k) p))
      (constantsFamily b c hc).ofHom_toHom)

/-- Constants restrict to constants with the same maps. -/
theorem constantsOn_precomp_eq (g : L ⟶ K)
    (c' : ∀ (k : SimplexCategory) (a : L.obj (op k)), B ⟶ F.obj (lastObj (g ≫ b) a))
    (hc' : ∀ {k l : SimplexCategory} (ψ : l ⟶ k) (a : L.obj (op k)),
      c' l (L.map ψ.op a) ≫ F.map (lastTransition (g ≫ b) ψ a) = c' k a)
    (h : ∀ k a, c' k a = c k (g.app _ a)) :
    constantsOn b c hc ≫ mapOver.precomp g rfl (Export.relativeNerve.proj F) =
      constantsOn (g ≫ b) c' hc' := by
  obtain rfl : c' = fun k a => c k (g.app _ a) := funext fun k => funext (h k)
  exact constantsOn_precomp b c hc g

end

/-- A transition of a chain in the image of a functor is the image of the transition. -/
theorem lastTransition_comp_nerveMap {J : Type u} [SmallCategory J] (g : K ⟶ nerve J) (h : J ⥤ I)
    {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)) :
    lastTransition (g ≫ nerveMap h) ψ a = h.map (lastTransition g ψ a) := by
  unfold lastTransition
  rw [h.map_comp, eqToHom_map]
  rfl

section Point

variable (F) (X : I)

/-- The value at an object, as the maps from a point over it. -/
def pointConstants :
    F.obj X ⟶ mapOver (SSet.const (objVertex X) : Δ[0] ⟶ nerve I)
      (Export.relativeNerve.proj F) :=
  mapOver.curry _ _ (snd _ _ ≫ valueIncl F X)
    (by rw [Category.assoc, valueIncl_proj, SSet.comp_const, SSet.comp_const])

/-- The value at an object is the maps from a point over it. -/
theorem isIso_pointConstants : IsIso (pointConstants F X) := by
  have : Mono (valueIncl F X) := by
    have h : (fibreValueIso F (𝟙 (nerve I)) X).hom ≫
        (fibre (Export.relativeNerve.proj F ≫ 𝟙 _)
          ((𝟙 (nerve I) : _ ⟶ _).app _ (objVertex X))).ι = valueIncl F X := rfl
    exact h ▸ mono_comp _ _
  let b : (Δ[0] : SSet.{u}) ⟶ nerve I := SSet.const (objVertex X)
  let M := mapOver b (Export.relativeNerve.proj F)
  let σ : M ⟶ relativeNerve F :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ mapOver.ev b _
  obtain ⟨v, hv⟩ := exists_eq_comp_valueIncl (X := X) σ (by
    rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc, SSet.comp_const])
  have he : (Δ[0] ◁ pointConstants F X) ≫ mapOver.ev b _ = snd _ _ ≫ valueIncl F X :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  refine ⟨v, ?_, ?_⟩
  · rw [← cancel_mono (valueIncl F X), Category.assoc, hv, Category.id_comp]
    have e : pointConstants F X ≫ lift (SSet.stdSimplex.isTerminalObj₀.from M) (𝟙 M) =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 (F.obj X)) ≫
          Δ[0] ◁ pointConstants F X :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by
        simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    rw [reassoc_of% e, he, lift_snd_assoc, Category.id_comp]
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, he, whiskerLeft_snd_assoc, hv,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc]
    refine (congrArg (· ≫ mapOver.ev b _) ?_).trans (Category.id_comp _)
    refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.id_comp]
    exact Category.comp_id _

end Point

variable (b : K ⟶ nerve I) (c : ∀ (k : SimplexCategory) (a : K.obj (op k)), B ⟶ F.obj (lastObj b a))
  (hc : ∀ {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)),
    c l (K.map ψ.op a) ≫ F.map (lastTransition b ψ a) = c k a) (v₀ : K _⦋0⦌)

/-- A vertex lies over the object at it. -/
theorem vertex_comp :
    SSet.yonedaEquiv.symm v₀ ≫ b =
      (SSet.const (objVertex (lastObj b v₀)) : Δ[0] ⟶ nerve I) := by
  rw [← SSet.yonedaEquiv_symm_zero]
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

/-- Constants restrict at a vertex to the map there. -/
theorem constantsOn_precomp_vertex :
    constantsOn b c hc ≫ mapOver.precomp (SSet.yonedaEquiv.symm v₀) (vertex_comp b v₀)
        (Export.relativeNerve.proj F) =
      c _ v₀ ≫ pointConstants F (lastObj b v₀) := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_constantsOn_ev, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, pointConstants, mapOver.whiskerLeft_curry_ev, whiskerLeft_snd_assoc]
  let b' : Δ[0] ⊗ B ⟶ nerve I := SSet.const (objVertex (lastObj b v₀))
  have hl : (SSet.yonedaEquiv.symm v₀ ▷ B) ≫ fst K B ≫ b = b' := by
    rw [whiskerRight_fst_assoc, vertex_comp, SSet.comp_const]
  have h₁ : ((SSet.yonedaEquiv.symm v₀ ▷ B) ≫ (constantsFamily b c hc).toHom) ≫
      Export.relativeNerve.proj F = b' := by
    rw [Category.assoc, Family.toHom_proj]
    exact hl
  have h₂ : (snd Δ[0] B ≫ c _ v₀ ≫ valueIncl F (lastObj b v₀)) ≫
      Export.relativeNerve.proj F = b' := by
    rw [Category.assoc, Category.assoc, valueIncl_proj, SSet.comp_const, SSet.comp_const]
  refine Monadicity.hom_ext h₁ h₂ fun k p => ?_
  refine Eq.trans ?_ ((Family.ofHom_comp (valueIncl F _) (valueIncl_proj _)
    (snd Δ[0] B ≫ c _ v₀) k p).trans (congrArg (fun φ : Family _ F =>
      φ.val k ((snd Δ[0] B ≫ c _ v₀).app (op k) p)) (constFamily F _).ofHom_toHom)).symm
  let ψ : k ⟶ ⦋0⦌ := SimplexCategory.isTerminalZero.from k
  have ha : (SSet.yonedaEquiv.symm v₀).app (op k) p.1 = K.map ψ.op v₀ := by
    have : p.1 = (Δ[0] : SSet.{u}).map ψ.op (SSet.stdSimplex.objEquiv.symm (𝟙 _)) :=
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [this, NatTrans.naturality_apply]
    exact congrArg (K.map ψ.op) (SSet.yonedaEquiv.apply_symm_apply v₀)
  refine (Family.ofHom_congr _ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Family.toHom_proj _))) h₁ k p).trans ?_
  refine (congrArg ((F.map _).app (op k)) ((Family.ofHom_comp (constantsFamily b c hc).toHom
    (Family.toHom_proj _) (SSet.yonedaEquiv.symm v₀ ▷ B) k p).trans
      (congrArg (fun φ : Family _ F => φ.val k ((SSet.yonedaEquiv.symm v₀ ▷ B).app (op k) p))
        (constantsFamily b c hc).ofHom_toHom))).trans ?_
  change (F.map _).app (op k) ((c k ((SSet.yonedaEquiv.symm v₀).app (op k) p.1)).app (op k) p.2) =
    (c _ v₀).app (op k) p.2
  rw [← constants_congr b c ha.symm, ← hc ψ v₀, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine (map_map_apply F _ _ _).trans (congrArg (fun f => (F.map f).app (op k) _) ?_)
  have hmap : (chainAt b v₀).map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last k.len)))) =
      eqToHom (congrArg (chainAt b v₀).obj
        (Subsingleton.elim (α := Fin 1) _ _)) := by
    rw [show homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last k.len))) =
      eqToHom (Fin.ext (by have := (ψ.toOrderHom (Fin.last k.len)).2; simp at this ⊢)) from
        Subsingleton.elim _ _, eqToHom_map]
  unfold lastTransition
  rw [hmap, eqToHom_trans]
  exact eqToHom_trans _ _

/-- **Constants which are an isomorphism at an initial vertex are a weak equivalence.** -/
theorem isWeakEquivalence_constantsOn_of_vertex (hF : ∀ i, KanComplex (F.obj i))
    (hv : leftAnodyne (SSet.yonedaEquiv.symm v₀)) [IsIso (c _ v₀)] :
    HigherCat.IsWeakEquivalence (constantsOn b c hc) := by
  have : Mono (SSet.yonedaEquiv.symm v₀) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have := isIso_pointConstants F (lastObj b v₀)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    ((leftFibrations_proj F hF).isWeakEquivalence_precomp _ hv (vertex_comp b v₀)) ?_
  rw [constantsOn_precomp_vertex b c hc v₀]
  exact HigherCat.isWeakEquivalence_of_isIso _

end InfinityCat.RelativeNerve

end
