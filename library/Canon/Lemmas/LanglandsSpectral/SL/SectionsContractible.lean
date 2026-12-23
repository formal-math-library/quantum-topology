import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.LanglandsSpectral.SL.SectionsFullyFaithful
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Sections over a mapping simplex are contractible when those over the terms are

Let `P` be a diagram with a map `h` from its mapping simplex to `Y` given by legs, and `p` a map
to `Y`.  If the boundaries of simplices of sections of `p` over each term extend, so do those of
sections over the mapping simplex: the family of the sections over the terms is then a trivial
fibration over the base, and its sections are the sections over the mapping simplex (Lurie,
*Higher topos theory*, Proposition 3.3.3.1).

## Main results

* `LanglandsSpectral.rlp_monomorphisms_restrictionFamily_proj`: the trivial fibration;
* `LanglandsSpectral.exists_extension_mapOver_of_legs`: extension of boundaries.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.Monadicity LanglandsStatement SSet

noncomputable section

namespace LanglandsSpectral

variable {C : Type u} [SmallCategory C]

/-- The opposite of a map with the right lifting property against monomorphisms has it. -/
theorem rlp_monomorphisms_opFunctor_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (opFunctor.map f) := by
  intro A B i hi
  have : Mono i := hi
  have : Mono (opFunctor.map i) := opEquivalence.{u}.functor.map_mono i
  exact (opEquivalence.toAdjunction.hasLiftingProperty_iff i f).1
    (hf (opFunctor.map i) (MorphismProperty.monomorphisms.infer_property _))

/-- Boundaries extend in the opposite when they extend. -/
theorem exists_extension_op {X : SSet.{u}}
    (hX : ∀ (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ X), ∃ τ : Δ[n] ⟶ X, ∂Δ[n].ι ≫ τ = σ)
    (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ X.op) : ∃ τ : Δ[n] ⟶ X.op, ∂Δ[n].ι ≫ τ = σ := by
  have := rlp_monomorphisms_opFunctor_map ((trivialFibrations_toUnit_iff_boundary X).2 hX)
    ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)
  have hT : IsTerminal (𝟙_ SSet.{u}).op :=
    (isTerminalTensorUnit (C := SSet.{u})).isTerminalObj opEquivalence.{u}.functor
  have sq : CommSq σ ∂Δ[n].ι (opFunctor.map (toUnit X)) (hT.from _) := ⟨hT.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **A family of contractible values is a trivial fibration over the base.** -/
theorem rlp_monomorphisms_restrictionFamily_proj (D : C ⥤ SSet.{u})
    (hD : ∀ (J : C) (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ D.obj J),
      ∃ τ : Δ[n] ⟶ D.obj J, ∂Δ[n].ι ≫ τ = σ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictionFamily.proj D) := by
  refine rlp_monomorphisms_opFunctor_map ?_
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨l, hl⟩ := exists_extension_op (hD (lastObj τ (topSimplex _))) n
    (pushLast τ _ σ sq.w)
  obtain ⟨L, hL, hLA, -⟩ := exists_extension_of_last τ last_mem_of_notMem_boundary σ sq.w l hl
  exact ⟨⟨⟨L, hLA, hL.trans (Category.id_comp _)⟩⟩⟩

variable {P : Cᵒᵖ ⥤ SSet.{u}} {Y Z : SSet.{u}} (p : Z ⟶ Y) {leg : ∀ J : C, P.obj (op J) ⟶ Y}
  (hleg : ∀ {I J : C} (f : I ⟶ J), P.map f.op ≫ leg I = leg J)

include hleg in
/-- The sections over the legs, with restriction. -/
def sectionsOverLegs : C ⥤ SSet.{u} where
  obj J := mapOver (leg J) p
  map f := mapOver.precomp (P.map f.op) (hleg f) p
  map_id J := mapOver.hom_ext _ _ (by
    change (P.map (𝟙 J).op ▷ _) ≫ mapOver.ev (leg J) p = _
    rw [op_id, P.map_id, MonoidalCategory.id_whiskerRight]
    rfl)
  map_comp f g := mapOver.hom_ext _ _ (by
    change (P.map (f ≫ g).op ▷ _) ≫ mapOver.ev _ p =
      (P.map g.op ▷ _) ≫ (P.map f.op ▷ _) ≫ mapOver.ev _ p
    rw [op_comp, P.map_comp, comp_whiskerRight_assoc])

/-- **Boundaries of sections over a mapping simplex extend when they extend over the legs.** -/
theorem exists_extension_mapOver_of_legs {h : firstVertexSimplex P ⟶ Y}
    (hh : ∀ (k : SimplexCategory) (e : (nerve C).op.obj (op k))
      (x : (P.obj (op (lastOf e))).obj (op k)),
      h.app (op k) (cellEquiv P k ⟨e, x⟩) = (leg (lastOf e)).app (op k) x)
    (hleg : ∀ {I J : C} (f : I ⟶ J), P.map f.op ≫ leg I = leg J)
    (hfill : ∀ (J : C) (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ mapOver (leg J) p),
      ∃ τ : Δ[n] ⟶ mapOver (leg J) p, ∂Δ[n].ι ≫ τ = σ)
    (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ mapOver h p) :
    ∃ τ : Δ[n] ⟶ mapOver h p, ∂Δ[n].ι ≫ τ = σ := by
  let D := sectionsOverLegs p hleg
  let ev : ∀ J : C, P.obj (op J) ⊗ D.obj J ⟶ Z := fun J => mapOver.ev (leg J) p
  have hev : ∀ {I J : C} (f : I ⟶ J),
      P.map f.op ▷ D.obj I ≫ ev I = P.obj (op J) ◁ D.map f ≫ ev J := fun _ => rfl
  have hinj : ∀ (J : C) (k : SimplexCategory) (x y : (D.obj J).obj (op k)),
      P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J =
        P.obj (op J) ◁ SSet.yonedaEquiv.symm y ≫ ev J → x = y :=
    fun J k x y e => SSet.yonedaEquiv.symm.injective (mapOver.hom_ext _ _ e)
  let ψ : firstVertexSimplex P ⊗ (∂Δ[n] : SSet.{u}) ⟶ Z := _ ◁ σ ≫ mapOver.ev h p
  have hψp : ψ ≫ p = fst _ _ ≫ h := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  obtain ⟨g, hg, hgψ⟩ := exists_reading_eq hev hinj ψ fun k a => by
    let l := lift (cellInclusion a.1) (snd _ _ ≫ SSet.yonedaEquiv.symm a.2) ≫ ψ
    have hl : l ≫ p = fst _ _ ≫ leg (lastOf a.1) := by
      rw [Category.assoc, hψp, lift_fst_assoc, cellInclusion_comp hh hleg a]
    refine ⟨SSet.yonedaEquiv (mapOver.curry (leg _) p l hl), ?_⟩
    refine ((congrArg (fun v => P.obj (op (lastOf a.1)) ◁ v ≫ ev (lastOf a.1))
      (SSet.yonedaEquiv.symm_apply_apply (mapOver.curry (leg _) p l hl))).trans
        (mapOver.whiskerLeft_curry_ev _ _ _ _)).symm
  have : Mono ((nerve C).op ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun _ _ e =>
      Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  have := rlp_monomorphisms_restrictionFamily_proj D hfill
    ((nerve C).op ◁ ∂Δ[n].ι) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq g ((nerve C).op ◁ ∂Δ[n].ι) (restrictionFamily.proj D) (fst _ _) :=
    ⟨hg.trans (whiskerLeft_fst _ _).symm⟩
  have hg' : sq.lift ≫ restrictionFamily.proj D = fst _ _ := sq.fac_right
  have hread : reading hev sq.lift hg' ≫ p = fst _ _ ≫ h := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_
    obtain ⟨k⟩ := m
    obtain ⟨⟨e, x⟩, rfl⟩ := (cellEquiv P k).surjective z
    change p.app (op k) ((readingHom hev _).app (op k) (cellEquiv P k ⟨e, x⟩, t)) =
      h.app (op k) (cellEquiv P k ⟨e, x⟩)
    rw [readingHom_app, hh]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (mapOver.ev_comp (leg (lastOf e)) p) (op k))
      ((x, familyValue (familyOfHom sq.lift hg') ((e, t) : ((nerve C).op ⊗ Δ[n]).obj (op k))) :
        (P.obj (op (lastOf e))).obj (op k) × (D.obj (lastOf e)).obj (op k))
  refine ⟨mapOver.curry h p _ hread, mapOver.hom_ext _ _ ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
    ← reading_comp hev ∂Δ[n].ι sq.lift hg'
      (((congrArg (· ≫ _) sq.fac_left).trans hg :))]
  refine Eq.trans ?_ hgψ
  congr 1
  exact sq.fac_left

end LanglandsSpectral

end
