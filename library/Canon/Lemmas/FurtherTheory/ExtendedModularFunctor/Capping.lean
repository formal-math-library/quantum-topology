/-
Capping the hole of the torus of an S-move in an extended modular functor.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.ClosedTorus
import Canon.Lemmas.FurtherTheory.SMoveTorus.MoveHole
import Canon.Lemmas.TensorCat.FusionRules
import Canon.TensorCat.ExtendedModularFunctor

/-!
# Capping the hole of the torus

When the hole of the torus carries the unit label, a disc may be glued in.  By the gluing and the
union axioms of an extended modular functor the space of the torus with the hole then lies in that
of the torus without a hole, compatibly with homeomorphisms.  So homeomorphisms which are isotopic
in the closed torus act alike, and the square of the S-move acts as the half turn.

## Main definitions

* `FurtherTheory.SMoveTorus.ofHomeo`: the morphism of a homeomorphism which keeps every circle.

## Main results

* `FurtherTheory.SMoveTorus.map_eq_of_sameClass`: isotopic in the closed torus, they act alike.
* `FurtherTheory.SMoveTorus.map_sMorphism_sMorphism`: the square of the S-move.
-/

open CategoryTheory MonoidalCategory Set Function Metric Topology AlgebraicTopology
open scoped Manifold unitInterval TensorProduct DirectSum
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor TensorCat
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- The morphism of a homeomorphism which keeps every circle. -/
def ofHomeo {S : ParametrizedSurface} {h : S.surface.carrier ≃ₜ S.surface.carrier}
    (hh : IsDiscHomeo (_root_.Equiv.refl S.index) h) (n : ℤ) : Morphism S S :=
  ⟨_root_.Equiv.refl _, Quot.mk _ ⟨h, hh⟩, n⟩

theorem ofHomeo_rep {S : ParametrizedSurface} {h : S.surface.carrier ≃ₜ S.surface.carrier}
    (hh : IsDiscHomeo (_root_.Equiv.refl S.index) h) (n : ℤ) :
    (ofHomeo hh n).IsRepresentedBy h :=
  ⟨hh, rfl⟩

/-- The closed torus with a round hole. -/
abbrev holedTorus : ParametrizedSurface :=
  TorusPlug.holed (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)

/-- The torus with a hole next to the capped disc that plugs it. -/
abbrev pluggedPair : ParametrizedSurface :=
  TorusPlug.pair (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)

/-- It is the disjoint union. -/
def pluggedUnion : Union holedTorus TorusPlug.capped pluggedPair where
  homeo := Homeomorph.refl _
  preserves := Manifold.Orientation.homeomorphPreserves_id _
  indexEquiv := _root_.Equiv.refl _
  disc_inl _ _ _ := rfl
  disc_inr _ _ _ := rfl
  lagrangian_eq := by
    have e : singularCohomologyB.map ℝ ℝ 1
        ((Homeomorph.refl _ : pluggedPair.surface.carrier ≃ₜ pluggedPair.surface.carrier) :
          C(pluggedPair.surface.carrier, pluggedPair.surface.carrier)) = LinearMap.id :=
      singularCohomologyB.map_id ..
    exact ((congrArg (Submodule.map · pluggedPair.lagrangian) e).trans (Submodule.map_id _)).symm

/-- A homeomorphism of the holed torus, the identity on the plug. -/
theorem isDiscHomeo_pluggedPair {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) h) :
    IsDiscHomeo (S := pluggedPair) (T := pluggedPair) (_root_.Equiv.refl _)
      (h.sumCongr (Homeomorph.refl _)) := by
  refine ⟨hh.1.sumCongr (Manifold.Orientation.homeomorphPreserves_id _), ?_⟩
  rintro (i | i) z hz
  · exact congrArg Sum.inl (hh.2 i z hz)
  · rfl

/-- It descends to the closed torus. -/
theorem apply_plug {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) h)
    {x : pluggedPair.surface.carrier} (hx : x ∈ pluggedPair.body) :
    h (TorusPlug.plug _ (windingClassOne_ne_zero ℝ) x) =
      TorusPlug.plug _ (windingClassOne_ne_zero ℝ) (h.sumCongr (Homeomorph.refl _) x) := by
  rcases x with q | p
  · rfl
  · obtain ⟨z, hz, -, e⟩ := TorusPlug.exists_coord _ (windingClassOne_ne_zero ℝ)
      ((TorusPlug.mem_body_inr _ (windingClassOne_ne_zero ℝ) p).1 hx)
    refine (congrArg h e).trans ((hh.2 () z (mem_closedBall_zero_iff.2 hz)).trans ?_)
    exact e.symm

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] in
/-- The morphism of an equality of labels that holds by definition does nothing. -/
theorem map_eqToHom_self {ι : Type} (F : (ι → C) ⥤ FGModuleCat.{0} ℂ) {l : ι → C} (h : l = l)
    (x : F.obj l) : F.map (eqToHom h) x = x := by
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- On the pair the two homeomorphisms act alike. -/
theorem map_pluggedPair_eq
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ))
    {h k : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) h)
    (hk : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) k)
    (hhk : SameClass h k) (n : ℤ) (i : SimpleClass C) (l : closedTorus.index → C)
    (z : (τ.space pluggedPair).obj (G.labels i.out (i.out)ᘁ l)) :
    τ.map (ofHomeo (isDiscHomeo_pluggedPair hh) n) (G.labels i.out (i.out)ᘁ l) z =
      τ.map (ofHomeo (isDiscHomeo_pluggedPair hk) n) (G.labels i.out (i.out)ᘁ l) z := by
  classical
  obtain ⟨⟨p, c, m⟩, h1, h2⟩ := hhk
  obtain rfl : p = _root_.Equiv.refl _ := _root_.Equiv.ext fun i => i.elim
  obtain ⟨y, rfl⟩ : ∃ y, τ.glueIso G l y i = z :=
    ⟨(τ.glueIso G l).symm (DirectSum.lof ℂ _ _ i z), by
      rw [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]⟩
  have key : ∀ {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
      (hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) h)
      (hg : Morphism.IsRepresentedBy (S := closedTorus) (T := closedTorus)
        ⟨_root_.Equiv.refl _, c, m⟩ h),
      τ.glueIso G l (τ.map (S := closedTorus) (T := closedTorus)
        ⟨_root_.Equiv.refl _, c, n⟩ l y) i =
        τ.map (ofHomeo (isDiscHomeo_pluggedPair hh) n) (G.labels i.out (i.out)ᘁ l)
          (τ.glueIso G l y i) := by
    intro h hh hg
    have e := τ.glueIso_map G G (ofHomeo (isDiscHomeo_pluggedPair hh) n)
      ⟨_root_.Equiv.refl _, c, n⟩ (h.sumCongr (Homeomorph.refl _)) h (ofHomeo_rep _ _) hg
      (fun x hx => by rw [hG]; exact apply_plug hh hx) rfl rfl (fun j => j.elim) rfl l i rfl y
    exact e.trans (congrArg _ (map_eqToHom_self _ _ _))
  rw [← key hh h1, ← key hk h2]

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- The labels of the pair, in two ways. -/
theorem labels_pluggedPair (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus) (X Y : C)
    (l : closedTorus.index → C) :
    pluggedUnion.labels (fun _ => X) (fun _ => Y) = G.labels X Y l := by
  funext j
  rcases j with j | j <;> simp [Gluing.labels, Gluing.labelsAt, Union.labels, pluggedUnion]

/-- A vector is cancelled from a tensor product. -/
theorem eq_of_tmul_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {x y : V} {w : W} (hw : w ≠ 0) (h : x ⊗ₜ[ℂ] w = y ⊗ₜ[ℂ] w) : x = y := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ W, φ w ≠ 0 := by
    by_contra! hc
    exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ w).1 hc)
  have e := congrArg ((TensorProduct.rid ℂ V).toLinearMap ∘ₗ φ.lTensor V) h
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul] at e
  exact smul_right_injective V hφ e

/-- With a simple label on the hole that the plug admits, the two homeomorphisms act alike. -/
theorem map_holedTorus_eq_of_ne_zero
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ))
    {h k : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) h)
    (hk : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) k)
    (hhk : SameClass h k) (n : ℤ) (i : SimpleClass C)
    {d : (τ.space TorusPlug.capped).obj fun _ => (i.out)ᘁ} (hd : d ≠ 0)
    (x : (τ.space holedTorus).obj fun _ => i.out) :
    τ.map (ofHomeo hh n) (fun _ => i.out) x = τ.map (ofHomeo hk n) (fun _ => i.out) x := by
  have key : ∀ {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
      (hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) h),
      τ.unionIso pluggedUnion (fun _ => i.out) (fun _ => (i.out)ᘁ)
        (τ.map (ofHomeo (isDiscHomeo_pluggedPair hh) n) _
          ((τ.unionIso pluggedUnion (fun _ => i.out) fun _ => (i.out)ᘁ).symm (x ⊗ₜ[ℂ] d))) =
        τ.map (ofHomeo hh n) (fun _ => i.out) x ⊗ₜ[ℂ] d := by
    intro h hh
    have e := τ.unionIso_map pluggedUnion pluggedUnion (ofHomeo hh n) (Morphism.id _)
      (ofHomeo (isDiscHomeo_pluggedPair hh) n) h (Homeomorph.refl _)
      (h.sumCongr (Homeomorph.refl _)) (ofHomeo_rep _ _) ⟨isDiscHomeo_refl, rfl⟩ (ofHomeo_rep _ _)
      (fun _ => rfl) (by rintro (i | i) <;> rfl) (add_zero n).symm (fun _ => i.out)
      (fun _ => (i.out)ᘁ) rfl
      ((τ.unionIso pluggedUnion (fun _ => i.out) fun _ => (i.out)ᘁ).symm (x ⊗ₜ[ℂ] d))
    refine (congrArg (fun w => τ.unionIso pluggedUnion _ _
      (τ.map (ofHomeo (isDiscHomeo_pluggedPair hh) n) _ w))
        (map_eqToHom_self (τ.space pluggedPair) rfl _)).symm.trans (e.trans ?_)
    refine ((congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans ?_)
    refine (TensorProduct.map_tmul _ _ _ _).trans ?_
    exact congrArg (τ.map (ofHomeo hh n) (fun _ => i.out) x ⊗ₜ[ℂ] ·)
      (τ.map_id TorusPlug.capped (fun _ => (i.out)ᘁ) d)
  have hL : ∀ (L : pluggedPair.index → C), L = G.labels i.out (i.out)ᘁ Empty.elim →
      ∀ z : (τ.space pluggedPair).obj L,
      τ.map (ofHomeo (isDiscHomeo_pluggedPair hh) n) L z =
        τ.map (ofHomeo (isDiscHomeo_pluggedPair hk) n) L z := by
    rintro _ rfl z
    exact map_pluggedPair_eq τ G hG hh hk hhk n i _ z
  refine eq_of_tmul_eq hd ?_
  rw [← key hh, ← key hk]
  exact congrArg _ (hL _ (labels_pluggedPair G _ _ _) _)

/-- The capped disc is the standard sphere with one hole, with doubled coordinate. -/
def cappedStandard : StandardSphere TorusPlug.capped 1 where
  order := finOneEquiv
  model := (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).onePointCongr.trans StereoSphere.model
  preserves z := ((StereoSphere.preservesOrientationAt_model (2 * z)).comp_right
    ((BordismPresentation.GenusZero.isOrientationPreservingAt_affine two_ne_zero 0 z).congr
      (Filter.Eventually.of_forall fun w => add_zero (2 * w)))).congr
        (Filter.Eventually.of_forall fun _ => rfl)
  disc_eq k w _ := by
    fin_cases k
    refine congrArg (fun u : ℂ => StereoSphere.model (u : OnePoint ℂ)) ?_
    show w = 2 * (2 * ((0 : ℕ) : ℂ) + w / 2)
    push_cast
    ring

/-- The plug admits the dual of the unit. -/
theorem exists_capped_ne_zero [IsFusion ℂ C] :
    ∃ d : (τ.space TorusPlug.capped).obj fun _ => ((SimpleClass.unit ℂ C).out)ᘁ, d ≠ 0 := by
  have := IsFusion.simple_unit ℂ C
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  let p : ExactPairing (SimpleClass.unit ℂ C).out (𝟙_ C) := exactPairingCongrLeft e
  let q : ExactPairing (SimpleClass.unit ℂ C).out ((SimpleClass.unit ℂ C).out)ᘁ := inferInstance
  let e' : 𝟙_ C ≅ tensorWord [((SimpleClass.unit ℂ C).out)ᘁ] := rightDualIso p q ≪≫ (ρ_ _).symm
  have hs : [((SimpleClass.unit ℂ C).out)ᘁ] =
      List.ofFn fun _ : Fin 1 => ((SimpleClass.unit ℂ C).out)ᘁ := by simp
  refine ⟨(τ.sphereIso cappedStandard _).symm (e'.hom ≫ eqToHom (congrArg tensorWord hs)),
    (LinearEquiv.map_ne_zero_iff _).2 fun h => ?_⟩
  have h2 := (cancel_mono (eqToHom (congrArg tensorWord hs))).1 (h.trans Limits.zero_comp.symm)
  exact id_nonzero (𝟙_ C) (by rw [← e'.hom_inv_id, h2, Limits.zero_comp])

/-- **Without label on the hole two homeomorphisms which represent one morphism of the closed
torus act alike.** -/
theorem map_holedTorus_eq [IsFusion ℂ C]
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ))
    {h k : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) h)
    (hk : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _) k)
    (hhk : SameClass h k) (n : ℤ) (x : (τ.space holedTorus).obj fun _ => 𝟙_ C) :
    τ.map (ofHomeo hh n) (fun _ => 𝟙_ C) x = τ.map (ofHomeo hk n) (fun _ => 𝟙_ C) x := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  obtain ⟨d, hd⟩ := exists_capped_ne_zero τ
  let η : (fun _ : holedTorus.index => (SimpleClass.unit ℂ C).out) ≅ fun _ => 𝟙_ C :=
    Pi.isoMk fun _ => e
  obtain ⟨y, rfl⟩ := (FGModuleCat.isoToLinearEquiv ((τ.space holedTorus).mapIso η)).surjective x
  refine (τ.map_natural (ofHomeo hh n) η.hom y).trans (Eq.trans ?_
    (τ.map_natural (ofHomeo hk n) η.hom y).symm)
  exact congrArg _ (map_holedTorus_eq_of_ne_zero τ G hG hh hk hhk n _ hd y)

/-- **Without label on the hole of the torus of an S-move, two homeomorphisms which represent one
morphism of the closed torus act alike.** -/
theorem map_eq_of_sameClass [IsFusion ℂ C]
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ))
    {f g : Morphism oneHoled oneHoled} {h k : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hf : f.IsRepresentedBy h) (hg : g.IsRepresentedBy k) (hfg : f.weight = g.weight)
    (hhk : SameClass h k) (x : (τ.space oneHoled).obj fun _ => 𝟙_ C) :
    τ.map f (fun _ => 𝟙_ C) x = τ.map g (fun _ => 𝟙_ C) x := by
  obtain ⟨e, he, hd⟩ := exists_moveHole
  have hE : IsDiscHomeo (S := oneHoled) (T := holedTorus) (_root_.Equiv.refl _) e :=
    ⟨he, fun _ w hw => hd w (mem_closedBall_zero_iff.1 hw)⟩
  let E : Morphism oneHoled holedTorus := ⟨_root_.Equiv.refl _, Quot.mk _ ⟨e, hE⟩, 0⟩
  have hEr : E.IsRepresentedBy e := ⟨hE, rfl⟩
  have key : ∀ {f : Morphism oneHoled oneHoled} {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
      (hf : f.IsRepresentedBy h), ∃ hh : IsDiscHomeo (S := holedTorus) (T := holedTorus)
        (_root_.Equiv.refl _) ((e.symm.trans h).trans e),
        E.comp (f.comp (ParametrizedMorphism.inverse E)) =
          ofHomeo hh (E.comp (f.comp (ParametrizedMorphism.inverse E))).weight := by
    intro f h hf
    have hr := ParametrizedMorphism.comp_rep hEr
      (ParametrizedMorphism.comp_rep hf (ParametrizedMorphism.inverse_rep hEr))
    have hp : (E.comp (f.comp (ParametrizedMorphism.inverse E))).perm = _root_.Equiv.refl _ :=
      Subsingleton.elim _ _
    obtain ⟨hr1, hr2⟩ := hr
    have hh : IsDiscHomeo (S := holedTorus) (T := holedTorus) (_root_.Equiv.refl _)
      ((e.symm.trans h).trans e) := hp ▸ hr1
    exact ⟨hh, ParametrizedMorphism.eq_of_rep hp ⟨hr1, hr2⟩ (ofHomeo_rep hh _) rfl⟩
  obtain ⟨hh, ef⟩ := key hf
  obtain ⟨hk, eg⟩ := key hg
  have hpush : ∀ L, f.push L = g.push L := fun L =>
    (ParametrizedMorphism.push_eq_comap hf L).trans ((hhk.comap_eq L).trans
      (ParametrizedMorphism.push_eq_comap hg L).symm)
  have hw : (E.comp (f.comp (ParametrizedMorphism.inverse E))).weight =
      (E.comp (g.comp (ParametrizedMorphism.inverse E))).weight := by
    simp only [ParametrizedMorphism.comp_weight, ParametrizedMorphism.comp_push, hpush, hfg]
  obtain ⟨y, rfl⟩ := (τ.map (ParametrizedMorphism.inverse E) fun _ => 𝟙_ C).surjective x
  refine (τ.map E fun _ => 𝟙_ C).injective ?_
  have hc : ∀ f : Morphism oneHoled oneHoled,
      τ.map (E.comp (f.comp (ParametrizedMorphism.inverse E))) (fun _ => 𝟙_ C) y =
        τ.map E (fun _ => 𝟙_ C) (τ.map f (fun _ => 𝟙_ C)
          (τ.map (ParametrizedMorphism.inverse E) (fun _ => 𝟙_ C) y)) := fun f =>
    (τ.map_comp E (f.comp (ParametrizedMorphism.inverse E)) (fun _ => 𝟙_ C) y).trans
      (congrArg _ (τ.map_comp f (ParametrizedMorphism.inverse E) (fun _ => 𝟙_ C) y))
  refine (hc f).symm.trans (Eq.trans ?_ (hc g))
  have he' := sameClass_refl he
  have hm := map_holedTorus_eq τ G hG hh hk ((he'.inv.comp hhk).comp he')
    (E.comp (f.comp (ParametrizedMorphism.inverse E))).weight y
  let Φ : Morphism holedTorus holedTorus → (τ.space holedTorus).obj fun _ => 𝟙_ C := fun F =>
    τ.map F (fun _ => 𝟙_ C) y
  exact (congrArg Φ ef).trans (hm.trans (hw ▸ (congrArg Φ eg).symm))

/-- **The square of the S-move acts as the half turn**, without label on the hole. -/
theorem map_sMorphism_sMorphism [IsFusion ℂ C]
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ))
    {g : Morphism oneHoled oneHoled} (hg : g.IsRepresentedBy halfTurn) (hw : g.weight = 0)
    (x : (τ.space oneHoled).obj fun _ => 𝟙_ C) :
    τ.map sMorphism (fun _ => 𝟙_ C) (τ.map sMorphism (fun _ => 𝟙_ C) x) =
      τ.map g (fun _ => 𝟙_ C) x :=
  (τ.map_comp sMorphism sMorphism (fun _ => 𝟙_ C) x).symm.trans
    (map_eq_of_sameClass τ G hG (ParametrizedMorphism.comp_rep sMorphism_isRepresentedBy
      sMorphism_isRepresentedBy) hg (weight_comp_sMorphism.trans hw.symm) sameClass_sMap_sMap x)

end FurtherTheory.SMoveTorus

end
