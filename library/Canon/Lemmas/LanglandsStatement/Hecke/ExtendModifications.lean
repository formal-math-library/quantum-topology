import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.SquareRestriction
import Canon.Lemmas.LanglandsStatement.Hecke.GlueExists

/-!
# Modifications of torsors extend from a completion

Let an open `U` of `Y` and a map `D ⟶ Y` cover `Y`, with gluing charts for a smaller open.  Then a
modification over `U ×_Y D` of the inverse image on `D` of a torsor on `Y` is that of one
modification over `U`.

## Main result

* `BeilinsonDrinfeldGrassmannian.HasGlueCharts.extendsModifications`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

namespace AlgebraicGeometry.SchemeTorsor.MapOver

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U U₁ U₂ V : Over B} {f : U ⟶ Y}
  {f₁ : U₁ ⟶ U} {f₂ : U₂ ⟶ U} {g₁ : V ⟶ U₁} {g₂ : V ⟶ U₂} {P : SchemeTorsor G Y}
  {Q : SchemeTorsor G U} {Q₁ : SchemeTorsor G U₁} {Q₂ : SchemeTorsor G U₂} {R : SchemeTorsor G V}

/-- A square of maps of torsors commutes when it does after a further map. -/
theorem comp_eq_comp (t : MapOver f Q P) {a₁ : MapOver g₁ R Q₁} {b₁ : MapOver f₁ Q₁ Q}
    {a₂ : MapOver g₂ R Q₂} {b₂ : MapOver f₂ Q₂ Q} (w : g₁ ≫ f₁ = g₂ ≫ f₂)
    (h : a₁.hom ≫ b₁.hom ≫ t.hom = a₂.hom ≫ b₂.hom ≫ t.hom) :
    a₁.hom ≫ b₁.hom = a₂.hom ≫ b₂.hom :=
  congrArg MapOver.hom (t.hom_ext_of_comp (m := a₁.compOver b₁ w) (m' := a₂.compOver b₂ rfl)
    ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)))

end AlgebraicGeometry.SchemeTorsor.MapOver

namespace BeilinsonDrinfeldGrassmannian

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y D U V U' : Over (Spec (CommRingCat.of k))} {o : U ⟶ Y} {w : V ⟶ D} {g : D ⟶ Y} {h : V ⟶ U}
  {j : U' ⟶ U}

/-- Isomorphisms of torsors that agree on an open with gluing charts agree. -/
theorem HasGlueCharts.iso_ext (hc : HasGlueCharts o g)
    {P P₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {a a' : P ≅ P₁}
    {T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) U} (t : MapOver o T P)
    (ha : t.hom ≫ a.hom.hom = t.hom ≫ a'.hom.hom) : a = a' := by
  have := P.flat
  refine Iso.ext (SchemeTorsor.Hom.ext (hc.torsor_hom_ext P₁ P.proj a.hom.hom_proj a'.hom.hom_proj
    fun s r hr => ?_))
  rw [← t.isPullback.lift_fst s r hr, Category.assoc, Category.assoc, ha]

/-- **Modifications extend along a square with gluing charts.** -/
theorem HasGlueCharts.extendsModifications (hc : HasGlueCharts (j ≫ o) g) (hp : HasGlueCharts j h)
    (hs : IsPullback h w o g)
    (hg : CanGlue ((Spec (.of H)).asOver (Spec (.of k))) (j ≫ o) g) :
    ExtendsModifications hs.w ((Spec (.of H)).asOver (Spec (.of k))) where
  iso_ext {P P'} a a' ha := by
    let r : MapOver j (P.pullback (j ≫ o)) (P.pullback o) :=
      (MapOver.ofPullback P o).lift (.ofPullback P (j ≫ o)) j rfl
    refine hc.iso_ext (r.comp (.ofPullback P o)) ?_
    have key : ∀ b : P ≅ P', (r.hom ≫ P.pullbackFst o) ≫ b.hom.hom =
        r.hom ≫ (pullbackMapIso o b).hom.hom ≫ P'.pullbackFst o := fun b => by
      rw [Category.assoc]
      exact congrArg (r.hom ≫ ·) (pullbackMap_fst b.hom).symm
    exact (key a).trans (ha ▸ (key a').symm)
  exists_torsor P Q α := by
    let e := hs.w
    let h' := Limits.pullback.fst j h
    let w' := Limits.pullback.snd j h
    have hV : IsPullback h' w' j h := .of_hasPullback j h
    have hD := hV.paste_vert hs
    let T := (P.pullback g).pullback w
    let m : MapOver w' (T.pullback w') T := .ofPullback T w'
    let tP : MapOver (w ≫ g) T P := (MapOver.ofPullback _ w).comp (.ofPullback P g)
    let eP : MapOver h' (T.pullback w') (P.pullback (j ≫ o)) :=
      (MapOver.ofPullback P (j ≫ o)).lift (m.comp tP) h' (by rw [hD.w, Category.assoc])
    have heP : eP.hom ≫ P.pullbackFst (j ≫ o) = m.hom ≫ tP.hom := MapOver.lift_hom_fst _ _ _ _
    let tQ : MapOver w T Q := (MapOver.ofIso α).compOver (.ofPullback Q w) (Category.id_comp w)
    obtain ⟨N, a, b, hab⟩ := hg hD eP (m.comp tQ)
    let a₁ : MapOver j (P.pullback (j ≫ o)) (P.pullback o) :=
      (MapOver.ofPullback P o).lift (.ofPullback P (j ≫ o)) j rfl
    have ha₁ : a₁.hom ≫ P.pullbackFst o = P.pullbackFst (j ≫ o) := MapOver.lift_hom_fst _ _ _ _
    let a₂ : MapOver j (P.pullback (j ≫ o)) (N.pullback o) := (MapOver.ofPullback N o).lift a j rfl
    have ha₂ : a₂.hom ≫ N.pullbackFst o = a.hom := MapOver.lift_hom_fst _ _ _ _
    let b₂ : MapOver h T (N.pullback o) := (MapOver.ofPullback N o).lift (tQ.comp b) h e
    have hb₂ : b₂.hom ≫ N.pullbackFst o = tQ.hom ≫ b.hom := MapOver.lift_hom_fst _ _ _ _
    have hsP : (squareMap e P).hom ≫ P.pullbackFst o = tP.hom := MapOver.restrict_hom_fst _ _ _
    obtain ⟨φ, hφa, hφb⟩ := hp.exists_hom hV eP m a₁ (squareMap e P)
      ((MapOver.ofPullback P o).comp_eq_comp hV.w
        ((congrArg (eP.hom ≫ ·) ha₁).trans (heP.trans (congrArg (m.hom ≫ ·) hsP).symm))) a₂ b₂
      ((MapOver.ofPullback N o).comp_eq_comp hV.w
        ((congrArg (eP.hom ≫ ·) ha₂).trans (hab.trans ((Category.assoc _ _ _).trans
          (congrArg (m.hom ≫ ·) hb₂).symm))))
    let c : (P.pullback g).pullback w ≅ (N.pullback g).pullback w :=
      α ≪≫ pullbackMapIso w b.toPullback
    have hc : c.hom.hom ≫ (squareMap e N).hom = b₂.hom :=
      congrArg MapOver.hom ((MapOver.ofPullback N o).hom_ext_of_comp
        (m := (MapOver.ofIso c).compOver (squareMap e N) (Category.id_comp h)) (m' := b₂) (by
          have h₁ : (squareMap e N).hom ≫ N.pullbackFst o =
            (N.pullback g).pullbackFst w ≫ N.pullbackFst g := MapOver.restrict_hom_fst _ _ _
          have h₂ : (pullbackMapIso w b.toPullback).hom.hom ≫ (N.pullback g).pullbackFst w =
            Q.pullbackFst w ≫ b.toPullback.hom.hom := pullbackMap_fst b.toPullback.hom
          have h₃ : b.toPullback.hom.hom ≫ N.pullbackFst g = b.hom := isoPullback_hom_fst _ _ _
          change ((α.hom.hom ≫ (pullbackMapIso w b.toPullback).hom.hom) ≫ _) ≫ N.pullbackFst o =
            b₂.hom ≫ N.pullbackFst o
          rw [hb₂, Category.assoc, h₁, Category.assoc,
            ← Category.assoc (pullbackMapIso w _).hom.hom, h₂, Category.assoc, h₃]
          exact (Category.assoc _ _ _).symm))
    refine ⟨N, asIso φ, b.toPullback.symm, ?_⟩
    rw [restrictIsoAlong_eq e (α := c) (hc.trans hφb.symm), pullbackMapIso, Functor.mapIso_symm]
    exact (Iso.trans_assoc _ _ _).trans ((congrArg (α ≪≫ ·) (Iso.self_symm_id _)).trans
      (Iso.trans_refl α))
  exists_iso {P P₁ P' P₁'} β β' a f hβ := by
    let e := hs.w
    let h' := Limits.pullback.fst j h
    let w' := Limits.pullback.snd j h
    have hV : IsPullback h' w' j h := .of_hasPullback j h
    have hD := hV.paste_vert hs
    let aₛ : MapOver (j ≫ o) (P₁.pullback (j ≫ o)) P₁ := .ofPullback P₁ (j ≫ o)
    let eP : MapOver h' ((P₁.pullback (j ≫ o)).pullback h') (P₁.pullback (j ≫ o)) :=
      .ofPullback _ h'
    let eQ : MapOver (w' ≫ w) ((P₁.pullback (j ≫ o)).pullback h') (P₁.pullback g) :=
      (MapOver.ofPullback P₁ g).lift (eP.comp aₛ) (w' ≫ w) hD.w.symm
    let r : MapOver j (P₁.pullback (j ≫ o)) (P₁.pullback o) :=
      (MapOver.ofPullback P₁ o).lift aₛ j rfl
    let γ : P₁.pullback o ≅ P₁'.pullback o := β.symm ≪≫ pullbackMapIso o a ≪≫ β'
    let a₂ : MapOver (j ≫ o) (P₁.pullback (j ≫ o)) P₁' :=
      (r.compOver (MapOver.ofIso γ) (Category.comp_id j)).comp (.ofPullback P₁' o)
    let b₂ : MapOver g (P₁.pullback g) P₁' :=
      (MapOver.ofIso f).compOver (.ofPullback P₁' g) (Category.id_comp g)
    have heQ : eQ.hom ≫ P₁.pullbackFst g = eP.hom ≫ aₛ.hom :=
      MapOver.lift_hom_fst (MapOver.ofPullback P₁ g) (eP.comp aₛ) _ _
    have hr : r.hom ≫ P₁.pullbackFst o = aₛ.hom := MapOver.lift_hom_fst _ _ _ _
    have hf : (pullbackMapIso w f).hom.hom ≫ (squareMap e P₁').hom =
        (squareMap e P₁).hom ≫ γ.hom.hom := by
      have : IsIso (restrictIsoAlong e β).hom.hom := isIso_hom _
      have h₁ : (restrictIsoAlong e β).hom.hom ≫ (pullbackMapIso w f).hom.hom =
          (pullbackMapIso w (pullbackMapIso g a)).hom.hom ≫ (restrictIsoAlong e β').hom.hom :=
        congrArg (fun i => i.hom.hom) hβ
      have h₂ : β.hom.hom ≫ γ.hom.hom = (pullbackMapIso o a).hom.hom ≫ β'.hom.hom :=
        congrArg (fun i => i.hom.hom) (Iso.self_symm_id_assoc β (pullbackMapIso o a ≪≫ β'))
      rw [← cancel_epi (restrictIsoAlong e β).hom.hom, ← Category.assoc, h₁, Category.assoc,
        restrictIsoAlong_squareMap, ← Category.assoc, pullbackMapIso_squareMap, Category.assoc,
        ← h₂, ← Category.assoc (restrictIsoAlong e β).hom.hom, restrictIsoAlong_squareMap,
        Category.assoc]
    let s : MapOver w' ((P₁.pullback (j ≫ o)).pullback h') ((P₁.pullback g).pullback w) :=
      (MapOver.ofPullback _ w).lift eQ w' rfl
    have hs : s.hom ≫ (P₁.pullback g).pullbackFst w = eQ.hom := MapOver.lift_hom_fst _ _ _ _
    have hsq := fun P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y =>
      (MapOver.restrict_hom_fst (MapOver.ofPullback P g) h e :
        (squareMap e P).hom ≫ P.pullbackFst o = (P.pullback g).pullbackFst w ≫ P.pullbackFst g)
    have hs' : s.hom ≫ (squareMap e P₁).hom = eP.hom ≫ r.hom :=
      (MapOver.ofPullback P₁ o).comp_eq_comp hV.w.symm ((congrArg (s.hom ≫ ·) (hsq P₁)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P₁.pullbackFst g) hs).trans
          (heQ.trans (congrArg (eP.hom ≫ ·) hr).symm))))
    have hfw : (pullbackMapIso w f).hom.hom ≫ (P₁'.pullback g).pullbackFst w =
        (P₁.pullback g).pullbackFst w ≫ f.hom.hom := pullbackMap_fst f.hom
    obtain ⟨φ, hφa, hφb⟩ := hc.exists_hom hD eP eQ aₛ (.ofPullback P₁ g) heQ.symm a₂ b₂ (by
      have h₁ := congrArg (· ≫ P₁'.pullbackFst g) hfw
      have h₂ := congrArg (· ≫ P₁'.pullbackFst o) hf
      simp only [Category.assoc] at h₁ h₂
      change eP.hom ≫ (r.hom ≫ γ.hom.hom) ≫ P₁'.pullbackFst o =
        eQ.hom ≫ f.hom.hom ≫ P₁'.pullbackFst g
      rw [← hs, Category.assoc, Category.assoc, ← h₁, ← Category.assoc eP.hom, ← hs',
        Category.assoc, ← h₂]
      exact congrArg (fun z => s.hom ≫ (pullbackMapIso w f).hom.hom ≫ z) (hsq P₁'))
    have hφ : (pullbackMapIso o (asIso φ)).hom.hom ≫ P₁'.pullbackFst o =
        P₁.pullbackFst o ≫ φ.hom := pullbackMap_fst φ
    have hγ : pullbackMapIso o (asIso φ) = γ := hp.iso_ext r
      ((MapOver.ofPullback P₁' o).comp_eq_comp (a₁ := r)
        (b₁ := MapOver.ofIso (pullbackMapIso o (asIso φ))) (a₂ := r) (b₂ := MapOver.ofIso γ) rfl (by
          change r.hom ≫ (pullbackMapIso o (asIso φ)).hom.hom ≫ P₁'.pullbackFst o =
            r.hom ≫ γ.hom.hom ≫ P₁'.pullbackFst o
          rw [hφ, ← Category.assoc, hr, hφa]
          exact Category.assoc _ _ _))
    refine ⟨asIso φ, ?_, ?_⟩
    · rw [hγ]
      exact Iso.self_symm_id_assoc β _
    · exact Iso.ext (SchemeTorsor.Hom.ext ((P₁'.isPullback_pullbackFst g).hom_ext
        ((pullbackMap_fst φ).trans hφb) ((Hom.hom_proj _).trans (Hom.hom_proj _).symm)))

end BeilinsonDrinfeldGrassmannian

end
