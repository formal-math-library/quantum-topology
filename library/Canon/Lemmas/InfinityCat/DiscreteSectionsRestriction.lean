import Canon.Lemmas.InfinityCat.DiscreteMappingSpace
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.InfinityCat.VertexRestriction

/-!
# Restriction to a vertex of sections with discrete values

Let `q` be a left fibration over `S` whose pullback along `w : B ⟶ S` is fibrewise equivalent to a
discrete left fibration over `B`.  When sections of the discrete fibration along `g : K ⟶ B` are
determined by their value at a vertex, so are the maps over `g ≫ w` into `q`, on components.

## Main results

* `InfinityCat.injective_mapπ₀_restrictVertex_of_discrete`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {S B K X D : SSet.{u}} {q : X ⟶ S} {w : B ⟶ S} {dD : D ⟶ B}
  {e : pullback q w ⟶ D}

/-- **Components of maps into a fibrewise discrete left fibration are determined at a vertex**
when the sections of the discrete model are. -/
theorem injective_mapπ₀_restrictVertex_of_discrete (hq : leftFibrations q)
    (hd : IsDiscreteLeftFibration dD) (he : trivialFibrations e) (hed : e ≫ dD = pullback.snd q w)
    (g : K ⟶ B) (x₀ : K _⦋0⦌) {t : S _⦋0⦌}
    (hx : SSet.const (X := Δ[0]) x₀ ≫ g ≫ w = SSet.const t)
    (hdet : ∀ s s' : K ⟶ D, s ≫ dD = g → s' ≫ dD = g →
      s.app (op ⦋0⦌) x₀ = s'.app (op ⦋0⦌) x₀ → s = s') :
    Function.Injective (SSet.mapπ₀ (mapOver.restrictVertex (g ≫ w) q x₀ hx)) := by
  have sq := IsPullback.of_hasPullback q w
  have hP : leftFibrations (pullback.snd q w) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hq
  have hfib : ∀ v : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map (pullback.snd q w) (SSet.const (X := Δ[0]) (g.app _ v)) dD
        (SSet.const (g.app _ v)) e (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hed.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := fun v => by
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
    refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (f' := pullback.fst (pullback.snd q w) (SSet.const (X := Δ[0]) (g.app _ v)))
      (f := pullback.fst dD (SSet.const (X := Δ[0]) (g.app _ v))) ?_ he
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback dD (SSet.const (X := Δ[0]) (g.app _ v)))
    convert IsPullback.of_hasPullback (pullback.snd q w)
      (SSet.const (X := Δ[0]) (g.app _ v)) using 1
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let Θ : mapOver (g ≫ w) q ⟶ mapOver g dD :=
    (mapOverIsoOfIsPullback sq g).inv ≫ mapOver.postcomp g e hed
  have hΘ : HigherCat.IsWeakEquivalence Θ :=
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      (mapOver.isWeakEquivalence_postcomp_of_fibrewise g hP hd.leftFibrations e hed hfib)
  let b₀ : B _⦋0⦌ := g.app _ x₀
  have hb₀ : SSet.const (X := Δ[0]) b₀ ≫ w = SSet.const t :=
    ((congrArg (· ≫ w) (SSet.const_comp x₀ g).symm).trans (Category.assoc _ _ _)).trans hx
  let F := pullback q (SSet.const (X := Δ[0]) t)
  let r : F ⟶ D :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const (X := Δ[0]) b₀)
      (by rw [Category.assoc, hb₀]; exact pullback.condition) ≫ e
  have hr : r ≫ dD = SSet.const b₀ := by
    rw [Category.assoc, hed, pullback.lift_snd, SSet.comp_const]
  have hrE : ∀ {a a' : F _⦋0⦌}, SSet.π₀.mk a = SSet.π₀.mk a' → r.app _ a = r.app _ a' := by
    intro a a' h
    refine congrArg (SSet.π₀.lift (fun a : F _⦋0⦌ => r.app (op ⦋0⦌) a) fun x y d => ?_) h
    have h' : dD.app _ (r.app _ d.edge) =
        B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b₀ := by
      rw [← NatTrans.comp_app_apply, hr]
      rfl
    have := hd.end_eq_start h'
    rw [vertexOf_app r d.edge 1, vertexOf_app r d.edge 0] at this
    have e₀ : vertexOf d.edge (0 : Fin 2) = x := Eq.trans
      (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => F.map θ.op d.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))
      d.src_eq
    have e₁ : vertexOf d.edge (1 : Fin 2) = y := Eq.trans
      (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => F.map θ.op d.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))
      d.tgt_eq
    rw [e₀, e₁] at this
    exact this.symm
  -- the value of the comparison at the vertex
  have hev : Θ ≫ lift (SSet.const x₀) (𝟙 _) ≫ mapOver.ev g dD =
      mapOver.restrictVertex (g ≫ w) q x₀ hx ≫ r := by
    have hl : Θ ≫ lift (SSet.const x₀) (𝟙 _) = lift (SSet.const x₀) (𝟙 _) ≫ (K ◁ Θ) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [reassoc_of% hl]
    simp only [Θ, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_postcomp_ev, r]
    simp only [← Category.assoc]
    refine congrArg (· ≫ e) ?_
    simp only [Category.assoc]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, mapOverIsoOfIsPullback,
        reassoc_of% (mapOver.whiskerLeft_curry_ev (p := g) (q := pullback.snd q w) _
          (sq.lift_snd _ _ _))]
      rw [sq.lift_fst, mapOver.restrictVertex_fst]
    · simp only [Category.assoc, pullback.lift_snd, mapOverIsoOfIsPullback,
        reassoc_of% (mapOver.whiskerLeft_curry_ev (p := g) (q := pullback.snd q w) _
          (sq.lift_snd _ _ _))]
      rw [sq.lift_snd, lift_fst_assoc, SSet.const_comp, SSet.comp_const, SSet.comp_const]
  intro a a' h
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨a', rfl⟩ := SSet.π₀.mk_surjective a'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine hΘ.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk (Subtype.ext ?_)
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let pt : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K)
  have hpt : ∀ v : (K ⊗ Δ[0] : SSet.{u}) _⦋0⦌, pt.app _ v.1 = v := fun v => Prod.ext rfl
    (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
  have hfst : pt ≫ fst K Δ[0] = 𝟙 K := lift_fst _ _
  have hval : ∀ z : (mapOver g dD) _⦋0⦌, (pt ≫ z.1) ≫ dD = g := fun z => by
    rw [Category.assoc, z.2, reassoc_of% hfst]
  have hat : ∀ z : (mapOver g dD) _⦋0⦌, (pt ≫ z.1).app _ x₀ =
      (lift (SSet.const x₀) (𝟙 _) ≫ mapOver.ev g dD).app _ z := fun z => by
    change z.1.app _ (pt.app _ x₀) = z.1.app _ (_, _)
    refine congrArg (z.1.app _) ((hpt ((K.map _ x₀), _)).symm.trans ?_).symm
    exact congrArg (pt.app _) (IsDiscreteLeftFibration.map_endo_eq_self K _ x₀)
  have key := hdet _ _ (hval (Θ.app _ a)) (hval (Θ.app _ a')) (by
    rw [hat, hat, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hev,
      NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact hrE h)
  refine hd.hom_ext ((Θ.app _ a).2.trans (Θ.app _ a').2.symm) fun v => ?_
  rw [← hpt v, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, key]

end InfinityCat

end
