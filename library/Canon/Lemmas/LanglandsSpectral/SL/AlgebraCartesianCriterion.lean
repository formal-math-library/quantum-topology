import Canon.Lemmas.InfinityCat.SectionKan.InertMaps
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraCoreflection
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionConservative

/-!
# Cartesian edges of algebras are seen on the underlying modules

Restriction of scalars of an algebra along any map of semifree algebras is taken position by
position, so the algebras form a Cartesian fibration over semifree algebras.  An edge is Cartesian
exactly when its values are, and, as the value at a set of points is seen on its members, exactly
when its underlying edge of modules is a quasi-isomorphism.

## Main results

* `LanglandsSpectral.mem_inertFamilies_of_isCartesianEdge`: restrictions of algebras.
* `LanglandsSpectral.isCoCartesianFibration_op_algebraFamilyProj`: the Cartesian fibration.
* `LanglandsSpectral.isCartesianEdge_algebraFamilyProj_iff`: the criterion.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open MonoidalClosed (curry uncurry)

noncomputable section

namespace LanglandsSpectral

section Families

variable {K X : SSet.{u}}

/-- The value of a family at an edge, as a value of evaluation. -/
theorem homVertexEquiv_symm_app_edge (z : ((ihom K).obj X) _⦋0⦌) (e : K _⦋1⦌) :
    ((homVertexEquiv _ _).symm z).app _ e =
      ((ihom.ev K).app X).app _ (e, ((ihom K).obj X).σ 0 z) := by
  have := homVertexEquiv_symm_app_eq_lift_comp_uncurry (𝟙 ((ihom K).obj X)) z
  rw [NatTrans.id_app, ConcreteCategory.id_apply, MonoidalClosed.uncurry_id_eq_ev] at this
  rw [this]
  exact congrArg (fun w => ((ihom.ev K).app X).app _ (e, w))
    (congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => ((ihom K).obj X).map φ.op z)
      (Subsingleton.elim _ _))

/-- An edge of families gives squares in the homotopy category, natural in the argument. -/
theorem exists_square_of_family [Quasicategory X] (g : ((ihom K).obj X) _⦋1⦌) {z z' : K _⦋0⦌}
    (e : Edge z z') :
    ∃ (a : Edge (((homVertexEquiv K X).symm (((ihom K).obj X).δ 1 g)).app _ z)
        (((homVertexEquiv K X).symm (((ihom K).obj X).δ 0 g)).app _ z))
      (b : Edge (((homVertexEquiv K X).symm (((ihom K).obj X).δ 1 g)).app _ z')
        (((homVertexEquiv K X).symm (((ihom K).obj X).δ 0 g)).app _ z')),
      a.edge = ((ihom.ev K).app X).app _ (K.σ 0 z, g) ∧
      b.edge = ((ihom.ev K).app X).app _ (K.σ 0 z', g) ∧
      HomotopyCategory.homMk a.toTruncated ≫
          HomotopyCategory.homMk
            (e.map ((homVertexEquiv K X).symm (((ihom K).obj X).δ 0 g))).toTruncated =
        HomotopyCategory.homMk
            (e.map ((homVertexEquiv K X).symm (((ihom K).obj X).δ 1 g))).toTruncated ≫
          HomotopyCategory.homMk b.toTruncated := by
  let Γ : K ⊗ Δ[1] ⟶ X := uncurry (SSet.yonedaEquiv.symm g)
  have hend : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Γ =
      (homVertexEquiv _ _).symm (((ihom K).obj X).δ i.rev g) := fun i => by
    have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (SSet.yonedaEquiv.symm g)
      (stdSimplex.obj₀Equiv.symm i)
    rw [← overObjects.yonedaEquiv_symm_app_rev g i.rev, Fin.rev_rev]
    exact h.symm
  have h₀ : ι₀ ≫ Γ = (homVertexEquiv _ _).symm (((ihom K).obj X).δ 1 g) := hend 0
  have h₁ : ι₁ ≫ Γ = (homVertexEquiv _ _).symm (((ihom K).obj X).δ 0 g) := hend 1
  have hc : ∀ w, (MapEdge.component Γ h₀ h₁ w).edge =
      ((ihom.ev K).app X).app _ (K.σ 0 w, g) := fun w => by
    refine Eq.trans ?_ ((congrArg (fun x => ((ihom.ev K).app X).app _ (K.σ 0 w, x))
      (Equiv.apply_symm_apply SSet.yonedaEquiv g)))
    rw [← ev_app_component]
    refine congrArg SSet.yonedaEquiv ?_
    dsimp only [Γ]
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  exact ⟨_, _, hc z, hc z', homMk_component_square Γ h₀ h₁ e⟩

end Families

variable (k : Type u) [CommRing k]

omit [CommRing k] in
/-- Every object of pointed finite sets is a set of points. -/
theorem exists_pt_eq (z : NFin.{u} _⦋0⦌) : ∃ n, z = NFin.pt.{u} n := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective z
  exact ⟨n, rfl⟩

/-- The scalars and the positions of the values of a family over one of algebras. -/
theorem moduleFamilyProj_ev {d : SimplexCategoryᵒᵖ}
    (g : ((ihom NFin.{u + 1}).obj (moduleFamily k)).obj d) {f : (DGAlgebra k).obj d}
    (hgp : ((ihom NFin.{u + 1}).map (moduleFamilyProj k)).app _ g = (constantBase k).app _ f)
    (l : NFin.{u + 1}.obj d) :
    (moduleFamilyProj k).app _ (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _ (l, g)) =
      (f, l) := by
  have h₁ := congrArg (fun φ : NFin.{u + 1} ⊗ (ihom NFin.{u + 1}).obj (moduleFamily k) ⟶
    DGAlgebra k ⊗ NFin.{u + 1} => φ.app _ (l, g))
      (ihom.ev_naturality NFin.{u + 1} (moduleFamilyProj k))
  refine h₁.symm.trans ?_
  show ((ihom.ev NFin.{u + 1}).app (DGAlgebra k ⊗ NFin.{u + 1})).app _
    (l, ((ihom NFin.{u + 1}).map (moduleFamilyProj k)).app _ g) = _
  rw [hgp]
  exact congrArg (fun φ : NFin.{u + 1} ⊗ DGAlgebra k ⟶ DGAlgebra k ⊗ NFin.{u + 1} => φ.app _ (l, f))
    (MonoidalClosed.whiskerLeft_curry_ihom_ev_app (g := (β_ NFin.{u + 1} (DGAlgebra k)).hom))

/-- The scalars and the positions of the edges of an end of a family. -/
theorem moduleFamilyProj_end (g : ((ihom NFin.{u + 1}).obj (moduleFamily k)) _⦋1⦌)
    {f : (DGAlgebra k) _⦋1⦌}
    (hgp : ((ihom NFin.{u + 1}).map (moduleFamilyProj k)).app _ g = (constantBase k).app _ f)
    (i : Fin 2) (e : NFin.{u + 1} _⦋1⦌) :
    (moduleFamilyProj k).app _ (((homVertexEquiv _ _).symm
      (((ihom NFin.{u + 1}).obj (moduleFamily k)).δ i g)).app _ e) =
        ((DGAlgebra k).σ 0 ((DGAlgebra k).δ i f), e) := by
  rw [homVertexEquiv_symm_app_edge]
  refine moduleFamilyProj_ev k _ ?_ e
  exact (σ_naturality_apply ((ihom NFin.{u + 1}).map (moduleFamilyProj k)) 0 _).trans
    ((congrArg _ ((δ_naturality_apply ((ihom NFin.{u + 1}).map (moduleFamilyProj k)) i g).trans
      ((congrArg _ hgp).trans (δ_naturality_apply (constantBase k) i f).symm))).trans
        (σ_naturality_apply (constantBase k) 0 _).symm)

variable [Algebra ℚ k]

/-- **Restriction of an algebra along any map of semifree algebras, position by position, is an
algebra.** -/
theorem mem_inertFamilies_of_isCartesianEdge (g : ((ihom NFin.{u + 1}).obj (moduleFamily k)) _⦋1⦌)
    {f : (DGAlgebra k) _⦋1⦌}
    (hgp : ((ihom NFin.{u + 1}).map (moduleFamilyProj k)).app _ g = (constantBase k).app _ f)
    (hg : ∀ l, SSet.IsCartesianEdge (moduleFamilyProj k)
      (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _ (NFin.{u + 1}.σ 0 l, g)))
    (h : ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ 0 g ∈ inertFamilies k) :
    ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ 1 g ∈ inertFamilies k := by
  have := quasicategory_moduleFamily (k := k)
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Prestack.quasicategory_mod _
  obtain ⟨G, H, hH₀, hH₁, hHq, hH⟩ := exists_moduleCoreflection k
  have hH' := fun x => (hH x).1
  intro e he
  obtain ⟨a, b, ha, hb, hab⟩ := exists_square_of_family g (Edge.mk' e)
  have hiso : ∀ {z : NFin.{u + 1} _⦋0⦌} {x y : (moduleFamily k) _⦋0⦌} (c : Edge x y),
      c.edge = ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _ (NFin.{u + 1}.σ 0 z, g) →
        IsIso (HomotopyCategory.homMk (c.map G).toTruncated) := fun {z} {x y} c hc => by
    obtain ⟨n, rfl⟩ := exists_pt_eq z
    exact (isCartesianEdge_iff_isIso_coreflection hH₀ hH₁ hHq hH' c
      (by rw [hc]; exact congrArg Prod.snd (moduleFamilyProj_ev k g hgp _))).1 (hc ▸ hg _)
  have hmod : InnerFibration (modProj (algebraVertex (groundSemifree k))) :=
    (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have hid : ∀ {c d : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌} (s : Edge c d),
      IsIso (HomotopyCategory.homMk s.toTruncated) →
        IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k))) s.edge := fun s hs =>
    isCoCartesianEdge_of_isInvertibleEdge hmod s ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hs)
  let B (i : Fin 2) : NFin.{u + 1} ⟶ moduleFamily k :=
    (homVertexEquiv _ _).symm (((ihom NFin.{u + 1}).obj (moduleFamily k)).δ i g)
  have hB : ∀ i, (moduleFamilyProj k).app _ ((B i).app _ e) =
      ((DGAlgebra k).σ 0 ((DGAlgebra k).δ i f), e) := fun i => moduleFamilyProj_end k g hgp i e
  have h₀ : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      (G.app _ ((B 0).app _ e)) :=
    isCoCartesianEdge_coreflection hH₀ hH₁ hHq hH' _ (h e he) (congrArg Prod.fst (hB 0))
      ((congrArg NFin.IsInertEdge (congrArg Prod.snd (hB 0))).mpr he)
  refine isCoCartesianEdge_of_coreflection hH₀ hH₁ hHq hH' ((Edge.mk' e).map (B 1))
    (congrArg Prod.fst (hB 1))
    ((congrArg NFin.IsInertEdge (congrArg Prod.snd (hB 1))).mpr he) ?_
  have hai := hiso a ha
  have hbi := hiso b hb
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk
    (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
      (b.map G).toTruncated))
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk
        (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
        (a.map G).toTruncated ≫
      HomotopyCategory.homMk
        (V := (truncation 2).obj (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
        (((Edge.mk' e).map (B 0)).map G).toTruncated)
  refine IsCoCartesianEdge.comp_of_homMk_eq (D := FinPtd.{u + 1}) hmod (f := c) (g := v)
    (k := ((Edge.mk' e).map (B 1)).map G) ?_
    (IsCoCartesianEdge.comp_of_homMk_eq (D := FinPtd.{u + 1}) hmod hc.symm (hid _ hai) h₀)
    (hid v (hv ▸ inferInstance))
  rw [hc, hv, IsIso.comp_inv_eq]
  exact ((mapHomotopyCategory ((truncation 2).map G)).map_comp _ _).symm.trans
    ((congrArg (mapHomotopyCategory ((truncation 2).map G)).map hab).trans
      ((mapHomotopyCategory ((truncation 2).map G)).map_comp _ _))

/-- Restrictions of algebras exist along every map, with Cartesian values. -/
theorem exists_pointwise_cartesianEdge (B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌)
    (f : (DGAlgebra k) _⦋1⦌) (hf : (DGAlgebra k).δ 0 f = (algebraFamilyProj k).app _ B) :
    ∃ e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌, (algebraFamily k : SSet.{u + 1}).δ 0 e = B ∧
      (algebraFamilyProj k).app _ e = f ∧ SSet.IsCartesianEdge (algebraFamilyProj k) e ∧
      ∀ l, SSet.IsCartesianEdge (moduleFamilyProj k)
        (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
          (NFin.{u + 1}.σ 0 l, (algebraFamilyFunctor k).app _ e)) := by
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  let N := NFin.{u + 1}
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((DGAlgebra k).δ 1 f)
  obtain ⟨R', hR'⟩ := exists_algebraVertex_eq ((algebraFamilyProj k).app _ B)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R) (S := R')
    (Edge.mk f hR.symm (hf.trans hR'.symm))
  change (algebraEdge φ).edge = f at hφ
  subst hφ
  let x := (algebraFamilyFunctor k).app _ B
  have hx : ((ihom N).map (moduleFamilyProj k)).app _ x =
      (constantBase k).app _ (algebraVertex R') := by
    rw [hR', ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, algebraFamilyFunctor_comp]
  obtain ⟨g, hg₀, hgp, hgc⟩ := exists_cartesian_ihom_lift (p := moduleFamilyProj k)
    (fun _ => True) (x := x) (f := (constantBase k).app _ (algebraEdge φ).edge)
    (by rw [← δ_naturality_apply, (algebraEdge φ).tgt_eq, hx]) fun l => by
      let z := ((ihom.ev N).app (moduleFamily k)).app _ (l, x)
      have hz : (moduleFamilyProj k).app _ z = (algebraVertex R', l) :=
        moduleFamilyProj_ev k x hx l
      let Y := tupleOf z
      have hY : tupleVertex Y = z :=
        (CoherentNerve.eq_vertexOf_obj.{u} (C := (moduleTuples k).Obj) z).symm
      have hYA : Y.alg = R' :=
        congrArg (fun S : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from S).obj ⟨⟨0⟩⟩)
          (congrArg Prod.fst hz)
      have hl : (moduleFamilyToNFin k).app _ z = l := congrArg Prod.snd hz
      obtain ⟨e, h₁, h₂, h₀, h₃, -⟩ := exists_cartesianEdge_restriction (R := R) Y
        (φ ≫ eqToHom (congrArg Subtype.val hYA.symm))
      refine ⟨e, h₀.trans hY, ?_, h₃, trivial⟩
      refine Eq.trans (Prod.ext (h₁.trans ?_) (h₂.trans ?_))
        (congrArg (fun ψ : N ⊗ DGAlgebra k ⟶ DGAlgebra k ⊗ N =>
          ψ.app _ (N.σ 0 l, (algebraEdge φ).edge))
          (MonoidalClosed.whiskerLeft_curry_ihom_ev_app (g := (β_ N (DGAlgebra k)).hom))).symm
      · subst hYA
        rw [eqToHom_refl, Category.comp_id]
        rfl
      · rw [← hl, ← hY]
        refine Eq.trans ?_ (congrArg (N.σ 0) (CoherentNerve.toNerveApp_ofOrderFunctor
          (isConstantOnEdges_moduleTuplesToFinPtd k) 0 (ComposableArrows.mk₀ Y))).symm
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hmem₀ : ((ihom N).obj (moduleFamily k)).δ 0 g ∈ inertFamilies k := by
    rw [hg₀]
    have h := B.2.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    exact h
  have hmem₁ := mem_inertFamilies_of_isCartesianEdge k g hgp (fun l => (hgc l).1) hmem₀
  let e₀ : ((ihom N).obj (moduleFamily k) ⊗ DGAlgebra k : SSet.{u + 1}) _⦋1⦌ :=
    (g, (algebraEdge φ).edge)
  have hmem : e₀ ∈ (algebraFamily k).obj (op ⦋1⦌) :=
    show _ ∧ _ from ⟨hgp, mem_fullSubcomplex_of_edge (Edge.mk' g) hmem₁ hmem₀⟩
  exact ⟨⟨e₀, hmem⟩, Subtype.ext (Prod.ext hg₀ ((algebraEdge φ).tgt_eq.trans hR')), rfl,
    isCartesianEdge_algebraFamily k _ fun l => (hgc l).1, fun l => (hgc l).1⟩

/-- **The algebras form a Cartesian fibration over semifree algebras.** -/
theorem isCoCartesianFibration_op_algebraFamilyProj :
    IsCoCartesianFibration (opFunctor.map (algebraFamilyProj k)) := by
  have := innerFibration_algebraFamilyProj k
  refine ⟨SSet.JoyalHorn.innerFibration_op, fun x f hf => ?_⟩
  obtain ⟨e, he₀, hep, he, -⟩ := exists_pointwise_cartesianEdge k (opObjEquiv x) (opObjEquiv f)
    (by
      rw [op_δ, Equiv.symm_apply_eq] at hf
      exact hf)
  exact ⟨opObjEquiv.symm e, by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg _ he₀,
    congrArg opObjEquiv.symm hep, (isCartesianEdge_iff_isCoCartesianEdge_op e).1 he⟩

/-- A Cartesian edge of algebras has Cartesian values. -/
theorem isCartesianEdge_values {e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (algebraFamilyProj k) e) (l : NFin.{u + 1} _⦋0⦌) :
    SSet.IsCartesianEdge (moduleFamilyProj k)
      (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
        (NFin.{u + 1}.σ 0 l, (algebraFamilyFunctor k).app _ e)) := by
  have := quasicategory_moduleFamily (k := k)
  have := quasicategory_algebraFamily k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have hp := innerFibration_algebraFamilyProj k
  let X : SSet.{u + 1} := (algebraFamily k : SSet.{u + 1})
  obtain ⟨g, hg₀, hgp, hgC, hgc⟩ := exists_pointwise_cartesianEdge k (X.δ 0 e)
    ((algebraFamilyProj k).app _ e) (δ_naturality_apply (algebraFamilyProj k) 0 e).symm
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hgC e hg₀.symm
    ((DGAlgebra k).σ 0 ((algebraFamilyProj k).app _ e))
    ((δ_comp_σ_self_apply (n := 1) 0 _).trans hgp.symm) (δ_comp_σ_succ_apply (n := 1) 0 _)
  let c : Edge (X.δ 1 g) (X.δ 0 e) := Edge.mk g rfl hg₀
  let w : Edge (X.δ 1 e) (X.δ 1 g) := Edge.mk (X.δ 2 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).symm.trans (congrArg _ hσ₁))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).trans
      (congrArg _ hσ₀))
  have hw : IsInvertibleEdge w := IsCartesianEdge.isInvertibleEdge_of_degenerate hp w
    (IsCartesianEdge.first_of_triangle hp σ (hσ₀.symm ▸ hgC) (hσ₁.symm ▸ he))
    (s := (DGAlgebra k).δ 1 ((algebraFamilyProj k).app _ e))
    ((δ_naturality_apply (algebraFamilyProj k) 2 σ).trans ((congrArg _ hσ).trans
      (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _)))
  let ev₁ : X ⟶ moduleFamily k := algebraFamilyFunctor k ≫ evalVertex (moduleFamily k) l
  have hev : ∀ x : X _⦋1⦌, ev₁.app _ x = ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
      (NFin.{u + 1}.σ 0 l, (algebraFamilyFunctor k).app _ x) := fun x =>
    have h := congrArg (fun a : NFin.{u + 1} _⦋1⦌ =>
      ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app (op ⦋1⦌)
        (a, (algebraFamilyFunctor k).app _ x))
      (InfinityCat.const_app_one l ((algebraFamilyFunctor k).app _ x))
    h
  have hcomp := HomotopyCategory.homMk_comp_homMk ((Edge.CompStruct.mk (e₀₁ := w) (e₁₂ := c)
    (e₀₂ := Edge.mk' e) σ rfl hσ₀ hσ₁).map ev₁).toTruncated
  have hwi := isIso_homMk_map ev₁ w
    (h := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hw))
  rw [← hev]
  exact isCartesianEdge_of_homMk_comp hcomp (isCartesianEdge_of_isIso_homMk _ hwi)
    (((hev g).symm ▸ hgc l :))

/-- A quasi-isomorphism of single modules is Cartesian, and conversely. -/
theorem isCartesianEdge_single_iff {e : (moduleFamily k) _⦋1⦌}
    (he : (moduleFamilyToNFin k).app _ e = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1)) :
    SSet.IsCartesianEdge (moduleFamilyProj k) e ↔ IsQuasiIsoEdge e := by
  have := quasicategory_moduleFamily (k := k)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edgeOne_eq
    (⟨e, mem_fibre_of_app_eq (SimplexCategory.σ 0) he⟩ : (singleModules k : SSet.{u + 1}) _⦋1⦌)
  obtain rfl : SemifreePair.edge f = e := congrArg Subtype.val hf
  rw [SemifreePair.isQuasiIsoEdge_edge_iff]
  constructor
  · intro h
    refine (SemifreePair.isCartesianEdge_edgeOne_iff f).1 ?_
    have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
    rw [isCartesianEdge_iff_isCoCartesianEdge_op] at h ⊢
    exact IsCoCartesianEdge.of_isPullback ((isPullback_moduleOneProj (k := k)).map opFunctor) h
  · intro h
    obtain ⟨R, M⟩ := X
    let φ : R.1 ⟶ Y.alg.1 := SemifreePair.algMap f
    obtain ⟨M', q, hq⟩ := DGModule.exists_semifree_resolution
      (Y.module.toDGModule.restrictScalars φ.hom)
    obtain ⟨g, hg⟩ := M.exists_comp_eq hq (DGModuleOver.Hom.map f)
    let qp : (⟨R, M'⟩ : SemifreePair k) ⟶ Y := ⟨φ.hom, q⟩
    have hgq : SemifreePair.ofHom g ≫ qp = f := DGModuleOver.hom_ext (Category.id_comp _)
      fun x => congrArg (fun e => e.toLinearMap x) hg
    have hqC : SSet.IsCartesianEdge (moduleFamilyProj k) (SemifreePair.edge qp) := by
      rw [← SemifreePair.restrictionEdge_eq_edge]
      exact isCartesianEdge_restrictionEdge _ _ _ fun _ => hq
    have hgQ : DGModule.quasiIsomorphisms R.1.obj g :=
      (DGModule.quasiIsomorphisms R.1.obj).of_postcomp g q hq.quasiIsomorphisms (hg.symm ▸ h)
    let P := SemifreePair.toFamily k
    let ge := (nerve.edgeMk (SemifreePair.ofHom g)).map P
    let qe := (nerve.edgeMk qp).map P
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (SemifreePair.ofHom g) qp f).2 hgq
    exact isCartesianEdge_of_homMk_comp (f := ge) (g := qe) (w := (nerve.edgeMk f).map P)
      (HomotopyCategory.homMk_comp_homMk (c.map P).toTruncated)
      (isCartesianEdge_of_isInvertibleEdge inferInstance ge
        ((isInvertibleEdge_iff_edge _).2 (SemifreePair.isInvertibleEdge_edge_ofHom hgQ))) hqC

/-- An edge of algebras whose underlying edge of modules is Cartesian has Cartesian values. -/
theorem isCartesianEdge_values_of_forget {e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e))
    (l : NFin.{u + 1} _⦋0⦌) :
    SSet.IsCartesianEdge (moduleFamilyProj k)
      (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
        (NFin.{u + 1}.σ 0 l, (algebraFamilyFunctor k).app _ e)) := by
  have := quasicategory_moduleFamily (k := k)
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Prestack.quasicategory_mod _
  obtain ⟨G, H, hH₀, hH₁, hHq, hH⟩ := exists_moduleCoreflection k
  have hH' := fun x => (hH x).1
  let g := (algebraFamilyFunctor k).app _ e
  let f := (algebraFamilyProj k).app _ e
  have hgp : ((ihom NFin.{u + 1}).map (moduleFamilyProj k)).app _ g = (constantBase k).app _ f :=
    e.2.1
  have hmem : ∀ i : Fin 2,
      ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ i g ∈ inertFamilies k := fun i => by
    show ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ i ((algebraFamilyFunctor k).app _ e) ∈ _
    rw [← δ_naturality_apply]
    have h := ((algebraFamily k : SSet.{u + 1}).δ i e).2.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    exact h
  obtain ⟨n, rfl⟩ := exists_pt_eq l
  obtain ⟨a, -, ha, -, -⟩ := exists_square_of_family g (Edge.id (NFin.pt.{u + 1} n))
  have hN : ∀ (z : NFin.{u + 1} _⦋0⦌) {x y : (moduleFamily k) _⦋0⦌} (c : Edge x y),
      c.edge = ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _ (NFin.{u + 1}.σ 0 z, g) →
        (moduleFamilyToNFin k).app _ c.edge = NFin.{u + 1}.σ 0 z := fun z x y c hc => by
    rw [hc]
    exact congrArg Prod.snd (moduleFamilyProj_ev k g hgp _)
  rw [← ha]
  refine (isCartesianEdge_iff_isIso_coreflection hH₀ hH₁ hHq hH' a (hN _ a ha)).2 ?_
  have hsm := isSymmetricMonoidal_modProj (groundSemifree k)
  obtain ⟨T, hT, heq⟩ := hsm.segal n
  have hGp := vectProj_coreflection hH₀ hHq
  have hproj : ∀ c : (moduleFamily k) _⦋1⦌,
      (modProj (algebraVertex (groundSemifree k))).app _ (G.app _ c) =
        (moduleFamilyToNFin k).app _ c := fun c => by
    rw [← NatTrans.comp_app_apply, hGp]
  refine isIso_homMk_of_pi_lift (D := FinPtd.{u + 1}) hsm.isCoCartesianFibration.1 hT heq
    (a.map G) ((hproj _).trans (hN _ a ha)) fun i => ?_
  obtain ⟨a', b, ha', hb, hab⟩ := exists_square_of_family g (NFin.rho.{u + 1} n i)
  obtain rfl : a' = a := Edge.ext (ha'.trans ha.symm)
  let B (j : Fin 2) : NFin.{u + 1} ⟶ moduleFamily k :=
    (homVertexEquiv _ _).symm (((ihom NFin.{u + 1}).obj (moduleFamily k)).δ j g)
  have hB : ∀ j, (moduleFamilyProj k).app _ ((B j).app _ (NFin.rho.{u + 1} n i).edge) =
      ((DGAlgebra k).σ 0 ((DGAlgebra k).δ j f), (NFin.rho.{u + 1} n i).edge) := fun j =>
    moduleFamilyProj_end k g hgp j _
  have hinert : NFin.IsInertEdge (NFin.rho.{u + 1} n i).edge := FinPtd.inertMaps_rho _ _
  have hcc : ∀ j, IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      (G.app _ ((B j).app _ (NFin.rho.{u + 1} n i).edge)) := fun j =>
    isCoCartesianEdge_coreflection hH₀ hH₁ hHq hH' _ (hmem j _ hinert) (congrArg Prod.fst (hB j))
      ((congrArg NFin.IsInertEdge (congrArg Prod.snd (hB j))).mpr hinert)
  refine ⟨_, _, ((NFin.rho.{u + 1} n i).map (B 1)).map G, ((NFin.rho.{u + 1} n i).map (B 0)).map G,
    b.map G, hcc 1, hcc 0, (hproj _).trans (congrArg Prod.snd (hB 1)),
    (hproj _).trans (congrArg Prod.snd (hB 0)), (hproj _).trans (hN _ b hb), ?_, ?_⟩
  · exact (((mapHomotopyCategory ((truncation 2).map G)).map_comp _ _).symm.trans
      ((congrArg (mapHomotopyCategory ((truncation 2).map G)).map hab).trans
        ((mapHomotopyCategory ((truncation 2).map G)).map_comp _ _))).symm
  · refine (isCartesianEdge_iff_isIso_coreflection hH₀ hH₁ hHq hH' b (hN _ b hb)).1 ?_
    refine (congrArg (SSet.IsCartesianEdge _) (Eq.trans ?_ hb.symm)).mp he
    have h := congrArg (fun a : NFin.{u + 1} _⦋1⦌ =>
      ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app (op ⦋1⦌) (a, g))
      (InfinityCat.const_app_one (NFin.pt.{u + 1} 1) g)
    exact h

/-- **An edge of algebras is Cartesian exactly when its underlying edge of modules is a
quasi-isomorphism.** -/
theorem isCartesianEdge_algebraFamilyProj_iff (e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌) :
    SSet.IsCartesianEdge (algebraFamilyProj k) e ↔
      IsQuasiIsoEdge ((algebraFamilyForget k).app _ e) := by
  have heq : ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
      (NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1), (algebraFamilyFunctor k).app _ e) =
        (algebraFamilyForget k).app _ e :=
    have h := congrArg (fun a : NFin.{u + 1} _⦋1⦌ =>
      ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app (op ⦋1⦌)
        (a, (algebraFamilyFunctor k).app _ e))
      (InfinityCat.const_app_one (NFin.pt.{u + 1} 1) ((algebraFamilyFunctor k).app _ e))
    h.symm
  rw [← isCartesianEdge_single_iff k (e := (algebraFamilyForget k).app _ e) (by
    rw [← heq]
    exact congrArg Prod.snd (moduleFamilyProj_ev k _ e.2.1 _))]
  refine ⟨fun h => heq ▸ isCartesianEdge_values k h _, fun h => ?_⟩
  exact isCartesianEdge_algebraFamily k e (isCartesianEdge_values_of_forget k h)

end LanglandsSpectral

end
