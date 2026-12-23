import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison
import Canon.Lemmas.InfinityCat.LinearRelativeAdjoint

/-!
# Existence of action spans

For every object `a` of a monoidal infinity-category and every object `m` of an infinity-category
tensored over it some span of coCartesian edges exhibits a value of `a ⊗ m`, with its source
exactly over `a`.  An edge whose image has the class of an identity is homotopic to one lying
exactly over the identity (Lurie, *Higher algebra*, 4.2.2.16 and 4.2.2.19).

## Main results

* `InfinityCat.exists_compStruct_over`: composites over a given composite.
* `InfinityCat.IsLeftTensored.exists_isActionSpan`: existence of action spans.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction

/-- Along an inner fibration two composable edges have a composite over a given composite of
their images. -/
theorem exists_compStruct_over {X S : SSet.{u}} {q : X ⟶ S} [InnerFibration q] {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) {h : Edge (q.app _ x) (q.app _ z)}
    (s : Edge.CompStruct (e₁.map q) (e₂.map q) h) :
    ∃ k : Edge x z, q.app _ k.edge = h.edge ∧ Nonempty (Edge.CompStruct e₁ e₂ k) := by
  let v := horn₂₁.isPushout.{u}.desc (SSet.yonedaEquiv.symm e₁.edge) (SSet.yonedaEquiv.symm e₂.edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.tgt_eq,
      e₂.src_eq])
  have sq : CommSq v (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι q
      (SSet.yonedaEquiv.symm s.simplex) := by
    refine ⟨horn₂₁.isPushout.hom_ext ?_ ?_⟩
    · rw [horn₂₁.isPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        s.d₂, SSet.yonedaEquiv_symm_comp]
      rfl
    · rw [horn₂₁.isPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        s.d₀, SSet.yonedaEquiv_symm_comp]
      rfl
  have : HasLiftingProperty (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι q :=
    mem_innerFibrations q _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let σ : X _⦋2⦌ := SSet.yonedaEquiv sq.lift
  have h₂ : X.δ 2 σ = e₁.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← horn.ι_ι 1 2 (by simp),
      Category.assoc, sq.fac_left, horn₂₁.isPushout.inl_desc]
  have h₀ : X.δ 0 σ = e₂.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← horn.ι_ι 1 0 (by simp),
      Category.assoc, sq.fac_left, horn₂₁.isPushout.inr_desc]
  have hσ : q.app _ σ = s.simplex := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, sq.fac_right]
  refine ⟨Edge.mk (X.δ 1 σ) ?_ ?_, ?_, ⟨Edge.CompStruct.mk σ h₂ h₀ rfl⟩⟩
  · refine Eq.trans ?_ ((congrArg (X.δ 1) h₂).trans e₁.src_eq)
    exact δ_comp_δ_self_apply (S := X) (i := (1 : Fin 2)) σ
  · refine Eq.trans ?_ ((congrArg (X.δ 0) h₀).trans e₂.tgt_eq)
    exact (δ_comp_δ_self_apply (S := X) (i := (0 : Fin 2)) σ).symm
  · exact (δ_naturality_apply q 1 σ).trans ((congrArg (S.δ 1) hσ).trans s.d₁)

/-- An edge whose image has the class of an identity has the class of an edge exactly over the
identity. -/
theorem exists_edge_over_id {X S : SSet.{u}} [Quasicategory X] [Quasicategory S] {q : X ⟶ S}
    [InnerFibration q] {x y : X _⦋0⦌} (e : Edge x y) {a : S _⦋0⦌} (hx : q.app _ x = a)
    (hy : q.app _ y = a)
    (h : HomotopyCategory.homMk (e.map q).toTruncated =
      eqToHom (congrArg HomotopyCategory.mk (hx.trans hy.symm))) :
    ∃ e' : Edge x y, q.app _ e'.edge = (Edge.id a).edge ∧
      HomotopyCategory.homMk e'.toTruncated = HomotopyCategory.homMk e.toTruncated := by
  subst hx
  let i : Edge (q.app _ x) (q.app _ y) := (Edge.id (q.app _ x)).ofEq rfl hy.symm
  have hi : HomotopyCategory.homMk i.toTruncated =
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
    have key : ∀ {b : S _⦋0⦌} (hb : q.app _ x = b),
        HomotopyCategory.homMk ((Edge.id (q.app _ x)).ofEq rfl hb).toTruncated =
          eqToHom (congrArg HomotopyCategory.mk hb) := by
      rintro b rfl
      exact HomotopyCategory.homMk_id _
    exact key hy.symm
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map q) ((Edge.id y).map q) i).2 (by
    rw [hi, ← h]
    erw [Edge.map_id, HomotopyCategory.homMk_id, Category.comp_id])
  obtain ⟨k, hk, ⟨t⟩⟩ := exists_compStruct_over e (Edge.id y) s
  refine ⟨k, hk, ?_⟩
  rw [← HomotopyCategory.homMk_comp_homMk t.toTruncated]
  erw [HomotopyCategory.homMk_id, Category.comp_id]

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- Every object of the underlying infinity-category is acted on by every object of `A`: there is
an action span. -/
theorem IsLeftTensored.exists_isActionSpan (hM : IsLeftTensored p r)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    ∃ (x : M _⦋0⦌) (y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) (π : Edge x m.1)
      (c : Edge x y.1), IsActionSpan p r a m y π c := by
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hM.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  have : InnerFibration (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p) := hM.isCoCartesianFibration.1
  let hr := hM.isTensored_homotopy
  let W := objectWord p a
  let mh := (fibreHo p r 0).obj (HomotopyCategory.mk m)
  obtain ⟨x₀, hx₀⟩ := HomotopyCategory.mk_surjective (hr.pair W mh)
  let gA : HomotopyCategory.mk (V := (truncation 2).obj A) (r.app _ x₀) ⟶
      HomotopyCategory.mk (V := (truncation 2).obj A) a.1 :=
    (eqToIso (congrArg (toBaseHo r).obj hx₀) ≪≫ hr.wordIso W mh).hom
  have : IsIso gA := Iso.isIso_hom _
  have hgA : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj)) gA := by
    have key : ∀ {X Y Z : ((truncation 2).obj A).HomotopyCategory} (h : X = Y) (g : Y ≅ Z),
        (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj)) g.hom →
          (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj)) (eqToIso h ≪≫ g).hom := by
      rintro X Y Z rfl g hg
      simpa using hg
    exact key _ _ (inferInstanceAs ((baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj))
      (hM.isTensored_homotopy.wordIso W mh).hom))
  obtain ⟨e₀, he₀⟩ := TwoCells.exists_homMk_eq gA
  obtain ⟨I⟩ := (isInvertibleEdge_iff_isIso_homMk e₀).2 (he₀.symm ▸ (inferInstance : IsIso gA))
  obtain ⟨x, e, ⟨J⟩, hre⟩ := hM.isIsofibration.2.2.2 x₀ _ e₀ ⟨I.ofEq rfl⟩
  have hx : r.app _ x = a.1 := (congrArg (r.app _) e.tgt_eq.symm).trans
    ((δ_naturality_apply r 0 e.edge).trans ((congrArg (A.δ 0) hre).trans e₀.tgt_eq))
  have : IsIso (HomotopyCategory.homMk e.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk e).1 ⟨J.ofEq rfl⟩
  have hbase : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj))
      ((toBaseHo r).map (HomotopyCategory.homMk e.toTruncated)) := by
    have key : ∀ {b : A _⦋0⦌} (d : Edge (r.app _ x₀) b) (hb : b = a.1), d.edge = e₀.edge →
        (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj))
          (HomotopyCategory.homMk d.toTruncated) := by
      rintro b d rfl hd
      rw [show d = e₀ from Edge.ext hd, he₀]
      exact hgA
    exact key (e.map r) hx hre
  have : (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj W.obj))
      (HomotopyCategory.homMk e.toTruncated) :=
    isHomLift_of_map _ _
  let π₀ : HomotopyCategory.mk x ⟶ Functor.Fiber.fiberInclusion.obj mh :=
    inv (HomotopyCategory.homMk e.toTruncated) ≫ eqToHom hx₀ ≫ hr.proj W mh
  have hπ₀ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t π₀ := by
    have h₁ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t
        (eqToHom hx₀ ≫ hr.proj W mh) := by
      have key : ∀ {X : ((truncation 2).obj M).HomotopyCategory} (h : X = hr.pair W mh),
          (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t (eqToHom h ≫ hr.proj W mh) := by
        rintro X rfl
        rw [eqToHom_refl, Category.id_comp]
        infer_instance
      exact key hx₀
    have := Functor.IsStronglyCocartesian.of_isIso (toBaseHo r ⋙ baseFunctor p)
      (𝟙 ((baseFunctor p).obj W.obj)) (inv (HomotopyCategory.homMk e.toTruncated))
    rw [← Category.id_comp W.t]
    infer_instance
  obtain ⟨π, hπ⟩ := TwoCells.exists_homMk_eq π₀
  rw [← hπ] at hπ₀
  have hπ₁ : (baseFunctor (r ≫ p)).IsStronglyCocartesian W.t
      (HomotopyCategory.homMk π.toTruncated) := by
    have key : ∀ P, toBaseHo r ⋙ baseFunctor p = P →
        (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian W.t
          (HomotopyCategory.homMk π.toTruncated) →
        P.IsStronglyCocartesian W.t (HomotopyCategory.homMk π.toTruncated) := by
      rintro P rfl h
      exact h
    exact key _ (toBaseHo_comp_baseFunctor _ _) hπ₀
  have hedge : ∀ {X : SSet.{u}} {q : X ⟶ NDelta.{u} 1} {R : (DeltaN.{u} 1)ᵒᵖ} {b c : X _⦋0⦌}
      (d : Edge b c) (i : Fin 2) (j : Fin 2) (hR : R = ordinal 1),
      SimplexCategory.δ (n := 0) j = SimplexCategory.const ⦋0⦌ ⦋1⦌ i →
      (baseFunctor q).IsHomLift (eqToHom hR ≫ vertexHom 1 i)
        (HomotopyCategory.homMk d.toTruncated) →
      q.app _ d.edge = (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) j)).edge := by
    intro X q R b c d i j hR hj h
    subst hR
    rw [eqToHom_refl, Category.id_comp] at h
    refine (mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) q d).symm.trans
      ((congrArg ComposableArrows.mk₁ (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) q d).symm).trans ?_)
    refine (congrArg ComposableArrows.arrowEquiv.symm
      (arrowMk_eq_of_isHomLift (baseFunctor q) (vertexHom 1 i)
        (HomotopyCategory.homMk d.toTruncated))).trans ?_
    exact congrArg (fun g => ComposableArrows.mk₁ (DualWords.ordHom g)) hj.symm
  have hpπ : (r ≫ p).app _ π.edge = (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 0)).edge :=
    hedge π (Fin.last 1) 0 (baseFunctor_obj_deltaUnderlying a) (by decide)
      hπ₁.toIsHomLift
  have hcπ : IsCoCartesianEdge (r ≫ p) π.edge :=
    isCoCartesianEdge_of_isStronglyCocartesian hM.isCoCartesianFibration π W.t
  have hxq : (baseFunctor (r ≫ p)).obj (HomotopyCategory.mk x) = ordinal 1 :=
    (IsHomLift.domain_eq (baseFunctor (r ≫ p)) W.t (HomotopyCategory.homMk π.toTruncated)).trans
      (baseFunctor_obj_deltaUnderlying a)
  obtain ⟨y, c, hpc, hcc⟩ := IsCoCartesianFibration.exists_edge
    (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p)) hM.isCoCartesianFibration x
    (eqToHom hxq ≫ vertexHom 1 0)
  have hc : (r ≫ p).app _ c.edge = (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 1)).edge := by
    refine hedge c 0 1 hxq (by decide) ?_
    exact isHomLift_homMk (D := (DeltaN.{u} 1)ᵒᵖ) (p := r ≫ p) c _ hpc
  have hy : y ∈ (tensoredUnderlying p r).obj (op ⦋0⦌) := (vertex_mem_fibre_iff _ _ _).2
    ((congrArg ((r ≫ p).app _) c.tgt_eq.symm).trans ((δ_naturality_apply (r ≫ p) 0 c.edge).trans
      ((congrArg ((NDelta.{u} 1).δ 0) hc).trans
        (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 1)).tgt_eq)))
  exact ⟨x, ⟨y, hy⟩, π, c, hx, ⟨hpπ, hcπ⟩, hc, hcc⟩

end InfinityCat
