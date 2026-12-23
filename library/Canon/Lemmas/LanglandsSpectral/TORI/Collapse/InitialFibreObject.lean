import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.FibreValues
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.NerveComparison
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.ZeroInitial

/-!
# Initial objects of fibres are zero

An object with contractible mapping spaces of a full part of the fibre over a tuple of a family on
correspondences in modules, containing the zero section, has values that are equivalent to zero:
its section is the end of a homotopy of sections from the zero section whose components are
coCartesian.  The part need not be a quasicategory, its edges are compared by their values.

## Main results

* `LanglandsSpectral.exists_zero_homotopy_of_isHomInitial`
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk)

noncomputable section

namespace LanglandsSpectral

/-- Chains of one arrow that are equal have heterogeneously equal arrows. -/
theorem heq_of_mk₁_eq {D : Type u} [Category.{u} D] {a b a' b' : D} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f') : HEq f f' :=
  congr_arg_heq (fun F : ComposableArrows D 1 => F.hom) h

/-- A monomorphism of simplicial sets is injective in each degree. -/
theorem app_injective_of_mono {A E : SSet.{u}} (T : A ⟶ E) [Mono T] (d : SimplexCategoryᵒᵖ) :
    Function.Injective (T.app d) :=
  (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app T).1 inferInstance d)

/-- The chain of the arrow of an edge in a nerve is the edge. -/
theorem mk₁_homEquiv_map {Y : SSet.{u}} {D : Type u} [Category.{u} D] (G : Y ⟶ nerve D)
    {a b : Y _⦋0⦌} (g : Edge a b) :
    ComposableArrows.mk₁ (nerve.homEquiv (g.map G)) = G.app _ g.edge :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

/-- The faces of the image of an edge are the images of its ends. -/
theorem δ_app_edge {A E : SSet.{u}} (T : A ⟶ E) {a : A _⦋0⦌} (γ : Edge a a) (i : Fin 2) :
    E.δ i (T.app _ γ.edge) = T.app _ a :=
  (NatTrans.naturality_apply T (SimplexCategory.δ i).op γ.edge).symm.trans
    (congrArg (T.app _) (match i with
      | 0 => γ.tgt_eq
      | 1 => γ.src_eq))

/-- A map of a category between the images of an object of a part comes from an edge of the part
if it is the image of an edge of the whole both of whose faces are that object. -/
theorem exists_edge_of_app_eq {A E : SSet.{u}} {D : Type u} [Category.{u} D] (T : A ⟶ E) [Mono T]
    (G : E ⟶ nerve D) {v : A _⦋0⦌}
    (m : nerveEquiv ((T ≫ G).app _ v) ⟶ nerveEquiv ((T ≫ G).app _ v)) {y : A _⦋1⦌} {e : E _⦋1⦌}
    (hy : T.app _ y = e) (he : ∀ i, E.δ i e = T.app _ v) {a b : D} {f : a ⟶ b}
    (hG : G.app _ e = ComposableArrows.mk₁ f) (hf : HEq f m) :
    ∃ g : Edge v v, nerve.homEquiv (g.map (T ≫ G)) = m := by
  have hd : ∀ i : Fin 2, A.δ i y = v := fun i => app_injective_of_mono T _
    ((NatTrans.naturality_apply T (SimplexCategory.δ i).op y).trans
      ((congrArg _ hy).trans (he i)))
  refine ⟨Edge.mk y (hd 1) (hd 0), eq_of_heq (HEq.trans ?_ hf)⟩
  exact heq_of_mk₁_eq ((mk₁_homEquiv_map _ _).trans ((congrArg (G.app _) hy).trans hG))

variable {k : Type u} [CommRing k] [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (InfinityCat.Operation π)}
  {β : W ⟶ DGAlgebra k} {σ₀ : ComposableArrows O 0}

omit [Algebra ℚ k] in
/-- The family of an object of the sections over the tuple is the section of its simplex. -/
theorem family_vertex {E : SSet.{u + 1}} {p : E ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
    {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s)
    {u₀ : (vertexSections ω β p σ₀) _⦋0⦌}
    (h : (toFibre ω β p σ₀).app _ u₀ = sectionSimplex hs) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      partPoints ω (constantChain σ₀ 0) ◁ SSet.yonedaEquiv.symm u₀ ≫ vertexFamily ω β p σ₀ = s := by
  have e : toLevel ω σ₀ 0 ≫ _ ◁ SSet.yonedaEquiv.symm u₀ ≫ vertexFamily ω β p σ₀ = s :=
    sectionSimplex_inj (hs := isCorrespondenceSection_toLevel ω β p σ₀ _) h
  refine Eq.trans ?_ e
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [lift_fst, lift_fst, collapse, restrict_eq_partsMap]
  refine ((partsMap_id (ω := ω) (σ₀ := σ₀) (n := 0)).symm.trans ?_)
  exact congrArg (partsMap ω σ₀) (OrderHom.ext _ _ (funext fun t => Subtype.ext (Prod.ext
    (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Subsingleton.elim (α := Fin 1) _ _)))))

omit [Algebra ℚ k] in
/-- The value of an object of the fibre. -/
theorem fibreValues_obj_eq [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    [InnerFibration (moduleFamilyProj k)] {Y : SSet.{u + 1}}
    (T : Y ⟶ tupleFibre ω β (moduleFamilyProj k) σ₀) {y : Y _⦋0⦌}
    {u₀ : (vertexSections ω β (moduleFamilyProj k) σ₀) _⦋0⦌}
    (e : (toFibre ω β (moduleFamilyProj k) σ₀).app _ u₀ = T.app _ y) :
    nerveEquiv ((T ≫ fibreValues ω β (moduleFamilyProj k) σ₀).app _ y) = HomotopyCategory.mk u₀ :=
  congrArg nerveEquiv ((congrArg ((fibreValues ω β (moduleFamilyProj k) σ₀).app _) e.symm).trans
    (fibreValues_toFibre_obj u₀))

/-- A vertex of an edge is one of its two faces. -/
theorem exists_eq_δ (w : ⦋0⦌ ⟶ ⦋1⦌) : ∃ i : Fin 2, w = SimplexCategory.δ i := by
  obtain h | h : w.toOrderHom 0 = (0 : Fin 2) ∨ w.toOrderHom 0 = (1 : Fin 2) :=
    (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (w.toOrderHom 0)
  · exact ⟨1, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => by
      fin_cases t; exact h))⟩
  · exact ⟨0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => by
      fin_cases t; exact h))⟩

omit [Algebra ℚ k] in
/-- Every map between the values of an object of a full part comes from an edge. -/
theorem exists_edge_homEquiv_eq [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    [InnerFibration (moduleFamilyProj k)] {Y : SSet.{u + 1}}
    (T : Y ⟶ tupleFibre ω β (moduleFamilyProj k) σ₀) [Mono T] (v : Y _⦋0⦌)
    (hT : ∀ e, (∀ i, (tupleFibre ω β (moduleFamilyProj k) σ₀).δ i e = T.app _ v) →
      ∃ y : Y _⦋1⦌, T.app _ y = e)
    (m : nerveEquiv ((T ≫ fibreValues ω β (moduleFamilyProj k) σ₀).app _ v) ⟶
      nerveEquiv ((T ≫ fibreValues ω β (moduleFamilyProj k) σ₀).app _ v)) :
    ∃ g : Edge v v,
      nerve.homEquiv (g.map (T ≫ fibreValues ω β (moduleFamilyProj k) σ₀)) = m := by
  obtain ⟨uv, huv⟩ := exists_toFibre_eq (T.app _ v)
  obtain ⟨γ, hγ⟩ := TwoCells.exists_homMk_eq (E := vertexSections ω β (moduleFamilyProj k) σ₀)
    (x := uv) (y := uv)
    (eqToHom (fibreValues_obj_eq T huv).symm ≫ m ≫ eqToHom (fibreValues_obj_eq T huv))
  have he : ∀ i : Fin 2, (tupleFibre ω β (moduleFamilyProj k) σ₀).δ i
      ((toFibre ω β (moduleFamilyProj k) σ₀).app _ γ.edge) = T.app _ v := fun i =>
    (δ_app_edge (toFibre ω β (moduleFamilyProj k) σ₀) γ i).trans huv
  obtain ⟨y, hy⟩ := hT _ he
  exact exists_edge_of_app_eq T _ m hy he (fibreValues_toFibre_map γ)
    ((heq_of_eq hγ).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

/-- **An initial object of a full part of a fibre that contains zero is zero**: its section is
joined to the zero section by a homotopy with coCartesian components. -/
theorem exists_zero_homotopy_of_isHomInitial {Y : SSet.{u + 1}}
    (j : Y ⟶ correspondenceFamily ω β (moduleFamilyProj k)) [Mono j]
    (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
      SSet.const (σ₀ : (nerve O) _⦋0⦌))
    (hfull : ∀ d (x : (correspondenceFamily ω β (moduleFamilyProj k)).obj d),
      x.1 = σ₀.whiskerLeft (OrderHom.const _ (0 : Fin 1)).monotone.functor →
      (∀ v : ⦋0⦌ ⟶ d.unop, (correspondenceFamily ω β (moduleFamilyProj k)).map v.op x ∈
        (SSet.Subcomplex.range j).obj _) → x ∈ (SSet.Subcomplex.range j).obj d)
    (z : Y _⦋0⦌) (hz : j.app _ z = (zeroFamily ω β).app (op ⦋0⦌) σ₀)
    {v : Y _⦋0⦌} (hv : IsHomInitial Y v) {s : partPoints ω (constantChain σ₀ 0) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (constantChain σ₀ 0) s)
    (hvs : j.app _ v = ⟨constantChain σ₀ 0, s, hs⟩) :
    ∃ h : partPoints ω (constantChain σ₀ 0) ⊗ Δ[1] ⟶ moduleFamily k,
      h ≫ moduleFamilyProj k = fst _ _ ≫ partPoints.base ω β (constantChain σ₀ 0) ∧
      SSet.ι₀ ≫ h = partPoints.base ω β (constantChain σ₀ 0) ≫ zeroTuples k ∧
      SSet.ι₁ ≫ h = s ∧
      ∀ c : (partPoints ω (constantChain σ₀ 0)) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
        (h.app _ ((partPoints ω (constantChain σ₀ 0)).σ 0 c,
          stdSimplex.objEquiv.symm (𝟙 _))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  obtain ⟨H, h₀, h₁, hc⟩ := exists_homotopy_of_proj_eq j hj hfull z hz
  let T : Y ⟶ tupleFibre ω β (moduleFamilyProj k) σ₀ :=
    SSet.Subcomplex.lift j (range_le_fibre _ _ _ hj)
  let G := T ≫ fibreValues ω β (moduleFamilyProj k) σ₀
  have hTv : T.app _ v = sectionSimplex hs := Subtype.ext hvs
  have : Mono T := mono_of_mono_fac (SSet.Subcomplex.lift_ι j _)
  obtain ⟨uv, huv⟩ := exists_toFibre_eq (T.app _ v)
  obtain ⟨uz, huz⟩ := exists_toFibre_eq (T.app _ z)
  have hlift := exists_edge_homEquiv_eq T v fun e he => by
    obtain ⟨y, hy⟩ := hfull _ e.1 (fst_eq_of_proj_eq
      (j := (fibre (correspondenceFamily.proj ω β (moduleFamilyProj k)) σ₀).ι)
      (fibre_ι_comp _ _) _ e) fun w => by
        obtain ⟨i, rfl⟩ := exists_eq_δ w
        exact ⟨v, (congrArg Subtype.val (he i)).symm⟩
    exact ⟨y, Subtype.ext hy⟩
  have hiso := isIso_component_of_isHomInitial G H h₀ h₁ hc hv hlift
  obtain ⟨γ, hγ⟩ := TwoCells.exists_homMk_eq (E := vertexSections ω β (moduleFamilyProj k) σ₀)
    (x := uz) (y := uv) (eqToHom (fibreValues_obj_eq T huz).symm ≫
      nerve.homEquiv ((homotopyComponent H h₀ h₁ v).map G) ≫
        eqToHom (fibreValues_obj_eq T huv))
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk γ (by rw [hγ]; infer_instance)
  have hzs : T.app _ z = sectionSimplex (σ₀ := σ₀) (n := 0)
      (isCorrespondenceSection_zero ω β (constantChain σ₀ 0)) := Subtype.ext (hz.trans
    (congrArg ((zeroFamily ω β).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      σ₀ = constantChain σ₀ 0)))
  refine ⟨partPoints ω (constantChain σ₀ 0) ◁ SSet.yonedaEquiv.symm γ.edge ≫
    vertexFamily ω β (moduleFamilyProj k) σ₀, whiskerLeft_vertexFamily_comp ω β _ σ₀ _, ?_, ?_,
    fun c => ?_⟩
  · refine Eq.trans ?_ (family_vertex (isCorrespondenceSection_zero ω β (constantChain σ₀ 0))
      (huz.trans hzs))
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, lift_snd_assoc, SSet.const_comp]
      exact congrArg SSet.const ((Edge.yonedaEquiv_symm_app_zero γ).trans
        ((congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ _ => f.app _ (stdSimplex.obj₀Equiv.symm 0))
          (SSet.yonedaEquiv_symm_zero uz)).trans (SSet.const_app_vertex _ _)).symm)
  · refine Eq.trans ?_ (family_vertex hs (huv.trans hTv))
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, lift_snd_assoc, SSet.const_comp]
      exact congrArg SSet.const ((Edge.yonedaEquiv_symm_app_one γ).trans
        ((congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ _ => f.app _ (stdSimplex.obj₀Equiv.symm 0))
          (SSet.yonedaEquiv_symm_zero uv)).trans (SSet.const_app_vertex _ _)).symm)
  · let ev := lift (SSet.const c) (𝟙 _) ≫ vertexFamily ω β (moduleFamilyProj k) σ₀
    have hcart := isCoCartesianEdge_of_isInvertibleEdge hp (γ.map ev)
      ⟨(I.map ev).ofEq rfl⟩
    refine Eq.mp (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_) hcart
    change (vertexFamily ω β (moduleFamilyProj k) σ₀).app _
        ((SSet.const c : _ ⟶ partPoints ω (constantChain σ₀ 0)).app _ γ.edge, γ.edge) =
      (vertexFamily ω β (moduleFamilyProj k) σ₀).app _
        ((partPoints ω (constantChain σ₀ 0)).σ 0 c, (SSet.yonedaEquiv.symm γ.edge).app _ _)
    rw [const_app_one_eq_σ]
    exact congrArg (fun t => (vertexFamily ω β (moduleFamilyProj k) σ₀).app (op ⦋1⦌)
      ((partPoints ω (constantChain σ₀ 0)).σ 0 c, t)) (SSet.yonedaEquiv_symm_app_id γ.edge).symm

end LanglandsSpectral

end
