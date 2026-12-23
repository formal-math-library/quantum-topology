import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionFamilies
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.Initial
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.IntegralTransform.BaseChange.Sections

/-!
# Universal arrows of coCartesian sections from pointwise ones

Let `U : M ⟶ N` be a map of coCartesian fibrations over `B` that preserves coCartesian edges and
`Y` a coCartesian section of `N` over `g (-, t) : K ⟶ B`.  If every value of `Y` has a universal
arrow to `U` in its fibre and universal arrows stay universal under transport along the edges of
`K`, then there is a coCartesian section `A` of `M` with an arrow `Y ⟶ U A` that is universal to
the map of categories of coCartesian sections, and universal at every point.  This glues partial
left adjoints along a cover: `K` is then the nerve of the cover and the condition on edges is base
change along its maps.

## Main results

* `InfinityCat.fibreSections.family_sectionsMap`: the map of sections is composition.
* `InfinityCat.exists_isUniversalArrow_sections`: the universal arrow of sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {M N B K T Z : SSet.{u}} {p : M ⟶ B} {q : N ⟶ B} {U : M ⟶ N} {g : K ⊗ T ⟶ B}
  {t : T _⦋0⦌}

/-- The family of the image of sections is the family followed by the map. -/
theorem fibreSections.family_sectionsMap (hp' : U ≫ q = p) (hU : MapsCoCartesianEdges p q U)
    (φ : Z ⟶ (fibre (coCartesianSectionsProj p g) t : SSet.{u})) :
    fibreSections.family (φ ≫ fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t) =
      fibreSections.family φ ≫ U := by
  rw [family, family, fibreMap, Category.assoc φ, Subcomplex.lift_ι, ← Category.assoc φ,
    Category.assoc _ (sectionsMap hp' hU), MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left (sectionsMap hp' hU), whiskerLeft_sectionsMap,
    ← Category.assoc, ← MonoidalClosed.uncurry_natural_left]

/-- Cylinders on families, as families of cylinders. -/
noncomputable abbrev cylinderToFamily (K Z : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ K ⊗ (Z ⊗ Δ[1]) :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))

/-- Families of cylinders, as cylinders on families. -/
noncomputable abbrev familyToCylinder (K Z : SSet.{u}) :
    K ⊗ (Z ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _))

/-- The objects under a section give vertical arrows out of its values, pointwise. -/
theorem exists_vertArrows_of_underObjects (hp' : U ≫ q = p) (hU : MapsCoCartesianEdges p q U)
    {y : K ⟶ N} (hu : y ≫ q = lift (𝟙 K) (SSet.const t) ≫ g)
    {Y : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) _⦋0⦌}
    (hY : ∀ W : SSet.{u}, fibreSections.family (SSet.const Y : W ⟶ _) = fst K W ≫ y)
    (f : Z ⟶ underObjects (fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t) Y) :
    ∃ m : K ⊗ Z ⟶ vertArrows q y U, m ≫ vertArrows.π₀ q y U = fst K Z ∧
      m ≫ vertArrows.π₁ q y U = fibreSections.family (f ≫ underObjects.base _ _) ∧
      vertArrows.arrow m =
        cylinderToFamily K Z ≫ fibreSections.family (underObjects.homotopy f) := by
  refine vertArrows.exists_lift (q := q) (f₀ := y) (f₁ := U) _ _ _ ?_ ?_ ?_
  · rw [← Category.assoc, show endIncl 0 (K ⊗ Z) ≫ cylinderToFamily K Z = K ◁ ι₀ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
        (by simp) (by simp)), ← fibreSections.family_comp, (underObjects.homotopy_ends f).1, hY]
  · rw [← Category.assoc, show endIncl 1 (K ⊗ Z) ≫ cylinderToFamily K Z = K ◁ ι₁ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
        (by simp) (by simp)), ← fibreSections.family_comp, (underObjects.homotopy_ends f).2,
      fibreSections.family_sectionsMap]
  · rw [Category.assoc, fibreSections.family_over, hu, lift_fst_assoc, Category.assoc]

/-- A section of the vertical arrows out of the values of a section, with targets moving along
coCartesian edges, is an edge of coCartesian sections into the image of its targets. -/
theorem exists_edge_of_vertArrows_section (hp' : U ≫ q = p) (hU : MapsCoCartesianEdges p q U)
    {y : K ⟶ N} (hu : y ≫ q = lift (𝟙 K) (SSet.const t) ≫ g)
    (hy : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (y.app _ e))
    {Y : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) _⦋0⦌}
    (hY : ∀ W : SSet.{u}, fibreSections.family (SSet.const Y : W ⟶ _) = fst K W ≫ y)
    (σ : K ⟶ vertArrows q y U) (hσπ : σ ≫ vertArrows.π₀ q y U = 𝟙 K)
    (hσc : ∀ e, IsCoCartesianEdge p ((σ ≫ vertArrows.π₁ q y U).app _ e)) :
    ∃ (A : (fibre (coCartesianSectionsProj p g) t : SSet.{u}) _⦋0⦌)
      (e : Edge Y ((fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t).app _ A)),
      (∀ W : SSet.{u}, fibreSections.family (SSet.const A : W ⟶ _) =
        fst K W ≫ σ ≫ vertArrows.π₁ q y U) ∧
      fibreSections.family (SSet.yonedaEquiv.symm e.edge) =
        lift (snd K Δ[1]) (fst K Δ[1]) ≫ vertArrows.arrow σ := by
  have hσp : σ ≫ vertArrows.π₁ q y U ≫ p = lift (𝟙 K) (SSet.const t) ≫ g := by
    rw [← hp', vertArrows.π₁_comp_eq, hu, reassoc_of% hσπ]
  obtain ⟨α, hα⟩ := fibreSections.exists_family_eq (q := p) (g := g) (t := t)
    (fst K (Δ[0] : SSet.{u}) ≫ σ ≫ vertArrows.π₁ q y U)
    (by rw [Category.assoc, Category.assoc, hσp]) (fun e _ => hσc e)
  obtain ⟨η, hη⟩ := fibreSections.exists_family_eq (q := q) (g := g) (t := t)
    (lift (snd K Δ[1]) (fst K Δ[1]) ≫ vertArrows.arrow σ)
    (by rw [Category.assoc, vertArrows.arrow_comp_proj, lift_snd_assoc, hu, reassoc_of% hσπ])
    (fun e j => by
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
      have hval : (lift (snd K (Δ[1] : SSet.{u})) (fst K Δ[1]) ≫ vertArrows.arrow σ).app _
          (e, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm ε)) =
            (endIncl ε K ≫ vertArrows.arrow σ).app _ e :=
        congrArg ((vertArrows.arrow σ).app _) (Prod.ext (const_app_one (A := K)
          (stdSimplex.obj₀Equiv.symm ε) e).symm rfl)
      rw [hval]
      match ε with
      | 0 =>
        rw [vertArrows.endIncl_zero_arrow, reassoc_of% hσπ]
        exact hy e
      | 1 =>
        rw [vertArrows.endIncl_one_arrow, ← Category.assoc, NatTrans.comp_app_apply]
        exact hU _ (hσc e))
  let A := SSet.yonedaEquiv α
  have hA : ∀ W : SSet.{u}, fibreSections.family (SSet.const A : W ⟶ _) =
      fst K W ≫ σ ≫ vertArrows.π₁ q y U := fun W => by
    rw [show (SSet.const A : W ⟶ (fibre (coCartesianSectionsProj p g) t : SSet.{u})) =
        stdSimplex.isTerminalObj₀.from W ≫ α by
      rw [← SSet.yonedaEquiv.symm_apply_apply α, SSet.yonedaEquiv_symm_zero, comp_const],
      fibreSections.family_comp, hα, whiskerLeft_fst_assoc]
  let G := fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t
  have hη₀ : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ η = SSet.const Y := by
    refine fibreSections.hom_ext ?_
    rw [fibreSections.family_comp, hη, hY, ← Category.assoc,
      show K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          lift (snd K Δ[1]) (fst K Δ[1]) = fst K Δ[0] ≫ endIncl 0 K from
        CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp),
      Category.assoc, vertArrows.endIncl_zero_arrow, reassoc_of% hσπ]
  have hη₁ : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ η =
      SSet.const A ≫ G := by
    refine fibreSections.hom_ext ?_
    rw [fibreSections.family_comp, hη, fibreSections.family_sectionsMap, hA, ← Category.assoc,
      show K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          lift (snd K Δ[1]) (fst K Δ[1]) = fst K Δ[0] ≫ endIncl 1 K from
        CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp),
      Category.assoc, vertArrows.endIncl_one_arrow, Category.assoc, Category.assoc]
  rw [const_comp, const_comp] at hη₁
  rw [const_comp] at hη₀
  let e : Edge Y (G.app _ A) := Edge.mk (SSet.yonedaEquiv η)
    ((δ_one_yonedaEquiv η).trans
      (by simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hη₀))
    ((δ_zero_yonedaEquiv η).trans
      (by simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hη₁))
  refine ⟨A, e, hA, ?_⟩
  simp only [e, Edge.mk_edge, Equiv.symm_apply_apply]
  exact hη

/-- A section of vertical arrows with initial values gives a strongly initial object under the
section, as an edge of coCartesian sections. -/
theorem isStronglyInitial_ofEdge_of_section (hp' : U ≫ q = p) (hU : MapsCoCartesianEdges p q U)
    {y : K ⟶ N} (hu : y ≫ q = lift (𝟙 K) (SSet.const t) ≫ g)
    (hy : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (y.app _ e))
    {Y : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) _⦋0⦌}
    (hY : ∀ W : SSet.{u}, fibreSections.family (SSet.const Y : W ⟶ _) = fst K W ≫ y)
    (σ : K ⟶ vertArrows q y U) (hσπ : σ ≫ vertArrows.π₀ q y U = 𝟙 K)
    (hσi : ∀ k, IsInitialOver (vertArrows.π₀ q y U) (σ.app _ k))
    {A : (fibre (coCartesianSectionsProj p g) t : SSet.{u}) _⦋0⦌}
    (hA : ∀ W : SSet.{u}, fibreSections.family (SSet.const A : W ⟶ _) =
      fst K W ≫ σ ≫ vertArrows.π₁ q y U)
    (e : Edge Y ((fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t).app _ A))
    (he : fibreSections.family (SSet.yonedaEquiv.symm e.edge) =
      lift (snd K Δ[1]) (fst K Δ[1]) ≫ vertArrows.arrow σ) :
    IsStronglyInitial (underObjects.ofEdge e) := by
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let G := fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t
  obtain ⟨x₀, hx₀⟩ := exists_hom_sections (π := vertArrows.π₀ q y U) (u := 𝟙 K)
    (fst K (Δ[0] : SSet.{u}) ≫ σ) (by rw [Category.assoc, hσπ])
  have hxi : IsStronglyInitial (SSet.yonedaEquiv x₀) := isStronglyInitial_sections _ fun k => by
    have : ((homVertexEquiv K _).symm (SSet.yonedaEquiv x₀).1).app _ k = σ.app _ k := by
      rw [show (SSet.yonedaEquiv x₀).1 =
          (x₀ ≫ (sections (vertArrows.π₀ q y U) (𝟙 K)).ι).app _ o from
            congrArg Subtype.val (((congrArg (fun w => w.app _ o)
              (show x₀ = SSet.const (SSet.yonedaEquiv x₀) by
                rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply])).trans
              (const_app_vertex _ _))).symm,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, hx₀]
      rfl
    exact this.symm ▸ hσi k
  intro n f hf
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_vertArrows_of_underObjects hp' hU hu hY f
  obtain ⟨s, hs⟩ := exists_hom_sections (π := vertArrows.π₀ q y U) (u := 𝟙 K) m
    (by rw [hm₀, Category.comp_id])
  let c : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryVertex n 0)
  have hc : c ≫ f = SSet.const (underObjects.ofEdge e) := by
    rw [← hf]
    exact const_comp _ _
  obtain ⟨τ, hτ⟩ := hxi n s (by
    have h : c ≫ s = x₀ := by
      refine sections_hom_ext ?_
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hs, hx₀]
      refine vertArrows.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hm₀, whiskerLeft_fst, Category.assoc, hσπ, Category.comp_id]
      · rw [Category.assoc, hm₁, ← fibreSections.family_comp, reassoc_of% hc, const_comp,
          underObjects.base_ofEdge, hA, Category.assoc]
      · rw [vertArrows.arrow_comp, hma, ← Category.assoc,
          show (Δ[1] : SSet.{u}) ◁ (K ◁ c) ≫ cylinderToFamily K _ =
              cylinderToFamily K Δ[0] ≫ K ◁ (c ▷ Δ[1]) from
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
              (by simp) (by simp)),
          Category.assoc, ← fibreSections.family_comp, ← underObjects.homotopy_comp, hc,
          underObjects.homotopy_const_ofEdge, fibreSections.family_comp]
        rw [he, vertArrows.arrow_comp]
        simp only [← Category.assoc]
        refine congrArg (· ≫ vertArrows.arrow σ) ?_
        exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← h]
    simp [c, SSet.yonedaEquiv_const, const_comp])
  let mτ : K ⊗ Δ[n + 1] ⟶ vertArrows q y U :=
    MonoidalClosed.uncurry (τ ≫ (sections (vertArrows.π₀ q y U) (𝟙 K)).ι)
  have hτ₀ : mτ ≫ vertArrows.π₀ q y U = fst K _ := by
    rw [uncurry_sections_comp, Category.comp_id]
  have hτm : K ◁ ∂Δ[n + 1].ι ≫ mτ = m := by
    rw [← MonoidalClosed.uncurry_natural_left, reassoc_of% hτ, hs]
  have hvert : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      v ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun v => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hψe : ∀ (e : K _⦋1⦌) (v : (Δ[n + 1] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p
        ((mτ ≫ vertArrows.π₁ q y U).app _ (e, (Δ[n + 1] : SSet.{u}).σ 0 v)) := fun e v => by
    have h := fibreSections.isCoCartesianEdge_family (f ≫ underObjects.base _ _) e ⟨v, hvert v⟩
    rw [← hm₁, ← hτm, Category.assoc] at h
    exact h
  have hτp : mτ ≫ vertArrows.π₁ q y U ≫ p = fst K _ ≫ lift (𝟙 K) (SSet.const t) ≫ g := by
    rw [← hp', vertArrows.π₁_comp_eq, hu, reassoc_of% hτ₀]
  obtain ⟨ψ, hψ⟩ := fibreSections.exists_family_eq (q := p) (g := g) (t := t)
    (mτ ≫ vertArrows.π₁ q y U) (by rw [Category.assoc, hτp]) hψe
  obtain ⟨ω, hω⟩ := fibreSections.exists_family_eq (q := q) (g := g) (t := t)
    (familyToCylinder K Δ[n + 1] ≫ vertArrows.arrow mτ)
    (by
      rw [Category.assoc, vertArrows.arrow_comp_proj, hu, reassoc_of% hτ₀, lift_snd_assoc,
        lift_fst_assoc])
    (fun e j => by
      obtain ⟨v, j⟩ := j
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
      have hval : (familyToCylinder K Δ[n + 1] ≫ vertArrows.arrow mτ).app _
          (e, (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).σ 0 (v, stdSimplex.obj₀Equiv.symm ε)) =
            (endIncl ε (K ⊗ Δ[n + 1]) ≫ vertArrows.arrow mτ).app _
              (e, (Δ[n + 1] : SSet.{u}).σ 0 v) :=
        congrArg ((vertArrows.arrow mτ).app _) (Prod.ext (const_app_one
          (A := (K ⊗ Δ[n + 1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm ε)
          (e, (Δ[n + 1] : SSet.{u}).σ 0 v)).symm rfl)
      rw [hval]
      match ε with
      | 0 =>
        rw [vertArrows.endIncl_zero_arrow, reassoc_of% hτ₀]
        exact hy e
      | 1 =>
        rw [vertArrows.endIncl_one_arrow, ← Category.assoc]
        exact hU _ (hψe e v))
  have hω₀ : ι₀ ≫ ω = SSet.const Y := fibreSections.hom_ext (by
    rw [fibreSections.family_comp, hω, hY, ← Category.assoc,
      show K ◁ ι₀ ≫ familyToCylinder K Δ[n + 1] = endIncl 0 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
          (by simp) (by simp)), vertArrows.endIncl_zero_arrow, reassoc_of% hτ₀])
  have hω₁ : ι₁ ≫ ω = ψ ≫ G := fibreSections.hom_ext (by
    rw [fibreSections.family_comp, hω, fibreSections.family_sectionsMap, hψ, ← Category.assoc,
      show K ◁ ι₁ ≫ familyToCylinder K Δ[n + 1] = endIncl 1 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
          (by simp) (by simp)), vertArrows.endIncl_one_arrow, Category.assoc])
  refine ⟨underObjects.mk ψ ω hω₀ hω₁, underObjects.hom_ext ?_ ?_⟩
  · refine fibreSections.hom_ext ?_
    rw [Category.assoc, underObjects.mk_base, fibreSections.family_comp, hψ, reassoc_of% hτm, hm₁]
  · refine fibreSections.hom_ext ?_
    rw [underObjects.homotopy_comp, underObjects.homotopy_mk, fibreSections.family_comp, hω,
      ← Category.assoc,
      show K ◁ (∂Δ[n + 1].ι ▷ Δ[1]) ≫ familyToCylinder K Δ[n + 1] =
          familyToCylinder K (∂Δ[n + 1] : SSet.{u}) ≫ (Δ[1] : SSet.{u}) ◁ (K ◁ ∂Δ[n + 1].ι) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
          (by simp) (by simp)),
      Category.assoc, ← vertArrows.arrow_comp, hτm, hma, ← Category.assoc,
      show familyToCylinder K (∂Δ[n + 1] : SSet.{u}) ≫ cylinderToFamily K _ = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (CartesianMonoidalCategory.hom_ext _ _
          (by simp) (by simp)), Category.id_comp]

/-- **Universal arrows of coCartesian sections from pointwise ones.**  If the values of a
coCartesian section have universal arrows to `U` in their fibres, which stay universal along the
edges of the base, the section has a universal arrow to the map of coCartesian sections, which is
universal at every point. -/
theorem exists_isUniversalArrow_sections [Quasicategory B] [Quasicategory K]
    (hp' : U ≫ q = p) (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hU : MapsCoCartesianEdges p q U) {y : K ⟶ N}
    (hu : y ≫ q = lift (𝟙 K) (SSet.const t) ≫ g)
    (Y : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) _⦋0⦌)
    (hY : fibreSections.family (SSet.const Y : Δ[0] ⟶ _) = fst K Δ[0] ≫ y)
    (hfree : ∀ k, ∃ (x : (fibre p ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}) _⦋0⦌)
      (a : Edge (X := (fibre q ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}))
        ⟨y.app _ k, vertArrows.app_mem_fibre hu k⟩ ((fibreMap U hp' _).app _ x)),
      IsUniversalArrow (fibreMap U hp' _) a)
    (htransport : ∀ (k k' : K _⦋0⦌) (e : Edge k k')
      (x : (fibre p ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}) _⦋0⦌)
      (a : Edge (X := (fibre q ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}))
        ⟨y.app _ k, vertArrows.app_mem_fibre hu k⟩ ((fibreMap U hp' _).app _ x))
      (x' : (fibre p ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k') : SSet.{u}) _⦋0⦌)
      (a' : Edge (X := (fibre q ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k') : SSet.{u}))
        ⟨y.app _ k', vertArrows.app_mem_fibre hu k'⟩ ((fibreMap U hp' _).app _ x'))
      (f : Edge x.1 x'.1),
      IsUniversalArrow (fibreMap U hp' _) a → IsCoCartesianEdge p f.edge →
      p.app _ f.edge = (lift (𝟙 K) (SSet.const t) ≫ g).app _ e.edge →
      HomotopyCategory.homMk (e.map y).toTruncated ≫
          HomotopyCategory.homMk (a'.map (fibre q _).ι).toTruncated =
        HomotopyCategory.homMk (a.map (fibre q _).ι).toTruncated ≫
          HomotopyCategory.homMk (f.map U).toTruncated →
      IsUniversalArrow (fibreMap U hp' _) a') :
    ∃ (A : (fibre (coCartesianSectionsProj p g) t : SSet.{u}) _⦋0⦌)
      (e : Edge Y ((fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t).app _ A)),
      IsUniversalArrow (fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t) e ∧
      ∀ k, ∃ (x : (fibre p ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}) _⦋0⦌)
        (a : Edge (X := (fibre q ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}))
          ⟨y.app _ k, vertArrows.app_mem_fibre hu k⟩ ((fibreMap U hp' _).app _ x)),
        x.1 = (fibreSections.family (SSet.const A : Δ[0] ⟶ _)).app _
            (k, stdSimplex.obj₀Equiv.symm 0) ∧
          a.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
            fibreSections.family (SSet.yonedaEquiv.symm e.edge)) ∧
          IsUniversalArrow (fibreMap U hp' _) a := by
  have := hq.1
  have := hp.1
  have : InnerFibration (coCartesianSectionsProj p g) := innerFibration_familiesProj hp.1
  have : InnerFibration (coCartesianSectionsProj q g) := innerFibration_familiesProj hq.1
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hY' : ∀ W : SSet.{u}, fibreSections.family (SSet.const Y : W ⟶ _) = fst K W ≫ y :=
    fun W => by
    rw [show (SSet.const Y : W ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})) =
        stdSimplex.isTerminalObj₀.from W ≫ SSet.const Y from (comp_const _ _).symm,
      fibreSections.family_comp, hY, whiskerLeft_fst_assoc]
  have hy : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (y.app _ e) := fun e => by
    have h := fibreSections.isCoCartesianEdge_family (SSet.const Y : Δ[0] ⟶ _) e o
    rw [hY] at h
    exact h
  obtain ⟨σ, hσπ, hσi, hσu, hσc⟩ :=
    vertArrows.exists_section_isUniversalArrow hp' hq hp hU hu hy
      (vertArrows.isUniversalArrow_of_edge hp' hq hu htransport) hfree
  obtain ⟨A, e, hA, hη⟩ := exists_edge_of_vertArrows_section hp' hU hu hy hY' σ hσπ hσc
  refine ⟨A, e, underObjects.isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_ofEdge_of_section hp' hU hu hy hY' σ hσπ hσi hA e hη), fun k => ?_⟩
  have hk : (vertArrows.π₀ q y U).app _ (σ.app _ k) = k :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσπ _) k :)
  have hx : (fibreSections.family (SSet.const A : Δ[0] ⟶ _)).app _ (k, o) =
      (vertArrows.π₁ q y U).app _ (σ.app _ k) := by
    rw [hA]
    rfl
  have he : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      fibreSections.family (SSet.yonedaEquiv.symm e.edge)) =
        cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) (σ.app _ k)))
          (stdSimplex.obj₀Equiv.symm 0) := by
    rw [hη, ← vertArrows.cylinderEdge_whiskerLeft_app, cylinderEdge,
      ← Category.assoc]
    congr 2
  have hu' := hσu k
  generalize σ.app _ k = z at hk hx he hu'
  subst hk
  exact ⟨vertArrows.fibreTarget hp' hu z, vertArrows.fibreArrow hp' hu z, hx.symm, he.symm, hu'⟩

end InfinityCat
