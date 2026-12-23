import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.FibreInitial
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.Universal
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Arrows of coCartesian sections that are universal at every point

Let `U : M ⟶ N` be a map of coCartesian fibrations that preserves coCartesian edges and `e` an
arrow from a coCartesian section of `N` to the image of one of `M`.  If the value of `e` at every
point is universal to `U` in its fibre, then `e` is universal to the map of categories of
coCartesian sections.  Nothing is asked about transport: the values of `e` are carried to one
another.

## Main results

* `InfinityCat.vertArrows.leftFibrations_objects`: vertical arrows over their two objects;
* `InfinityCat.isUniversalArrow_sections`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {M N S K : SSet.{u}} {p : M ⟶ S} {q : N ⟶ S} {U : M ⟶ N} {u : K ⟶ S} {y : K ⟶ N}

namespace vertArrows

/-- The two objects of a vertical arrow. -/
def objects (hp' : U ≫ q = p) (hu : y ≫ q = u) : vertArrows q y U ⟶ pullback u p :=
  pullback.lift (π₀ q y U) (π₁ q y U) (by rw [← hu, ← hp', π₁_comp_eq])

/-- Vertical arrows out of the values of a coCartesian section form a left fibration over their
objects. -/
theorem leftFibrations_objects [InnerFibration q] (hp' : U ≫ q = p) (hu : y ≫ q = u)
    (hy : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (y.app _ e)) :
    SSet.leftFibrations (objects hp' hu) := by
  let a : pullback u p ⟶ N := pullback.fst u p ≫ y
  let b : pullback u p ⟶ N := pullback.snd u p ≫ U
  have hab : a ≫ q = b ≫ q := by
    rw [Category.assoc, hu, Category.assoc, hp', pullback.condition]
  have h := sectionArrows.leftFibrations_proj_of_source (q := q) (a := a) (b := b) hab
    fun e => hy _
  intro _ _ i hi
  refine ⟨fun {f v} sq => ?_⟩
  have := h i hi
  have hf₀ : f ≫ π₀ q y U = i ≫ v ≫ pullback.fst u p := by
    rw [← reassoc_of% sq.w, objects, pullback.lift_fst]
  have hf₁ : f ≫ π₁ q y U = i ≫ v ≫ pullback.snd u p := by
    rw [← reassoc_of% sq.w, objects, pullback.lift_snd]
  obtain ⟨m, hm, hma⟩ := sectionArrows.exists_lift (q := q) (a := a) (b := b) (i ≫ v) (arrow f)
    (by rw [endIncl_zero_arrow, reassoc_of% hf₀, Category.assoc])
    (by rw [endIncl_one_arrow, reassoc_of% hf₁, Category.assoc])
    (by rw [arrow_comp_proj, reassoc_of% hf₀]; simp only [a, Category.assoc])
  have sq' : CommSq m i (sectionArrows.proj q a b) v := ⟨hm⟩
  obtain ⟨l, hl₀, hl₁, hla⟩ := exists_lift (q := q) (f₀ := y) (f₁ := U) (v ≫ pullback.fst u p)
    (v ≫ pullback.snd u p) (sectionArrows.arrow sq'.lift)
    (by rw [sectionArrows.endIncl_zero_arrow, reassoc_of% sq'.fac_right, Category.assoc])
    (by rw [sectionArrows.endIncl_one_arrow, reassoc_of% sq'.fac_right, Category.assoc])
    (by
      rw [sectionArrows.arrow_comp_proj, reassoc_of% sq'.fac_right]
      simp only [a, Category.assoc])
  refine ⟨⟨⟨l, hom_ext ?_ ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, hl₀, hf₀]
  · rw [Category.assoc, hl₁, hf₁]
  · rw [arrow_comp, hla, ← sectionArrows.arrow_comp, sq'.fac_left, hma]
  · rw [Category.assoc, objects, pullback.lift_fst, hl₀]
  · rw [Category.assoc, objects, pullback.lift_snd, hl₁]

/-- The universal values of a section of vertical arrows, with targets moving along coCartesian
edges, are initial over the base. -/
theorem isInitialOver_section [Quasicategory S] [Quasicategory K] (hp' : U ≫ q = p)
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hU : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (U.app _ e)) (hu : y ≫ q = u)
    (hy : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (y.app _ e)) (σ : K ⟶ vertArrows q y U)
    (hσ : σ ≫ π₀ q y U = 𝟙 K) (hσc : ∀ e, IsCoCartesianEdge p ((σ ≫ π₁ q y U).app _ e))
    (hσu : ∀ k, IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu (σ.app _ k))) (k : K _⦋0⦌) :
    IsInitialOver (π₀ q y U) (σ.app _ k) := by
  have := hq.1
  have := hp.1
  have : InnerFibration (π₀ q y U) := by
    have : InnerFibration (U ≫ q) := hp'.symm ▸ hp.1
    exact innerFibration_π₀
  have hK : IsCoCartesianFibration (pullback.fst u p) :=
    hp.of_isPullback (IsPullback.of_hasPullback u p).flip
  have hσπ : ∀ {n} (x : K.obj n), (π₀ q y U).app n (σ.app n x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) x
  have hr₀ : objects hp' hu ≫ pullback.fst u p = π₀ q y U := pullback.lift_fst _ _ _
  have hr₁ : objects hp' hu ≫ pullback.snd u p = π₁ q y U := pullback.lift_snd _ _ _
  have hr : ∀ d : (vertArrows q y U) _⦋1⦌, IsCoCartesianEdge p ((π₁ q y U).app _ d) →
      IsCoCartesianEdge (pullback.fst u p) ((objects hp' hu).app _ d) := fun d hd =>
    .of_isPullback (IsPullback.of_hasPullback u p).flip (by
      rwa [← NatTrans.comp_app_apply, hr₁])
  refine isInitialOver_of_isFibrewiseInitialOver (qY := 𝟙 K) (𝒴 := fun _ => True)
    (hasForwardTransport_source hp' hq hp hU hy)
    (fun A L i _ a H g hH hg hg₀ _ => ⟨H, Category.comp_id _, by rw [← hg, Category.comp_id],
      hH.trans (Category.comp_id _), fun _ => trivial⟩)
    (fun w => by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ hp.1 _)
    (fun _ _ => trivial) fun z' ee hee => ?_
  let d := σ.app _ ((π₀ q y U).app _ ee.edge)
  have hk : K.δ 1 ((π₀ q y U).app _ ee.edge) = k := by
    rw [← SSet.δ_naturality_apply, ee.src_eq, hσπ]
  obtain ⟨ε, hε, hεπ⟩ := exists_invertible_edge_of_lifts hK.1 (leftFibrations_objects hp' hu hy)
    d ee.edge (by rw [ee.src_eq, ← SSet.δ_naturality_apply, hk])
    (by rw [hr₀]; exact (hσπ _).symm) (hr d (hσc _)) (hr _ hee)
  rw [hr₀] at hεπ
  have h := isFibrewiseInitialOver_id_of_isUniversalArrow hp' hu _
    (hσu (K.δ 0 ((π₀ q y U).app _ ee.edge)))
  rw [SSet.δ_naturality_apply] at h
  exact ee.tgt_eq ▸ h.of_edge ε hε hεπ

end vertArrows

variable {B T : SSet.{u}} {p : M ⟶ B} {q : N ⟶ B} {g : K ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- **An arrow of coCartesian sections is universal as soon as all its values are.** -/
theorem isUniversalArrow_sections [Quasicategory B] [Quasicategory K] (hp' : U ≫ q = p)
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hU : MapsCoCartesianEdges p q U) (hu : y ≫ q = lift (𝟙 K) (SSet.const t) ≫ g)
    {Y : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) _⦋0⦌}
    (hY : fibreSections.family (SSet.const Y : Δ[0] ⟶ _) = fst K Δ[0] ≫ y)
    {A : (fibre (coCartesianSectionsProj p g) t : SSet.{u}) _⦋0⦌}
    (e : Edge Y ((fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t).app _ A))
    (he : ∀ k, ∃ (x : (fibre p ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}) _⦋0⦌)
      (a : Edge (X := (fibre q ((lift (𝟙 K) (SSet.const t) ≫ g).app _ k) : SSet.{u}))
        ⟨y.app _ k, vertArrows.app_mem_fibre hu k⟩ ((fibreMap U hp' _).app _ x)),
      x.1 = (fibreSections.family (SSet.const A : Δ[0] ⟶ _)).app _
          (k, stdSimplex.obj₀Equiv.symm 0) ∧
        a.edge.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
          fibreSections.family (SSet.yonedaEquiv.symm e.edge)) ∧
        IsUniversalArrow (fibreMap U hp' _) a) :
    IsUniversalArrow (fibreMap (sectionsMap (g := g) hp' hU) (sectionsMap_base hp' hU) t) e := by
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
  -- the values of the arrow, as a section of the vertical arrows
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_vertArrows_of_underObjects hp' hU hu hY'
    (SSet.const (underObjects.ofEdge e) : Δ[0] ⟶ _)
  let ι : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  have hι : ∀ W : SSet.{u}, fst K W ≫ ι = K ◁ stdSimplex.isTerminalObj₀.from W := fun W =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [ι])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hσ : (ι ≫ m) ≫ vertArrows.π₀ q y U = 𝟙 K := by
    rw [Category.assoc, hm₀, lift_fst]
  have hA : ∀ W : SSet.{u}, fibreSections.family (SSet.const A : W ⟶ _) =
      fst K W ≫ (ι ≫ m) ≫ vertArrows.π₁ q y U := fun W => by
    rw [Category.assoc, hm₁, reassoc_of% hι, ← fibreSections.family_comp, const_comp, comp_const,
      underObjects.base_ofEdge]
  have hη : fibreSections.family (SSet.yonedaEquiv.symm e.edge) =
      lift (snd K Δ[1]) (fst K Δ[1]) ≫ vertArrows.arrow (ι ≫ m) := by
    rw [vertArrows.arrow_comp, hma, underObjects.homotopy_const_ofEdge, fibreSections.family_comp]
    simp only [← Category.assoc]
    refine Eq.trans (Category.id_comp _).symm (congrArg (· ≫ _) ?_)
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [ι]) (by simp)
  refine underObjects.isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_ofEdge_of_section hp' hU hu hy hY' (ι ≫ m) hσ
      (vertArrows.isInitialOver_section hp' hq hp hU hu hy (ι ≫ m) hσ (fun ε => ?_) fun k => ?_)
      hA e hη)
  · have h := fibreSections.isCoCartesianEdge_family (SSet.const A : Δ[0] ⟶ _) ε o
    rw [hA] at h
    exact h
  · obtain ⟨x, a, hx, ha, hu'⟩ := he k
    have hk : (vertArrows.π₀ q y U).app _ ((ι ≫ m).app _ k) = k :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) k :)
    have hx' : x.1 = (vertArrows.π₁ q y U).app _ ((ι ≫ m).app _ k) := by
      rw [hx, hA]
      rfl
    have ha' : a.edge.1 = cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) ((ι ≫ m).app _ k)))
        (stdSimplex.obj₀Equiv.symm 0) := by
      rw [ha, hη, ← vertArrows.cylinderEdge_whiskerLeft_app, cylinderEdge, ← Category.assoc]
      congr 2
    generalize (ι ≫ m).app _ k = z at hk hx' ha'
    subst hk
    exact hu'.of_endpoints_eq rfl (Subtype.ext hx') _ (Subtype.ext ha'.symm)

end InfinityCat
