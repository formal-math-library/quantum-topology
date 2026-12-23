import Canon.Lemmas.InfinityCat.CatElements.ClassifiedUnique
import Canon.Lemmas.InfinityCat.CatElements.RestrictedTransports
import Canon.Lemmas.InfinityCat.ModuleCategory.ConnectedMaps

/-!
# Diagrams on a cylinder with prescribed ends

A coCartesian fibration over `K × Δ¹` has a map between its ends, which leads from the part over the
first end to the part over the last.  Conversely let `g` be a map between the coCartesian fibrations
of two diagrams of infinity-categories on `K`, and let it preserve coCartesian edges.  Then `g` is
the map between the ends of a diagram on `K × Δ¹`, whose ends are equal to the two given diagrams.

## Main results

* `InfinityCat.isMapOfEnds_of_retraction`
* `InfinityCat.exists_connectsMaps`: the diagram, with the identifications of both ends.
* `InfinityCat.exists_isMapOfEnds_of_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open FurtherTheory InfinityCat.transportArrows
open InfinityCat.LeftStraighten InfinityCat.Straightening InfinityCat.SystemTransports

namespace InfinityCat

section Retraction

variable {K E F Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]} {a : F ⟶ E} {p : F ⟶ K} {q : Y ⟶ K}

/-- **A retraction to the last end** is the map between the ends on the part over the first end. -/
theorem isMapOfEnds_of_retraction [Quasicategory K] (sq : IsPullback a p P ι₀)
    (hq : IsCoCartesianFibration q) {g : E ⟶ Y} (hg : g ≫ q = P ≫ fst _ _)
    (hgc : ∀ e, IsCoCartesianEdge P e → IsCoCartesianEdge q (g.app _ e))
    (ht : IsEquivalenceOver (lastPart.proj P) q ((lastPart P).ι ≫ g)) :
    IsMapOfEnds P a q (a ≫ g) := by
  have := hq.1
  have := quasicategory_of_innerFibration q
  refine ⟨sq.lift _ _ start_comp, _, sq.lift_fst _ _ _, ht, ?_⟩
  rw [sq.lift_fst_assoc, ← Category.assoc (target P), target_ι]
  let A := coCartesianArrowsOver.arrow P (cylinderArrows K)
  let H := (β_ (transportArrows P) Δ[1]).hom ≫ MonoidalClosed.uncurry A ≫ g
  have hβ : ∀ i : Fin 2, lift (𝟙 (transportArrows P)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ _ Δ[1]).hom = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hend : ∀ i : Fin 2, lift (𝟙 (transportArrows P))
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = (A ≫ arrowEnd E i) ≫ g := fun i => by
    rw [reassoc_of% hβ i, ← Category.assoc, InfinityCat.lift_const_uncurry]
  have hH : H ≫ q = fst _ _ ≫ transportArrows.proj P := by
    simp only [H, Category.assoc]
    rw [hg, ← Category.assoc (MonoidalClosed.uncurry A), ← MonoidalClosed.uncurry_natural_right,
      coCartesianArrowsOver.arrow_map, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    simp
  have hH₀ : H ≫ q = fst _ _ ≫ (coCartesianArrowsOver.start _ _ ≫ g) ≫ q := by
    rw [hH, Category.assoc, hg, ← Category.assoc (coCartesianArrowsOver.start _ _), start_comp,
      Category.assoc, ι₀_fst, Category.comp_id]
  refine areNaturallyEquivalentOver_of_transformation H (hend 0) (hend 1) hH₀ fun k =>
    (isInvertibleEdge_iff_edge _).2 ?_
  have hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ H =
      (lift (𝟙 Δ[1]) (SSet.const k) ≫ MonoidalClosed.uncurry A) ≫ g := by
    rw [lift_braiding_hom_assoc, Category.assoc]
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hq.1 (Edge.mk' _) ?_ ?_
  · change IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))
    rw [hk, SSet.yonedaEquiv_comp, ← ihomEdge_app]
    exact hgc _ (coCartesianArrowsOver.isCoCartesianEdge_arrow k)
  · change K.IsInvertibleEdge (q.app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_fst_assoc, const_comp,
      SSet.yonedaEquiv_const_one]
    exact isInvertibleEdge_σ _

end Retraction

variable {K : SSet.{u}}

/-- Restricted systems have the transports of the systems. -/
theorem DiagramTransports.map_ofSystems_pull {A : SSet.{u}} (i : A ⟶ K) {E : Family K}
    {L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})}
    (hL : IsSystemsOn E L) (hL' : IsSystemsOn (E.pull i) (SSet.uliftFunctor.{u + 1, u}.map i ≫ L))
    {e d : SimplexCategoryᵒᵖ} (b : A.obj e) (c : Idx.{u} e)
    (x : ((simplexValue (L ≫ systemsToCatInfty) (i.app e b)).obj ⟨c⟩).carrier.obj d)
    (I : (out.{u} c.down).obj d) :
    (E.pullMap i).app d ((DiagramTransports.ofSystems hL').map b c x I) =
      (DiagramTransports.ofSystems hL).map (i.app e b) c x I := by
  have hg : snd _ _ ≫ SSet.yonedaEquiv.symm (i.app _ b) =
      (snd (Δ[0] : SSet.{u}) _ ≫ SSet.yonedaEquiv.symm b) ≫ i := by
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
  have key := SystemTransports.readMap_pull E i (L.app e ⟨i.app _ b⟩).1 hg (hL' e b)
    (hL e (i.app _ b))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app key d) _

/-- The fibration of restricted systems is the restriction of that of the systems. -/
theorem DiagramTransports.areNaturallyEquivalentOver_ofSystems_pull {A : SSet.{u}} (i : A ⟶ K)
    {E : Family K} [InnerFibration E.proj] [InnerFibration (E.pull i).proj]
    {L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})}
    (hL : IsSystemsOn E L)
    (hL' : IsSystemsOn (E.pull i) (SSet.uliftFunctor.{u + 1, u}.map i ≫ L)) :
    AreNaturallyEquivalentOver E.proj ((DiagramTransports.ofSystems hL').toFibration ≫ E.pullMap i)
      (elementsPull CatObj.forget i (L ≫ systemsToCatInfty) ≫
        (DiagramTransports.ofSystems hL).toFibration) :=
  DiagramTransports.areNaturallyEquivalentOver_toFibration (DiagramTransports.ofSystems hL)
    (DiagramTransports.ofSystems hL') (Family.pullMap_proj _ _)
    (DiagramTransports.map_ofSystems_pull i hL hL')

/-- The fibration of the systems is classified by their diagram. -/
theorem DiagramTransports.isClassifyingEquivalence_ofSystems [Quasicategory K] {E : Family K}
    (hE : Straightening.IsCoCartesianFamily E)
    {L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})}
    (hL : IsSystemsOn E L) : IsClassifyingEquivalence (L ≫ systemsToCatInfty) E.proj
      (have := hE.1; (DiagramTransports.ofSystems hL).toFibration) :=
  have := hE.1
  (DiagramTransports.ofSystems hL).isClassifyingEquivalence_toFibration hE
    (DiagramTransports.isCoCartesianEdge_ofSystems hL hE _) fun k =>
      have := (DiagramTransports.ofSystems hL).isIso_toFibre k
        (DiagramTransports.existsUnique_ofSystems hL _ k ⟨(0 : Fin 1)⟩)
      have : Quasicategory (fibre E.proj k : SSet.{u}) := quasicategory_fibre _ k
      isEquivalence_of_isIso _

/-- A map from the elements of a diagram on a cylinder that is an equivalence on the last end leads
between the ends. -/
theorem isMapOfEnds_of_restriction [Quasicategory K]
    {D : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}} {Y : SSet.{u}} {q : Y ⟶ K}
    (hq : IsCoCartesianFibration q) {G : catElements D ⟶ Y}
    (hG : G ≫ q = catElements.proj D ≫ fst _ _)
    (hGc : ∀ e, IsCoCartesianEdge (catElements.proj D) e → IsCoCartesianEdge q (G.app _ e))
    (ht : IsEquivalence (elementsPull CatObj.forget ι₁ D ≫ G))
    {g : catElements (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D) ⟶ Y}
    (hg : AreNaturallyEquivalentOver q (elementsPull CatObj.forget ι₀ D ≫ G) g) :
    IsMapOfEnds (catElements.proj D) (firstPart rfl) q g := by
  have := quasicategory_cylinder K
  have hP := isCoCartesianFibration_catElementsProj D
  have hl := isCoCartesianFibration_lastPart hP
  have := hl.1
  have := hq.1
  have := quasicategory_of_innerFibration (lastPart.proj (catElements.proj D))
  have := ht.1
  let e := (FurtherNotions.AssociatedMap.isPullback_lastPart (catElements.proj D)).isoIsPullback _ _
    (isPullback_elementsPull CatObj.forget ι₁ D)
  have he : e.hom ≫ elementsPull CatObj.forget ι₁ D = Subcomplex.ι _ :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have ht' : IsEquivalenceOver (lastPart.proj (catElements.proj D)) q (Subcomplex.ι _ ≫ G) := by
    refine IsEquivalence.isEquivalenceOver ?_ hl hq (by rw [Category.assoc, hG])
    refine (congrArg IsEquivalence ?_).mpr ((isEquivalence_of_isIso e.hom).comp ht)
    exact (congrArg (· ≫ G) he).symm.trans (Category.assoc _ _ _)
  have h := (isMapOfEnds_of_retraction (isPullback_elementsPull CatObj.forget ι₀ D) hq hG hGc
    ht').comp hP hq (CatTransfer.isEquivalenceOver_refl q) (f' := g) (by
      rw [Category.comp_id]
      exact CatTransfer.areNaturallyEquivalentOver_symm hq hg)
  exact (congrArg (fun a => IsMapOfEnds (catElements.proj D) a q g)
    (Category.id_comp (elementsPull CatObj.forget ι₀ D))).mpr h

/-- **Every map of fibrations is that of a diagram on the cylinder** whose ends are given. -/
theorem exists_connectsMaps [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {Y : SSet.{u}} {q : Y ⟶ K}
    {f' : catElements p' ⟶ Y} (hf' : IsClassifyingEquivalence p' q f') {g : catElements p ⟶ Y}
    (hg : g ≫ q = catElements.proj p)
    (hgc : ∀ e, IsCoCartesianEdge (catElements.proj p) e → IsCoCartesianEdge q (g.app _ e)) :
    ∃ (χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u})
      (h₀ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ)
      (h₁ : p' = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ χ), ConnectsMaps h₀ h₁ q g f' := by
  have hq := hf'.1
  have := hq.1
  obtain ⟨E₀, L₀, hE₀, hL₀, rfl⟩ := exists_systemsOn_of_diagram p
  obtain ⟨E₁, L₁, hE₁, hL₁, rfl⟩ := exists_systemsOn_of_diagram p'
  have := hE₀.1
  have := hE₁.1
  let f₀ := (DiagramTransports.ofSystems hL₀).toFibration
  let f₁ := (DiagramTransports.ofSystems hL₁).toFibration
  have hf₀ : IsClassifyingEquivalence _ E₀.proj f₀ :=
    DiagramTransports.isClassifyingEquivalence_ofSystems hE₀ hL₀
  have hf₁ : IsClassifyingEquivalence _ E₁.proj f₁ :=
    DiagramTransports.isClassifyingEquivalence_ofSystems hE₁ hL₁
  have hp₀ := isCoCartesianFibration_catElementsProj (L₀ ≫ systemsToCatInfty)
  have hp₁ := isCoCartesianFibration_catElementsProj (L₁ ≫ systemsToCatInfty)
  obtain ⟨-, -, s₀, hs₀, hs₀c, hs₀u, -⟩ := CatTransfer.exists_inverse_preserving hp₀ hE₀ hf₀.2
  obtain ⟨hf₁p, hf₁c, s₁, hs₁, hs₁c, hs₁u, -⟩ :=
    CatTransfer.exists_inverse_preserving hp₁ hE₁ hf₁.2
  obtain ⟨hf'p, hf'c, s', hs', hs'c, -, hs'u⟩ :=
    CatTransfer.exists_inverse_preserving hp₁ hq hf'.2
  -- the map between the two families
  let a : E₀.total ⟶ Y := s₀ ≫ g
  have ha : a ≫ q = E₀.proj := by simp only [a, Category.assoc, hg, hs₀]
  let χ : E₀.total ⟶ E₁.total := a ≫ s' ≫ f₁
  have hχ : χ ≫ E₁.proj = E₀.proj := by simp only [χ, Category.assoc, hf₁p, hs', ha]
  obtain ⟨E, h₀, h₁, π, hE, hπ, hπc, hπ₀, hπ₁⟩ := exists_family_of_hom hE₀ hE₁
    (Family.Hom.ofTotalMap χ hχ) fun b hb => by
      rw [totalMap_ofTotalMap]
      exact hf₁c _ (hs'c _ (hgc _ (hs₀c b hb)))
  rw [totalMap_ofTotalMap] at hπ₀
  -- its map to the target fibration
  let b : E₁.total ⟶ Y := s₁ ≫ f'
  have hb : b ≫ q = E₁.proj := by simp only [b, Category.assoc, hf'p, hs₁]
  have hχb : AreNaturallyEquivalentOver q (χ ≫ b) a := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right f' hf'p
      (CatTransfer.areNaturallyEquivalentOver_comp_left (a ≫ s')
        (CatTransfer.areNaturallyEquivalentOver_symm hp₁ hs₁u))
    have h' := CatTransfer.areNaturallyEquivalentOver_comp_left a hs'u
    simp only [Category.assoc, Category.comp_id] at h h'
    simp only [χ, b, Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_trans hq h h'
  subst h₀ h₁
  rw [eqToHom_refl, Category.id_comp] at hπ₀
  rw [eqToHom_refl] at hπ₁
  obtain ⟨L, hLa, hLb, hL⟩ := exists_isSystemsOn_ends hE hL₀ hL₁
  subst hLa hLb
  have := quasicategory_cylinder K
  have := hE.1
  let D := L ≫ systemsToCatInfty
  let f := (DiagramTransports.ofSystems hL).toFibration
  have hf : IsClassifyingEquivalence D E.proj f :=
    DiagramTransports.isClassifyingEquivalence_ofSystems hE hL
  have hP := isCoCartesianFibration_catElementsProj D
  obtain ⟨hfp, hfc, -⟩ := CatTransfer.exists_inverse_preserving hP hE hf.2
  have hπb : (π ≫ b) ≫ q = E.proj ≫ fst K Δ[1] := by rw [Category.assoc, hb, hπ]
  let G : catElements D ⟶ Y := f ≫ π ≫ b
  have hG : G ≫ q = catElements.proj D ≫ fst _ _ := by
    rw [Category.assoc, hπb, reassoc_of% hfp]
  have hGc : ∀ e, IsCoCartesianEdge (catElements.proj D) e → IsCoCartesianEdge q (G.app _ e) :=
    fun e he => hf'c _ (hs₁c _ (hπc _ (hfc _ he)))
  -- its restrictions to the two ends
  have hG₀ : AreNaturallyEquivalentOver q (elementsPull CatObj.forget ι₀ D ≫ G) g := by
    have h := (DiagramTransports.areNaturallyEquivalentOver_ofSystems_pull ι₀ hL hL₀).comp_of_comm
      (q := q) (π ≫ b) (fst K Δ[1]) hπb
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left f₀ hχb
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right g hg
      (CatTransfer.areNaturallyEquivalentOver_symm hp₀ hs₀u)
    simp only [Category.assoc, Category.id_comp] at h h₁ h₂
    rw [reassoc_of% hπ₀] at h
    exact CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq h)
      (CatTransfer.areNaturallyEquivalentOver_trans hq h₁ h₂)
  have hG₁ : AreNaturallyEquivalentOver q (elementsPull CatObj.forget ι₁ D ≫ G) f' := by
    have h := (DiagramTransports.areNaturallyEquivalentOver_ofSystems_pull ι₁ hL hL₁).comp_of_comm
      (q := q) (π ≫ b) (fst K Δ[1]) hπb
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right f' hf'p
      (CatTransfer.areNaturallyEquivalentOver_symm hp₁ hs₁u)
    simp only [Category.assoc, Category.id_comp] at h h₂
    rw [reassoc_of% hπ₁] at h
    exact CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq h) h₂
  exact ⟨D, rfl, rfl, G, hG, hGc, hG₀, hG₁⟩

/-- **Every map of fibrations is the map between the ends of a diagram** whose ends are given. -/
theorem exists_isMapOfEnds_of_ends [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {Y : SSet.{u}} {q : Y ⟶ K}
    {f' : catElements p' ⟶ Y} (hf' : IsClassifyingEquivalence p' q f') {g : catElements p ⟶ Y}
    (hg : g ≫ q = catElements.proj p)
    (hgc : ∀ e, IsCoCartesianEdge (catElements.proj p) e → IsCoCartesianEdge q (g.app _ e)) :
    ∃ (χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u})
      (h : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ),
      SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ χ = p' ∧
        IsMapOfEnds (catElements.proj χ) (firstPart h) q g := by
  obtain ⟨χ, rfl, rfl, G, hG, hGc, hG₀, hG₁⟩ := exists_connectsMaps hf' hg hgc
  have := hf'.1.1
  have := quasicategory_of_innerFibration q
  have := (isCoCartesianFibration_catElementsProj (SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ χ)).1
  have := quasicategory_of_innerFibration
    (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ χ))
  exact ⟨χ, rfl, rfl, isMapOfEnds_of_restriction hf'.1 hG hGc
    (hf'.2.isEquivalence.of_areNaturallyEquivalent hG₁.areNaturallyEquivalent.symm) hG₀⟩

end InfinityCat
