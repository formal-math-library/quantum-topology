import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.ModuleCategory.TransportSections
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness
import Canon.Lemmas.FurtherNotions.AssociatedMap.Cylinder

/-!
# The map between the ends of a coCartesian fibration over a cylinder

Let `P : E ⟶ K × Δ¹` be a coCartesian fibration with the part `F` over the first end.  The map from
`F` that sends the source of a coCartesian edge over `{k} × Δ¹` to its target is associated to `P`,
and every map associated to `P` is this one after an equivalence of the sources.

## Main results

* `FurtherTheory.IsMapOfEnds.isAssociatedMap`
* `FurtherTheory.exists_isMapOfEnds`
* `FurtherTheory.isMapOfEnds_of_cylinder`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityCat.transportArrows

namespace FurtherTheory

variable {K E F X Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]} {a : F ⟶ E} {p : F ⟶ K} {q : Y ⟶ K}

/-- **The map between the ends** is associated to the fibration. -/
theorem IsMapOfEnds.isAssociatedMap (hP : IsCoCartesianFibration P) (sq : IsPullback a p P ι₀)
    {f : F ⟶ Y} (h : IsMapOfEnds P a q f) : f ≫ q = p ∧ IsAssociatedMap P q f := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  obtain rfl := eq_lift_of_start sq hs
  obtain ⟨σ, hσp, hσ, hσ'⟩ := exists_start_section hP sq
  have hp := (hP.of_isPullback sq).1
  have hsp : sq.lift _ _ start_comp ≫ p = transportArrows.proj P := sq.lift_snd _ _ _
  have hf : f ≫ q = p := by
    have h := congrArg (σ ≫ ·) (CatTransfer.comp_eq_of_areNaturallyEquivalentOver hst)
    simp only [Category.assoc] at h
    rw [ht.1, target_proj, hσp, reassoc_of% hσ] at h
    exact h.symm
  refine ⟨hf, sq.lift _ _ start_comp, t, ⟨by rw [hf, hsp], σ, by rw [hf, hσp], hσ', ?_⟩, ht, hst⟩
  rw [hσ, hf]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- The map between the ends may be followed by an equivalence. -/
theorem IsMapOfEnds.comp [Quasicategory K] (hP : IsCoCartesianFibration P) {f : F ⟶ Y}
    (h : IsMapOfEnds P a q f) {Y' : SSet.{u}} {q' : Y' ⟶ K} (hq' : IsCoCartesianFibration q')
    {y : Y ⟶ Y'} (hy : IsEquivalenceOver q q' y) {f' : F ⟶ Y'}
    (hf : AreNaturallyEquivalentOver q' f' (f ≫ y)) : IsMapOfEnds P a q' f' := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  have := hq'.1
  refine ⟨s, t ≫ y, hs, ht.comp hy (isCoCartesianFibration_lastPart hP), ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right y hy.1 hst
  simp only [Category.assoc] at h
  exact CatTransfer.areNaturallyEquivalentOver_trans hq'
    (CatTransfer.areNaturallyEquivalentOver_comp_left s hf) h

/-- **There is a map between the ends** to every fibration that is equivalent to the part over the
last end. -/
theorem exists_isMapOfEnds_of_lastPart (hP : IsCoCartesianFibration P) (sq : IsPullback a p P ι₀)
    (hq : IsCoCartesianFibration q) {t : (lastPart P : SSet.{u}) ⟶ Y}
    (ht : IsEquivalenceOver (lastPart.proj P) q t) : ∃ f : F ⟶ Y, IsMapOfEnds P a q f := by
  have := hq.1
  obtain ⟨σ, -, -, hσ⟩ := exists_start_section hP sq
  refine ⟨σ ≫ target P ≫ t, sq.lift _ _ start_comp, t, sq.lift_fst _ _ _, ht, ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := q) (target P ≫ t)
    (by rw [Category.assoc, ht.1, target_proj]) hσ
  rw [Category.id_comp] at h
  simpa only [Category.assoc] using CatTransfer.areNaturallyEquivalentOver_symm hq h

/-- **Every associated map** is the map between the ends after an equivalence. -/
theorem exists_isMapOfEnds [Quasicategory K] (hP : IsCoCartesianFibration P)
    (sq : IsPullback a p P ι₀) {r : X ⟶ Y} (h : IsAssociatedMap P q r) :
    ∃ c : F ⟶ X, IsEquivalenceOver p (r ≫ q) c ∧ IsMapOfEnds P a q (c ≫ r) := by
  have hq := h.isCoCartesianFibration hP
  have := hq.1
  obtain ⟨m, t, hm, ht, hmt⟩ := h
  obtain ⟨σ, hσp, hσ, hσ'⟩ := exists_start_section hP sq
  have hp := hP.of_isPullback sq
  have := hp.1
  have hsp : sq.lift _ _ start_comp ≫ p = transportArrows.proj P := sq.lift_snd _ _ _
  have hσe : IsEquivalenceOver p (transportArrows.proj P) σ :=
    ⟨hσp, _, hsp, hσ ▸ CatTransfer.areNaturallyEquivalentOver_rfl _,
      CatTransfer.areNaturallyEquivalentOver_symm
        (coCartesianArrowsOver.isCoCartesianFibration_proj hP) hσ'⟩
  refine ⟨σ ≫ m, hσe.comp hm hp, sq.lift _ _ start_comp, t, sq.lift_fst _ _ _, ht, ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := q) (m ≫ r)
    (by rw [Category.assoc, hm.1]) hσ'
  rw [Category.id_comp] at h
  simp only [Category.assoc] at h ⊢
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq h) hmt

open FurtherNotions.AssociatedMap (mapCylinder fromSource fromTarget)

/-- **The map between the ends of a cylinder.**  Let a fibration be equivalent to the cylinder of a
map `r`, by an equivalence that is `c` over the first end.  Then its map between the ends is `r`
after `c`. -/
theorem isMapOfEnds_of_cylinder [Quasicategory K] (hP : IsCoCartesianFibration P)
    (sq : IsPullback a p P ι₀) {r : X ⟶ Y} (hq : IsCoCartesianFibration q)
    (hs : IsCoCartesianFibration (r ≫ q))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ q) e → IsCoCartesianEdge q (r.app _ e))
    {g : E ⟶ mapCylinder q r} (hg : IsEquivalenceOver P (mapCylinder.proj q r) g) {c : F ⟶ X}
    (hc : AreNaturallyEquivalentOver (mapCylinder.proj q r) (c ≫ ι₀ ≫ fromSource q r) (a ≫ g)) :
    IsMapOfEnds P a q (c ≫ r) := by
  have sqT := FurtherNotions.AssociatedMap.isPullback_fromTarget q r
  have hZ := FurtherNotions.AssociatedMap.isCoCartesianFibration_mapCylinder hq hs hr
  have hgc := (CatTransfer.exists_inverse_preserving hP hZ hg).2.1
  have := hq.1
  obtain ⟨v, hv, hv₀, hv₁⟩ := transportArrows.exists_lift
    (FurtherNotions.AssociatedMap.fromSource_proj q r) fun x => by
      rw [SSet.yonedaEquiv_comp]
      have he : IsCoCartesianEdge (r ≫ q)
          ((SSet.const x : Δ[1] ⟶ X).app _ (yonedaEquiv (𝟙 Δ[1]))) :=
        (InfinityCat.const_app_edge x _).symm ▸ isCoCartesianEdge_σ hs.1 x
      exact FurtherNotions.AssociatedMap.isCoCartesianEdge_fromSource hq hs _ _ he (hr _ he)
  obtain ⟨t, ht, ht'⟩ := hg.exists_baseChange hP hZ
    (FurtherNotions.AssociatedMap.isPullback_lastPart P) sqT
  obtain rfl := hg.1
  let s := sq.lift _ _ start_comp
  have hsa : s ≫ a = coCartesianArrowsOver.start _ _ := sq.lift_fst _ _ _
  have hsp : s ≫ p = transportArrows.proj _ := sq.lift_snd _ _ _
  refine ⟨s, t, hsa, ht', ?_⟩
  let m := coCartesianArrowsOver.map g (mapCylinder.proj q r) (cylinderArrows K) hgc
  have hm : m ≫ transportArrows.proj _ = transportArrows.proj _ :=
    coCartesianArrowsOver.map_proj _ _ _ _
  have hcp : c ≫ r ≫ q = p := by
    have h := CatTransfer.comp_eq_of_areNaturallyEquivalentOver hc
    rw [Category.assoc, sq.w, Category.assoc, Category.assoc,
      FurtherNotions.AssociatedMap.fromSource_proj, ι₀_comp] at h
    simpa only [Category.assoc, ι₀_fst, Category.comp_id] using
      (congrArg (· ≫ fst K Δ[1]) h).symm
  -- the coCartesian edges of the cylinder have the same sources
  have key : AreNaturallyEquivalentOver (transportArrows.proj (mapCylinder.proj q r))
      (s ≫ c ≫ v) m := by
    refine areNaturallyEquivalentOver_of_start hZ ?_ ?_
    · rw [hm, Category.assoc, Category.assoc, hv, hcp, hsp]
    · have h₀ : (s ≫ c ≫ v) ≫ coCartesianArrowsOver.start _ _ = s ≫ c ≫ ι₀ ≫ fromSource q r := by
        rw [Category.assoc, Category.assoc, hv₀]
      have h₁ : m ≫ coCartesianArrowsOver.start _ _ = s ≫ a ≫ g :=
        (coCartesianArrowsOver.map_start _ _ _ _).trans (by rw [← Category.assoc, hsa])
      rw [h₀, h₁]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left s hc
  -- so they have the same targets
  let y : (lastPart (mapCylinder.proj q r) : SSet.{u}) ⟶ Y := sqT.lift (Subcomplex.ι _)
    (lastPart.proj _) (FurtherNotions.AssociatedMap.isPullback_lastPart _).w
  have hy : y ≫ q = lastPart.proj _ := sqT.lift_snd _ _ _
  have hyt : y ≫ fromTarget q r = Subcomplex.ι _ := sqT.lift_fst _ _ _
  have h₁ : v ≫ target _ ≫ y = r := by
    refine sqT.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hyt, target_ι, hv₁,
        FurtherNotions.AssociatedMap.ι₁_fromSource]
    · rw [Category.assoc, Category.assoc, hy, target_proj, hv]
  have h₂ : m ≫ target _ ≫ y = target _ ≫ t := by
    refine sqT.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hyt, target_ι, Category.assoc, ht,
        ← Category.assoc (target _), target_ι]
      exact coCartesianArrowsOver.map_finish _ _ _ _
    · rw [Category.assoc, Category.assoc, hy, target_proj, hm, Category.assoc, ht'.1, target_proj]
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := q) (target _ ≫ y)
    (by rw [Category.assoc, hy, target_proj]) key
  rw [h₂] at h
  simpa only [Category.assoc, h₁] using h

section Diagrams

variable {χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
  {φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  (h : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ)

/-- The fibration of the restriction of a diagram is the part over the first end. -/
theorem isPullback_firstPart :
    IsPullback (firstPart h) (catElements.proj φ) (catElements.proj χ) ι₀ := by
  subst h
  exact isPullback_elementsPull CatObj.forget ι₀ χ

/-- The map between the ends for an equal restriction. -/
theorem isMapOfEnds_firstPart
    {f : catElements (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ) ⟶ Y}
    (hf : IsMapOfEnds (catElements.proj χ) (elementsPull CatObj.forget ι₀ χ) q f) :
    IsMapOfEnds (catElements.proj χ) (firstPart h) q (eqToHom (congrArg catElements h) ≫ f) := by
  subst h
  exact hf

end Diagrams

end FurtherTheory
