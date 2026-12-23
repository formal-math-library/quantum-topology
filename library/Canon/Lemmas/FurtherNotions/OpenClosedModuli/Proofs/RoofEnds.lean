/-
Surfaces with circles on both sides, in the roof over cells and surfaces.
-/
import Canon.Lemmas.CategoryTheory.Twisted.DensityFunctor
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.IncomingCircles
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.AnnulusChains

/-!
# Surfaces with circles on both sides, over the roof

Annuli turn the circles of cells and of surfaces into open boundaries.  Then cells and surfaces
are compared by the roof over the two categories of open surfaces.

## Main results

* `FurtherNotions.OpenClosedModuli.areHomologous_roofChains`: the image of the roof in surfaces.
* `FurtherNotions.OpenClosedModuli.exists_roof_ends`: **the cycles of surfaces that belong to cycles of
  cells.**
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension StatementNotions.OpenModuli
open FurtherNotions.CircleCap FurtherNotions.CircleCapping
open SurfaceFamily (orientationTheory isSmooth_orientationTheory)

universe u

noncomputable section

/-- The values of a composite of functors, up to a boundary. -/
theorem CategoryTheory.DGSymmetricMonoidalFunctor.areHomologous_map_comp {R : Type*} [CommRing R]
    {A B C D E : Type*} [Category* A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
    [DGSymmetricMonoidalCategory R A] [Category* B] [Preadditive B] [Linear R B]
    [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B] [Category* C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] [Category* D]
    [Preadditive D] [Linear R D] [ChainDGCategory R D] [DGSymmetricMonoidalCategory R D]
    [Category* E] [Preadditive E] [Linear R E] [ChainDGCategory R E]
    [DGSymmetricMonoidalCategory R E] (F : DGSymmetricMonoidalFunctor R A B)
    (G : DGSymmetricMonoidalFunctor R B C) (H : DGSymmetricMonoidalFunctor R C D)
    (I : DGSymmetricMonoidalFunctor R D E) {T : DGSymmetricMonoidalFunctor R A E}
    (hT : T = (F.comp (G.comp H)).comp I) {X Y : A} {e : X ⟶ Y} {q : T.obj X ⟶ T.obj Y}
    {q' : G.obj (F.obj X) ⟶ G.obj (F.obj Y)} (hq : I.map (H.map q') ≍ q)
    (h : AreHomologous (R := R) (G.map (F.map e)) q') : AreHomologous (R := R) (T.map e) q := by
  subst hT
  exact eq_of_heq hq ▸ areHomologous_map (areHomologous_map h)

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] {d : ℤ} {L : Type u}

/-- Let the maps `f` and `w` respect projections and let `w` be a quasi-isomorphism.  If a cycle `v`
has the same image as `x`, and `x` is homologous to an element of the image of the projection, then
so is `v`. -/
theorem proj_sub_mem_range {A C D : GComplex.{u, u} K} {P : A.Projection} {Q : C.Projection}
    {R : D.Projection} {f : A.carrier →ₗ[K] C.carrier} {w : D.carrier →ₗ[K] C.carrier}
    (hf : ∀ x, f (A.d x) = C.d (f x)) (hw : IsHomologyIso D.d C.d w)
    (hf' : ∀ x, f (P.proj x) = Q.proj (f x)) (hw' : ∀ x, w (R.proj x) = Q.proj (w x))
    {x y t : A.carrier} {v : D.carrier} (hv : D.d v = 0) (hx : f x = w v) (hy : P.proj y = y)
    (ht : A.d t = y - x) : R.proj v - v ∈ LinearMap.range D.d := by
  refine hw.2.1 _ (by rw [map_sub, R.d_proj, hv, map_zero, sub_zero]) ⟨f (t - P.proj t), ?_⟩
  rw [← hf, map_sub A.d, P.d_proj, ht, map_sub P.proj, hy, sub_sub_sub_cancel_left, map_sub, hf',
    hx, map_sub, hw']

variable [CharZero K] {α β : OpenClosedBoundary L} {γ δ : OpenBoundary L}

/-- The chain `y` has the classes `z`, up to a boundary. -/
def HasClasses (y : SurfaceChains (StatementNotions.OpenModuli.det K d γ δ))
    (z : ((StatementNotions.OpenModuli.surfaceCategory L).hom γ δ).Chains K d) : Prop :=
  z - SurfaceChains.equiv K d γ δ y ∈ LinearMap.range (OrientedSimplicialSet.boundary K d _)

variable (K d L) in
theorem map_equiv (X Y : (StatementNotions.OpenModuli.surfaceCategory L).ChainCategory K d)
    (y : SurfaceChains (StatementNotions.OpenModuli.det K d X.boundary Y.boundary)) :
    (OpenClosedChains.openInclusion K d L).map ((ModuliChains.ofClasses K d L).map
      (SurfaceChains.equiv K d X.boundary Y.boundary y)) = y :=
  (SurfaceChains.equiv K d X.boundary Y.boundary).symm_apply_apply y

/-- **The surfaces of a morphism of the roof** are given by their classes, up to a boundary. -/
theorem areHomologous_roofChains {e : roofObj K d γ ⟶ roofObj K d δ}
    {y : (⟨γ.1⟩ : OpenClosedChains K d L) ⟶ ⟨δ.1⟩}
    (h : HasClasses y ((orientedFamilyMap L).functor.chainMap K d γ δ
      ((flaggedSurfacesToSurfaces _).chainMap K d γ δ (DGPullback.right _ _ e)))) :
    AreHomologous ((roofChains K d L).map e) y := by
  let F := DGPullback.sndFunctor (toFlags K d L) (forgetStructures K d L)
  let G := toSurfaceClasses K d L
  have h' : HasClasses (γ := (G.obj (F.obj (roofObj K d γ))).boundary)
    (δ := (G.obj (F.obj (roofObj K d δ))).boundary) y (G.map (F.map e)) := h
  exact DGSymmetricMonoidalFunctor.areHomologous_map_comp F G (ModuliChains.ofClasses K d L)
    (OpenClosedChains.openInclusion K d L) (T := roofChains K d L) rfl (heq_of_eq (map_equiv K d L
      (G.obj (F.obj (roofObj K d γ))) (G.obj (F.obj (roofObj K d δ))) y)) h'

variable (K d γ δ) in
/-- The functor from cells to chains of filling systems, on chains of surfaces. -/
def cellFlags : ChainFactorization.SurfaceChains K d γ.1 δ.1 →ₗ[K]
    ((fillingFlags (orientationTheory L)).hom γ δ).Chains K d :=
  (Universal.contraction L K d).discSystem.chainMap γ δ ∘ₗ
    (fullHom (R := K) _ (openObj K d γ) (openObj K d δ)).symm.toLinearMap

theorem cellFlags_boundary (x : ChainFactorization.SurfaceChains K d γ.1 δ.1) :
    cellFlags K d γ δ (CellList.boundaryChain K d γ.1 δ.1 x) =
      OrientedSimplicialSet.boundary K d _ (cellFlags K d γ δ x) :=
  (toFlags K d L).map_d ((fullHom (R := K) _ (openObj K d γ) (openObj K d δ)).symm x)

/-- Cells with given rims and entries have such filling systems. -/
theorem cellFlags_proj (I : Set (Fin γ.1.numOpen)) (J : Set (Fin δ.1.numOpen))
    (x : ChainFactorization.SurfaceChains K d γ.1 δ.1) :
    cellFlags K d γ δ ((endsProjection K d I J).proj x) =
      ((rimsPart γ.1 J ⊓ entriesPart δ.1 I).fillingClasses (orientationTheory L)).proj K d
        (cellFlags K d γ δ x) :=
  functor_map_proj (X := openObj K d γ) (Y := openObj K d δ) _
    (isInvariant_hasRims.and (isInvariant_hasEntries I))
    (fun hl h => and_congr (h.hasRims_iff hl) (h.hasEntries_iff hl))
    ((fullHom (R := K) _ (openObj K d γ) (openObj K d δ)).symm x)

/-- **Surfaces with circles on both sides, over the roof.** For each cycle `g` of cells from `α` to
`β` there is a cycle `f` of surfaces, such that both come from one morphism of the roof after annuli
are glued to the circles of `α` and the circles of `β` are capped. -/
theorem exists_roof_ends {b : L} {I : Set (Fin γ.1.numOpen)} {J : Set (Fin δ.1.numOpen)}
    {ac : ChainFactorization.SurfaceChains K d γ.1 α}
    (hac : IsOpening I fun β => CellList.glueChain K d γ.1 α β ac)
    {am : SurfaceChains (det K d γ.1 α)} (ham : IsAnnulusChain I am)
    {kc : ChainFactorization.SurfaceChains K d β δ.1} (hkc : IsCaps b J β.numClosed kc)
    {km : SurfaceChains (det K d β δ.1)} (hkm : IsCapChain J km)
    {g : (⟨α⟩ : OpenClosed K d L) ⟶ ⟨β⟩} (hg : ChainDGCategory.d _ _ g = 0) :
    ∃ (f : (⟨α⟩ : OpenClosedChains K d L) ⟶ ⟨β⟩) (e : roofObj K d γ ⟶ roofObj K d δ),
      ChainDGCategory.d _ _ f = 0 ∧ ChainDGCategory.d _ _ e = 0 ∧
      AreHomologous ((roofCells K d L).map e)
        ((show (⟨γ.1⟩ : OpenClosed K d L) ⟶ ⟨α⟩ from ac) ≫ g ≫
          (show (⟨β⟩ : OpenClosed K d L) ⟶ ⟨δ.1⟩ from kc)) ∧
      AreHomologous ((roofChains K d L).map e)
        ((show (⟨γ.1⟩ : OpenClosedChains K d L) ⟶ ⟨α⟩ from am) ≫ f ≫
          (show (⟨β⟩ : OpenClosedChains K d L) ⟶ ⟨δ.1⟩ from km)) := by
  let T := orientationTheory L
  let p : ModuliPart γ.1 δ.1 := rimsPart γ.1 J ⊓ entriesPart δ.1 I
  let P := endsProjection K d I J
  let Q := (endsPart I J).projection K d
  obtain ⟨c, hc, hc'⟩ := hac.exists_isHomologyIso γ.2 hkc
  obtain ⟨r, hr, hr'⟩ := ham.exists_isHomologyIso hkm
  let N := fullHom (R := K) _ (openObj K d γ) (openObj K d δ)
  -- the cells are lifted to a cycle of the roof
  have hcg : P.image.d (c g) = 0 := by
    have h := d_eq_zero_of_isHomologyIso hc' hg
    rw [← one_smul K (P.image.d (c g)), ← GComplex.koszul_self (β.numClosed * d), ← smul_smul]
    exact (congrArg (GComplex.koszul K (β.numClosed * d) • ·) h).trans (smul_zero _)
  have hG := isQuasiFullyFaithful_flaggedSurfacesToFlags (L := L) (K := K) d ⟨γ⟩ ⟨δ⟩
  obtain ⟨e, he, t, ht⟩ := (DGPullback.isHomologyIso_left (F := toFlags K d L)
    (G := forgetStructures K d L) (X := roofObj K d γ) (Y := roofObj K d δ) hG
      (OrientedSimplicialSet.Hom.surjective_mapChains _
        (surjective_flaggedSurfacesToFlags _))).2.2 (N.symm (c g).1)
          ((congrArg N.symm (congrArg Subtype.val hcg)).trans (map_zero _))
  -- its surfaces have the same rims and entries, up to a boundary
  let v : ((flaggedSurfaces T).hom γ δ).Chains K d := DGPullback.right _ _ e
  have hvd : OrientedSimplicialSet.boundary K d _ v = 0 := congrArg (DGPullback.right _ _) he
  have hv : (p.flaggedClasses T).proj K d v - v ∈
      LinearMap.range (OrientedSimplicialSet.boundary K d _) := by
    refine proj_sub_mem_range (A := GComplex.ofFamily (CellChains K d L) (γ.1, δ.1)) (P := P)
      (Q := (p.fillingClasses T).projection K d) (R := (p.flaggedClasses T).projection K d)
      (f := cellFlags K d γ δ) cellFlags_boundary hG (cellFlags_proj I J)
      (OrientedSimplicialSet.Part.proj_mapChains _ _ _ (p.flaggedSurfacesToFlags_mem_iff _))
      (x := N (DGPullback.left _ _ e)) (y := (c g).1) (t := N t) hvd ?_ (P.mem_range.1 (c g).2)
      (congrArg N ht)
    exact (Category.comp_id _).symm.trans ((DGPullback.w e).trans (Category.id_comp _))
  let F := (orientedFamilyMap L).functor.chainMap K d γ δ ∘ₗ
    (flaggedSurfacesToSurfaces (orientationTheory L)).chainMap K d γ δ
  have hF := (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d
    ⟨γ⟩ ⟨δ⟩).comp ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
      (K := K) (d := d) bijective_classMap_orientedFamilyMap ⟨γ⟩ ⟨δ⟩)
  let z : ((StatementNotions.OpenModuli.surfaceCategory L).hom γ δ).Chains K d := F v
  have hz : Q.proj z - z ∈ LinearMap.range (OrientedSimplicialSet.boundary K d _) := by
    obtain ⟨u, hu⟩ := hv
    refine ⟨F u, (LinearMap.congr_fun hF.1 u).symm.trans ((congrArg F hu).trans
      ((map_sub F _ _).trans (congrArg (· - z) ?_)))⟩
    exact (congrArg ((orientedFamilyMap L).functor.chainMap K d γ δ)
        (OrientedSimplicialSet.Part.proj_mapChains _ _ _ (p.flaggedSurfacesToSurfaces_mem_iff _)
          v)).trans (OrientedSimplicialSet.Part.proj_mapChains _ _ _ p.orientedFamilyMap_mem_iff _)
  have hzd : OrientedSimplicialSet.boundary K d _ z = 0 := d_eq_zero_of_isHomologyIso hF hvd
  have hzd' : Q.image.d (Q.proj.rangeRestrict z) = 0 :=
    Subtype.ext ((Q.d_proj z).trans ((congrArg Q.proj hzd).trans (map_zero _)))
  obtain ⟨f, hf, w, hw⟩ := hr'.2.2 (Q.proj.rangeRestrict z)
    ((congrArg (GComplex.koszul K (β.numClosed * d) • ·) hzd').trans (smul_zero _))
  refine ⟨f, e, hf, he, ⟨-t.hom, ?_⟩, areHomologous_roofChains ?_⟩
  · have h₁ : ChainDGCategory.d _ _ t.hom = (c g).1 - (DGPullback.left _ _ e).hom :=
      congrArg N ht
    exact (map_neg _ _).trans ((congrArg Neg.neg h₁).trans ((neg_sub _ _).trans
      (congrArg ((DGPullback.left _ _ e).hom - ·) ((hc g).trans (glueChain_assoc ac g kc)))))
  · have h₁ : z - (r f).1 ∈ LinearMap.range (OrientedSimplicialSet.boundary K d _) := by
      rw [← sub_sub_sub_cancel_left (r f).1 z (Q.proj z)]
      exact sub_mem ⟨GComplex.koszul K (β.numClosed * d) • w.1, (map_smul _ _ _).trans
        (congrArg Subtype.val hw)⟩ hz
    let a : (⟨γ.1⟩ : OpenClosedChains K d L) ⟶ ⟨α⟩ := am
    let k : (⟨β⟩ : OpenClosedChains K d L) ⟶ ⟨δ.1⟩ := km
    rw [hr] at h₁
    exact (congrArg (HasClasses · z) (Category.assoc a f k)).mp h₁

end FurtherNotions.OpenClosedModuli

end
