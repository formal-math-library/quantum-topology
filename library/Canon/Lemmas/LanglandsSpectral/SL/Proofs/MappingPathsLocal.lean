import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.MappingPrestack.DescentTransfer
import Canon.Lemmas.DerivedGeometry.MappingPrestack.RelativeDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.PointLocus
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.MappingPathsPoint

/-!
# Paths of a mapping object are affine when they are locally

Let `τ : T ⟶ B` be a discrete left fibration over a base of algebras, `N` a left fibration over
`T` and `V` one over `B` with descent.  A map to `T` of the arrows out of an algebra is a left
fibration, so maps out of `N` into `V` descend along basic covers relative to `T`, whether or not
`T` does.  So the paths of the mapping object over `T` are affine if they are affine over the
localisations of every point of `T` at functions with a combination equal to one.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3;
Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Ch. 2, §1.

## Main results

* `LanglandsSpectral.restricts_mappingFibration_of_lift`: descent relative to `T`.
* `LanglandsSpectral.isAffineMorphism_ends_mappingFibration_of_cover`: locality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory VerticalPath)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {B T : SSet.{u + 1}} [Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} {τ : T ⟶ B} {N : Over T} {V : Over B}

/-- **Descent relative to a discrete base.**  Maps out of the family descend along a basic cover
from every map of the arrows out of an algebra to `T` over the base. -/
theorem restricts_mappingFibration_of_lift (hτ : IsDiscreteLeftFibration τ)
    (hN : leftFibrations N.hom) (hV : leftFibrations V.hom) (hd : HasBasicDescent π V.hom)
    {s : B _⦋0⦌} {n : ℕ} (f : Fin n → pointRing π (𝟙 B) s) (hf : Ideal.span (Set.range f) = ⊤)
    (b : slice s ⟶ T) (hb : b ≫ τ = sliceEnd s) :
    Restricts (subι b (fullSubcomplex _ (unitArrows π f)))
      (mappingFibration N ((Over.pullback τ).obj V)) := by
  have hbl : leftFibrations b := hτ.leftFibrations_of_comp hb (leftFibrations_sliceEnd s)
  refine restricts_mappingFibration_over (C := B) (W := Over.mk τ) (T := Over.mk b)
    hτ.leftFibrations hV hbl hN _ (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ (mem_unitArrows_of_edge π)) hbl) fun e => ?_
  let p : pullback b N.hom ⟶ B := (pullback.snd b N.hom ≫ N.hom) ≫ τ
  have hp : pullback.fst b N.hom ≫ sliceEnd s = p := by
    rw [← hb, ← Category.assoc, pullback.condition]
  have cond : ∀ {m : SimplexCategoryᵒᵖ} (z : (pullback b N.hom).obj m),
      (sliceEnd s).app m ((pullback.fst b N.hom).app m z) = p.app m z := fun z =>
    congrArg (fun g : pullback b N.hom ⟶ B => g.app _ z) hp
  let r : SSet.Edge s (p.app _ e) :=
    SSet.Edge.mk (sliceEdge ((pullback.fst b N.hom).app _ e)).edge (sliceEdge _).src_eq
      ((sliceEdge _).tgt_eq.trans (cond e))
  refine ⟨fullSubcomplex _ (unitArrows π fun j => (edgeMap π r).hom (f j)), ?_,
    hd _ n _ (span_range_map (edgeMap π r).hom.toRingHom hf)⟩
  rw [← SSet.Subcomplex.preimage_comp]
  refine preimage_fullSubcomplex_eq _ _ fun c => exists_congr fun j => ?_
  let E := sliceEdge c
  refine (isUnit_edgeMap_congr π _ _ (map_sliceEdge_edge p e c).symm _).trans ?_
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun φ => IsUnit (φ.hom (f j)))
    (edgeMap_sliceEdge_comp π (E.map (pullback.fst b N.hom)))))
  exact isUnit_edgeMap_comp_congr π r (E.map p) (sliceEdge _)
    ((E.map (pullback.fst b N.hom)).map (sliceEnd s)) rfl (cond E.edge).symm (f j)

/-- **Descent of the fibre product of paths with a pair.**  The base change of the paths of the
mapping object to a pair of its points descends along basic covers. -/
theorem hasBasicDescent_pointFibreProduct_ends (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s))
    (hτ : IsDiscreteLeftFibration τ) (hN : leftFibrations N.hom) (hV : leftFibrations V.hom)
    (hd : HasBasicDescent π V.hom)
    (y : (pullback (mappingFibration N ((Over.pullback τ).obj V)).hom
      (mappingFibration N ((Over.pullback τ).obj V)).hom) _⦋0⦌) :
    HasBasicDescent π (pointFibreProduct.toBase
      (VerticalPath.ends (mappingFibration N ((Over.pullback τ).obj V)).hom) y
      ((pullback.fst _ _ ≫ (mappingFibration N ((Over.pullback τ).obj V)).hom) ≫ τ)) := by
  have : Quasicategory T := quasicategory_of_leftFibrations hτ.leftFibrations
  let M := mappingFibration N ((Over.pullback τ).obj V)
  have hM : leftFibrations M.hom := mappingFibration.leftFibrations_hom
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left τ V) hV)
  let q₂ : pullback M.hom M.hom ⟶ T := pullback.fst _ _ ≫ M.hom
  have hq₂ : leftFibrations q₂ := leftFibrations_diagonalObj hM
  have hq₂τ : leftFibrations (q₂ ≫ τ) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hq₂ hτ.leftFibrations
  let ε := VerticalPath.ends M.hom
  have hε : leftFibrations ε := hM.leftFibrations_ends
  have : Quasicategory (pullback M.hom M.hom) := quasicategory_of_leftFibrations hq₂τ
  let σ := altSlice.forget (SSet.const y : Δ[0] ⟶ pullback M.hom M.hom)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσq : leftFibrations (σ ≫ q₂ ≫ τ) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ hq₂τ
  have sq := (isPullback_fibreProduct ε σ)
  let i := sq.isoPullback
  intro s n f hf
  let C := fullSubcomplex (slice s) (unitArrows π f)
  have hL := hasBasicDescent_of_isStronglyInitial hrep hσq
    (HomInitial.isStronglyInitial_identity (X := pullback M.hom M.hom) y) s n f hf
  refine Restricts.of_lifts (W := Over.mk (σ ≫ q₂ ≫ τ))
    (Over.homMk ((pointFibreProduct ε y).ι ≫ snd _ _) rfl)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hε) hL fun b => ?_
  have hb : (b.left ≫ σ ≫ q₂) ≫ τ = sliceEnd s := by
    refine Eq.trans ?_ (Over.w b)
    exact (Category.assoc _ _ _).trans (congrArg (b.left ≫ ·) (Category.assoc _ _ _))
  let bT := b.left ≫ σ ≫ q₂
  -- descent of mapping objects, pairs and paths over `T`
  have h₁ : Restricts (subι bT C) M := restricts_mappingFibration_of_lift hτ hN hV hd f hf bT hb
  have h₀ : Restricts (subι bT C) (Over.mk (𝟙 T)) :=
    restricts_of_rlp _ (MorphismProperty.rlp_of_isIso _ (𝟙 T))
  have hid : leftFibrations (𝟙 T) := MorphismProperty.id_mem leftHornInclusions.rlp _
  have h₂ : Restricts (subι bT C) (Over.mk q₂) := by
    have h := Restricts.pullback (Over.homMk M.hom (Category.comp_id _) : M ⟶ Over.mk (𝟙 T)) hM hM
      hid M.hom h₁ h₀ (by change Restricts _ (Over.mk (M.hom ≫ 𝟙 T)); rwa [Category.comp_id])
    change Restricts _ (Over.mk (pullback.snd M.hom M.hom ≫ M.hom ≫ 𝟙 T)) at h
    rwa [Category.comp_id, ← pullback.condition] at h
  have hεq : ε ≫ q₂ = VerticalPath.source M.hom ≫ M.hom := by
    rw [← Category.assoc, VerticalPath.ends_fst]
  have h₃ : Restricts (subι bT C) (Over.mk (ε ≫ q₂)) := by
    rw [hεq]
    exact Restricts.of_trivialFibration
      (Over.homMk (VerticalPath.source M.hom) rfl :
        Over.mk (VerticalPath.source M.hom ≫ M.hom) ⟶ M)
      (leftFibrations_of_trivialFibrations hM.rlp_monomorphisms_source)
      hM.rlp_monomorphisms_source h₁
  -- along the lift
  have hεq' : leftFibrations (ε ≫ q₂) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hε hq₂
  have h₄ := Restricts.lift (W := Over.mk (ε ≫ q₂)) (M := Over.mk q₂) hεq' hq₂
    (Over.homMk ε rfl) hε h₃ h₂ (Over.homMk (b.left ≫ σ) (Category.assoc _ _ _))
  let j : Over.mk (C.ι ≫ b.left) ⟶ Over.mk b.left := Over.homMk C.ι rfl
  have h₅ : Restricts j (Over.mk (pullback.snd ε σ)) :=
    (restricts_over_pullback_iff (W := Over.mk ε) (p := σ) j).2
      (Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp))
        (Over.isoMk (Iso.refl _) (by simp)) (by ext1; simp [j])) h₄)
  exact Restricts.of_trivialFibration
    (Over.homMk i.hom sq.isoPullback_hom_snd :
      Over.mk ((pointFibreProduct ε y).ι ≫ snd _ _) ⟶ Over.mk (pullback.snd ε σ))
    (leftFibrations_of_trivialFibrations (MorphismProperty.rlp_of_isIso _ i.hom))
    (MorphismProperty.rlp_of_isIso _ i.hom) h₅

/-- **Locality of affineness of paths.**  The paths of the mapping object are affine over pairs of
its points if every point of `T` has functions with a combination equal to one such that, over
localisations at them, sections over the family of affine left fibrations are affine. -/
theorem isAffineMorphism_ends_mappingFibration_of_cover (hπ : HasLocalisations π)
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π)
    (hτ : IsDiscreteLeftFibration τ) (hN : leftFibrations N.hom) (hV : leftFibrations V.hom)
    (hd : HasBasicDescent π V.hom) (hVd : HasAffineDiagonal V.hom)
    (hcover : ∀ t : T _⦋0⦌, ∃ (n : ℕ) (r c : Fin (n + 1) → pointRing π τ t),
      ∑ j, c j * r j = 1 ∧ ∀ j (t' : T _⦋0⦌) (e : SSet.Edge t t'),
        IsLocalisationAt π (e.map τ) (r j) →
        ∀ {K : SSet.{u + 1}} (l : K ⟶ T), leftFibrations l →
        ∀ x : K _⦋0⦌, IsStronglyInitial x → l.app _ x = t' →
        ∀ {P : SSet.{u + 1}} (p : P ⟶ pullback N.hom l), leftFibrations p → IsAffineMorphism p →
          IsAffineMorphism (endsPushforward (pullback.snd N.hom l) p).hom) :
    IsAffineMorphism (VerticalPath.ends (mappingFibration N ((Over.pullback τ).obj V)).hom) := by
  intro y
  let W := (Over.pullback τ).obj V
  have hW : leftFibrations W.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left τ V) hV
  have hdiag : IsAffineMorphism (pullback.diagonal W.hom) :=
    isAffineMorphism_diagonal_of_isPullback hV hτ.leftFibrations (isPullback_left τ V)
      ((hasAffineDiagonal_iff hV).1 hVd)
  have : Quasicategory T := quasicategory_of_leftFibrations hτ.leftFibrations
  let M := mappingFibration N W
  have hM : leftFibrations M.hom := mappingFibration.leftFibrations_hom hW
  let q₂ : pullback M.hom M.hom ⟶ T := pullback.fst _ _ ≫ M.hom
  have hq₂ : leftFibrations q₂ := leftFibrations_diagonalObj hM
  let ε := VerticalPath.ends M.hom
  have hε : leftFibrations ε := hM.leftFibrations_ends
  let d : pullback M.hom M.hom ⟶ B := q₂ ≫ τ
  have hdl : leftFibrations d :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hq₂ hτ.leftFibrations
  have : Quasicategory (pullback M.hom M.hom) := quasicategory_of_leftFibrations hdl
  have hεd : leftFibrations (ε ≫ d) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hε hdl
  have : Quasicategory (VerticalPath M.hom) := quasicategory_of_leftFibrations hε
  obtain ⟨n, r, c, hsum, hloc⟩ := hcover (q₂.app _ y)
  let r' : Fin (n + 1) → pointRing π d y := r
  let c' : Fin (n + 1) → pointRing π d y := c
  refine exists_isStronglyInitial_of_loci hπ hrep hglue n (pointFibreProduct.toBase ε y d)
    (pointFibreProduct.leftFibrations_toBase hεd)
    (hasBasicDescent_pointFibreProduct_ends hrep hτ hN hV hd y)
    (fun j => pointFibreProduct.pointValue ε y d (r' j))
    (fun j => pointFibreProduct.pointValue ε y d (c' j))
    (fun j => pointFibreProduct.isNaturalElement_pointValue _)
    (fun j => pointFibreProduct.isNaturalElement_pointValue _) (fun z => ?_) fun j => ?_
  · have hsum' : ∑ j, c' j * r' j = 1 := hsum
    have h := congrArg (pointMap π d (slicePointEdge z.1.2)).hom hsum'
    rw [map_sum, map_one] at h
    simp only [map_mul] at h
    exact h
  -- the locus of one function is the base change to a localisation
  obtain ⟨b, e, he⟩ := hπ (d.app _ y) (r' j)
  obtain ⟨e₁, he₁, hde⟩ := hdl.exists_lift_edge y e.edge e.src_eq
  let L : SSet.Edge y ((pullback M.hom M.hom).δ 0 e₁) := SSet.Edge.mk e₁ he₁ rfl
  have hL : IsLocalisationAt π (L.map d) (r' j) := by
    obtain rfl : b = d.app _ ((pullback M.hom M.hom).δ 0 e₁) := by
      rw [← e.tgt_eq, ← hde]
      exact (SSet.δ_naturality_apply d 0 e₁).symm
    rwa [show L.map d = e from SSet.Edge.ext hde]
  obtain ⟨x, hx, hxt⟩ := exists_slice_vertex (q₂.app _ ((pullback M.hom M.hom).δ 0 e₁))
  have h' := exists_isStronglyInitial_underObjects_ends_mappingFibration hN hW hdiag
    (altSlice.leftFibrations_forget _) hx
    (fun p hp hpa => hloc j _ (L.map q₂) hL _ (altSlice.leftFibrations_forget _) x hx hxt p hp hpa)
    _ hxt.symm
  obtain ⟨z', hz'⟩ :=
    (exists_isStronglyInitial_pointFibreProduct_iff_underObjects ε _).2 h'
  obtain ⟨z, hmem, -, hz, -⟩ :=
    pointFibreProduct.exists_isStronglyInitial_locus (f := ε) hdl L hL hz'
  exact ⟨_, hz⟩

end LanglandsSpectral

end
