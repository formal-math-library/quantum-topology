import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowEnds
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromColimit
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.SSet.CoconeApexFixed

/-!
# Initial triples at the start of an edge stay initial over the edge

The triples over an edge `σ` of `K`, an arrow out of a point of the edge with a point of `Z` over
its end, deform onto those at the start of the edge by composing the arrows with the edge.  So
their inclusion is left anodyne, and an initial triple at the start is initial over the whole
edge.  A vertex of a quasicategory with left anodyne inclusion is strongly initial.

## Main results

* `InfinityCat.isStronglyInitial_of_leftAnodyne`: left anodyne vertices are strongly initial.
* `InfinityCat.LocalComma.leftAnodyne_edgeStart`: the start of an edge.
* `InfinityCat.LocalComma.isStronglyInitial_edgeStart`: initial triples over an edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- A vertex of a quasicategory with left anodyne inclusion is strongly initial. -/
theorem isStronglyInitial_of_leftAnodyne {X : SSet.{u}} [Quasicategory X] {x : X _⦋0⦌}
    (hx : leftAnodyne (SSet.yonedaEquiv.symm x)) : IsStronglyInitial x := by
  let π := altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  let t : (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
    altSlice.coconeVertexOf (p := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (SSet.const x) x (comp_const _ _) (comp_const _ _)
  have ht : π.app _ t = x := SSet.yonedaEquiv_const x
  have := hx π (altSlice.leftFibrations_forget _)
  have sq : CommSq (SSet.yonedaEquiv.symm t) (SSet.yonedaEquiv.symm x) π (𝟙 X) :=
    ⟨by rw [SSet.yonedaEquiv_symm_comp, ht, Category.comp_id]⟩
  intro n b hb
  obtain ⟨F, hF⟩ := HomInitial.isStronglyInitial_identity x n (b ≫ sq.lift) (by
    rw [NatTrans.comp_app_apply, hb]
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h)
  exact ⟨F ≫ π, by rw [reassoc_of% hF, sq.fac_right, Category.comp_id]⟩

end InfinityCat

namespace SSet

/-- Maps out of a union of two images agree if their pullbacks agree. -/
theorem hom_ext_sup_range {A B X W : SSet.{u}} (a : A ⟶ X) (b : B ⟶ X) {f g : X ⟶ W}
    (ha : a ≫ f = a ≫ g) (hb : b ≫ f = b ≫ g) :
    (Subcomplex.range a ⊔ Subcomplex.range b).ι ≫ f =
      (Subcomplex.range a ⊔ Subcomplex.range b).ι ≫ g := by
  ext k ⟨y, hy⟩
  rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha k) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb k) x

end SSet

namespace SSet.ArrowRetraction

variable {B M : SSet.{u}}

/-- Constant arrows shrink constantly. -/
theorem shrink_constArrow (f : M ⟶ B) :
    shrink (f ≫ SSet.ArrowRetraction.constArrow B) =
      (fst M Δ[1] ≫ f) ≫ SSet.ArrowRetraction.constArrow B := by
  refine toHomotopy_injective ?_
  rw [shrink, toHomotopy_toArrows, toHomotopy_comp_constArrow, toHomotopy_comp_constArrow,
    whiskerLeft_fst_assoc]
  simp

end SSet.ArrowRetraction

namespace InfinityCat.LocalComma

variable {K Z L : SSet.{u}} {z : Z ⟶ K}

/-- The triples over a simplicial set form a quasicategory. -/
theorem quasicategory_arrowTriples [Quasicategory K] [Quasicategory L] (hz : leftFibrations z)
    (σ : L ⟶ K) : Quasicategory (arrowTriples σ z) := by
  have h : InnerFibration (pullback.fst σ (source K)) := by
    have := (isIsofibration_arrowEnd_zero K).2.2.1
    rw [arrowEnd_eq_evalAt] at this
    exact InfinityCat.Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback σ (source K)).flip this
  have : Quasicategory (arrowPairs σ) := quasicategory_of_innerFibration (pullback.fst σ (source K))
  exact DerivedGeometry.quasicategory_of_leftFibrations (q := pullback.fst _ z)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback (pullback.snd σ (source K) ≫ target K) z).flip hz)

variable [Quasicategory K] (σ : (Δ[1] : SSet.{u}) ⟶ K) (z)

/-- The point at the start of the interval. -/
abbrev intervalStart : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- The triples at the start of an edge, among those over the edge. -/
abbrev edgeStart : arrowTriples (intervalStart ≫ σ) z ⟶ arrowTriples σ z :=
  arrowTriplesMap intervalStart rfl z

/-- The start of the interval is fixed by the contraction onto it. -/
theorem intervalStart_minMap :
    intervalStart.{u} ▷ Δ[1] ≫ InitialVertex.minMap = fst _ _ ≫ intervalStart := by
  rw [show intervalStart.{u} ▷ (Δ[1] : SSet.{u}) =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _) from by
      ext : 1 <;> simp [comp_const],
    lift_const_zero_comp_minMap, comp_const]

/-- The arrows from the start of the edge to the point of a triple. -/
abbrev edgeTracks : arrowTriples σ z ⟶ (ihom Δ[1]).obj K :=
  toArrows (triplePoint σ z ▷ Δ[1] ≫ InitialVertex.minMap ≫ σ)

omit [Quasicategory K] in
/-- The tracks are constant at the start. -/
theorem edgeStart_tracks :
    edgeStart z σ ≫ edgeTracks z σ =
      (triplePoint _ z ≫ intervalStart ≫ σ) ≫ SSet.ArrowRetraction.constArrow K := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_comp_constArrow, ← comp_whiskerRight_assoc,
    arrowTriplesMap_point, comp_whiskerRight_assoc, reassoc_of% intervalStart_minMap,
    whiskerRight_fst_assoc]

omit [Quasicategory K] in
/-- The tracks end at the points. -/
theorem edgeTracks_target : edgeTracks z σ ≫ target K = triplePoint σ z ≫ σ := by
  have h : (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ InitialVertex.minMap = 𝟙 _ :=
    lift_comp_minMap_const_one _
  rw [comp_target, toHomotopy_toArrows, ← Category.assoc, ι₁_comp, Category.assoc,
    reassoc_of% h]

/-- The arrows of the triples composed with the tracks. -/
theorem exists_edgeStart_arrows : ∃ g : arrowTriples σ z ⊗ Δ[1] ⟶ (ihom Δ[1]).obj K,
    g ≫ source K = triplePoint σ z ▷ Δ[1] ≫ InitialVertex.minMap ≫ σ ∧
    g ≫ target K = fst _ _ ≫ tripleEnd σ z ≫ z ∧ ι₁ ≫ g = tripleArrow σ z ∧
    edgeStart z σ ▷ Δ[1] ≫ g = fst _ _ ≫ tripleArrow _ z := by
  obtain ⟨J, hJ⟩ : ∃ J, J = edgeStart z σ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = edgeTracks z σ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = tripleArrow σ z := ⟨_, rfl⟩
  have hγ₁ : γ ≫ target K = a ≫ source K := by
    rw [hγ, edgeTracks_target, triplePoint_comp, ha]
  have hJγ : J ≫ γ = (J ≫ a ≫ source K) ≫ SSet.ArrowRetraction.constArrow K := by
    rw [hJ, hγ, edgeStart_tracks, ha, ← triplePoint_comp,
      ← Category.assoc (edgeStart z σ) (triplePoint σ z), arrowTriplesMap_point]
    simp only [Category.assoc]
  have hJa : J ≫ a = tripleArrow _ z := by rw [hJ, ha, arrowTriplesMap_arrow]
  let A : (arrowTriples σ z ⊗ Δ[1]).Subcomplex :=
    Subcomplex.range (ι₁ : arrowTriples σ z ⟶ _) ⊔ Subcomplex.range (J ▷ Δ[1])
  have e₁ : ι₁ ≫ shrink γ = (ι₁ ≫ (fst _ _ ≫ a) ≫ source K) ≫
      SSet.ArrowRetraction.constArrow K := by
    rw [ι₁_shrink, hγ₁, Category.assoc (fst _ _), ι₁_fst_assoc]
  have e₂ : J ▷ Δ[1] ≫ shrink γ = (J ▷ Δ[1] ≫ (fst _ _ ≫ a) ≫ source K) ≫
      SSet.ArrowRetraction.constArrow K := by
    rw [shrink_comp, hJγ, SSet.ArrowRetraction.shrink_constArrow, Category.assoc (fst _ _) a,
      whiskerRight_fst_assoc]
  obtain ⟨g', hg's, hg't, hg'A⟩ := exists_comp A.ι (shrink γ) (fst _ _ ≫ a)
    (by rw [shrink_target, hγ₁, Category.assoc])
    ((hom_ext_sup_range _ _ (e₁.trans (Category.assoc _ _ _))
      (e₂.trans (Category.assoc _ _ _))).trans (Category.assoc _ _ _).symm)
  refine ⟨g', ?_, ?_, ?_, ?_⟩
  · rw [hg's, shrink_source, hγ, toHomotopy_toArrows]
  · rw [hg't, ha, Category.assoc, tripleArrow_comp]
  · have e : Subcomplex.lift (B := A) (ι₁ : arrowTriples σ z ⟶ _) (by
        rintro k _ ⟨b, rfl⟩
        exact Or.inl ⟨b, rfl⟩) ≫ A.ι = ι₁ := Subcomplex.lift_ι _ _
    rw [← e, Category.assoc, hg'A, reassoc_of% e, ι₁_fst_assoc, ha]
  · have e : Subcomplex.lift (B := A) (J ▷ Δ[1]) (by
        rintro k _ ⟨b, rfl⟩
        exact Or.inr ⟨b, rfl⟩) ≫ A.ι = J ▷ Δ[1] := Subcomplex.lift_ι _ _
    rw [← hJ, ← e, Category.assoc, hg'A, reassoc_of% e, whiskerRight_fst_assoc, hJa]

/-- **The inclusion of the triples at the start of an edge is left anodyne.** -/
theorem leftAnodyne_edgeStart : leftAnodyne (edgeStart z σ) := by
  have : Mono (intervalStart.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (edgeStart z σ) := mono_arrowTriplesMap _ _ z
  obtain ⟨g, hgs, hgt, hg₁, hgJ⟩ := exists_edgeStart_arrows z σ
  have hm₁ : (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ InitialVertex.minMap = 𝟙 _ :=
    lift_comp_minMap_const_one _
  have hm₀ : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ InitialVertex.minMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    lift_comp_minMap_const_zero _
  let h : arrowTriples σ z ⊗ Δ[1] ⟶ arrowTriples σ z :=
    triplesLift σ z (triplePoint σ z ▷ Δ[1] ≫ InitialVertex.minMap) g (fst _ _ ≫ tripleEnd σ z)
      (by rw [Category.assoc, hgs]) (by rw [hgt, Category.assoc])
  let r : arrowTriples σ z ⟶ arrowTriples (intervalStart ≫ σ) z :=
    triplesLift _ z (stdSimplex.isTerminalObj₀.from _) (ι₀ ≫ g) (tripleEnd σ z)
      (by rw [Category.assoc, hgs, ι₀_comp_assoc, reassoc_of% hm₀, ← Category.assoc, comp_const,
          ← Category.assoc, comp_const])
      (by rw [Category.assoc, hgt, ι₀_fst_assoc])
  refine leftAnodyne_of_deformation (edgeStart z σ) r h (fst _ _) (triples_ext ?_ ?_ ?_)
    (triples_ext ?_ ?_ ?_) (triples_ext ?_ ?_ ?_)
  · simp only [h, r, edgeStart, Category.assoc, triplesLift_point, arrowTriplesMap_point,
      ι₀_comp_assoc, hm₀, comp_const]
  · simp only [h, r, Category.assoc, triplesLift_arrow, arrowTriplesMap_arrow]
  · simp only [h, r, Category.assoc, triplesLift_end, arrowTriplesMap_end, ι₀_fst_assoc]
  · simp only [h, Category.assoc, triplesLift_point, ι₁_comp_assoc, hm₁, Category.comp_id,
      Category.id_comp]
  · simp only [h, Category.assoc, triplesLift_arrow, hg₁, Category.id_comp]
  · simp only [h, Category.assoc, triplesLift_end, ι₁_fst_assoc, Category.id_comp]
  · simp only [h, edgeStart, Category.assoc, triplesLift_point]
    rw [arrowTriplesMap_point,
      ← comp_whiskerRight_assoc, arrowTriplesMap_point, comp_whiskerRight_assoc,
      intervalStart_minMap, whiskerRight_fst_assoc]
  · rw [Category.assoc, arrowTriplesMap_arrow, Category.assoc, triplesLift_arrow, hgJ]
  · rw [Category.assoc, arrowTriplesMap_end, Category.assoc, triplesLift_end,
      whiskerRight_fst_assoc, arrowTriplesMap_end]

/-- **An initial triple at the start of an edge is initial over the edge.** -/
theorem isStronglyInitial_edgeStart (hz : leftFibrations z)
    (c : (Δ[0] : SSet.{u}) ⟶ arrowTriples (intervalStart ≫ σ) z) (hc : leftAnodyne c) :
    IsStronglyInitial (SSet.yonedaEquiv (c ≫ edgeStart z σ)) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have := quasicategory_arrowTriples hz σ
  refine isStronglyInitial_of_leftAnodyne ?_
  rw [Equiv.symm_apply_apply]
  exact leftAnodyne.comp_mem _ _ hc (leftAnodyne_edgeStart z σ)

end InfinityCat.LocalComma
