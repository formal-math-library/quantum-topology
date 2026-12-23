/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Cover
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Kernel

/-!
# Collars of coupons in the exterior of a graph

When the tracks of the coupons change, the paths to the base point change by loops at the bottom and
the top of each coupon.  These loops go into a collar under the double of its page, which moves the
morphism of the coupon in the weight of the sheets.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.withCouponTracks`: the graph with other tracks of the
  coupons.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.poleLoop`: the loops.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.cornerPath_withCouponTracks`: the paths at the corners.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.slitWeight_withCouponTracks_extend`: what the collars
  make of the weight.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar FieldTheoryResults.CutExterior
open FurtherTheory.GraphHQFT DefectTQFT.SurgeryHQFT
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Tracks

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} (P : ColouredCutGraph S φ)
  (T : ∀ c, Path x (P.map (P.graph.couponBase c)))

/-- The coloured graph with other tracks of the coupons. -/
def withCouponTracks : ColouredCutGraph S φ :=
  { P with colouring := P.colouring.withCouponTracks T }

open scoped Classical in
/-- The loop by which the path to the base point changes at a point, with other tracks of the
coupons: at the bottom and the top of a coupon along its track and back along the other one. -/
def poleLoop (q : P.space.W) : Path x x :=
  if h : ∃ p : Fin P.graph.coupons × Bool, P.graph.corner (.inl p) = q then
    (P.colouring.couponTrack h.choose.1).trans (T h.choose.1).symm
  else Path.refl x

theorem poleLoop_corner (p : Fin P.graph.coupons × Bool) :
    P.poleLoop T (P.graph.corner (.inl p)) =
      (P.colouring.couponTrack p.1).trans (T p.1).symm := by
  have h : ∃ p', P.graph.corner (.inl p') = P.graph.corner (.inl p) := ⟨p, rfl⟩
  rw [poleLoop, dif_pos h, Sum.inl_injective (P.graph.corner_injective h.choose_spec)]

theorem poleLoop_of_ne {q : P.space.W} (h : ∀ p, P.graph.corner (.inl p) ≠ q) :
    P.poleLoop T q = Path.refl x :=
  dif_neg fun ⟨p, hp⟩ => h p hp

theorem class_poleLoop (p : Fin P.graph.coupons × Bool) :
    φ (FundamentalGroup.Concat.mk (P.poleLoop T (P.graph.corner (.inl p)))) =
      (P.colouring.couponElem T p.1)⁻¹ := by
  rw [poleLoop_corner, CutGraph.Colouring.couponElem, quot_inv]
  rfl

/-- The new paths at the corners are the old ones and these loops. -/
theorem cornerPath_withCouponTracks (v : P.graph.Corner) :
    ((P.withCouponTracks T).colouring.cornerPath v).Homotopic
      ((P.colouring.cornerPath v).trans (P.poleLoop T (P.graph.corner v))) := by
  rcases v with p | p
  · rw [poleLoop_corner]
    have key : ∀ {a b c : X} (l : Path a b) (τ σ : Path c b),
        (l.trans σ.symm).Homotopic ((l.trans τ.symm).trans (τ.trans σ.symm)) := fun l τ σ =>
      Path.Homotopic.Quotient.eq.1 (by
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
        rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc _ (.mk τ),
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans])
    exact key _ _ _
  · rw [poleLoop_of_ne _ _ fun p' h => by cases P.graph.corner_injective h]
    exact (Path.Homotopic.trans_refl _).symm

end Tracks

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  [Nonempty R.Label] (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ)
  (T : ∀ c, Path x (P.map (P.graph.couponBase c)))

section Kernel

variable {P} {I : Type} {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (P.map q) x}
  {D : (P.region f η).Model}

/-- The double of the page of a coupon in a model. -/
def lensInclusion (D : (P.region f η).Model) (c : Fin P.graph.coupons) :
    C((wholeSegment (P.graph.size_pos c)).DoublePoint, D.cob.W) :=
  D.bordism.inEnd.comp (lensPlace D c)

open scoped Classical in
/-- **The collar of the double of a page on the weight of its coupon**, for labels and states on the
model. -/
theorem collarKernel_lens (hP : (P.region f η).IsRegular)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (A : (P.region f η).System φ)
    (m : ∀ r, SlitMap R (P.colouring.colour r)) (c : Fin P.graph.coupons)
    {ρ : PathDegree (P.graph.doublePattern c).Space G} {σ : PathDegree D.cob.W G}
    (hρ : ∀ {a b}, a ∈ range (P.graph.doublePattern c).inner →
      b ∈ range (P.graph.doublePattern c).inner → ∀ p : Path a b, ρ.deg p =
        σ.deg (p.map ((lensInclusion D c).continuous.comp
          (continuous_fst.comp continuous_subtype_val))))
    {g : G} (hg : colourDeg ρ ((P.graph.doublePattern c).collarSystem id)
      ((wholeSegment (P.graph.size_pos c)).edgePoint [] (.inl false)) = g)
    {χ : D.cob.W → R.Label} {s : D.cob.W → ℕ}
    (hχ : ∀ p ∈ (A.onModel D).edgeCentres, χ p ∈ R.labelsOfDegree (colourDeg σ (A.onModel D) p))
    (hs : ∀ p ∈ (A.onModel D).faceCentres,
      s p ∈ stateSet (A.onModel D) (fun a b e => Finset.range (R.rank a b e)) χ p)
    (hslit : ∀ b j u, χ (lensInclusion D c ((wholeSegment (P.graph.size_pos c)).innerSide []
        ((j, .inl u), !b) (bif u then 2 else 0)).1.1) =
      bif u then (m (P.graph.strand (P.graph.sideArc c b j) b)).hi
      else (m (P.graph.strand (P.graph.sideArc c b j) b)).lo) :
    collarKernel ((P.graph.doublePattern c).collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
        R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1))
        (fun μ ν => pageWeight hγ cr m (P.colouring.hom c) (P.graph.size_pos c)
          (fun b z => ((P.graph.doublePattern c).collarSystem id).edgeCentres.piecewise μ
            (fun _ => Classical.arbitrary R.Label) ((P.graph.doublePattern c).outer
              (doublePoint (P.graph.size_pos c) b z)))
          fun b z => ((P.graph.doublePattern c).collarSystem id).faceCentres.piecewise ν
            (fun _ => Classical.arbitrary ℕ) ((P.graph.doublePattern c).outer
              (doublePoint (P.graph.size_pos c) b z)))
        (fun z => χ (lensInclusion D c z.1.1)) (fun z => s (lensInclusion D c z.1.1)) =
      pageWeight hγ cr m (movedHom (Crossing.structure' hγ.anchor cr) g (P.colouring.hom c))
        (P.graph.size_pos c)
        (fun b z => χ (lensInclusion D c (doublePoint (P.graph.size_pos c) b z)))
        fun b z => s (lensInclusion D c (doublePoint (P.graph.size_pos c) b z)) := by
  refine collarKernel_pageWeight hγ cr m (P.graph.size_pos c) (P.colouring.hom c) hc ρ hg
    (fun y => χ (lensInclusion D c y)) (fun y => s (lensInclusion D c y)) (fun d l => ?_)
    (fun d => ?_) fun j u b => ?_
  · obtain ⟨a, -, ha, -⟩ := exists_faceMapping_onModel (D := D) A hP c d
    have h := hχ _ ((A.onModel D).mem_edgeCentres.2
      ⟨a.1, _, _, succAbove_side_lt a.2 l, rfl⟩)
    rw [Reps.mem_labelsOfDegree, ← colourDeg_innerSide (f := lensInclusion D c) hρ
      (A.isGlued_onModel D) ha l, edgeCentre_innerSide (f := lensInclusion D c) ha l] at h
    exact h
  · obtain ⟨a, -, ha, -⟩ := exists_faceMapping_onModel (D := D) A hP c d
    have h := hs _ ((A.onModel D).mem_faceCentres.2 ⟨a.1, a.2, rfl⟩)
    rw [stateSet_innerMiddle (f := lensInclusion D c) _ _ ha, Finset.mem_range] at h
    exact (congrArg s (ha stdSimplex.barycenter)).symm.trans_lt h
  · have h := hslit (!b) j u
    rw [Bool.not_not] at h
    refine h.trans ?_
    cases b <;> rfl

end Kernel

section Extend

variable {P} {I : Type} {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (P.map q) x}
  (D : (P.region f η).Model)

omit [IsAdditiveSpherical k C] [Nonempty R.Label] in
theorem extend_sheetDouble {J : Type*} (χ : D.cob.W → J) (e : P.space.W → J)
    (c : Fin P.graph.coupons) (y : (wholeSegment (P.graph.size_pos c)).DoublePoint) :
    extend D.place χ e (P.graph.sheetDouble c y) = χ (lensInclusion D c y) := by
  rw [← place_lensPlace D]
  exact D.injective_place.extend_apply _ _ _

omit [IsAdditiveSpherical k C] [Nonempty R.Label] in
theorem extend_comp_sheet {J : Type*} (χ : D.cob.W → J) (e : P.space.W → J)
    (c : Fin P.graph.coupons) (b : Bool) : extend D.place χ e ∘ P.graph.sheet c b =
      fun z => χ (lensInclusion D c (doublePoint (P.graph.size_pos c) b z)) :=
  funext fun z => (congrArg _ (P.graph.sheetDouble_doublePoint c b z).symm).trans
    (extend_sheetDouble D χ e c _)

omit [Nonempty R.Label] in
open scoped Classical in
/-- The weight of labels and states on a model. -/
theorem slitWeight_extend (m : ∀ r, SlitMap R (P.colouring.colour r)) (χ : D.cob.W → R.Label)
    (s : D.cob.W → ℕ) (e : P.space.W → R.Label) (e' : P.space.W → ℕ) :
    P.slitWeight m (extend D.place χ e) (extend D.place s e') =
      (∏ r, P.strandWeight m (extend D.place χ e) r) *
        ∏ c, pageWeight hγ cr m (P.colouring.hom c) (P.graph.size_pos c)
          (fun b z => χ (lensInclusion D c (doublePoint (P.graph.size_pos c) b z)))
          fun b z => s (lensInclusion D c (doublePoint (P.graph.size_pos c) b z)) := by
  rw [slitWeight]
  refine congrArg _ (Finset.prod_congr rfl fun c _ => ?_)
  exact congrArg₂ (pageWeight hγ cr m _ _) (funext fun b => extend_comp_sheet D χ e c b)
    (funext fun b => extend_comp_sheet D s e' c b)

end Extend

omit [Nonempty R.Label] in
/-- The weight of a coupon for a morphism between equal rows. -/
theorem pageWeight_eqToHom {ι : Type} [Finite ι] {V : ι → γ.GCentre} (m : ∀ a, SlitMap R (V a))
    {r₁ r₂ r₁' r₂' : List (G × ι)} (h : r₁' = r₁) (h' : r₂ = r₂')
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r₁ ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r₂) {n : ℕ} (hn : 0 < n)
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m (eqToHom (congrArg (rowObj (Crossing.structure' hγ.anchor cr) V) h) ≫ f ≫
      eqToHom (congrArg (rowObj (Crossing.structure' hγ.anchor cr) V) h')) hn χ s =
        pageWeight hγ cr m f hn χ s := by
  subst h h'
  simp

omit [Nonempty R.Label] in
open scoped Classical in
/-- The weight for other tracks of the coupons has the moved morphisms. -/
theorem slitWeight_withCouponTracks (m : ∀ r, SlitMap R (P.colouring.colour r))
    (χ : P.space.W → R.Label) (s : P.space.W → ℕ) :
    (P.withCouponTracks T).slitWeight m χ s = (∏ r, P.strandWeight m χ r) *
      ∏ c, pageWeight hγ cr m (movedHom (Crossing.structure' hγ.anchor cr)
        (P.colouring.couponElem T c) (P.colouring.hom c)) (P.graph.size_pos c)
          (fun b => χ ∘ P.graph.sheet c b) fun b => s ∘ P.graph.sheet c b :=
  congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun c _ => pageWeight_eqToHom m
    (map_moveLabel_ofFn _ _ _).symm (map_moveLabel_ofFn _ _ _) _ (P.graph.size_pos c) _ _)

variable {P} in
open scoped Classical in
/-- **The weight for other tracks of the coupons** is what the collars of the doubles of the pages
make of the old one, at labels and states on a model. -/
theorem slitWeight_withCouponTracks_extend {I : Type} {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)}
    {η : ∀ q, Path (P.map q) x} {D : (P.region f η).Model} (hP : (P.region f η).IsRegular)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (A : (P.region f η).System φ)
    (m : ∀ r, SlitMap R (P.colouring.colour r))
    {ρ : ∀ c, PathDegree (P.graph.doublePattern c).Space G} {σ : PathDegree D.cob.W G}
    (hρ : ∀ c {a b}, a ∈ range (P.graph.doublePattern c).inner →
      b ∈ range (P.graph.doublePattern c).inner → ∀ p : Path a b, (ρ c).deg p =
        σ.deg (p.map ((lensInclusion D c).continuous.comp
          (continuous_fst.comp continuous_subtype_val))))
    (hg : ∀ c, colourDeg (ρ c) ((P.graph.doublePattern c).collarSystem id)
      ((wholeSegment (P.graph.size_pos c)).edgePoint [] (.inl false)) = P.colouring.couponElem T c)
    {χ : D.cob.W → R.Label} {s : D.cob.W → ℕ}
    (hχ : ∀ p ∈ (A.onModel D).edgeCentres, χ p ∈ R.labelsOfDegree (colourDeg σ (A.onModel D) p))
    (hs : ∀ p ∈ (A.onModel D).faceCentres,
      s p ∈ stateSet (A.onModel D) (fun a b e => Finset.range (R.rank a b e)) χ p) :
    (P.withCouponTracks T).slitWeight m (extend D.place χ fun _ => Classical.arbitrary R.Label)
        (extend D.place s fun _ => 0) =
      (∏ r, P.strandWeight m (extend D.place χ fun _ => Classical.arbitrary R.Label) r) *
        ∏ c, collarKernel ((P.graph.doublePattern c).collarSystem id) {z | z.1.2 = 0} (ρ c) R.gp
          R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1))
          (fun μ ν => pageWeight hγ cr m (P.colouring.hom c) (P.graph.size_pos c)
            (fun b z => ((P.graph.doublePattern c).collarSystem id).edgeCentres.piecewise μ
              (fun _ => Classical.arbitrary R.Label) ((P.graph.doublePattern c).outer
                (doublePoint (P.graph.size_pos c) b z)))
            fun b z => ((P.graph.doublePattern c).collarSystem id).faceCentres.piecewise ν
              (fun _ => Classical.arbitrary ℕ) ((P.graph.doublePattern c).outer
                (doublePoint (P.graph.size_pos c) b z)))
          (fun z => χ (lensInclusion D c z.1.1)) fun z => s (lensInclusion D c z.1.1) := by
  refine (slitWeight_withCouponTracks P T m (extend D.place χ fun _ => Classical.arbitrary R.Label)
    (extend D.place s fun _ => 0)).trans ?_
  by_cases h0 : ∏ r, P.strandWeight m (extend D.place χ fun _ => Classical.arbitrary R.Label) r = 0
  · rw [h0, zero_mul, zero_mul]
  refine congrArg _ (Finset.prod_congr rfl fun c _ => Eq.trans ?_
    (collarKernel_lens hP hc A m c (hρ c) (hg c) hχ hs fun b j u => ?_).symm)
  · exact congrArg₂ (pageWeight hγ cr m _ _) (funext fun b => extend_comp_sheet D χ _ c b)
      (funext fun b => extend_comp_sheet D s _ c b)
  · have h := (Finset.prod_ne_zero_iff.1 h0) (P.graph.strand (P.graph.sideArc c b j) b)
      (Finset.mem_univ _)
    have h' := (ite_ne_right_iff.1 h).1
    rw [P.graph.slitSide_strand, P.graph.slitSide_strand] at h'
    have e := fun u => (congrArg (extend D.place χ fun _ => Classical.arbitrary R.Label)
      (P.graph.slitSide_sideArc c b u j)).trans (extend_sheetDouble D χ _ c _)
    cases u
    · exact (e false).symm.trans h'.2
    · exact (e true).symm.trans h'.1

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
