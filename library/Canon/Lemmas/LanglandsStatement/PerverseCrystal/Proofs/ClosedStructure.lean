import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.HorizontalSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SeenPurity
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PerverseUnits

/-!
# Structure crystals of smooth closed subvarieties

Let a smooth scheme `W` of dimension `d` be embedded in a prestack in groupoids as a cut-out locus.
The crystal supported there whose restriction to `W` is the shift `O[-d]` of the structure crystal
is perverse, and it has no maps to coconnective crystals supported in a proper closed subset.  Its
values at the charts in a locus which meets `W` in a smooth scheme are bounded by the dimension of
this scheme.

## Main results

* `LanglandsStatement.hasChartBound_of_coversLocus`: its bounds at charts.
* `LanglandsStatement.isPerverse_of_coversLocus`: it is perverse.
* `LanglandsStatement.subsingleton_hom_of_mem_zeroCrystals`: its maps to crystals with a smaller
  support.
* `LanglandsStatement.valueVanishes_of_coversLocus`: its values at the charts in a smaller locus.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  SatakeTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt restrictPointsι restrictPointsLift)
open ClassicalLanglands (dimensionLocus)
open LanglandsTheory (exists_dgPoint_lift hoPullback hoPullback_comp tupleOf_sectionValue
  valueVanishes_iff_of_isShift)
open LanglandsTheory.CrystalPoint (dgPoint isSeparated_of_fullSubcategory ofReductionPoint
  schemePrestack smooth_of_fullSubcategory)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals avoiding)

namespace LanglandsStatement

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- The values of a crystal in the sense of supports are those of its tuples. -/
theorem valueVanishes_iff_valueTuple {P : ClassicalPrestack k}
    {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌}
    {n : ℤ} : ValueVanishes P F y n ↔
      ∀ a, ((valueTuple P.deRham F y).obj a).toDGModule.HomologyVanishes n := by
  unfold ValueVanishes
  rw [tupleOf_sectionValue]

variable [IsAlgClosed k]

section Scheme

variable {W : (smoothSeparatedFiniteType k).FullSubcategory} {d : ℕ}
  (hW : dimensionLocus W.obj d = ⊤)

include hW

/-- The bounds at charts of the structure crystal of a smooth scheme. -/
theorem hasChartBound_structureSheaf :
    HasChartBound (schemePrestack W.obj) d (structureSheaf (schemePrestack W.obj).deRham) := by
  let := HasDerivedCategory.standard (DModule W.obj)
  obtain ⟨E, hE, ⟨u⟩⟩ := exists_isCrystalComparison_unit W
  refine (hE.hasChartBound_iff_isGE hW u _).2 ?_
  rw [sub_self]
  infer_instance

/-- The structure crystal of a smooth scheme has no maps to crystals in higher degrees. -/
theorem subsingleton_hom_structureSheaf
    {K : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : HasChartBound (schemePrestack W.obj) (d - 1) K) :
    Subsingleton (hoObj (structureSheaf (schemePrestack W.obj).deRham) ⟶ hoObj K) := by
  let := HasDerivedCategory.standard (DModule W.obj)
  obtain ⟨E, hE, ⟨u⟩⟩ := exists_isCrystalComparison_unit W
  have := hE.isEquivalence
  let j := E.objObjPreimageIso (hoObj K)
  have : (E.objPreimage (hoObj K)).IsGE (0 + 1) := by
    have h := (hE.hasChartBound_iff_isGE hW j _).1 hK
    rwa [sub_sub_cancel] at h
  exact subsingleton_hom_of_counterparts (𝟭 _) E 0 u.symm j.symm Function.injective_id
    E.map_surjective

/-- The shifts of the structure crystal of a smooth scheme have no maps to crystals in higher
degrees. -/
theorem subsingleton_hom_of_isShift_structureSheaf {n : ℤ}
    {F K : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsShift _ n (structureSheaf _) F)
    (hK : HasChartBound (schemePrestack W.obj) (d + n - 1) K) :
    Subsingleton (hoObj F ⟶ hoObj K) := by
  have hst := isStableCategory_qcoh (schemePrestack W.obj).deRham
  obtain ⟨y, hy⟩ := DerivedFoundations.exists_isShift hst (-n) K
  have h := (hy y).2 ⟨Iso.refl _⟩
  refine subsingleton_hom_of_isShift hst hF (neg_neg n ▸ h.neg hst)
    (subsingleton_hom_structureSheaf hW ?_)
  convert hK.of_isShift h using 1
  ring

end Scheme

variable {P : ClassicalPrestack k} {W : (smoothSeparatedFiniteType k).FullSubcategory} {d : ℕ}
  (hW : dimensionLocus W.obj d = ⊤)
  {G : (schemePrestack W.obj).toBasedCategory ⥤ᵇ P.toBasedCategory} {N : HoCrystals P}

section Pushforward

variable {n : ℤ}
  (e : IsShift _ n (structureSheaf (schemePrestack W.obj).deRham) ((hoPullback G).obj N).as.as)

include hW e

/-- **The bounds at charts** of a crystal that is a shift of the structure crystal on its smooth
support. -/
theorem hasChartBound_of_coversLocus {S O : Set P.obj} (hcut : CutOut P S O)
    (hG : CoversLocus G S) (hN : N.as.as ∈ zeroCrystals P O) :
    HasChartBound P (d + n) N.as.as :=
  hasChartBound_of_pullback G hcut hG hN ((hasChartBound_structureSheaf hW).of_isShift e)

/-- **The values at the charts in a locus** which meets the support of the crystal in a smooth
scheme are bounded by its dimension. -/
theorem valueVanishes_of_coversLocus {L : ObjectProperty P.obj} {S O O' : Set P.obj}
    (hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b) (hL' : CutOut P {a | L a} O')
    (hS : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ S → b ∈ S) (hcut : CutOut P S O)
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O) (hN : N.as.as ∈ zeroCrystals P O)
    (hG : CoversLocus G {a | a ∈ S ∧ L a}) (hGL : ∀ b, L (G.obj b)) {m : ℕ}
    {y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart P m y)
    (hyL : L (classicalPointAt y)) {i : ℤ} (hi : d + n - m < i) : ValueVanishes P N.as.as y i := by
  let R := ClassicalPrestack.restrictPoints P L hL
  have hR : ∀ a b : R.obj, IsReduced (R.p.obj b) →
      Function.Bijective ((restrictPointsι P L hL).map : (a ⟶ b) → _) := fun _ _ _ =>
    ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩
  have hRL : CoversLocus (restrictPointsι P L hL) {a | L a} := coversLocus_restrictPointsι hL
  obtain ⟨N', hN', ⟨j⟩⟩ := hRL.exists_hoPullback_iso hR hL'
    ((hoPullback (restrictPointsι P L hL)).obj N)
  have hN'O : N'.as.as ∈ zeroCrystals P (O' ∪ O) :=
    mem_zeroCrystals_union (D := restrictPointsι P L hL) hL' (fun a ha => Or.inr ⟨⟨a, ha⟩, rfl⟩) hO
      hN' (mem_zeroCrystals_of_iso j.symm (hoPullback_mem_zeroCrystals hN))
  let T : Bool → Set P.obj := fun i => if i then S else {a | L a}
  let Q : Bool → Set P.obj := fun i => if i then O else O'
  have hT : ∀ i, CutOut P (T i) (Q i) := Bool.rec hL' hcut
  have hTc : ∀ i {a b : P.obj}, (a ⟶ b) → a ∈ T i → b ∈ T i := Bool.rec hL hS
  have hset : {a | a ∈ S ∧ L a} = {a | ∀ i, a ∈ T i} := Set.ext fun a => by
    simp [T, and_comm]
  have hmono {A : Set P.obj} (hA : A ⊆ O' ∪ O) : N'.as.as ∈ zeroCrystals P A :=
    LanglandsTheory.Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
      homologyVanishes_of_mem_zeroCrystals hN'O (hA hy) n
  have hN'' : N'.as.as ∈ zeroCrystals P (avoiding P {a | ∀ i, a ∈ T i}) :=
    mem_zeroCrystals_avoiding hT _ hTc (Bool.rec (hmono Set.subset_union_left)
      (hmono Set.subset_union_right))
  let Ψ : (schemePrestack W.obj).toBasedCategory ⥤ᵇ R.toBasedCategory := restrictPointsLift G hGL
  have hΨ : hoPullback G = hoPullback (restrictPointsι P L hL) ⋙ hoPullback Ψ :=
    (hoPullback_comp Ψ (restrictPointsι P L hL)).symm
  have e' : IsShift _ n (structureSheaf (schemePrestack W.obj).deRham)
      ((hoPullback G).obj N').as.as := by
    obtain ⟨y', hy'⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh _) n
      (structureSheaf (schemePrestack W.obj).deRham)
    have i : (hoPullback G).obj N' ≅ (hoPullback G).obj N :=
      eqToIso (by rw [hΨ]; rfl) ≪≫ (hoPullback Ψ).mapIso j ≪≫ eqToIso (by rw [hΨ]; rfl)
    exact (hy' _).2 (((hy' _).1 e).map (· ≪≫ i.symm))
  have hb := hasChartBound_of_coversLocus hW e' (cutOut_forall hTc hT) (hset ▸ hG) hN'' m y hy i hi
  obtain ⟨q, rfl, -⟩ := exists_dgPoint_lift (restrictPointsι P L hL) y
    (w := ⟨classicalPointAt y, hyL⟩) rfl
  exact valueVanishes_iff_valueTuple.2 ((OneLabel.homologyVanishes_crystalPullback_iff _ N q i).1
    ((forall_homologyVanishes_iff_of_hoObj_iso j q i).1
      ((OneLabel.homologyVanishes_crystalPullback_iff _ N' q i).2
        (valueVanishes_iff_valueTuple.1 hb))))

end Pushforward

include hW in
/-- **The crystal supported on a smooth closed subvariety** of dimension `d` whose restriction there
is `O[-d]` is perverse. -/
theorem isPerverse_of_coversLocus {S O : Set P.obj} (hcut : CutOut P S O) (hG : CoversLocus G S)
    (hff : ∀ a b : (schemePrestack W.obj).obj, IsReduced ((schemePrestack W.obj).p.obj b) →
      Function.Bijective (G.map : (a ⟶ b) → _)) (hN : N.as.as ∈ zeroCrystals P O)
    (e : IsShift _ (-d : ℤ) (structureSheaf (schemePrestack W.obj).deRham)
      ((hoPullback G).obj N).as.as) : IsPerverse P N.as.as := by
  refine ⟨fun K hK K' hK' => ?_, (mem_perverseCoconnective_iff_hasChartBound P _).2
    (by simpa using hasChartBound_of_coversLocus hW e hcut hG hN)⟩
  have hK₁ : IsShift (QCoh P.deRham : SSet.{u + 1}) (-1) K K' := ⟨K, hK', ⟨Iso.refl _⟩⟩
  have hK₂ := ((mem_perverseCoconnective_iff_hasChartBound P K).1 hK).of_isShift hK₁
  have : Subsingleton ((hoPullback G).obj N ⟶ (hoPullback G).obj (hoObj K')) :=
    subsingleton_hom_of_isShift_structureSheaf hW e (by
      rw [add_neg_cancel]
      exact hK₂.pullback G fun _ _ ha h => nonempty_iso_of_obj ha h hff)
  exact (hG.bijective_hoPullback_map hff hcut hN).1.subsingleton

include hW in
/-- **It has no maps to coconnective crystals** that vanish on a non-empty open part of its
support. -/
theorem subsingleton_hom_of_mem_zeroCrystals [IrreducibleSpace W.obj.left] {S O O' : Set P.obj}
    (hcut : CutOut P S O) (hG : CoversLocus G S)
    (hff : ∀ a b : (schemePrestack W.obj).obj, IsReduced ((schemePrestack W.obj).p.obj b) →
      Function.Bijective (G.map : (a ⟶ b) → _)) (hN : N.as.as ∈ zeroCrystals P O) {n : ℤ}
    (e : IsShift _ n (structureSheaf (schemePrestack W.obj).deRham) ((hoPullback G).obj N).as.as)
    {U : W.obj.left.Opens} (hU : (U : Set W.obj.left).Nonempty)
    (hUO : ∀ b : (schemePrestack W.obj).obj, Set.range b.2.left ⊆ U → G.obj b ∈ O')
    {K : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hK : HasChartBound P (d + n) K)
    (hKO : K ∈ zeroCrystals P O') : Subsingleton (N ⟶ hoObj K) := by
  have hst := isStableCategory_qcoh (schemePrestack W.obj).deRham
  have hKW := hK.pullback G fun _ _ ha h => nonempty_iso_of_obj ha h hff
  obtain ⟨y, hy⟩ := DerivedFoundations.exists_isShift hst (-n) ((hoPullback G).obj (hoObj K)).as.as
  have h := (hy y).2 ⟨Iso.refl _⟩
  have hv : VanishesOn U y := fun c _ _ hc i => by
    have hc' : classicalPointAt (dgPoint ((ofReductionPoint W.obj).obj c)) ∈ G.obj ⁻¹' O' := by
      rw [classicalPointAt_dgPoint]
      refine hUO _ (Set.Subset.trans ?_ hc)
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    exact valueVanishes_iff_valueTuple.1 ((valueVanishes_iff_of_isShift _ _ h _ i).2
      (valueVanishes_iff_valueTuple.2 (homologyVanishes_of_mem_zeroCrystals
        (hoPullback_mem_zeroCrystals (D := G) (N := (hoObj K : HoCrystals P)) hKO) hc' _)))
  have : Subsingleton ((hoPullback G).obj N ⟶ (hoPullback G).obj (hoObj K)) :=
    subsingleton_hom_of_isShift hst e (neg_neg n ▸ h.neg hst)
      (subsingleton_hom_structureSheaf_of_vanishesOn hW hU (by
        convert hKW.of_isShift h using 1
        ring) hv)
  exact (hG.bijective_hoPullback_map hff hcut hN).1.subsingleton

end LanglandsStatement

end
