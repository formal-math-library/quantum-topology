import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections

/-!
# A family with its colours replaced

Let `qA : A ⟶ N(O)` be a family with a restriction `K` to a family of colours `qB : B ⟶ N(O')`
along a functor `Φ : O ⥤ O'` and let `S : R ⟶ B` be a map of families over `N(O')`.  If all three
are coCartesian fibrations, both maps carry coCartesian edges to locally coCartesian ones and `A`
is fibred in isofibrations over the base change of `B`, then `A ×_B R` is a coCartesian fibration
over `N(O)` and its coCartesian edges have locally coCartesian colours.

For Hecke actions `A` is the automorphic family, `B` its local part and `S` a Satake functor.

## Main results

* `LanglandsSpectral.isCoCartesianFibration_colourPullback`
* `LanglandsSpectral.isLocallyCoCartesianEdge_colour`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

namespace LanglandsSpectral

variable {O O' : Type u} [Category.{0} O] [Category.{0} O'] {Φ : O ⥤ O'} {A B R : SSet.{u}}
  {qA : A ⟶ nerve O} {qB : B ⟶ nerve O'} {qR : R ⟶ nerve O'} {K : A ⟶ B} {S : R ⟶ B}

/-- The colours of a point of the fibre product, over the operators of the module family. -/
noncomputable abbrev toColours (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR) :
    pullback K S ⟶ pullback qR (nerveMap Φ) :=
  pullback.lift (pullback.snd K S) (pullback.fst K S ≫ qA) (by
    rw [← hS, ← Category.assoc, ← pullback.condition, Category.assoc, hK, Category.assoc])

/-- The map of colours, base changed to the operators of the module family. -/
noncomputable abbrev coloursMap (hS : S ≫ qB = qR) :
    pullback qR (nerveMap Φ) ⟶ pullback qB (nerveMap Φ) :=
  pullback.lift (pullback.fst _ _ ≫ S) (pullback.snd _ _) (by
    rw [Category.assoc, hS, pullback.condition])

/-- The fibre product with the colours is one over the operators of the module family. -/
theorem isPullback_toColours (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR) :
    IsPullback (pullback.fst K S) (toColours hK hS) (pullback.lift K qA hK) (coloursMap hS) := by
  have hR : IsPullback (pullback.fst qR (nerveMap Φ)) (coloursMap hS) S
      (pullback.fst qB (nerveMap Φ)) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback qB (nerveMap Φ))
    rw [pullback.lift_snd, hS]
    exact IsPullback.of_hasPullback qR (nerveMap Φ)
  refine (IsPullback.of_right ?_ ?_ hR).flip
  · rw [pullback.lift_fst, pullback.lift_fst]
    exact (IsPullback.of_hasPullback K S).flip
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact pullback.condition.symm
    · simp only [Category.assoc, pullback.lift_snd]

/-- The base change of a map of families sends coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_coloursMap (hS : S ≫ qB = qR) (hqB : IsCoCartesianFibration qB)
    (hqR : IsCoCartesianFibration qR)
    (hS' : ∀ e, IsCoCartesianEdge qR e → IsLocallyCoCartesianEdge qB (S.app _ e))
    (e : (pullback qR (nerveMap Φ)) _⦋1⦌)
    (he : IsCoCartesianEdge (pullback.snd qR (nerveMap Φ)) e) :
    IsCoCartesianEdge (pullback.snd qB (nerveMap Φ)) ((coloursMap hS).app _ e) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback qB (nerveMap Φ)) ?_
  have h := hS' _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hqR
    (IsPullback.of_hasPullback qR (nerveMap Φ)) e).2 he)
  rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hqB] at h
  rwa [← NatTrans.comp_app_apply, ← pullback.lift_fst (pullback.fst qR (nerveMap Φ) ≫ S)
    (pullback.snd _ _) (by rw [Category.assoc, hS, pullback.condition])] at h

/-- The restriction to the base changed colours sends coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_lift (hK : K ≫ qB = qA ≫ nerveMap Φ)
    (hqB : IsCoCartesianFibration qB)
    (hK' : ∀ e, IsCoCartesianEdge qA e → IsLocallyCoCartesianEdge qB (K.app _ e))
    (e : A _⦋1⦌) (he : IsCoCartesianEdge qA e) :
    IsCoCartesianEdge (pullback.snd qB (nerveMap Φ)) ((pullback.lift K qA hK).app _ e) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback qB (nerveMap Φ)) ?_
  have h := hK' e he
  rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hqB] at h
  rwa [← pullback.lift_fst K qA hK] at h

variable (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR) (hqA : IsCoCartesianFibration qA)
  (hqB : IsCoCartesianFibration qB) (hqR : IsCoCartesianFibration qR)
  (hK' : ∀ e, IsCoCartesianEdge qA e → IsLocallyCoCartesianEdge qB (K.app _ e))
  (hS' : ∀ e, IsCoCartesianEdge qR e → IsLocallyCoCartesianEdge qB (S.app _ e))
  [InnerFibration (pullback.lift K qA hK)]
  (hiso : ∀ s, InfinityCat.IsIsofibration
    (fibreMap (pullback.lift K qA hK) (pullback.lift_snd K qA hK) s))

include hK hS hqA hqB hqR hK' hS' hiso

/-- **Colours replaced along a map of families**: the fibre product is a coCartesian fibration
over the operators of the module family. -/
theorem isCoCartesianFibration_colourPullback :
    IsCoCartesianFibration (pullback.fst K S ≫ qA) := by
  have h := isCoCartesianFibration_fibreProduct (isPullback_toColours hK hS)
    (qZ := pullback.snd qB (nerveMap Φ)) (qX := pullback.snd qR (nerveMap Φ))
    (pullback.lift_snd _ _ _) (pullback.lift_snd K qA hK)
    (hqR.of_isPullback (IsPullback.of_hasPullback _ _)) hqA
    (hqB.of_isPullback (IsPullback.of_hasPullback _ _))
    (isCoCartesianEdge_coloursMap hS hqB hqR hS') (isCoCartesianEdge_lift hK hqB hK') hiso
  rwa [pullback.lift_snd] at h

/-- The colours of a coCartesian edge of the fibre product form a locally coCartesian edge. -/
theorem isLocallyCoCartesianEdge_colour (e : (pullback K S) _⦋1⦌)
    (he : IsCoCartesianEdge (pullback.fst K S ≫ qA) e) :
    IsLocallyCoCartesianEdge qR ((pullback.snd K S).app _ e) := by
  have hp := isCoCartesianFibration_colourPullback hK hS hqA hqB hqR hK' hS' hiso
  have hR' := hqR.of_isPullback (IsPullback.of_hasPullback qR (nerveMap Φ))
  have hB' := hqB.of_isPullback (IsPullback.of_hasPullback qB (nerveMap Φ))
  have hcomp : toColours hK hS ≫ pullback.snd qR (nerveMap Φ) = pullback.fst K S ≫ qA :=
    pullback.lift_snd _ _ _
  obtain ⟨w, hw₁, hwf, hwA, hwR⟩ := exists_isCoCartesianEdge_fibreProduct
    (isPullback_toColours hK hS) (qZ := pullback.snd qB (nerveMap Φ))
    (qX := pullback.snd qR (nerveMap Φ)) (pullback.lift_snd _ _ _) (pullback.lift_snd K qA hK)
    hR' hqA hB' (isCoCartesianEdge_coloursMap hS hqB hqR hS') (isCoCartesianEdge_lift hK hqB hK')
    hiso ((pullback K S).δ 1 e) ((pullback.fst K S ≫ qA).app _ e) (by
      rw [hcomp]
      exact (δ_naturality_apply _ 1 e).symm)
  have hwc : IsCoCartesianEdge (pullback.fst K S ≫ qA) w := hcomp ▸
    isCoCartesianEdge_fibreProduct (isPullback_toColours hK hS) (pullback.lift_snd K qA hK)
      hB'.1 (isCoCartesianEdge_lift hK hqB hK') hwA hwR
  have h := isCoCartesianEdge_app_of_same_source (T := toColours hK hS) hp hR'.1 he hwc hw₁.symm
    (hcomp ▸ hwf) hwR
  have h' := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hqR
    (IsPullback.of_hasPullback qR (nerveMap Φ)) _).2 h
  rw [← NatTrans.comp_app_apply, pullback.lift_fst] at h'
  exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hqR _).1 h'

end LanglandsSpectral
