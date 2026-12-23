import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.FromOneLabel
import Canon.Lemmas.LanglandsSpectral.HK.ColouredFibration

/-!
# Detection by colours and a value, when the colours are replaced

If the colours and the value along an operation identify the fibre over the source with the
product of the fibre of colours and the fibre over the target, they detect objects and every pair
of them lifts.  This identification passes from a family to the family with its colours replaced
along a map that is an isomorphism on the colours over the target.

## Main definitions

* `LanglandsTheory.IdentifiesFibre`: colours and the value along an operation are an equivalence to
  a product.

## Main results

* `LanglandsTheory.IdentifiesFibre.detectsBy`, `LanglandsTheory.IdentifiesFibre.liftsAlong`
* `LanglandsTheory.isCoCartesianEdge_fst_colourPullback`
* `LanglandsTheory.isEquivalence_lift_colourMap_colourPullback`
-/

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

namespace LanglandsTheory

section Detection

variable {A R : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {colours : A ⟶ R}
  {hcol : colours ≫ qR = q ≫ nerveMap algebraPart}

/-- The colours and the value along `f` identify the fibre over its source with the product of
the fibre of colours and the fibre over its target. -/
def IdentifiesFibre {X Y : HeckeActionOperad.{u + 1}} (hcol : colours ≫ qR = q ≫ nerveMap algebraPart)
    (f : X ⟶ Y) : Prop :=
  ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm Y),
    IsAssociatedFunctor q (nerve.edgeMk f) F ∧
      InfinityCat.IsEquivalence (lift (colourMap hcol _) F)

/-- Colours and a value that identify the fibre with a product detect objects. -/
theorem IdentifiesFibre.detectsBy (hq : IsCoCartesianFibration q) (hqR : InnerFibration qR)
    {X Y : HeckeActionOperad.{u + 1}} {f : X ⟶ Y} (hf : IdentifiesFibre hcol f) :
    DetectsBy hcol f := by
  intro K g g' F hF hc hv
  obtain ⟨F₀, hF₀, h⟩ := hf
  have := hq.1
  have := hqR
  have : Quasicategory (fibre q (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (colourFibre qR X) := InfinityCat.quasicategory_fibre _ _
  have := quasicategory_tensorObj (colourFibre qR X) (fibre q (nerveEquiv.symm Y))
  have hFF := hF₀.areNaturallyEquivalent hq rfl hF
  obtain ⟨hX, -, G, hG, -⟩ := h
  have hv' : AreNaturallyEquivalent (g ≫ F₀) (g' ≫ F₀) :=
    ((hFF.comp_left g).trans hv).trans (hFF.comp_left g').symm
  have he : AreNaturallyEquivalent (g ≫ lift (colourMap hcol _) F₀)
      (g' ≫ lift (colourMap hcol _) F₀) := by
    simpa only [comp_lift] using (hc.lift_left (g ≫ F₀)).trans (hv'.lift (g' ≫ colourMap hcol _))
  have h₁ := hG.comp_left g
  have h₂ := hG.comp_left g'
  rw [Category.comp_id, ← Category.assoc] at h₁ h₂
  exact (h₁.trans (he.comp_right G)).trans h₂.symm

/-- Colours and a value that identify the fibre with a product have a common lift. -/
theorem IdentifiesFibre.liftsAlong (hq : IsCoCartesianFibration q) (hqR : InnerFibration qR)
    {X Y : HeckeActionOperad.{u + 1}} {f : X ⟶ Y} (hf : IdentifiesFibre hcol f) :
    LiftsAlong hcol f := by
  intro K m c F hF
  obtain ⟨F₀, hF₀, h⟩ := hf
  have := hq.1
  have := hqR
  have : Quasicategory (fibre q (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (colourFibre qR X) := InfinityCat.quasicategory_fibre _ _
  obtain ⟨-, -, G, -, hG⟩ := h
  have hG' := hG.comp_left (lift (SSet.const c) m)
  rw [← Category.assoc, Category.comp_id] at hG'
  refine ⟨lift (SSet.const c) m ≫ G, ?_, ?_⟩
  · simpa only [Category.assoc, lift_fst] using hG'.comp_right (fst _ _)
  · refine ((hF₀.areNaturallyEquivalent hq rfl hF).comp_left _).symm.trans ?_
    simpa only [Category.assoc, lift_snd] using hG'.comp_right (snd _ _)

end Detection

section Replaced

variable {O O' : Type u} [Category.{0} O] [Category.{0} O'] {Φ : O ⥤ O'} {A B R : SSet.{u}}
  {qA : A ⟶ nerve O} {qB : B ⟶ nerve O'} {qR : R ⟶ nerve O'} {K : A ⟶ B} {S : R ⟶ B}
  (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR)

include hK hS in
/-- The colours of the family with replaced colours lie over the operators of colours. -/
theorem colourPullback_snd_proj :
    pullback.snd K S ≫ qR = (pullback.fst K S ≫ qA) ≫ nerveMap Φ := by
  rw [← hS, ← Category.assoc, ← pullback.condition, Category.assoc, hK, Category.assoc]

/-- Over a vertex, the family with replaced colours is the fibre product of the fibres. -/
theorem isPullback_colourMap (s : (nerve O) _⦋0⦌) :
    IsPullback (fibreMap (p := pullback.fst K S ≫ qA) (q := qA) (pullback.fst K S) rfl s)
      (colourMap (colourPullback_snd_proj hK hS) s) (colourMap hK s)
      (fibreMap (p := qR) (q := qB) S hS ((nerveMap Φ).app _ s)) := by
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b h => ?_
  · rw [← cancel_mono (fibre qB ((nerveMap Φ).app _ s)).ι]
    simp only [fibreMap, Category.assoc, colourMap_ι, colourMap_ι_assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, pullback.condition]
  · rw [← cancel_mono (fibre (pullback.fst K S ≫ qA) s).ι]
    refine pullback.hom_ext ?_ ?_
    · have := congrArg (· ≫ (fibre qA s).ι) h₁
      simpa only [fibreMap, Category.assoc, Subcomplex.lift_ι] using this
    · have := congrArg (· ≫ (fibre qR ((nerveMap Φ).app _ s)).ι) h₂
      simpa only [Category.assoc, colourMap_ι] using this
  · have hab := congrArg (· ≫ (fibre qB ((nerveMap Φ).app _ s)).ι) h
    simp only [fibreMap, Category.assoc, colourMap_ι, Subcomplex.lift_ι] at hab
    let c : Z ⟶ pullback K S := pullback.lift (a ≫ (fibre _ _).ι) (b ≫ (fibre _ _).ι)
      (by simpa only [Category.assoc] using hab)
    refine ⟨Subcomplex.lift c (range_le_fibre _ _ _ ?_), ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const]
    · rw [← cancel_mono (fibre qA s).ι, fibreMap, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, pullback.lift_fst]
    · rw [← cancel_mono (fibre qR _).ι, Category.assoc, colourMap_ι, Subcomplex.lift_ι_assoc,
        pullback.lift_snd]

/-- The fibres of a family of colours after base change are its fibres. -/
theorem isIso_colourMap_baseChange (s : (nerve O) _⦋0⦌) :
    IsIso (colourMap (pullback.condition (f := qB) (g := nerveMap Φ)) s) := by
  let c : (fibre qB ((nerveMap Φ).app _ s) : SSet.{u}) ⟶ pullback qB (nerveMap Φ) :=
    pullback.lift (fibre qB _).ι (SSet.const s) (by rw [fibre_ι_comp, const_comp])
  refine ⟨Subcomplex.lift c (range_le_fibre _ _ _ (pullback.lift_snd _ _ _)), ?_, ?_⟩
  · rw [← cancel_mono (fibre (pullback.snd qB (nerveMap Φ)) s).ι]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Category.id_comp]
      exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (colourMap_ι _ s)
    · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Category.id_comp, fibre_ι_comp]
      exact (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (comp_const _ _)
  · rw [← cancel_mono (fibre qB ((nerveMap Φ).app _ s)).ι, Category.assoc, colourMap_ι,
      Subcomplex.lift_ι_assoc, Category.id_comp]
    exact pullback.lift_fst _ _ _

variable (hqA : IsCoCartesianFibration qA) (hqB : IsCoCartesianFibration qB)
  (hqR : IsCoCartesianFibration qR)
  (hK' : ∀ e, IsCoCartesianEdge qA e → IsLocallyCoCartesianEdge qB (K.app _ e))
  (hS' : ∀ e, IsCoCartesianEdge qR e → IsLocallyCoCartesianEdge qB (S.app _ e))
  [InnerFibration (pullback.lift K qA hK)]
  (hiso : ∀ s, InfinityCat.IsIsofibration
    (fibreMap (pullback.lift K qA hK) (pullback.lift_snd K qA hK) s))

omit [InnerFibration (pullback.lift K qA hK)] in
include hqB hiso in
/-- Colours of the objects over a vertex form an isofibration. -/
theorem isIsofibration_colourMap (s : (nerve O) _⦋0⦌) :
    InfinityCat.IsIsofibration (colourMap hK s) := by
  have := (hqB.of_isPullback (IsPullback.of_hasPullback qB (nerveMap Φ))).1
  have := InfinityCat.quasicategory_fibre (pullback.snd qB (nerveMap Φ)) s
  have := isIso_colourMap_baseChange (qB := qB) (Φ := Φ) s
  have e : colourMap hK s =
      fibreMap (p := qA) (pullback.lift K qA hK) (pullback.lift_snd K qA hK) s ≫
        colourMap (pullback.condition (f := qB) (g := nerveMap Φ)) s := by
    rw [← cancel_mono (fibre qB ((nerveMap Φ).app _ s)).ι, Category.assoc, colourMap_ι,
      colourMap_ι, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc]
    exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
  exact e ▸ (hiso s).trans (isIsofibration_isoMap _)

include hK hS hqA hqB hqR hK' hS' hiso

/-- The first component of a coCartesian edge of the family with replaced colours is
coCartesian. -/
theorem isCoCartesianEdge_fst_colourPullback (e : (pullback K S) _⦋1⦌)
    (he : IsCoCartesianEdge (pullback.fst K S ≫ qA) e) :
    IsCoCartesianEdge qA ((pullback.fst K S).app _ e) := by
  have hp := isCoCartesianFibration_colourPullback hK hS hqA hqB hqR hK' hS' hiso
  have hB' := hqB.of_isPullback (IsPullback.of_hasPullback qB (nerveMap Φ))
  have hcomp : toColours hK hS ≫ pullback.snd qR (nerveMap Φ) = pullback.fst K S ≫ qA :=
    pullback.lift_snd _ _ _
  obtain ⟨w, hw₁, hwf, hwA, hwR⟩ := exists_isCoCartesianEdge_fibreProduct
    (isPullback_toColours hK hS) (qZ := pullback.snd qB (nerveMap Φ))
    (qX := pullback.snd qR (nerveMap Φ)) (pullback.lift_snd _ _ _) (pullback.lift_snd K qA hK)
    (hqR.of_isPullback (IsPullback.of_hasPullback qR (nerveMap Φ))) hqA hB'
    (isCoCartesianEdge_coloursMap hS hqB hqR hS') (isCoCartesianEdge_lift hK hqB hK')
    hiso ((pullback K S).δ 1 e) ((pullback.fst K S ≫ qA).app _ e) (by
      rw [hcomp]
      exact (δ_naturality_apply _ 1 e).symm)
  have hwc : IsCoCartesianEdge (pullback.fst K S ≫ qA) w := hcomp ▸
    isCoCartesianEdge_fibreProduct (isPullback_toColours hK hS) (pullback.lift_snd K qA hK)
      hB'.1 (isCoCartesianEdge_lift hK hqB hK') hwA hwR
  exact isCoCartesianEdge_app_of_same_source (T := pullback.fst K S) hp hqA.1 he hwc hw₁.symm
    (hcomp ▸ hwf) hwA

/-- **Colours replaced**: if colours and the value along an edge identify a fibre of `A` with a
product and `S` is an isomorphism on the colours over the end of the edge, they do so in the
family with replaced colours. -/
theorem isEquivalence_lift_colourMap_colourPullback {s t : (nerve O) _⦋0⦌} {f : Edge s t}
    {F : (fibre qA s : SSet.{u}) ⟶ fibre qA t} (hF : IsAssociatedFunctor qA f F)
    (h : InfinityCat.IsEquivalence (lift (colourMap hK s) F))
    [IsIso (fibreMap (p := qR) (q := qB) S hS ((nerveMap Φ).app _ t))]
    {G : (fibre (pullback.fst K S ≫ qA) s : SSet.{u}) ⟶ fibre (pullback.fst K S ≫ qA) t}
    (hG : IsAssociatedFunctor (pullback.fst K S ≫ qA) f G) :
    InfinityCat.IsEquivalence (lift (colourMap (colourPullback_snd_proj hK hS) s) G) := by
  have := hqA.1
  have := hqR.1
  have : Quasicategory (fibre qA t : SSet.{u}) := InfinityCat.quasicategory_fibre _ _
  have : Quasicategory (fibre qR ((nerveMap Φ).app _ s) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre _ _
  let i : (fibre (pullback.fst K S ≫ qA) t : SSet.{u}) ⟶ fibre qA t :=
    fibreMap (p := pullback.fst K S ≫ qA) (q := qA) (pullback.fst K S) rfl t
  have hi : IsIso i := (isPullback_colourMap hK hS t).isIso_fst_of_isIso
  have := quasicategory_tensorObj (fibre qR ((nerveMap Φ).app _ s) : SSet.{u}) (fibre qA t)
  have h₁ := IsEquivalence.of_isPullback_lift (isIsofibration_colourMap hK hqB hiso s) h
    (isPullback_colourMap hK hS s)
  have hnat := IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hqA (pullback.fst K S)
    (p := pullback.fst K S ≫ qA) rfl
    (isCoCartesianEdge_fst_colourPullback hK hS hqA hqB hqR hK' hS' hiso) hG hF
  have h₂ := h₁.of_areNaturallyEquivalent
    (hnat.symm.lift (colourMap (colourPullback_snd_proj hK hS) s))
  have h₃ := h₂.iso_comp_iso (Iso.refl _)
    (whiskerLeftIso (fibre qR ((nerveMap Φ).app _ s) : SSet.{u}) (asIso i).symm)
  convert h₃ using 1
  ext1 <;> simp [i]

end Replaced

end LanglandsTheory
