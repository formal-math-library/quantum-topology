import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ReplacedEnd

/-!
# Classifying functors are unique

Left fibrations with small fibres that are equivalent over the base have naturally equivalent
classifying maps: the fibre product by paths has trivial fibrations to both.  So two functors to
spaces that classify the same left fibration are naturally equivalent.

See more: Lurie, *Higher topos theory*, Remark 3.3.2.3.

## Main results

* `FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_isEquivalenceOver`
* `FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_isClassifiedBySpaces`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.LeftStraighten Family InfinityFoundations
open FoundationalLemmas.SigmaInfinity

noncomputable section

namespace FurtherNotions.MappingSpectrum

/-- Lifts of a map out of a small simplicial set along a map with small fibres form a small set. -/
theorem small_lifts {B K X : SSet.{u}} {p : X ⟶ B}
    (hp : ∀ (d : SimplexCategoryᵒᵖ) (b : B.obj d), Small.{w} {x : X.obj d // p.app d x = b})
    (hK : ∀ d, Small.{w} (K.obj d)) (f : K ⟶ B) : Small.{w} {l : K ⟶ X // l ≫ p = f} := by
  exact small_of_injective (β := ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
      {x : X.obj d // p.app d x = f.app d k})
    (f := fun l d k => ⟨l.1.app d k, congrArg (fun φ : K ⟶ B => φ.app d k) l.2⟩) fun l l' h =>
      Subtype.ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun k =>
        congrArg Subtype.val (congrFun (congrFun h d) k))

/-- The fibre product by paths of objects with small fibres has small fibres. -/
theorem small_pathFibreProduct {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)
    (hX : ∀ d (b : B.obj d), Small.{w} {x : X.left.obj d // X.hom.app d x = b})
    (hU : ∀ d (b : B.obj d), Small.{w} {x : U.left.obj d // U.hom.app d x = b})
    (hV : ∀ d (b : B.obj d), Small.{w} {x : V.left.obj d // V.hom.app d x = b})
    (d : SimplexCategoryᵒᵖ) (b : B.obj d) :
    Small.{w} {x // (pathFibreProduct f g).hom.app d x = b} := by
  let E := pathFibreProduct f g
  let K : SSet.{u} := SSet.stdSimplex.obj d.unop ⊗ Δ[1]
  let c : K ⟶ B := fst _ _ ≫ SSet.yonedaEquiv.symm b
  have := hX d b
  have := hU d b
  have := small_lifts hV (K := K) (fun n => by
    have := small_obj_stdSimplex.{w, u} d.unop.len n
    have := small_obj_stdSimplex.{w, u} 1 n
    exact small_prod (α := (SSet.stdSimplex.obj d.unop : SSet.{u}).obj n)
      (β := (Δ[1] : SSet.{u}).obj n)) c
  have hc : ∀ x : {x : E.left.obj d // E.hom.app d x = b},
      (SSet.yonedaEquiv.symm x.1 ▷ Δ[1] ≫ pathFibreProduct.homotopy f g) ≫ V.hom = c := fun x => by
    rw [Category.assoc, pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc,
      SSet.yonedaEquiv_symm_comp, x.2]
  have h₁ : ∀ x : {x : E.left.obj d // E.hom.app d x = b},
      X.hom.app d ((pathFibreProduct.fst f g).left.app d x.1) = b := fun x =>
    (congrArg (fun φ : E.left ⟶ B => φ.app d x.1) (Over.w (pathFibreProduct.fst f g))).trans x.2
  have h₂ : ∀ x : {x : E.left.obj d // E.hom.app d x = b},
      U.hom.app d ((pathFibreProduct.snd f g).left.app d x.1) = b := fun x =>
    (congrArg (fun φ : E.left ⟶ B => φ.app d x.1) (Over.w (pathFibreProduct.snd f g))).trans x.2
  refine small_of_injective (β := {x : X.left.obj d // X.hom.app d x = b} ×
      {x : U.left.obj d // U.hom.app d x = b} × {l : K ⟶ V.left // l ≫ V.hom = c})
    (f := fun x => (⟨(pathFibreProduct.fst f g).left.app d x.1, h₁ x⟩,
      ⟨(pathFibreProduct.snd f g).left.app d x.1, h₂ x⟩, ⟨_, hc x⟩)) fun x x' h =>
    Subtype.ext (SSet.yonedaEquiv.symm.injective (pathFibreProduct.hom_ext ?_ ?_
      (congrArg (fun z => z.2.2.1) h)))
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun z => SSet.yonedaEquiv.symm z.1.1) h
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun z => SSet.yonedaEquiv.symm z.2.1.1) h

/-- A family is the family of fibres of its projection. -/
def isoOfMapProj {B : SSet.{u}} (e : Family B) : Family.Iso e (ofMap e.proj) where
  equiv b := Equiv.ofBijective (fun v => ⟨⟨b, v⟩, rfl⟩)
    ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2,
      fun ⟨⟨_, v⟩, hv⟩ => ⟨e.transport hv v, Subtype.ext (e.mk_transport hv v)⟩⟩
  equiv_act θ h v := Subtype.ext (e.total_ext h.symm (e.transport_act θ _ _ v))

/-- **Left families that are equivalent over the base have naturally equivalent classifying
maps.** -/
theorem areNaturallyEquivalent_of_isEquivalenceOver {B : SSet.{u + 1}} [Quasicategory B]
    [Quasicategory leftUniverse.{u}] {F G : B ⟶ leftUniverse.{u}}
    {g : (spaceFamily.{u}.pull F).total ⟶ (spaceFamily.{u}.pull G).total}
    (h : IsEquivalenceOver (spaceFamily.{u}.pull F).proj (spaceFamily.{u}.pull G).proj g) :
    AreNaturallyEquivalent F G := by
  have hU : spaceFamily.{u}.IsLeft := leftFibrations_universalFamily
  let P : Over B := Over.mk (spaceFamily.{u}.pull F).proj
  let L : Over B := Over.mk (spaceFamily.{u}.pull G).proj
  let g' : P ⟶ L := Over.homMk g h.1
  let E := pathFibreProduct (𝟙 L) g'
  have hP : leftFibrations P.hom := hU.pull F
  have hL : leftFibrations L.hom := hU.pull G
  have hE : leftFibrations E.hom := pathFibreProduct.leftFibrations_hom _ _ hL hP hL
  have hs : ∀ (H : B ⟶ leftUniverse.{u}) (d : SimplexCategoryᵒᵖ) (b : B.obj d),
      Small.{u} {x // (spaceFamily.{u}.pull H).proj.app d x = b} := fun H d b =>
    small_map ((universalLabelling d (H.app d b)).2.trans
      ((isoOfMapProj (spaceFamily.{u}.pull H)).equiv b)).symm
  let Q : SmallLabelling (ofMap E.hom) := fun d b =>
    haveI : Small.{u} ((ofMap E.hom).Fibre b) :=
      small_pathFibreProduct (𝟙 L) g' (hs G) (hs F) (hs G) d b
    ⟨Shrink.{u} ((ofMap E.hom).Fibre b), (equivShrink _).symm⟩
  let φ := (classifyLabelledIso (ofMap E.hom) Q (isLeft_ofMap hE)).symm
  have h₀ := areNaturallyEquivalent_of_trivialFibration (Over.w (pathFibreProduct.snd (𝟙 L) g'))
    (pathFibreProduct.trivialFibrations_snd_id g' hL) hP φ (isoOfMapProj _)
  have h₁ := areNaturallyEquivalent_of_trivialFibration (Over.w (pathFibreProduct.fst (𝟙 L) g'))
    (pathFibreProduct.rlp_monomorphisms_fst_id_of_isEquivalenceOver hP hL g' h) hL φ
    (isoOfMapProj _)
  exact h₀.symm.trans h₁

/-- **Functors to spaces that classify the same left fibration are naturally equivalent.** -/
theorem areNaturallyEquivalent_of_isClassifiedBySpaces {X B : SSet.{w + 1}} [Quasicategory B]
    {p : X ⟶ B} {F G : B ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces p F)
    (hG : IsClassifiedBySpaces p G) : AreNaturallyEquivalent F G := by
  obtain ⟨hU, Φ, E, hE, hΦ, hP, hv⟩ := exists_universe_equivalence.{w}
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨a, ha⟩ := exists_isEquivalenceOver_spaceFamily (hE := hE) hΦ hP hv
  obtain ⟨-, -, Ψ, -, hΨ⟩ := id hΦ
  have hS : spaceFamily.{w}.IsLeft := leftFibrations_universalFamily
  have key : ∀ H : B ⟶ kanComplexNerve.{w}, ∃ c,
      IsEquivalenceOver (spaceFamily.{w}.pull (H ≫ Ψ)).proj (classifiedFibration.proj H) c := by
    intro H
    obtain ⟨b, -, hb⟩ := ha.exists_baseChange (leftFibrations.isCoCartesianFibration hS)
      (leftFibrations.isCoCartesianFibration
        (SatakeTheory.ClassifiedFibration.leftFibrations_proj Φ))
      (isPullback_pullMap spaceFamily.{w} (H ≫ Ψ))
      (isPullback_classifiedFibration_baseChange (H ≫ Ψ) Φ)
    have hH : AreNaturallyEquivalent ((H ≫ Ψ) ≫ Φ) H := by
      have h := hΨ.comp_left H
      rwa [Category.comp_id, ← Category.assoc] at h
    obtain ⟨e, he⟩ := exists_isEquivalenceOver_proj hH
    exact ⟨_, hb.comp he (leftFibrations.isCoCartesianFibration (hS.pull _))⟩
  obtain ⟨f, hf⟩ := key F
  obtain ⟨g, hg⟩ := key G
  obtain ⟨hp, χ, hχ⟩ := hF
  obtain ⟨-, ψ, hψ⟩ := hG
  have hpc := leftFibrations.isCoCartesianFibration hp
  obtain ⟨χ', hχ', -⟩ := hχ.exists_inverse hpc
  obtain ⟨g', hg', -⟩ := hg.exists_inverse (leftFibrations.isCoCartesianFibration (hS.pull _))
  have h := areNaturallyEquivalent_of_isEquivalenceOver
    (((hf.comp hχ' (leftFibrations.isCoCartesianFibration (hS.pull _))).comp hψ
      (leftFibrations.isCoCartesianFibration (hS.pull _))).comp hg'
        (leftFibrations.isCoCartesianFibration (hS.pull _)))
  have h' := h.comp_right Φ
  have hF' := hΨ.comp_left F
  have hG' := hΨ.comp_left G
  rw [Category.comp_id, ← Category.assoc] at hF' hG'
  exact (hF'.symm.trans h').trans hG'

end FurtherNotions.MappingSpectrum
