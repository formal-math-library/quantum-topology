import Canon.Lemmas.LanglandsTheory.SegalLocal.LocalCuts
import Canon.Lemmas.LanglandsTheory.SegalLocal.GlueMorphisms
import Canon.Lemmas.LanglandsTheory.SegalLocal.PartBundles

/-!
# Morphisms out of a chain given by frames

A chain whose frame at the lift of every cut of a part with all labels is that of the part maps to
the part.  Over a given morphism to a common part it maps to a part on some of the labels as soon
as the bundles of that part at its cuts map compatibly into cuts of the chain near these labels.

## Main results

* `LanglandsTheory.exists_chainHom_of_frames`, `LanglandsTheory.exists_chainHom_over_part`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Hecke (topNode le_topNode chainHom_ext_top exists_chainHom_of_cuts)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Frames that agree at their own punctures restrict to each other. -/
theorem Frame.AgreeOn.restricts [IsProper X.hom] {ρ : FactorisationOperation.{w}}
    {R : CommAlgCat.{u} k} {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
    {T : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
    {J : Set (FactorisationOperation.Label ρ)} {A B : Frame T J} (h : A.AgreeOn J B) :
    A.Restricts B :=
  have ⟨_, hA, hB⟩ := h
  hA.trans (hB.unique ⟨subset_rfl, MapOver.idMap B.bundle (labelsHom_refl (x := x) subset_rfl),
    Category.comp_id _⟩ subset_rfl)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

section Whole

variable {A Y : ChainPoint.{u, w} X (hopfGroup k H)}
  (hA : (FactorisationOperation.colour A.operation).isHecke = true)
  (hY : (FactorisationOperation.colour Y.operation).isHecke = true)
  (ov : A.operation ⟶ Y.operation) (φ : A.algebra ⟶ Y.algebra) [IsIso φ]
  (hp : ∀ i, Y.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap ov i))
  (hs : Set.range (FactorisationOperation.labelMap ov) = Set.univ)
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc A.points Set.univ)))}
  (e : MapOver (functionsTestHom X (labelsHom A.points (subset_refl Set.univ))) T
    (A.torsor (topNode hA)))
  (τ : MapOver (functionsTestHom X (partHom ov φ hp hs (topNode hY) (subset_refl Set.univ)))
    (Y.torsor (topNode hY)) T)
  (hframe : ∀ c : ChainNode Y.operation, ∃ (F : Frame T ∅)
    (m : MapOver (functionsTestHom X (partHom ov φ hp hs c (Set.empty_subset Set.univ)))
      (Y.torsor (aroundAll c ∅)) F.bundle),
    (Y.restrict (le_topNode hY c ∅)).hom ≫ m.hom = τ.hom ≫ F.toBundle.hom ∧
      ((chainFrame A hA ((aroundAll c ∅).lift ov) ∅).changeTop e).AgreeOn ∅ F)

include e τ hframe in
omit [IsIso φ] in
/-- **A chain with the frames of a part with all labels maps to the part**, by the given map off
all labels. -/
theorem exists_chainHom_of_frames :
    ∃ (cv : A ⟶ Y) (ho : ChainPoint.Hom.operation cv = ov), ChainPoint.Hom.map cv = φ ∧
      (ChainPoint.Hom.torsor cv (topNode hY)).hom ≫ (A.restrict (n := (topNode hY).lift ov)
          (n' := (topNode hY).lift (ChainPoint.Hom.operation cv)) (by rw [ho])).hom =
        τ.hom ≫ e.hom ≫
          (A.restrict (topNode_equiv ov hA hY (Set.range_eq_univ.1 hs)).2).hom := by
  have le₂ := (topNode_equiv ov hA hY (Set.range_eq_univ.1 hs)).2
  have hle : ∀ c : ChainNode Y.operation,
      (aroundAll c ∅).lift ov ≤ aroundAll ((aroundAll c ∅).lift ov) ∅ := fun c =>
    ⟨fun j _ => (Set.image_univ_of_surjective (Set.range_eq_univ.1 hs)).ge (Set.mem_univ j),
      fun j hj => absurd hj (by rintro ⟨i, hi, -⟩; exact hi), fun _ ha => absurd Iff.rfl ha⟩
  let top : MapOver (functionsTestHom X (ChainPoint.liftDiscHom ov φ hp (topNode hY)))
      (Y.torsor (topNode hY)) (A.torsor ((topNode hY).lift ov)) :=
    (τ.compOver e rfl).compOver (A.restrict le₂) (by
      rw [ChainPoint.functionsTestHom_comp _ _
          (labelsHom A.points (subset_refl Set.univ) ≫ partHom ov φ hp hs (topNode hY) subset_rfl)
          rfl]
      exact ChainPoint.functionsTestHom_comp _ _ _
        ((Category.id_comp _).trans (Category.id_comp φ)))
  have key : ∀ c : ChainNode Y.operation,
      ∃ t : MapOver (functionsTestHom X (ChainPoint.liftDiscHom ov φ hp (aroundAll c ∅)))
          (Y.torsor (aroundAll c ∅)) (A.torsor ((aroundAll c ∅).lift ov)),
        (Y.restrict (le_topNode hY c ∅)).hom ≫ t.hom =
          top.hom ≫ (A.restrict (ChainNode.lift_monotone ov (le_topNode hY c ∅))).hom := by
    intro c
    obtain ⟨F, m, hm, hF⟩ := hframe c
    obtain ⟨_, i, hi⟩ := hF.restricts
    refine ⟨(m.compOver i rfl).compOver (A.restrict (hle c)) (by
      rw [ChainPoint.functionsTestHom_comp _ _
          (labelsHom A.points (subset_refl (∅ : Set (FactorisationOperation.Label A.operation))) ≫
            partHom ov φ hp hs c (Set.empty_subset Set.univ)) rfl]
      exact ChainPoint.functionsTestHom_comp _ _ _
        ((Category.id_comp _).trans (Category.id_comp φ))), ?_⟩
    show _ ≫ (m.hom ≫ i.hom) ≫ _ = ((τ.hom ≫ e.hom) ≫ _) ≫ _
    change _ = e.hom ≫ (A.restrict (le_topNode hA ((aroundAll c ∅).lift ov) ∅)).hom at hi
    rw [← Category.assoc, ← Category.assoc, hm, Category.assoc τ.hom, hi]
    simp only [Category.assoc, A.restrict_trans]
  choose t ht using key
  obtain ⟨cv, ho, hm, htop⟩ := exists_chainHom_of_cuts hY ov φ hp top t ht
  exact ⟨cv, ho, hm, htop.trans (Category.assoc _ _ _)⟩

end Whole

section Over

variable {A U V : ChainPoint.{u, w} X (hopfGroup k H)} (pu : U ⟶ V)
  [IsIso (ChainPoint.Hom.map pu)] (g : A ⟶ V) (o : A.operation ⟶ U.operation)
  (φ : A.algebra ⟶ U.algebra)
  (hp : ∀ i, U.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i))
  (hgo : o ≫ ChainPoint.Hom.operation pu = ChainPoint.Hom.operation g)
  (hgm : φ ≫ ChainPoint.Hom.map pu = ChainPoint.Hom.map g)
  (hU : (FactorisationOperation.colour U.operation).isHecke = true)
  (hV : (FactorisationOperation.colour V.operation).isHecke = true)
  (hs : Function.Surjective (FactorisationOperation.labelMap (ChainPoint.Hom.operation pu)))

include hgo hgm hs hp hU in
/-- **Over a morphism to a common part a chain maps to a part on some labels** when the bundles
of the part at its cuts map compatibly into cuts of the chain. -/
theorem exists_chainHom_over_part
    (hcuts : ∀ z : ChainNode U.operation, ∃ (n : ChainNode A.operation)
      (hn : aroundAll n ∅ ≤ (aroundAll z ∅).lift o)
      (hz : aroundAll z ∅ ≤ (topNode hV).lift (ChainPoint.Hom.operation pu))
      (m : MapOver (functionsTestHom X (ChainPoint.liftDiscHom o φ hp (aroundAll z ∅)) ≫
        functionsTestHom X (ChainNode.discHom A.disjoint hn)) (U.torsor (aroundAll z ∅))
        (A.torsor (aroundAll n ∅))),
      (ChainPoint.Hom.torsor pu (topNode hV)).hom ≫ (U.restrict hz).hom ≫ m.hom =
        (ChainPoint.Hom.torsor g (topNode hV)).hom ≫
          (A.restrict (hn.trans (lift_le_lift_part (B := U) pu g hgo hz))).hom) :
    ∃ cu : A ⟶ U, ChainPoint.Hom.operation cu = o ∧ ChainPoint.Hom.map cu = φ ∧ cu ≫ pu = g := by
  obtain ⟨le₁, le₂⟩ := topNode_equiv (ChainPoint.Hom.operation pu) hU hV hs
  obtain ⟨top, htop⟩ := exists_nodeTorsorMap_of_part pu g hgo hgm (hp := hp) le₁ le₂
  have key : ∀ z : ChainNode U.operation,
      ∃ t : NodeTorsorMap o φ hp (aroundAll z ∅),
        (U.restrict (le_topNode hU z ∅)).hom ≫ t.hom =
          top.hom ≫ (A.restrict (ChainNode.lift_monotone o (le_topNode hU z ∅))).hom := by
    intro z
    obtain ⟨n, hn, hz, m, hm⟩ := hcuts z
    let t : NodeTorsorMap o φ hp (aroundAll z ∅) := (A.restrict hn).lift m _ rfl
    refine ⟨t, hom_comp_eq_of_comp (A.restrict hn) (U.restrict (le_topNode hU z ∅)) t
      (top.compOver (A.restrict (ChainNode.lift_monotone o (le_topNode hU z ∅))) rfl)
      (Hecke.restrict_liftDiscHom o φ hp (le_topNode hU z ∅)) ?_⟩
    show _ = (top.hom ≫ _) ≫ _
    rw [MapOver.lift_hom_fst, Category.assoc, A.restrict_trans]
    have := LanglandsSpectral.isIso_chainTorsor_hom pu (topNode hV)
    have := isIso_restrict_of_le_of_le le₁ le₂
    refine (cancel_epi ((ChainPoint.Hom.torsor pu (topNode hV)).hom ≫ (U.restrict le₁).hom)).1 ?_
    simp only [Category.assoc]
    rw [← Category.assoc (U.restrict le₁).hom, U.restrict_trans, hm, reassoc_of% htop,
      A.restrict_trans]
  choose t ht using key
  obtain ⟨cu, ho, hm, htt⟩ := exists_chainHom_of_cuts hU o φ hp top t ht
  subst ho hm
  have e : ChainPoint.Hom.torsor cu (topNode hU) = top :=
    MapOver.ext ((ChainPoint.comp_restrict_self _ _).symm.trans htt)
  refine ⟨cu, rfl, rfl, chainHom_ext_top hV hgo hgm ?_⟩
  obtain ⟨h₁, h₂⟩ := carriesPart_torsor cu pu le₁ (y := topNode hV)
  rw [e, htop] at h₂
  have hle' : (topNode hV).lift (ChainPoint.Hom.operation g) ≤
      (topNode hU).lift (ChainPoint.Hom.operation cu) := by
    rw [← hgo]
    exact (ChainNode.lift_comp_le _ _ _).1.trans (ChainNode.lift_monotone _ le₂)
  have := isIso_restrict_of_le_of_le
    (lift_le_lift_part (B := U) pu g hgo (o := ChainPoint.Hom.operation cu) le₁) hle'
  refine (cancel_mono (A.restrict (lift_le_lift_part (B := U) pu g hgo le₁)).hom).1 ?_
  rw [Category.assoc, A.restrict_trans]
  exact h₂.symm

end Over

end LanglandsTheory

end
