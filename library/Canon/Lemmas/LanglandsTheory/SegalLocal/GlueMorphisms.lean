import Canon.Lemmas.LanglandsTheory.SegalLocal.GlueHom

/-!
# Morphisms into a chain covered by two parts glue

Let a chain on discs map to two parts with the same image in a common part, along isomorphisms of
algebras, so that one part has all its labels and, cluster by cluster, each cut comes from that
part, or from it off some labels and from the other on the disc around them.  Then morphisms into
the chain are compatible pairs of morphisms into the parts.

## Main definitions

* `LanglandsTheory.IsCoveredByParts`

## Main results

* `LanglandsTheory.chainHom_eq_of_comp_eq`
* `LanglandsTheory.exists_chainHom_of_parts`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Hecke (topNode le_topNode chainHom_ext_top exists_chainHom_of_cuts)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B U Y V : ChainPoint.{u, w} X (hopfGroup k H)}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A part with all labels has its node off all labels over that of the whole. -/
theorem topNode_equiv {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (h : (FactorisationOperation.colour ρ).isHecke = true)
    (h₁ : (FactorisationOperation.colour ρ').isHecke = true)
    (hs : Function.Surjective (FactorisationOperation.labelMap f)) :
    topNode h ≤ (topNode h₁).lift f ∧ (topNode h₁).lift f ≤ topNode h :=
  have hp : ((topNode h₁).lift f).punctured = Set.univ :=
    Set.image_univ_of_surjective hs
  have hu : ((topNode h₁).lift f).support = Set.univ :=
    Set.image_univ_of_surjective hs
  ⟨⟨Set.subset_univ _, fun j _ _ => hp ▸ Set.mem_univ j, fun _ _ j _ _ => hp ▸ Set.mem_univ j⟩,
    ⟨hu ▸ subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩⟩

omit [IsAlgClosed k] in
/-- The maps of a morphism carry its composites. -/
theorem carriesPart_torsor (χ : A ⟶ B) (p : B ⟶ U) {m : ChainNode B.operation}
    {y : ChainNode U.operation} (hm : m ≤ y.lift (ChainPoint.Hom.operation p)) :
    CarriesPart (hp := ChainPoint.Hom.points_eq χ) p (χ ≫ p) rfl
      (ChainPoint.Hom.torsor χ m) y := by
  refine ⟨hm, ?_⟩
  show _ = (((ChainPoint.Hom.torsor p y).hom ≫ (ChainPoint.Hom.torsor χ _).hom) ≫ _) ≫ _
  simp only [Category.assoc]
  rw [ChainPoint.Hom.naturality χ hm, A.restrict_trans]

omit [IsAlgClosed k] in
/-- A composite agrees with a map carried at its node when the maps of the morphism do. -/
theorem carriesPart_of_eq {o : A.operation ⟶ B.operation} {φ : A.algebra ⟶ B.algebra}
    {hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i)}
    {u w' : B ⟶ U} {g z : A ⟶ U} (hu : w' = u) (hg : z = g)
    {hgo : o ≫ ChainPoint.Hom.operation u = ChainPoint.Hom.operation g}
    {hop : o ≫ ChainPoint.Hom.operation w' = ChainPoint.Hom.operation z}
    {m : ChainNode B.operation} {t : NodeTorsorMap o φ hp m} {y : ChainNode U.operation}
    (h : CarriesPart u g hgo t y) : CarriesPart w' z hop t y := by
  subst hu hg
  exact h

/-- **Morphisms into a chain are determined by their composites to a part with all labels.** -/
theorem chainHom_eq_of_comp_eq (p : B ⟶ U) [IsIso (ChainPoint.Hom.map p)]
    (h : (FactorisationOperation.colour B.operation).isHecke = true)
    (h₁ : (FactorisationOperation.colour U.operation).isHecke = true)
    (hs : Function.Surjective (FactorisationOperation.labelMap (ChainPoint.Hom.operation p)))
    {f g : A ⟶ B} (ho : ChainPoint.Hom.operation f = ChainPoint.Hom.operation g)
    (hm : ChainPoint.Hom.map f = ChainPoint.Hom.map g) (e : f ≫ p = g ≫ p) : f = g := by
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  change o = o' at ho
  change φ = φ' at hm
  subst ho hm
  let f : A ⟶ B := ⟨o, φ, hp, t, hn⟩
  let g : A ⟶ B := ⟨o, φ, hp, t', hn'⟩
  obtain ⟨le₁, le₂⟩ := topNode_equiv (ChainPoint.Hom.operation p) h h₁ hs
  have c₁ : CarriesPart p (f ≫ p) rfl (t (topNode h)) (topNode h₁) :=
    carriesPart_torsor f p le₁
  have c₂ : CarriesPart p (f ≫ p) rfl (t' (topNode h)) (topNode h₁) :=
    carriesPart_of_eq (hgo := rfl) rfl e (carriesPart_torsor g p le₁)
  refine chainHom_ext_top h rfl rfl ((ChainPoint.comp_restrict_self _ _).trans ?_)
  exact congrArg MapOver.hom (c₁.unique c₂ le₂)

variable {ρ ρU ρY ρV : FactorisationOperation.{w}}

/-- Cluster by cluster each cut comes from one part, or from it off some labels and from the
other on the disc around them, the two meeting in a node of the common part. -/
def IsCoveredByParts (ou : ρ ⟶ ρU) (ov : ρ ⟶ ρY) (opu : ρU ⟶ ρV) (opy : ρY ⟶ ρV) : Prop :=
  ∀ (c : ChainNode ρ) (i : FactorisationOperation.Label ρ),
    let J := {j | ¬ (FactorisationOperation.colour ρ).cluster i j}
    (∃ y : ChainNode ρY, y.support = Set.univ ∧
      aroundAll c J ≤ y.lift ov ∧ y.lift ov ≤ aroundAll c J) ∨
    ∃ (Q : Set (FactorisationOperation.Label ρ)) (m mp : ChainNode ρ)
      (y e : ChainNode ρY) (z : ChainNode ρU) (E : ChainNode ρV),
      (m.support = Q ∧ m.punctured = ∅ ∧ mp.support = Q ∧ mp.punctured = Q) ∧
      (aroundAll c J ≤ m ∧ m ≤ mp ∧ aroundAll c (J ∪ Q) ≤ mp) ∧
      (y.support = Set.univ ∧ aroundAll c (J ∪ Q) ≤ y.lift ov ∧
        y.lift ov ≤ aroundAll c (J ∪ Q)) ∧
      (y ≤ e ∧ E.lift opy ≤ e ∧
        mp ≤ e.lift ov ∧ e.lift ov ≤ mp) ∧
      (z ≤ E.lift opu ∧ z.lift ou ≤ m)

variable {u : B ⟶ U} {v : B ⟶ Y} {pu : U ⟶ V} {py : Y ⟶ V}

/-- **Compatible morphisms into the parts give one into the chain.** -/
theorem exists_chainHom_of_parts [IsIso (ChainPoint.Hom.map u)] [IsIso (ChainPoint.Hom.map v)]
    [IsIso (ChainPoint.Hom.map pu)] (hw : u ≫ pu = v ≫ py)
    (hB : (FactorisationOperation.colour B.operation).isHecke = true)
    (hY : (FactorisationOperation.colour Y.operation).isHecke = true)
    (hV : (FactorisationOperation.colour U.operation).isHecke = true →
      (FactorisationOperation.colour V.operation).isHecke = true)
    (hv : Function.Surjective (FactorisationOperation.labelMap (ChainPoint.Hom.operation v)))
    (hpu : Function.Surjective (FactorisationOperation.labelMap (ChainPoint.Hom.operation pu)))
    (hcov : IsCoveredByParts (ChainPoint.Hom.operation u) (ChainPoint.Hom.operation v)
      (ChainPoint.Hom.operation pu) (ChainPoint.Hom.operation py)) (o : A.operation ⟶ B.operation)
    (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i))
    {gu : A ⟶ U} {gv : A ⟶ Y}
    (hou : o ≫ ChainPoint.Hom.operation u = ChainPoint.Hom.operation gu)
    (hov : o ≫ ChainPoint.Hom.operation v = ChainPoint.Hom.operation gv)
    (hmu : φ ≫ ChainPoint.Hom.map u = ChainPoint.Hom.map gu)
    (hmv : φ ≫ ChainPoint.Hom.map v = ChainPoint.Hom.map gv) (hg : gu ≫ pu = gv ≫ py) :
    ∃ χ : A ⟶ B, ChainPoint.Hom.operation χ = o ∧ ChainPoint.Hom.map χ = φ ∧
      χ ≫ u = gu ∧ χ ≫ v = gv := by
  classical
  obtain ⟨le₁, le₂⟩ := topNode_equiv (ChainPoint.Hom.operation v) hB hY hv
  obtain ⟨top, htop⟩ := exists_nodeTorsorMap_of_part v gv hov hmv (hp := hp) le₁ le₂
  have hct : CarriesPart v gv hov top (topNode hY) := ⟨le₁, htop⟩
  have hye : ∀ y : ChainNode Y.operation, y.support = Set.univ → y ≤ topNode hY := fun y hy =>
    ⟨hy ▸ subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩
  have hopu : o ≫ ChainPoint.Hom.operation (u ≫ pu) = ChainPoint.Hom.operation (gu ≫ pu) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ChainPoint.Hom.operation pu) hou)
  have hopy : o ≫ ChainPoint.Hom.operation (v ≫ py) = ChainPoint.Hom.operation (gv ≫ py) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ChainPoint.Hom.operation py) hov)
  have : IsIso (ChainPoint.Hom.map (u ≫ pu)) := inferInstanceAs (IsIso
    (ChainPoint.Hom.map u ≫ ChainPoint.Hom.map pu))
  have hext : ∀ c : ChainNode B.operation, ExtendsTop top c ∅ := by
    intro c
    refine ExtendsTop.of_clusters (fun i => ?_) ?_
    · rw [Set.empty_union]
      rcases hcov c i with ⟨y, hy, hy₁, hy₂⟩ | ⟨Q, m, mp, y, e, z, E, ⟨hs, hp0, hps, hpp⟩,
        ⟨l₂, hle, hmid⟩, ⟨hy, hy₁, hy₂⟩, ⟨hyE, hEe, he₁, he₂⟩, ⟨hzE, hz⟩⟩
      · obtain ⟨t, -, ht⟩ := extendsTop_of_part hmv hct (hye y hy) le₂ hy₁ hy₂
        exact ⟨t, ht⟩
      obtain ⟨t₁, hc₁, ht₁⟩ := extendsTop_of_part hmv hct (hye y hy) le₂ hy₁ hy₂
      let W := E.lift (ChainPoint.Hom.operation (u ≫ pu))
      let w := z.lift (ChainPoint.Hom.operation u)
      have hWv : W = E.lift (ChainPoint.Hom.operation (v ≫ py)) :=
        congrArg (fun f : B ⟶ V => E.lift (ChainPoint.Hom.operation f)) hw
      have lu := ChainNode.lift_comp_le (ChainPoint.Hom.operation u) (ChainPoint.Hom.operation pu) E
      have lv₁ : W ≤ (E.lift (ChainPoint.Hom.operation py)).lift (ChainPoint.Hom.operation v) :=
        hWv.le.trans (ChainNode.lift_comp_le _ _ _).1
      have lv₂ : (E.lift (ChainPoint.Hom.operation py)).lift (ChainPoint.Hom.operation v) ≤ W :=
        (ChainNode.lift_comp_le _ _ _).2.trans hWv.ge
      have hwW : w ≤ W := (ChainNode.lift_monotone _ hzE).trans lu.2
      have hWm : W ≤ mp := lv₁.trans ((ChainNode.lift_monotone _ hEe).trans he₂)
      obtain ⟨tz, htz⟩ := exists_nodeTorsorMap_of_part u gu hou hmu (hp := hp) (m := w) (y := z)
        le_rfl le_rfl
      obtain ⟨su, hsu⟩ := exists_nodeTorsorMap_of_part u gu hou hmu (hp := hp) (m := W)
        (y := E.lift (ChainPoint.Hom.operation pu)) lu.1 lu.2
      obtain ⟨sv, hsv⟩ := exists_nodeTorsorMap_of_part v gv hov hmv (hp := hp) lv₁ lv₂
      obtain ⟨te, hte⟩ := exists_nodeTorsorMap_of_part v gv hov hmv (hp := hp) he₁ he₂
      obtain rfl : sv = su := CarriesPart.unique (u := u ≫ pu) (g := gu ≫ pu) (hgo := hopu)
        (carriesPart_of_eq (hgo := hopy) hw hg
          (CarriesPart.comp (hgo := hov) py (⟨lv₁, hsv⟩ : CarriesPart v gv hov sv _) hopy))
        (CarriesPart.comp (hgo := hou) pu (⟨lu.1, hsu⟩ : CarriesPart u gu hou su _) hopu)
        le_rfl
      let tm : NodeTorsorMap o φ hp m := (A.restrict (ChainNode.lift_monotone o hz)).lift
        ((B.restrict hz).compOver tz (Hecke.restrict_liftDiscHom o φ hp hz)) _ rfl
      have htm : tm.hom ≫ (A.restrict (ChainNode.lift_monotone o hz)).hom =
          (B.restrict hz).hom ≫ tz.hom := MapOver.lift_hom_fst _ _ _ _
      have e₁ : (B.restrict hle).hom ≫ tm.hom =
          te.hom ≫ (A.restrict (ChainNode.lift_monotone o hle)).hom := by
        refine hom_comp_eq_of_comp (A.restrict (ChainNode.lift_monotone o hz)) (B.restrict hle) tm
          (te.compOver (A.restrict _) rfl) (Hecke.restrict_liftDiscHom o φ hp hle) ?_
        show _ = (te.hom ≫ _) ≫ _
        rw [htm, ← Category.assoc, B.restrict_trans, Category.assoc, A.restrict_trans]
        have ez := CarriesPart.agree (hgo := hou)
          (⟨le_rfl, htz⟩ : CarriesPart u gu hou tz z) (⟨lu.1, hsu⟩ : CarriesPart u gu hou sv _)
          hzE lu.2 hwW (le_refl w)
        have ee := CarriesPart.agree (hgo := hov)
          (⟨lv₁, hsv⟩ : CarriesPart v gv hov sv _) (⟨he₁, hte⟩ : CarriesPart v gv hov te e)
          hEe he₂ hWm (le_refl W)
        rw [A.restrict_refl, Category.comp_id] at ez ee
        rw [← B.restrict_trans hwW hWm, Category.assoc, ez, reassoc_of% ee, A.restrict_trans]
      refine ExtendsTop.of_disc hs hp0 hps hpp l₂ hle t₁ ht₁ tm hmid ?_
      rw [reassoc_of% e₁, A.restrict_trans, CarriesPart.agree (hgo := hov) hc₁
        (⟨he₁, hte⟩ : CarriesPart v gv hov te e) hyE he₂ hmid
        (aroundAll_mono c Set.subset_union_left)]
    · refine ExtendsTop.mono (n := topNode hB) (J := Set.univ) ⟨top, ?_⟩
        ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩
      rw [B.restrict_refl, A.restrict_refl, Category.id_comp, Category.comp_id]
  choose t ht using hext
  obtain ⟨χ, ho, hm, htt⟩ := exists_chainHom_of_cuts hB o φ hp top t ht
  subst ho hm
  have e : ChainPoint.Hom.torsor χ (topNode hB) = top :=
    MapOver.ext ((ChainPoint.comp_restrict_self _ _).symm.trans htt)
  have hχv : χ ≫ v = gv := by
    refine chainHom_ext_top hY hov hmv ?_
    obtain ⟨h₁, h₂⟩ := carriesPart_torsor χ v le₁ (y := topNode hY)
    rw [e, htop] at h₂
    have hle' : (topNode hY).lift (ChainPoint.Hom.operation gv) ≤
        (topNode hB).lift (ChainPoint.Hom.operation χ) := by
      rw [← hov]
      exact (ChainNode.lift_comp_le _ _ _).1.trans (ChainNode.lift_monotone _ le₂)
    have := isIso_restrict_of_le_of_le
      (lift_le_lift_part (B := B) v gv hov (o := ChainPoint.Hom.operation χ) le₁)
      hle'
    refine (cancel_mono (A.restrict (lift_le_lift_part (B := B) v gv hov le₁)).hom).1 ?_
    rw [Category.assoc, A.restrict_trans]
    exact h₂.symm
  refine ⟨χ, rfl, rfl, ?_, hχv⟩
  by_cases hU : (FactorisationOperation.colour U.operation).isHecke = true
  swap
  · exact ChainPoint.Hom.ext' hou hmu fun m => absurd m.isHecke hU
  refine chainHom_eq_of_comp_eq pu hU (hV hU) hpu hou hmu ?_
  rw [Category.assoc, hw, ← Category.assoc, hχv, hg]

end LanglandsTheory

end
