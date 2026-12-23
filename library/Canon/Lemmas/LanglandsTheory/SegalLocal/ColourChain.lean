import Canon.Lemmas.LanglandsTheory.SegalLocal.CompositeChain
import Canon.Lemmas.LanglandsTheory.SegalLocal.GluingSquare

/-!
# Compatible chains over the parts at a colour glue

Let chains over the part at a colour and over the part after it have the same image over the
colour alone, along isomorphisms of algebras.  Then there is a chain over the whole with the
algebra and points of the latter that maps to both, with one morphism to the common part.  When
the colour is of base kind the chain is that of the part after it, and without nodes when the
output is too.

## Main results

* `LanglandsTheory.exists_chain_colour`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

open Hecke (topNode le_topNode)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- A part with all labels whose cuts are all the cuts has a chain mapping to it. -/
theorem exists_chain_after {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} {Y : ChainPoint.{u, w} X (hopfGroup k H)}
    (ov : ρ ⟶ Y.operation) (φv : R ⟶ Y.algebra) [IsIso φv]
    (hpv : ∀ i, Y.points i = testHom φv ≫ x (labelMap ov i))
    (hx : IsClusterDisjoint X (colour ρ) x) (hρ : (colour ρ).isHecke = true)
    (hY : (colour Y.operation).isHecke = true) (hv : Function.Surjective (labelMap ov))
    (cover : ∀ (n : ChainNode ρ) i,
      ∃ y : ChainNode Y.operation, changedLabels n (y.lift ov) ⊆ offCluster i) :
    ∃ (P : ChainPoint.{u, w} X (hopfGroup k H)) (eP : P.operation = ρ) (eA : P.algebra = R)
      (cv : P ⟶ Y), ChainPoint.Hom.operation cv = eqToHom eP ≫ ov ∧
        ChainPoint.Hom.map cv = eqToHom eA ≫ φv := by
  obtain ⟨T, ⟨eY⟩⟩ := exists_topBundle (x := x) (ov := ov) (φv := φv) (hpv := hpv)
    (hQv := Set.range_eq_univ.2 hv) (hY := hY)
  let S : LocalCuts T :=
    { Index := ChainNode Y.operation
      cut := fun y => y.lift ov
      frame := fun y => partFrame eY y (Set.empty_subset Set.univ)
      agree := agreeOn_partFrame eY
      cover := cover }
  obtain ⟨cv, ho, hm, -⟩ := exists_chainHom_after (A := S.chain hx) (hA := hρ) eY
    (S.chainTop hx hρ) fun y => (S.isFrameAt_chainFrame hx hρ _).agreeOn S hx
      (fun s i h => (S.agree y s).mono h) fun _ ⟨_, ha, _⟩ => absurd Iff.rfl ha
  exact ⟨S.chain hx, rfl, rfl, cv, ho.trans (Category.id_comp ov).symm,
    hm.trans (Category.id_comp φv).symm⟩

/-- Compatible chains glue along a square whose first leg keeps all labels and whose parts meet in
nodes of the common part and cover every cut, to a chain with the algebra of the first part. -/
theorem exists_chain_square {ρ : FactorisationOperation.{w}}
    {U Y V : ChainPoint.{u, w} X (hopfGroup k H)} (pu : U ⟶ V) (py : Y ⟶ V)
    [IsIso (ChainPoint.Hom.map pu)] [IsIso (ChainPoint.Hom.map py)]
    (ou : ρ ⟶ U.operation) (ov : ρ ⟶ Y.operation)
    (hsq : ou ≫ ChainPoint.Hom.operation pu = ov ≫ ChainPoint.Hom.operation py)
    (hv : Function.Bijective (labelMap ov))
    (hs : Function.Surjective (labelMap (ChainPoint.Hom.operation pu)))
    (hcl : ∀ i j, (colour Y.operation).cluster i j →
      (colour ρ).cluster (labelMap ov i) (labelMap ov j))
    (hY : (colour Y.operation).isHecke = (colour ρ).isHecke)
    (hV : (colour V.operation).isHecke = (colour U.operation).isHecke)
    (hU : (colour U.operation).isHecke = true → (colour ρ).isHecke = true)
    (nest : ∀ (y : ChainNode Y.operation) (z : ChainNode U.operation),
      ∃ E : ChainNode V.operation,
        changedLabels y (E.lift (ChainPoint.Hom.operation py)) ⊆
            labelMap ov ⁻¹' changedLabels (y.lift ov) (z.lift ou) ∧
          changedLabels (E.lift (ChainPoint.Hom.operation pu)) z ⊆
            labelMap ou ⁻¹' changedLabels (y.lift ov) (z.lift ou))
    (hout : ∀ (z : ChainNode U.operation) (E : ChainNode V.operation),
      changedLabels (z.lift ou) ((E.lift (ChainPoint.Hom.operation py)).lift ov) ⊆
        Set.range (labelMap ou))
    (cover : ∀ (n : ChainNode ρ) i,
      (∃ y : ChainNode Y.operation, changedLabels n (y.lift ov) ⊆ offCluster i) ∨
        ∃ z : ChainNode U.operation, changedLabels n (z.lift ou) ⊆ offCluster i) :
    ∃ (P : ChainPoint.{u, w} X (hopfGroup k H)) (eP : P.operation = ρ) (cu : P ⟶ U) (cv : P ⟶ Y),
      ChainPoint.Hom.operation cu = eqToHom eP ≫ ou ∧
        ChainPoint.Hom.operation cv = eqToHom eP ≫ ov ∧
        (∃ e : P.algebra = Y.algebra, ChainPoint.Hom.map cv = eqToHom e) ∧
          cu ≫ pu = cv ≫ py := by
  let e := (Equiv.ofBijective _ hv).symm
  let x : Label ρ → (testScheme Y.algebra ⟶ X) := fun j => Y.points (e j)
  have he : ∀ i, e (labelMap ov i) = i := (Equiv.ofBijective _ hv).symm_apply_apply
  have hx : IsClusterDisjoint X (colour ρ) x := fun i j hij => Y.disjoint _ _ fun h => hij (by
    have := hcl _ _ h
    have he' : ∀ l, labelMap ov (e l) = l := (Equiv.ofBijective _ hv).apply_symm_apply
    rwa [he', he'] at this)
  let φu : Y.algebra ⟶ U.algebra := ChainPoint.Hom.map py ≫ inv (ChainPoint.Hom.map pu)
  have hpv : ∀ i, Y.points i = testHom (𝟙 Y.algebra) ≫ x (labelMap ov i) := fun i => by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    exact congrArg Y.points (he i).symm
  have hpu : ∀ i, U.points i = testHom φu ≫ x (labelMap ou i) := by
    intro i
    obtain ⟨l, rfl⟩ := hs i
    have h : x (labelMap ou (labelMap (ChainPoint.Hom.operation pu) l)) =
        Y.points (labelMap (ChainPoint.Hom.operation py) l) := by
      rw [← labelMap_comp, hsq, labelMap_comp]
      exact congrArg Y.points (he _)
    rw [h, ← LanglandsSpectral.testHom_inv_comp (ChainPoint.Hom.map pu)
      (U.points (labelMap (ChainPoint.Hom.operation pu) l)), ← ChainPoint.Hom.points_eq pu l,
      ChainPoint.Hom.points_eq py l, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
  have hsqm : φu ≫ ChainPoint.Hom.map pu = 𝟙 _ ≫ ChainPoint.Hom.map py := by simp [φu]
  by_cases hd : (colour U.operation).isHecke = true
  · obtain ⟨P, eP, eA, cu, cv, hcu, hcv, hm, h⟩ := exists_chain_of_parts pu py hsqm hsq
      (hV.trans hd) hs hpu hpv hx (hU hd) hd (hY.trans (hU hd)) hv nest hout cover
    exact ⟨P, eP, cu, cv, hcu, hcv, ⟨eA, hm.trans (Category.comp_id _)⟩, h⟩
  obtain ⟨P, eP, eA, cv, hcv, hm⟩ : ∃ (P : ChainPoint.{u, w} X (hopfGroup k H))
      (eP : P.operation = ρ) (eA : P.algebra = Y.algebra) (cv : P ⟶ Y),
      ChainPoint.Hom.operation cv = eqToHom eP ≫ ov ∧
        ChainPoint.Hom.map cv = eqToHom eA ≫ 𝟙 Y.algebra := by
    by_cases hc : (colour ρ).isHecke = true
    · exact exists_chain_after ov (𝟙 _) hpv hx hc (hY.trans hc) hv.2 fun n i =>
        (cover n i).resolve_right fun ⟨z, _⟩ => hd z.isHecke
    · obtain ⟨t⟩ : Nonempty (∀ n : ChainNode ρ, SchemeTorsor (hopfGroup k H)
          (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))) :=
        ⟨fun n => absurd n.isHecke hc⟩
      have hc' : ¬ (colour Y.operation).isHecke = true := fun h => hc (hY.symm.trans h)
      exact ⟨⟨ρ, Y.algebra, x, hx, t, fun {n _} _ => absurd n.isHecke hc,
          fun n => absurd n.isHecke hc, fun {n _ _} _ _ => absurd n.isHecke hc⟩, rfl, rfl,
        ⟨ov, 𝟙 _, hpv, fun n => absurd n.isHecke hc', fun {n _} _ => absurd n.isHecke hc'⟩,
        (Category.id_comp ov).symm, (Category.id_comp (𝟙 Y.algebra)).symm⟩
  have hd' : ¬ (colour V.operation).isHecke = true := fun h => hd (hV.symm.trans h)
  refine ⟨P, eP, ⟨eqToHom eP ≫ ou, ChainPoint.Hom.map cv ≫ φu, fun i => ?_,
    fun n => absurd n.isHecke hd, fun {n _} _ => absurd n.isHecke hd⟩, cv, rfl, hcv,
    ⟨eA, hm.trans (Category.comp_id _)⟩, ChainPoint.Hom.ext' ?_ ?_ fun n => absurd n.isHecke hd'⟩
  · obtain ⟨l, hl⟩ := hv.2 (labelMap ou i)
    rw [hpu i, PuncturedDiscData.testHom_comp (ChainPoint.Hom.map cv) φu, labelMap_comp, ← hl, ← labelMap_comp, ← hcv,
      Category.assoc, ← ChainPoint.Hom.points_eq cv l]
    exact congrArg (_ ≫ ·) (congrArg Y.points (he l))
  · show (eqToHom eP ≫ ou) ≫ ChainPoint.Hom.operation pu =
      ChainPoint.Hom.operation cv ≫ ChainPoint.Hom.operation py
    rw [hcv, Category.assoc, Category.assoc, hsq]
  · show (ChainPoint.Hom.map cv ≫ φu) ≫ ChainPoint.Hom.map pu =
      ChainPoint.Hom.map cv ≫ ChainPoint.Hom.map py
    rw [Category.assoc, hsqm, Category.id_comp]

variable {S T Z : FactorisationOperad.{w}} {φ : S ⟶ T} {γ : T ⟶ Z} {d : Fin T.index.card}
  {c : Fin Z.index.card} (hdc : γ.index d = some c)
  (hkept : ∀ b, γ.index b = some c → b ≠ d → ∀ a a', φ.index a = some b → φ.index a' = some b →
    (S.colour a).isHecke = true → (S.colour a').isHecke = true → a = a')
  {ov : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, Z, γ, c⟩}
  {ou : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨S, T, φ, d⟩}
  {opu : (⟨S, T, φ, d⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}
  {opy : (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}
  (hov : ov.pre = φ ∧ ov.post = 𝟙 Z) (hou : ou.pre = 𝟙 S ∧ ou.post = γ)
  (hopu : opu.pre = φ ∧ opu.post = 𝟙 T) (hopy : opy.pre = 𝟙 T ∧ opy.post = γ)

include hdc hkept hov hou hopu hopy in
/-- **Compatible chains over the parts at a colour glue**, to a chain with the algebra of the one
over the part after it. -/
theorem exists_chain_colour {U Y V : ChainPoint.{u, w} X (hopfGroup k H)} (pu : U ⟶ V) (py : Y ⟶ V)
    (eU : U.operation = ⟨S, T, φ, d⟩) (eY : Y.operation = ⟨T, Z, γ, c⟩)
    (eV : V.operation = ⟨T, T, 𝟙 T, d⟩)
    (hpu : ChainPoint.Hom.operation pu = eqToHom eU ≫ opu ≫ eqToHom eV.symm)
    (hpy : ChainPoint.Hom.operation py = eqToHom eY ≫ opy ≫ eqToHom eV.symm)
    [IsIso (ChainPoint.Hom.map pu)] [IsIso (ChainPoint.Hom.map py)] :
    ∃ (P : ChainPoint.{u, w} X (hopfGroup k H))
      (eP : P.operation = ⟨S, Z, φ ≫ γ, c⟩) (cu : P ⟶ U) (cv : P ⟶ Y),
      ChainPoint.Hom.operation cu = eqToHom eP ≫ ou ≫ eqToHom eU.symm ∧
        ChainPoint.Hom.operation cv = eqToHom eP ≫ ov ≫ eqToHom eY.symm ∧
        (∃ e : P.algebra = Y.algebra, ChainPoint.Hom.map cv = eqToHom e) ∧
          cu ≫ pu = cv ≫ py := by
  have key : ∀ {ρU ρY ρV : FactorisationOperation.{w}} (eU : ρU = ⟨S, T, φ, d⟩)
      (eY : ρY = ⟨T, Z, γ, c⟩) (eV : ρV = ⟨T, T, 𝟙 T, d⟩) (pu₀ : ρU ⟶ ρV) (py₀ : ρY ⟶ ρV),
      pu₀ = eqToHom eU ≫ opu ≫ eqToHom eV.symm → py₀ = eqToHom eY ≫ opy ≫ eqToHom eV.symm →
      (ou ≫ eqToHom eU.symm) ≫ pu₀ = (ov ≫ eqToHom eY.symm) ≫ py₀ ∧
        Function.Bijective (labelMap (ov ≫ eqToHom eY.symm)) ∧
        Function.Surjective (labelMap pu₀) ∧
        (∀ i j, (colour ρY).cluster i j →
          (colour (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w})).cluster
            (labelMap (ov ≫ eqToHom eY.symm) i) (labelMap (ov ≫ eqToHom eY.symm) j)) ∧
        (colour ρY).isHecke = (Z.colour c).isHecke ∧
        (colour ρV).isHecke = (colour ρU).isHecke ∧
        ((colour ρU).isHecke = true → (Z.colour c).isHecke = true) ∧
        (∀ (y : ChainNode ρY) (z : ChainNode ρU), ∃ E : ChainNode ρV,
          changedLabels y (E.lift py₀) ⊆ labelMap (ov ≫ eqToHom eY.symm) ⁻¹'
              changedLabels (y.lift (ov ≫ eqToHom eY.symm)) (z.lift (ou ≫ eqToHom eU.symm)) ∧
            changedLabels (E.lift pu₀) z ⊆ labelMap (ou ≫ eqToHom eU.symm) ⁻¹'
              changedLabels (y.lift (ov ≫ eqToHom eY.symm)) (z.lift (ou ≫ eqToHom eU.symm))) ∧
        (∀ (z : ChainNode ρU) (E : ChainNode ρV),
          changedLabels (z.lift (ou ≫ eqToHom eU.symm))
              ((E.lift py₀).lift (ov ≫ eqToHom eY.symm)) ⊆
            Set.range (labelMap (ou ≫ eqToHom eU.symm))) ∧
        ∀ (n : ChainNode (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w})) i,
          (∃ y : ChainNode ρY, changedLabels n (y.lift (ov ≫ eqToHom eY.symm)) ⊆ offCluster i) ∨
            ∃ z : ChainNode ρU, changedLabels n (z.lift (ou ≫ eqToHom eU.symm)) ⊆ offCluster i := by
    rintro _ _ _ rfl rfl rfl pu₀ py₀ rfl rfl
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    refine ⟨?_, ⟨fun i j h => (labelMap_after hov i).symm.trans (h.trans (labelMap_after hov j)),
        fun j => ⟨j, labelMap_after hov j⟩⟩, fun i => ⟨i, labelMap_over hopu i⟩,
      fun i j h => ?_, trivial, trivial, fun h => γ.hecke_of_meets hdc h,
      exists_node_between hdc hkept hov hou hopu hopy,
      changedLabels_lift_colour hdc hkept hov hou hopy,
      exists_cut_of_isCoveredByParts (isCoveredByParts_colour hdc hkept hov hou hopu hopy)⟩
    · refine InfinityCat.Operation.Hom.ext ?_ ?_
      · show ou.pre ≫ opu.pre = ov.pre ≫ opy.pre
        rw [hou.1, hopu.1, hov.1, hopy.1, Category.id_comp, Category.comp_id]
      · show opu.post ≫ ou.post = opy.post ≫ ov.post
        rw [hou.2, hopu.2, hov.2, hopy.2, Category.id_comp, Category.comp_id]
    · rw [labelMap_after hov, labelMap_after hov]
      exact h
  obtain ⟨hsq, hv, hs, hcl, hY, hV, hU, nest, hout, cover⟩ := key eU eY eV _ _ hpu hpy
  exact exists_chain_square pu py _ _ hsq hv hs hcl hY hV hU nest hout cover

end LanglandsTheory

end
