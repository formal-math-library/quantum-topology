import Canon.Lemmas.LanglandsTheory.Hecke.Segal.NodeBundles
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Restriction between nodes over one colour of the middle

Two nodes over one colour of the middle have bundles glued from the outer part off its labels and
from the inner part at it on the disc.  So a restriction of nodes of the inner part gives one of
these bundles, extending the identifications off all labels and compatible with the discs.

## Main results

* `LanglandsTheory.Segal.exists_colourRestrict`
-/

noncomputable section

universe u w v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A part of the curve of the outer part with the punctured points of a node of the whole is that
of the node. -/
theorem exists_domainIso {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {P : GlobalChain.{u, w} X G} {ρ : ModuleOperation.{w}}
    {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
    (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))
    {p : GlobalNode P.operation} {n : GlobalNode ρ} (h : n.punctured = (p.lift oP).punctured) :
    ∃ j : p.domain P.points ⟶ n.domain x, IsIso j ∧ j ≫ domainι x n = domainι P.points p := by
  have hp : ∀ q ∈ n.puncturedPoints x, testHom (𝟙 P.algebra) ≫ q ∈ p.puncturedPoints P.points := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
    rw [h] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, by simp [testHom, hx]⟩
  refine ⟨GlobalNode.domainHom x n p (𝟙 _) hp, isIso_domainHom _ fun q hq => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
    have hi' : ModuleOperation.labelMap oP i ∈ n.punctured := by
      rw [h]
      exact ⟨i, hi, rfl⟩
    exact ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨_, hi', rfl⟩, by simp [testHom, hx]⟩
  · rw [GlobalNode.domainHom_ι, whiskerLeft_testHom_id, Category.comp_id]

omit [IsSmoothProjectiveCurve X.hom] in
/-- Two bundles on schemes over one open part, the first glued from an open and a completion, and
pieces of the second compatible with those of the first, give a map between them. -/
theorem exists_mapOver_of_pieces {H : Type u} [CommRing H] [HopfAlgebra k H]
    {Y Y' U D Dp Y₀ V : Over (Spec (CommRingCat.of k))} {jU : U ⟶ Y} {i : D ⟶ Y}
    {u : Dp ⟶ U} {w : Dp ⟶ D} (hc : BeilinsonDrinfeldGrassmannian.HasGlueCharts jU i)
    (hDp : IsPullback u w jU i) (jS : Y ⟶ Y') [IsIso jS] {q : Y' ⟶ Y₀}
    (hq : ∀ {Z : Over (Spec (CommRingCat.of k))} {f g : Z ⟶ Y'}, f ≫ q = g ≫ q → f = g)
    {P : SchemeTorsor (hopfGroup k H) U} {Q : SchemeTorsor (hopfGroup k H) D}
    {M : SchemeTorsor (hopfGroup k H) Dp} (eP : MapOver u M P) (eQ : MapOver w M Q)
    {N : SchemeTorsor (hopfGroup k H) Y'} {Z Z₀ : SchemeTorsor (hopfGroup k H) Y₀}
    (toZ : MapOver q N Z) {fU : U ⟶ Y₀} {fD : D ⟶ Y₀} (hU : jU ≫ jS ≫ q = fU)
    (hD : i ≫ jS ≫ q = fD) (a : MapOver fU P Z) (b : MapOver fD Q Z)
    (hab : eP.hom ≫ a.hom = eQ.hom ≫ b.hom) (a₀ : MapOver fU P Z₀) (b₀ : MapOver fD Q Z₀)
    (hab₀ : eP.hom ≫ a₀.hom = eQ.hom ≫ b₀.hom) {T : SchemeTorsor (hopfGroup k H) V}
    {g : V ⟶ U} {g' : V ⟶ Y'} (tP : MapOver g T P) (tN : MapOver g' T N) {fV : V ⟶ Y₀}
    (hg : g ≫ fU = fV) (hg' : g' ≫ q = fV) (ht : tN.hom ≫ toZ.hom = tP.hom ≫ a.hom) :
    ∃ r : MapOver q N Z₀, tN.hom ≫ r.hom = tP.hom ≫ a₀.hom ∧
      ∀ {j : D ⟶ Y'} (m : MapOver j Q N), j ≫ q = fD → m.hom ≫ toZ.hom = b.hom →
        m.hom ≫ r.hom = b₀.hom := by
  let e : MapOver jS (N.pullback jS) N := MapOver.ofPullback N jS
  let aU : MapOver (jU ≫ jS) P N := toZ.lift a (jU ≫ jS) (by rw [Category.assoc, hU])
  let aD : MapOver (i ≫ jS) Q N := toZ.lift b (i ≫ jS) (by rw [Category.assoc, hD])
  have hab' : eP.hom ≫ (e.lift aU jU rfl).hom = eQ.hom ≫ (e.lift aD i rfl).hom := by
    refine e.isPullback.hom_ext ?_ ?_
    · refine toZ.isPullback.hom_ext ?_ ?_
      · simp only [Category.assoc, MapOver.lift_hom_fst_assoc]
        rw [MapOver.lift_hom_fst, MapOver.lift_hom_fst, hab]
      · simp only [Category.assoc, MapOver.lift_hom_fst_assoc]
        rw [aU.isPullback.w, aD.isPullback.w, reassoc_of% eP.isPullback.w,
          reassoc_of% eQ.isPullback.w, hDp.w_assoc]
    · simp only [Category.assoc]
      rw [(e.lift aU jU rfl).isPullback.w, (e.lift aD i rfl).isPullback.w,
        reassoc_of% eP.isPullback.w, reassoc_of% eQ.isPullback.w, hDp.w]
  obtain ⟨r, hrU, hrD⟩ := hc.exists_mapOver hDp eP eQ (e.lift aU jU rfl) (e.lift aD i rfl) hab'
    (f := jS ≫ q) hU hD a₀ b₀ hab₀
  refine ⟨(inverseMap e).compOver r (IsIso.inv_hom_id_assoc jS q), ?_, fun {j} m hj hm => ?_⟩
  · have htN : tN.hom = tP.hom ≫ (e.lift aU jU rfl).hom ≫ e.hom := by
      rw [MapOver.lift_hom_fst]
      refine toZ.isPullback.hom_ext ?_ ?_
      · rw [ht, Category.assoc, MapOver.lift_hom_fst]
      · rw [Category.assoc, aU.isPullback.w, ← Category.assoc tP.hom, tP.isPullback.w,
          Category.assoc, tN.isPullback.w]
        exact congrArg (_ ≫ ·) (hq (by rw [hg', Category.assoc, Category.assoc, hU, hg]))
    show _ ≫ (inverseMap e).hom ≫ r.hom = _
    rw [htN, Category.assoc, Category.assoc, comp_inverseMap_assoc, hrU]
  · have hm' : m.hom = (e.lift aD i rfl).hom ≫ e.hom := by
      rw [MapOver.lift_hom_fst]
      refine toZ.isPullback.hom_ext ?_ ?_
      · rw [hm, MapOver.lift_hom_fst]
      · rw [m.isPullback.w, aD.isPullback.w]
        exact congrArg (_ ≫ ·) (hq (by rw [hj, Category.assoc, hD]))
    show _ ≫ (inverseMap e).hom ≫ r.hom = _
    rw [hm', Category.assoc, comp_inverseMap_assoc, hrD]

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : ModuleOperation.{w}}
  {P Q E : GlobalChain.{u, w} X (hopfGroup k H)} {ι : Type v}
  {B₀ E₀ : ι → ColourChain.{u, w} X (hopfGroup k H)}
  {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
  {oQ : ρ ⟶ Q.operation} {oc : ∀ b, CrossMap ρ (B₀ b).operation} {pE : P ⟶ E} {qE : Q ⟶ E}
  [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))] [∀ b, IsIso (pc b).map]
  (h : IsCompositeOperation oP oQ oc pE qE pc qc)
  (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))
  {N : GlobalCut ρ → SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra)}
  {t : ∀ c, MapOver (domainι x (wholeNode ρ)) (topBundle hx) (N c)}
  (hN : ∀ c : GlobalCut ρ, Fits h hx c.1 (N c) (t c))

omit [IsAlgClosed k] [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))] [∀ b, IsIso (pc b).map] in
include h in
/-- The node of the outer part under a node at a colour has its punctured points. -/
theorem punctured_outerNode_underNode (b : ι) (m : ChainNode (B₀ b).chain.operation) :
    (colourLift oc b m).punctured =
      ((outerNode (pc b) (underNode (qc b) (h.isHecke b) m)).lift oP).punctured := by
  rw [← h.colourLift_lift]
  exact lift_node_punctured (B₀ b) (oc b)
    (Set.image_preimage_eq _ (h.label_bijective b).2).symm

/-- **A restriction of nodes at one colour gives one of the glued bundles**, compatible with the
restriction off all labels and with that on the disc. -/
theorem exists_colourRestrict (b : ι) {m m' : ChainNode (B₀ b).chain.operation}
    (hs : m.support = Set.univ) (hs' : m'.support = Set.univ) (hle : m ≤ m') :
    ∃ r : MapOver (domainι x (colourLift oc b m'))
        ((cutBundlesOf N t).nodeTorsor (colourLift oc b m'))
        (N (cutAt (colourLift oc b m))),
      ((cutBundlesOf N t).topMap (colourLift oc b m')).hom ≫ r.hom =
          (t (cutAt (colourLift oc b m))).hom ∧
        ∀ {j : testScheme (PuncturedDiscData.functionsFunctor.obj (m'.disc (B₀ b).chain.points)) ⟶
            (colourLift oc b m').domain x}
          (a : MapOver j ((B₀ b).chain.torsor m')
            ((cutBundlesOf N t).nodeTorsor (colourLift oc b m'))),
          j ≫ domainι x (colourLift oc b m') =
              colourι (pc b) (qc b) (h.isHecke b) (h.label_bijective b) m' →
          a.hom ≫ (cutBundlesOfMap N t (colourLift oc b m')).hom = (discMap h hx hN b m').hom →
            a.hom ≫ r.hom = ((B₀ b).chain.restrict hle).hom ≫ (discMap h hx hN b m).hom := by
  have hk := h.isHecke b
  have hl := h.label_bijective b
  obtain ⟨jS, hjS, hjS'⟩ := exists_domainIso hx (punctured_outerNode_underNode h b m')
  have hle' := outerNode_mono (pc b) (underNode_le_puncNode (qc b) hk m') rfl
  have hab₀ : ((pc b).restriction (puncNode hk)).torsor.hom ≫ (pieceMap h hx hN b m).hom =
      (overlapMap (qc b) hk hl hs').hom ≫ ((B₀ b).chain.restrict hle).hom ≫
        (discMap h hx hN b m).hom := by
    refine (restriction_pieceMap h hx hN b m hs).trans ?_
    show (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _ ≫ _
    simp only [Category.assoc]
    rw [← Category.assoc ((B₀ b).chain.restrict _).hom, (B₀ b).chain.restrict_trans]
  obtain ⟨r, hrt, hrD⟩ := exists_mapOver_of_pieces (T := (cutBundlesOf N t).top)
    (hasGlueCharts_colourPiece (pc b) (qc b) hk hl hs')
    (isPullback_colourPiece (pc b) (qc b) hk hl hs') jS graphsComplement.hom_ext
    ((pc b).restriction (puncNode hk)).torsor (overlapMap (qc b) hk hl hs')
    (cutBundlesOfMap N t (colourLift oc b m'))
    (show GlobalNode.restrictDomain P.points hle' ≫ jS ≫ domainι x (colourLift oc b m') =
      domainι P.points (outerNode (pc b) (puncNode hk)) by rw [hjS', restrictDomain_domainι])
    (show discι (pc b) (qc b) hk hl m' ≫ jS ≫ domainι x (colourLift oc b m') =
      colourι (pc b) (qc b) hk hl m' by rw [hjS', colourι])
    (pieceMap h hx hN b m') (discMap h hx hN b m') (restriction_pieceMap h hx hN b m' hs')
    (pieceMap h hx hN b m)
    (((B₀ b).chain.restrict hle).compOver (discMap h hx hN b m)
      (colourι_natural (pc b) (qc b) hk hl hle)) hab₀
    (topOuter hx (outerNode (pc b) (puncNode hk)))
    ((cutBundlesOf N t).topMap (colourLift oc b m')) (topOuter_base hx _)
    (restrictDomain_domainι x (le_wholeNode (colourLift oc b m')))
    ((topMap_cutBundlesOfMap N t _).trans (topOuter_pieceMap h hx hN b m').symm)
  exact ⟨r, hrt.trans (topOuter_pieceMap h hx hN b m),
    fun a hj ha => hrD a hj ha⟩

end LanglandsTheory.Segal

end
