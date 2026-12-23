import Canon.Bridge.Proofs.InfinityCat.BilinearDomain.Ends
import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.BilinearRestriction
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Proofs.CommutativeModuleCones
import Canon.Lemmas.InfinityCat.SectionColimitOverBase
import Canon.Lemmas.InfinityCat.SectionFibreRestriction
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Colimits of linear and bilinear functors to a presentable module

Into a module in presentable infinity-categories the colimit-preserving linear functors and the
bilinear functors have colimits of every small shape.  At every vertex they are transported
cones, so over the empty set they are colimits in the underlying infinity-category, and
restriction along a bilinear functor preserves them (Lurie, *Higher algebra*, Corollary 4.2.3.5
and Section 4.8.4).

## Main results

* `InfinityCat.IsCommutativeModule.IsTransportedCone.isColimitCocone`
* `InfinityCat.exists_isColimitCocone_cocontinuousModuleFunctors`,
  `InfinityCat.hasColimitsOfShape_cocontinuousModuleFunctors`
* `InfinityCat.exists_isColimitCocone_bilinearFunctors`,
  `InfinityCat.hasColimitsOfShape_bilinearFunctors`
* `InfinityCat.IsCommutativeModule.preservesColimitsOfShape_precomposition`,
  `InfinityCat.IsCommutativeModule.preservesColimitsOfShape_sectionsPrecomposition`,
  `InfinityCat.preservesColimitsOfShape_bilinearRestriction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V N M T E K L : SSet.{u}} {q : V ⟶ NFin.{u}}
  {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

/-- A transported cone over the empty set is a colimit cocone in the underlying
infinity-category. -/
theorem IsCommutativeModule.IsTransportedCone.isColimitCocone
    {h : IsCommutativeModule q sE rE} {c : L ⊗ Δ[1] ⟶ (fibre sE (NMarked.pt 0) : SSet.{u})}
    {x : (fibre sE (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (hc : h.IsTransportedCone (c ≫ (fibre sE (NMarked.pt 0)).ι) x.1) : IsColimitCocone c x := by
  obtain ⟨v, c', x', hc', hx', hk⟩ := hc
  obtain rfl : v = NMarked.pt 0 :=
    ((vertex_mem_fibre_iff sE v x'.1).1 x'.2).symm.trans
      ((congrArg (sE.app _) hx').trans ((vertex_mem_fibre_iff sE _ x.1).1 x.2))
  obtain rfl : c' = c := (cancel_mono (fibre sE _).ι).1 hc'
  obtain rfl : x' = x := Subtype.ext hx'
  have := hk.colimit (Edge.id _) (𝟙 _) (isAssociatedFunctor_id h.isCoCartesianFibration _)
  rwa [Category.comp_id] at this

/-- Swapping the structure maps does not lose the algebra over the sets with a marked point. -/
private theorem mono_swap : Mono (lift (pullback.snd q (NMarked.collapse.{u} (ι := Unit)))
    (pullback.fst q (NMarked.collapse.{u} (ι := Unit)))) :=
  ⟨fun a b hab => pullback.hom_ext
    (by simpa using congrArg (· ≫ snd _ _) hab) (by simpa using congrArg (· ≫ fst _ _) hab)⟩

/-- Maps over the structure maps are the sections of the map to the algebra. -/
theorem IsCommutativeModule.fibre_lift_eq_sections (h : IsCommutativeModule q sE rE)
    {a : K ⟶ NMarked.{u} Unit}
    {b : K ⟶ V} (hab : b ≫ q = a ≫ NMarked.collapse) :
    fibre ((ihom K).map (lift sE rE)) (homVertexEquiv K _ (lift a b)) =
      sections h.toAlgebraOver (pullback.lift b a hab) := by
  have := mono_swap (q := q)
  rw [← fibre_ihom_map_comp_mono h.toAlgebraOver
    (lift (pullback.snd q NMarked.collapse) (pullback.fst q NMarked.collapse))]
  simp only [comp_lift, pullback.lift_fst, pullback.lift_snd]

/-- A family of sections of the map to the algebra lies over the sets with a marked point. -/
private theorem uncurry_ι_comp {h : IsCommutativeModule q sE rE}
    {u : K ⟶ pullback q (NMarked.collapse.{u} (ι := Unit))} {C : ((ihom K).obj E).Subcomplex}
    (hC : C ≤ sections h.toAlgebraOver u) :
    MonoidalClosed.uncurry C.ι ≫ sE = fst _ _ ≫ u ≫ pullback.snd _ _ := by
  have e := congrArg (· ≫ pullback.snd _ _)
    (uncurry_sections_comp (π := h.toAlgebraOver) (u := u) (Subcomplex.homOfLE hC))
  simp only [Category.assoc, h.toAlgebraOver_snd] at e
  exact e

/-- Maps into a module that carry given edges to coCartesian edges. -/
private def preserving (s : E ⟶ NMarked.{u} Unit) (Ed : Set (K _⦋1⦌)) :
    Set (((ihom K).obj E) _⦋0⦌) :=
  {x | ∀ e ∈ Ed, IsCoCartesianEdge s (((homVertexEquiv K E).symm x).app _ e)}

/-- **Restriction to sections of the map to the algebra preserves colimits** that are transported
cones at every vertex. -/
theorem IsCommutativeModule.preservesColimitsOfShape_precomposition
    (h : IsCommutativeModule q sE rE) {K' : SSet.{u}} (φ : K' ⟶ K)
    {C : ((ihom K).obj E).Subcomplex} {C' : ((ihom K').obj E).Subcomplex}
    {u : K' ⟶ pullback q (NMarked.collapse.{u} (ι := Unit))}
    {P : Set (((ihom K').obj E) _⦋0⦌)} (hC' : C' = fullSections h.toAlgebraOver u P)
    [Quasicategory (C' : SSet.{u})] (R : (C : SSet.{u}) ⟶ (C' : SSet.{u}))
    (hR : R ≫ C'.ι = C.ι ≫ (MonoidalClosed.pre φ).app E)
    (hC : ∀ d : L ⟶ (C : SSet.{u}), ∃ (c : L ⊗ Δ[1] ⟶ (C : SSet.{u}))
      (x : (C : SSet.{u}) _⦋0⦌), ι₀ ≫ c = d ∧ IsColimitCocone c x ∧ ∀ k : K _⦋0⦌,
        h.IsTransportedCone (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ C.ι))
          (((homVertexEquiv K E).symm x.1).app _ k)) :
    PreservesColimitsOfShape L R := by
  refine preservesColimitsOfShape_of_exists _ fun d => ?_
  obtain ⟨c, x, hd, hc, hk⟩ := hC d
  refine ⟨c, x, hd, hc, ?_⟩
  have := h.isIsofibration.2.2.1
  refine isColimitCocone_of_isInitialOver (r := h.toAlgebraOver) hC'
    (ι₁_comp_comp_eq_const _ hc.1) fun k z hz hza => ?_
  refine IsCommutativeModule.IsTransportedCone.isInitialOver
    ((congr (congrArg h.IsTransportedCone ?_) ?_).mpr (hk (φ.app _ k)))
  · rw [hz, Category.assoc, hR, ← Category.assoc,
      MonoidalClosed.uncurry_natural_left (c ≫ _), MonoidalClosed.uncurry_pre,
      lift_whiskerLeft_assoc, lift_whiskerRight_assoc, SSet.const_comp,
      MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc]
  · refine hza.trans ?_
    exact congrArg (fun ψ : K' ⟶ E => ψ.app _ k) ((homVertexEquiv K' E).symm_apply_eq.2
      ((congrArg (fun f : (C : SSet.{u}) ⟶ (ihom K').obj E => f.app _ x) hR).trans
        ((congrArg (((MonoidalClosed.pre φ).app E).app _)
          ((homVertexEquiv K E).apply_symm_apply x.1).symm).trans
            (rfl : _ = homVertexEquiv _ E (φ ≫ (homVertexEquiv K E).symm x.1)))))

/-- **Restriction of maps over the structure maps of a module preserves colimits** that are
transported cones at every vertex. -/
theorem IsCommutativeModule.preservesColimitsOfShape_sectionsPrecomposition
    (h : IsCommutativeModule q sE rE) {K' : SSet.{u}} {a : K' ⟶ NMarked.{u} Unit} {b : K' ⟶ V}
    (hab : b ≫ q = a ≫ NMarked.collapse) {φ : K' ⟶ K} {n : K ⟶ NMarked.{u} Unit ⊗ V}
    {P : (K' ⟶ E) → Prop} {Q : (K ⟶ E) → Prop} (hφ : φ ≫ n = lift a b)
    (hPQ : ∀ G : K ⟶ E, G ≫ lift sE rE = n → Q G → P (φ ≫ G))
    (hC : ∀ d : L ⟶ (sectionsWith (lift sE rE) n Q : SSet.{u}),
      ∃ (c : L ⊗ Δ[1] ⟶ (sectionsWith (lift sE rE) n Q : SSet.{u}))
        (x : (sectionsWith (lift sE rE) n Q : SSet.{u}) _⦋0⦌),
        ι₀ ≫ c = d ∧ IsColimitCocone c x ∧ ∀ k : K _⦋0⦌, h.IsTransportedCone
          (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ Subcomplex.ι _))
          (((homVertexEquiv K E).symm x.1).app _ k)) :
    PreservesColimitsOfShape L
      (sectionsPrecomposition (π := lift sE rE) (P := P) hφ hPQ) := by
  have := h.innerFibration_lift
  exact h.preservesColimitsOfShape_precomposition φ (u := pullback.lift b a hab)
    (by rw [show sectionsWith (lift sE rE) (lift a b) P = fibre ((ihom K').map (lift sE rE))
      (homVertexEquiv K' _ (lift a b)) ⊓ fullSubcomplex _ _ from rfl,
      h.fibre_lift_eq_sections hab]) _ (sectionsPrecomposition_ι hφ hPQ) hC

variable (hE : IsPresentableCommutativeModule.{w} q sE rE) (h : IsCommutativeModule q sE rE)
  (hL : ∀ n, Small.{w} (L.obj n))

include hE hL

/-- Sections into a presentable module that carry given edges to coCartesian edges have colimits,
with a transported cone at every vertex. -/
private theorem exists_isColimitCocone_moduleSections
    {u : K ⟶ pullback q (NMarked.collapse.{u} (ι := Unit))} {Ed : Set (K _⦋1⦌)}
    (hu : ∀ e ∈ Ed, IsCoCartesianEdge (pullback.snd q NMarked.collapse) (u.app _ e))
    (d : L ⟶ (fullSections h.toAlgebraOver u (preserving sE Ed) : SSet.{u})) :
    ∃ (c : L ⊗ Δ[1] ⟶ (fullSections h.toAlgebraOver u (preserving sE Ed) : SSet.{u}))
      (x : (fullSections h.toAlgebraOver u (preserving sE Ed) : SSet.{u}) _⦋0⦌),
      ι₀ ≫ c = d ∧ IsColimitCocone c x ∧ ∀ k : K _⦋0⦌, h.IsTransportedCone
        (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ Subcomplex.ι _))
        (((homVertexEquiv K E).symm x.1).app _ k) := by
  have hA := hE.actPreserves h hL
  have hU := hE.hasColimitsOfShape_fibre hL
  obtain ⟨c, x, hd, hc, hk⟩ := exists_isColimitCocone_fullSections_over
    (p := pullback.snd q (NMarked.collapse.{u} (ι := Unit))) h.isIsofibration
    (h.isCoCartesianFibration_algebraOver Unit) h.isCoCartesianFibration_toAlgebraOver
    h.isCoCartesianEdge_toAlgebraOver
    (fun z => h.IsTransportedCone (relativeCones.coneAt z) (relativeCones.apexAt z))
    (fun z hz => hz.isInitialOver) (fun z z' e he hz => hz.of_isTransportEdge e he)
    (IsCommutativeModule.exists_isTransportedCone hA hU) hu
    (fun v _ => forall₂_congr fun e _ =>
      iff_of_eq (congrArg (IsCoCartesianEdge · _) h.toAlgebraOver_snd.symm)) d
  refine ⟨c, x, hd, hc, fun k => ?_⟩
  obtain ⟨z, hz, hzc, hza⟩ := hk k
  exact hzc ▸ hza ▸ hz

/-- Transported colimits of maps preserve small colimits over the empty set after a given map
when the members do. -/
private theorem preservesSmallColimits_of_isTransportedCone {D : SSet.{u}} [Quasicategory D]
    {C : ((ihom K).obj E).Subcomplex} {τ : K ⟶ NMarked.{u} Unit}
    (hC : MonoidalClosed.uncurry C.ι ≫ sE = fst _ _ ≫ τ)
    (g : D ⟶ (fibre τ (NMarked.pt 0) : SSet.{u})) {c : L ⊗ Δ[1] ⟶ (C : SSet.{u})}
    {x : (C : SSet.{u}) _⦋0⦌} (hc : ι₁ ≫ c = SSet.const x)
    (hk : ∀ k : K _⦋0⦌, h.IsTransportedCone
      (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ C.ι))
      (((homVertexEquiv K E).symm x.1).app _ k))
    (hl : ∀ l : L _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (g ≫ homOfVertex ((restrictToFibre C hC _).app _ ((ι₀ ≫ c).app _ l)))) :
    SSet.PreservesSmallColimits.{w} (g ≫ homOfVertex ((restrictToFibre C hC _).app _ x)) := by
  have := h.quasicategory_fibre_module (NMarked.pt 0)
  refine preservesSmallColimits_comp_homOfVertex (h := c ≫ restrictToFibre C hC _)
    (fun T hT => hE.hasColimitsOfShape_fibre hT) hL g
    (ι₁_comp_comp_eq_const _ hc) (fun d => ?_) fun l => ?_
  · refine IsCommutativeModule.IsTransportedCone.isColimitCocone (h := h) ?_
    refine (congr (congrArg h.IsTransportedCone ?_) ?_).mpr (hk d.1)
    · rw [Category.assoc c, Category.assoc c, restrictToFibre_evalAt,
        MonoidalClosed.uncurry_natural_left]
      ext m y
      rfl
    · refine (congrArg Subtype.val
        (homOfVertex_app_app (restrictToFibre C hC _) x d)).symm.trans ?_
      exact congrArg (fun φ : (fibre τ (NMarked.pt 0) : SSet.{u}) ⟶ E => φ.app _ d)
        (homOfVertex_restrictToFibre (hZ := hC) x)
  · rw [← Category.assoc]
    exact hl l

include h

/-- **Colimit-preserving linear functors into a presentable module have colimits**, with a
transported cone at every vertex. -/
theorem exists_isColimitCocone_cocontinuousModuleFunctors (hN : IsCommutativeModule q sN rN)
    (d : L ⟶ (cocontinuousModuleFunctors.{w} sN rN sE rE : SSet.{u})) :
    ∃ (c : L ⊗ Δ[1] ⟶ (cocontinuousModuleFunctors.{w} sN rN sE rE : SSet.{u}))
      (x : (cocontinuousModuleFunctors.{w} sN rN sE rE : SSet.{u}) _⦋0⦌),
      ι₀ ≫ c = d ∧ IsColimitCocone c x ∧ ∀ k : N _⦋0⦌, h.IsTransportedCone
        (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ Subcomplex.ι _))
        (((homVertexEquiv N E).symm x.1).app _ k) := by
  let u : N ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) := pullback.lift rN sN hN.comp_eq
  let P := preserving sE {e | IsCoCartesianEdge sN e}
  let Q := {x | IsCocontinuousModuleFunctor.{w} sN rN sE rE ((homVertexEquiv N E).symm x)}
  let Z := fullSections h.toAlgebraOver u P
  have hQ : Q ⊆ P := fun v ⟨_, _, hv, _⟩ => hv
  have heq : cocontinuousModuleFunctors.{w} sN rN sE rE = Z ⊓ fullSubcomplex _ Q := by
    rw [cocontinuousModuleFunctors, h.fibre_lift_eq_sections hN.comp_eq]
    exact le_antisymm (fun m y hy => ⟨⟨hy.1, fun f => hQ (hy.2 f)⟩, hy.2⟩)
      fun m y hy => ⟨hy.1.1, hy.2⟩
  have hle : cocontinuousModuleFunctors.{w} sN rN sE rE ≤ Z := heq ▸ inf_le_left
  obtain ⟨c, x, hd, hc, hk⟩ := exists_isColimitCocone_moduleSections hE h hL (u := u)
    (fun e he => hN.isCoCartesianEdge_lift e he) (d ≫ Subcomplex.homOfLE hle)
  let F := (homVertexEquiv N E).symm x.1
  have hF : F ≫ h.toAlgebraOver = u := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 x.2.1,
      Equiv.symm_apply_apply]
  have hFr : F ≫ rE = rN := by
    have := hF =≫ pullback.fst _ _
    rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at this
  have hFs : F ≫ sE = sN := by
    have := hF =≫ pullback.snd _ _
    rwa [Category.assoc, h.toAlgebraOver_snd, pullback.lift_snd] at this
  have hZ : MonoidalClosed.uncurry Z.ι ≫ sE = fst _ _ ≫ sN :=
    (uncurry_ι_comp inf_le_left).trans (congrArg (fst _ _ ≫ ·) (pullback.lift_snd _ _ _))
  have hG : ∀ (z : (Z : SSet.{u}) _⦋0⦌)
      (hz : (homVertexEquiv N E).symm z.1 ≫ sE = sN),
      homOfVertex ((restrictToFibre Z hZ (NMarked.pt 0)).app _ z) =
        fibreMap ((homVertexEquiv N E).symm z.1) hz (NMarked.pt 0) := fun z hz => by
    rw [← cancel_mono (fibre sE _).ι, homOfVertex_restrictToFibre, fibreMap, Subcomplex.lift_ι]
  have hx : x.1 ∈ Q := by
    refine ⟨hFr, hFs, (vertex_mem_fullSubcomplex_iff _).1 x.2.2, ?_⟩
    have := hN.quasicategory_fibre_module (NMarked.pt 0)
    rw [← hG x hFs, ← Category.id_comp (homOfVertex _)]
    refine preservesSmallColimits_of_isTransportedCone hE h hL hZ _ hc.1 hk fun l => ?_
    obtain ⟨-, hs, -, hdl⟩ := (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
    rw [Category.id_comp]
    refine (congrArg (fun φ : L ⟶ (Z : SSet.{u}) => SSet.PreservesSmallColimits.{w}
      (homOfVertex ((restrictToFibre Z hZ (NMarked.pt 0)).app _ (φ.app _ l)))) hd).mpr ?_
    exact (congrArg SSet.PreservesSmallColimits.{w}
      (hG ((d ≫ Subcomplex.homOfLE hle).app _ l) hs)).mpr hdl
  obtain ⟨c', x', hd', hcc, hxx, hc'⟩ := exists_isColimitCocone_of_le heq d
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.ι) hd)) hc hx
  refine ⟨c', x', hd', hc', fun k => ?_⟩
  rw [hcc, hxx]
  exact hk k

/-- **Colimit-preserving linear functors into a presentable module have small colimits.** -/
theorem hasColimitsOfShape_cocontinuousModuleFunctors (hN : IsCommutativeModule q sN rN) :
    HasColimitsOfShape L (cocontinuousModuleFunctors.{w} sN rN sE rE : SSet.{u}) := fun d =>
  let ⟨c, x, hd, hc, _⟩ := exists_isColimitCocone_cocontinuousModuleFunctors hE h hL hN d
  ⟨c, x, hd, hc⟩

/-- A transported colimit of bilinear functors is bilinear. -/
private theorem isBilinearFunctor_of_isTransportedCone (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM)
    {C : ((ihom (modulePairs sN rN sM rM)).obj E).Subcomplex}
    (hC : MonoidalClosed.uncurry C.ι ≫ sE =
      fst _ _ ≫ bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    {c : L ⊗ Δ[1] ⟶ (C : SSet.{u})} {x : (C : SSet.{u}) _⦋0⦌} (hc : ι₁ ≫ c = SSet.const x)
    (hk : ∀ k : (modulePairs sN rN sM rM) _⦋0⦌, h.IsTransportedCone
      (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ C.ι))
      (((homVertexEquiv _ E).symm x.1).app _ k))
    (hFr : (homVertexEquiv _ E).symm x.1 ≫ rE = bilinearDomain.toAlgebra sN rN sM rM)
    (hFs : (homVertexEquiv _ E).symm x.1 ≫ sE =
      bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hFc : ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
      IsCoCartesianEdge sE (((homVertexEquiv _ E).symm x.1).app _ e))
    (hl : ∀ l : L _⦋0⦌, modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE
      ((homVertexEquiv _ E).symm ((ι₀ ≫ c).app _ l).1)) :
    modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE ((homVertexEquiv _ E).symm x.1) := by
  let τ : modulePairs sN rN sM rM ⟶ NMarked.{u} Unit :=
    bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth
  let B₀ : SSet.{u} := fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt 0)
  let j : B₀ ⟶ (fibre τ (NMarked.pt 0) : SSet.{u}) :=
    Subcomplex.lift (fibre _ _).ι (range_le_fibre τ (NMarked.pt 0) _ (by
      rw [← Category.assoc, fibre_ι_comp, SSet.const_comp]
      rfl))
  have hG : ∀ (z : (C : SSet.{u}) _⦋0⦌)
      (hz : (homVertexEquiv _ E).symm z.1 ≫ sE = τ),
      j ≫ homOfVertex ((restrictToFibre C hC (NMarked.pt 0)).app _ z) =
        fibreMapOver (NMarked.relabel NMarked.keepBoth) ((homVertexEquiv _ E).symm z.1) hz
          (NMarked.pt.{u} (ι := Fin 2) 0) := fun z hz => by
    refine (cancel_mono (fibre sE (NMarked.pt 0)).ι).1 ?_
    rw [Category.assoc, homOfVertex_restrictToFibre, ← Category.assoc, Subcomplex.lift_ι]
    rfl
  obtain ⟨_, _, i, hi₁, hi₂⟩ := bilinearDomain.isEquivalence_ends hN hM
  have := h.quasicategory_fibre_module (NMarked.pt 0)
  have := hN.quasicategory_fibre_module (NMarked.pt 0)
  have := hM.quasicategory_fibre_module (NMarked.pt 0)
  have : Quasicategory (fibre sE ((NMarked.relabel NMarked.keepBoth).app _
      (NMarked.pt.{u} (ι := Fin 2) 0)) : SSet.{u}) := h.quasicategory_fibre_module _
  let X₀ := i ≫ j ≫ homOfVertex ((restrictToFibre C hC (NMarked.pt 0)).app _ x)
  have hvar : ∀ (D : SSet.{u}) [Quasicategory D]
      (g : D ⟶ (fibre sN (NMarked.pt 0) : SSet.{u}) ⊗ (fibre sM (NMarked.pt 0) : SSet.{u})),
      (∀ (H : _ ⟶ (fibre sE (NMarked.pt 0) : SSet.{u})),
        PreservesColimitsInEachVariable.{w} H → SSet.PreservesSmallColimits.{w} (g ≫ H)) →
      SSet.PreservesSmallColimits.{w} (g ≫ X₀) := fun D _ g hg => by
    rw [show g ≫ X₀ = ((g ≫ i) ≫ j) ≫
      homOfVertex ((restrictToFibre C hC (NMarked.pt 0)).app _ x) by simp [X₀]]
    refine preservesSmallColimits_of_isTransportedCone hE h hL hC _ hc hk fun l => ?_
    obtain ⟨-, hs, -, H, hH, hHl⟩ := modulePairs.isBilinearFunctor_iff.1 (hl l)
    rw [Category.assoc, hG _ hs]
    refine preservesSmallColimits_of_areNaturallyEquivalent
      (fun T hT => hE.hasColimitsOfShape_fibre hT) (hg H hH) ?_
    have e₁ := hHl.comp_left (g ≫ i)
    have e₂ := (hi₂.comp_left g).comp_right H
    simp only [Category.assoc, Category.comp_id] at e₁ e₂ ⊢
    exact (e₁.trans e₂).symm
  refine modulePairs.isBilinearFunctor_iff.2 ⟨hFr, hFs, hFc, X₀,
    ⟨fun y => hvar _ _ fun H hH => hH.1 y, fun y => hvar _ _ fun H hH => hH.2 y⟩, ?_⟩
  rw [← hG x hFs]
  have e := hi₁.comp_right (j ≫ homOfVertex ((restrictToFibre C hC (NMarked.pt 0)).app _ x))
  simp only [Category.assoc, Category.id_comp] at e
  exact e

/-- **Bilinear functors into a presentable module have colimits**, with a transported cone at
every vertex. -/
theorem exists_isColimitCocone_bilinearFunctors (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM)
    (d : L ⟶ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u})) :
    ∃ (c : L ⊗ Δ[1] ⟶ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}))
      (x : (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}) _⦋0⦌),
      ι₀ ≫ c = d ∧ IsColimitCocone c x ∧ ∀ k : (modulePairs sN rN sM rM) _⦋0⦌,
        h.IsTransportedCone
          (lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ Subcomplex.ι _))
          (((homVertexEquiv _ E).symm x.1).app _ k) := by
  let K₂ := modulePairs sN rN sM rM
  let τ : K₂ ⟶ NMarked.{u} Unit :=
    bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth
  have hcol : ∀ φ : Fin 2 → Option Unit,
      NMarked.relabel φ ≫ NMarked.collapse.{u} = NMarked.collapse := fun φ =>
    congrArg nerveMap (MarkedFin.relabel_collapse φ)
  have hab : bilinearDomain.toAlgebra sN rN sM rM ≫ q = τ ≫ NMarked.collapse := by
    rw [bilinearDomain.toAlgebra, Category.assoc, hN.comp_eq, ← Category.assoc,
      bilinearDomain.fstVar_comp, Category.assoc, Category.assoc, hcol, hcol]
  let u : K₂ ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) := pullback.lift _ τ hab
  let Ed := {e | IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e}
  let P := preserving sE Ed
  let Q := {x | modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE ((homVertexEquiv K₂ E).symm x)}
  let Z := fullSections h.toAlgebraOver u P
  have hQ : Q ⊆ P := fun v ⟨_, _, hv, _⟩ => hv
  have heq : modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE = Z ⊓ fullSubcomplex _ Q := by
    rw [modulePairs.bilinearFunctors, bilinearFunctors, Category.comp_id,
      h.fibre_lift_eq_sections hab]
    exact le_antisymm (fun m y hy => ⟨⟨hy.1, fun f => hQ (hy.2 f)⟩, hy.2⟩)
      fun m y hy => ⟨hy.1.1, hy.2⟩
  have hle : modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE ≤ Z := heq ▸ inf_le_left
  have hu : ∀ e ∈ Ed, IsCoCartesianEdge (pullback.snd q NMarked.collapse) (u.app _ e) := by
    intro e he
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) ?_
    rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, pullback.lift_fst]
    exact hN.isCoCartesianEdge_map _ ((bilinearDomain.isCoCartesianEdge_toBase_iff hN.comp_eq
      hN.isCoCartesianFibration hN.isCoCartesianEdge_map hM e).1 he).1
  obtain ⟨c, x, hd, hc, hk⟩ := exists_isColimitCocone_moduleSections hE h hL hu
    (d ≫ Subcomplex.homOfLE hle)
  let F := (homVertexEquiv K₂ E).symm x.1
  have hF : F ≫ h.toAlgebraOver = u := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 x.2.1,
      Equiv.symm_apply_apply]
  have hFr : F ≫ rE = bilinearDomain.toAlgebra sN rN sM rM := by
    have := hF =≫ pullback.fst _ _
    rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at this
  have hFs : F ≫ sE = τ := by
    have := hF =≫ pullback.snd _ _
    rwa [Category.assoc, h.toAlgebraOver_snd, pullback.lift_snd] at this
  have hZ : MonoidalClosed.uncurry Z.ι ≫ sE = fst _ _ ≫ τ :=
    (uncurry_ι_comp inf_le_left).trans (congrArg (fst _ _ ≫ ·) (pullback.lift_snd _ _ _))
  have hx : x.1 ∈ Q :=
    isBilinearFunctor_of_isTransportedCone hE h hL hN hM hZ hc.1 hk hFr hFs
      ((vertex_mem_fullSubcomplex_iff _).1 x.2.2) fun l => by
        rw [hd]
        exact (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
  obtain ⟨c', x', hd', hcc, hxx, hc'⟩ := exists_isColimitCocone_of_le heq d
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.ι) hd)) hc hx
  refine ⟨c', x', hd', hc', fun k => ?_⟩
  rw [hcc, hxx]
  exact hk k

/-- **Bilinear functors into a presentable module have small colimits.** -/
theorem hasColimitsOfShape_bilinearFunctors (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) :
    HasColimitsOfShape L (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}) := fun d =>
  let ⟨c, x, hd, hc, _⟩ := exists_isColimitCocone_bilinearFunctors hE h hL hN hM d
  ⟨c, x, hd, hc⟩

/-- **Restriction along a bilinear functor preserves small colimits.** -/
theorem preservesColimitsOfShape_bilinearRestriction (hT : IsCommutativeModule q sT rT)
    {P : modulePairs sN rN sM rM ⟶ T}
    (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P)
    [Quasicategory (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u})] :
    PreservesColimitsOfShape L (bilinearRestriction (sE := sE) (rE := rE) hP) := by
  have hab : bilinearDomain.toAlgebra sN rN sM rM ≫ q =
      (bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth) ≫
        NMarked.collapse := by
    obtain ⟨hPr, hPs, -⟩ := modulePairs.isBilinearFunctor_iff.1 hP
    rw [← hPr, ← hPs, Category.assoc, hT.comp_eq, Category.assoc]
  exact h.preservesColimitsOfShape_precomposition P (u := pullback.lift _ _ hab)
    (by rw [modulePairs.bilinearFunctors, bilinearFunctors, Category.comp_id,
      h.fibre_lift_eq_sections hab]) _ (bilinearRestriction_ι hP)
    (exists_isColimitCocone_cocontinuousModuleFunctors hE h hL hT)

end InfinityCat
