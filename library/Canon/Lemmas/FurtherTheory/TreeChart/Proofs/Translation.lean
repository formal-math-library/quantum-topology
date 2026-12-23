/-
The maps on foam homology of drawn links moved sideways.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherTheory.TreeChart.SlidDrawing
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.ChainAssoc
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.Translation
import Canon.Lemmas.FurtherProofs.SplitProduct.SideMap

/-!
# Drawn links moved sideways

A drawn link is moved along the first axis of space, and its diagram is moved in its plane.  Every
movie of this motion has the map that moves foams with the diagram, so products of foams side by
side are kept.  In this way two drawn links side by side become a split union about the plane
`x₀ = 0`.

## Main results

* `FurtherTheory.TreeChart.isTranslation_slidDrawing`: the map of the motion.
* `FurtherTheory.TreeChart.isSplitProduct_movedMap`: it keeps products.
* `FurtherTheory.TreeChart.exists_isTranslation`: **two drawn links side by side are moved to a
  split union.**
-/

open Set Function Filter Metric Knot GlFoam FoamCat FloerLinks
open FurtherProofs.LasagnaAlgebra (shiftPlane shiftPlane_apply translatedLink)
open FurtherProofs.SplitProduct (cycles classOf classOf_induction homologyMap_classOf
  isMovieMap_translated)
open KhovanovStudies.LasagnaAlgebra (foamInto chainEquiv_single stateSpaceEquiv_foamClass)
open scoped ContDiff Topology Manifold TensorProduct

noncomputable section

namespace FurtherTheory.TreeChart

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- Every movie of the motion of a drawn link has the map that moves foams with the diagram. -/
theorem isTranslation_slidDrawing (X : DrawnLink) (v : ℝ × ℝ) (c : ℝ) :
    IsTranslation N k c X (slidDrawing X v c)
      (((shiftPlane v).movedMap N X.diagram).homologyMap k) := by
  refine ⟨⟨rfl, fun i t => rfl⟩, fun τ hτ ⟨ε, hε, h0, h1⟩ => ?_⟩
  have hτ0 : τ 0 = 0 := h0 0 hε
  have hτ1 : τ 1 = 1 := h1 1 (by linarith)
  let f : X.link.Isotopy (slidLink X.link c) :=
    { toFun := fun t => slidLink X.link (τ t * c)
      contMDiff' := fun i => Link.contMDiff_prod_iff_contDiff.2 (by
        have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (EuclideanSpace.single 0 (τ q.1 * c) : Space) :=
          contDiff_euclidean.2 fun j => by
            simp only [PiLp.single_apply]
            split_ifs
            exacts [(hτ.comp contDiff_fst).mul contDiff_const, contDiff_const]
        exact ((X.link.contDiff i).comp contDiff_snd).sub h)
      start' := ⟨ε, hε, fun t ht => by
        rw [h0 t ht, zero_mul]
        exact Link.ext fun i s => by simp [slidLink_apply]⟩
      finish' := ⟨ε, hε, fun t ht => by rw [h1 t ht, hτ1]⟩
      isReparametrization' := by
        rw [hτ1, one_mul]
        exact Link.IsReparametrization.refl _ }
  let S : LinkCobordism X.link (slidDrawing X v c).link := f.track (Equiv.refl _) fun _ _ => rfl
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) (translatedLink X v).uncoloured
  have hev : IsMovieMap N k (translatedLink X v) (slidDrawing X v c) S LinearMap.id := by
    refine .event (X := translatedLink X v) (Y := slidDrawing X v c) (E := S)
      (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun t => slidLink X.link (τ t * c),
        fun t => (translatedLink X v).chart.trans (Homeomorph.addLeft (-(τ t * c), 0)),
        hF.isIsotopyMap, (homologyMap_eq_id k F hid).symm,
        ⟨fun i => f.contDiff_apply i, fun t _ x => Iff.rfl⟩, ?_,
        fun t _ => draws_slidLink X.link (translatedLink X v).draws _, fun x _ => ?_,
        fun x _ => ?_⟩) (LinkCobordism.SameFrames.refl _).isotopicB
    · have hc : Continuous fun p : ℝ × (ℝ × ℝ) => ((-(τ p.1 * c), 0) : ℝ × ℝ) := by
        have := hτ.continuous
        fun_prop
      exact hc.add ((translatedLink X v).chart.continuous.comp continuous_snd)
    · show ((-(τ 0 * c), 0) : ℝ × ℝ) + _ = _
      rw [hτ0, zero_mul, neg_zero, Prod.mk_zero_zero, zero_add]
      rfl
    · show ((-(τ 1 * c), 0) : ℝ × ℝ) + _ = (-c, 0) + _
      rw [hτ1, one_mul]
      rfl
  refine ⟨S, ?_, fun x t => mem_carrier_slidLink X.link⟩
  exact IsMovieMap.comp (isMovieMap_translated (N := N) (k := k) X v) hev
    (LinkCobordism.isotopic_cylinder_stack S)

/-! ## The map of the motion -/

section Moved

variable (A : OrientedAffine) {D D' D'' : DrawnDiagram}

/-- Classes of one cycle in equal degrees are equal. -/
theorem classOf_eq_of_val {i j j' : ℤ} (h : j = j') {c : cycles k D N i j}
    {c' : cycles k D N i j'} (hc : c.1 = c'.1) : classOf k c = classOf k c' := by
  subst h
  rw [Subtype.ext hc]

/-- A cycle moved with its diagram. -/
def movedCycle {i j : ℤ} (c : cycles k D N i j) : cycles k (A.diagram D) N i j :=
  ⟨(A.movedMap N D).specialMap k i c.1, Submodule.mem_inf.2
    ⟨by simpa only [add_zero] using (A.movedMap N D).specialMap_mem k i j c.2.1,
      ((A.movedMap N D).cycleMap k i j c).2.2⟩⟩

/-- The map of the motion on the class of a cycle. -/
theorem homologyMap_movedMap {i j : ℤ} (c : cycles k D N i j) :
    (A.movedMap N D).homologyMap k (classOf k c) = classOf k (movedCycle A c) :=
  (homologyMap_classOf k _ c).trans (classOf_eq_of_val (add_zero j) rfl)

variable (N D) in
/-- The chain map back from the moved diagram. -/
def unmovedMap : GradedChainMap N (A.diagram D) D 0 where
  toFun i := (A.chainEquiv N D i).symm.toLinearMap
  comm i i' := LinearMap.ext fun x => A.differential_chainEquiv_symm N D i i' x
  shifts i j x hx := by
    rw [add_zero]
    show (A.chainEquiv N D i).symm x ∈ _
    rw [← A.chainEquiv_mem_chainPart, LinearEquiv.apply_symm_apply]
    exact hx

/-- The map of the motion is injective. -/
theorem injective_homologyMap_movedMap : Injective ((A.movedMap N D).homologyMap k) := by
  refine LeftInverse.injective (g := (unmovedMap N A D).homologyMap k) fun x => ?_
  induction x using classOf_induction with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i j c =>
    rw [homologyMap_movedMap, homologyMap_classOf]
    refine classOf_eq_of_val (add_zero j) ?_
    have key : ∀ x : D.SpecialChain N ℤ k i, (unmovedMap N A D).specialMap k i
        ((A.movedMap N D).specialMap k i x) = x := fun x => by
      induction x using FurtherProofs.SplitProduct.specialChain_induction with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul a x =>
        rw [GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk]
        exact congrArg (fun y => a ⊗ₜ[ℤ] Submodule.Quotient.mk y)
          ((A.chainEquiv N D i).symm_apply_apply x)
    exact key c.1

/-- The motion takes the chain of a foam to that of the moved foam. -/
theorem specialMap_foamChain {i : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)) :
    (A.movedMap N D).specialMap k i (foamChain N k r F) =
      foamChain N k (A.degreeEquiv D i r) (foamInto A (A.isRenaming_resolution D r.1) F) := by
  classical
  exact congrArg (fun y => (1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk y)
    ((chainEquiv_single A r (StateSpace.foamClass N ℤ F)).trans
      (congrArg (Pi.single (M := fun s : {s : (A.diagram D).State //
        (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
        (A.degreeEquiv D i r)) (stateSpaceEquiv_foamClass A N r.1 F)))

/-- Foams side by side are moved to foams side by side. -/
theorem isFoamUnion_foamInto {Γ₁ Γ₂ Γ₃ Δ₁ Δ₂ Δ₃ : PlaneWeb}
    (h₁ : PlaneWeb.IsRenaming A.perm Γ₁ Δ₁) (h₂ : PlaneWeb.IsRenaming A.perm Γ₂ Δ₂)
    (h₃ : PlaneWeb.IsRenaming A.perm Γ₃ Δ₃) {F : FoamBetween PlaneWeb.empty Γ₁}
    {G : FoamBetween PlaneWeb.empty Γ₂} {W : FoamBetween PlaneWeb.empty Γ₃}
    (h : IsFoamUnion F G W) :
    IsFoamUnion (foamInto A h₁ F) (foamInto A h₂ G) (foamInto A h₃ W) := by
  obtain ⟨f, hl, hr⟩ := h
  refine ⟨f, fun s => ?_, fun s => ?_⟩
  · obtain ⟨hv, ht, hd⟩ := hl s
    exact ⟨funext fun i => congrArg (planeMap A.perm) (congrFun hv i), ht, hd⟩
  · obtain ⟨hv, ht, hd⟩ := hr s
    exact ⟨funext fun i => congrArg (planeMap A.perm) (congrFun hv i), ht, hd⟩

/-- **The map of the motion keeps products of foams side by side.** -/
theorem isSplitProduct_movedMap {x : KhR N k D} {y : KhR N k D'} {z : KhR N k D''}
    (h : IsSplitProduct N k x y z) :
    IsSplitProduct N k ((A.movedMap N D).homologyMap k x) ((A.movedMap N D').homologyMap k y)
      ((A.movedMap N D'').homologyMap k z) := by
  obtain ⟨i, j, i', j', cx, cy, cz, m, n, a, b, r, r', t, F, G, W, hW, hx, hy, hz, rfl, rfl,
    rfl⟩ := h
  refine ⟨i, j, i', j', movedCycle A cx, movedCycle A cy, movedCycle A cz, m, n, a, b,
    fun u => A.degreeEquiv D i (r u), fun v => A.degreeEquiv D' i' (r' v),
    fun u v => A.degreeEquiv D'' (i + i') (t u v),
    fun u => foamInto A (A.isRenaming_resolution D (r u).1) (F u),
    fun v => foamInto A (A.isRenaming_resolution D' (r' v).1) (G v),
    fun u v => foamInto A (A.isRenaming_resolution D'' (t u v).1) (W u v),
    fun u v => ⟨(hW u v).1, isFoamUnion_foamInto A _ _ _ (hW u v).2⟩, ?_, ?_, ?_,
    homologyMap_movedMap A cx, homologyMap_movedMap A cy, homologyMap_movedMap A cz⟩
  · show (A.movedMap N D).specialMap k i cx.1 = _
    rw [hx, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, specialMap_foamChain]
  · show (A.movedMap N D').specialMap k i' cy.1 = _
    rw [hy, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, specialMap_foamChain]
  · show (A.movedMap N D'').specialMap k (i + i') cz.1 = _
    rw [hz, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, specialMap_foamChain]

end Moved

/-! ## Drawn links side by side -/

/-- The points of a moved diagram, moved back, are those of the diagram. -/
theorem neg_add_mem_diagramSupport {D : DrawnDiagram} {v x : ℝ × ℝ}
    (h : x ∈ diagramSupport ((shiftPlane v).diagram D)) : -v + x ∈ diagramSupport D := by
  obtain ⟨e, he⟩ := mem_iUnion.1 h
  rw [← (shiftPlane v).image_segment] at he
  obtain ⟨y, hy, rfl⟩ := he
  rw [shiftPlane_apply, neg_add_cancel_left]
  exact mem_iUnion.2 ⟨e, hy⟩

/-- **Two drawn links side by side are moved to a split union**, and the maps of the motion keep
products. -/
theorem exists_isTranslation (N : ℕ) (k : Type) [CommRing k] {X Y Z : DrawnLink} {c : ℝ}
    (hX : ∀ x ∈ X.link.carrier, x 0 < c) (hY : ∀ y ∈ Y.link.carrier, c < y 0)
    (h : IsPair X Y Z) :
    ∃ (X' Y' Z' : DrawnLink) (f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram)
      (f' : KhR N k Y.diagram →ₗ[k] KhR N k Y'.diagram)
      (f'' : KhR N k Z.diagram →ₗ[k] KhR N k Z'.diagram),
      IsSplitUnion X' Y' Z' ∧ IsTranslation N k c X X' f ∧ IsTranslation N k c Y Y' f' ∧
      IsTranslation N k c Z Z' f'' ∧ Injective f'' ∧
      ∀ x y z, IsSplitProduct N k x y z → IsSplitProduct N k (f x) (f' y) (f'' z) := by
  obtain ⟨⟨b, hb, hb'⟩, hn, f, hf, hc⟩ := h.joined
  refine ⟨slidDrawing X (-b, 0) c, slidDrawing Y (-b, 0) c, slidDrawing Z (-b, 0) c, _, _, _,
    ⟨fun x hx => ?_, fun y hy => ?_, ?_, ⟨fun e => ?_, fun e => ?_, hn, f, ?_, hc⟩,
      fun x hx => ?_, fun x hx => ?_⟩,
    isTranslation_slidDrawing X _ c, isTranslation_slidDrawing Y _ c,
    isTranslation_slidDrawing Z _ c, injective_homologyMap_movedMap _,
    fun x y z => isSplitProduct_movedMap _⟩
  · have := hX _ ((mem_carrier_slidLink X.link).1 hx)
    simpa using this
  · have := hY _ ((mem_carrier_slidLink Y.link).1 hy)
    simpa using this
  · ext x
    refine (mem_carrier_slidLink Z.link).trans ?_
    rw [h.carrier]
    exact or_congr (mem_carrier_slidLink X.link).symm (mem_carrier_slidLink Y.link).symm
  · show -b + (X.diagram.tail e).1 < 0
    linarith [hb e]
  · show 0 < -b + (Y.diagram.tail e).1
    linarith [hb' e]
  · rintro (e | e)
    · exact ⟨congrArg (shiftPlane _).map (hf (.inl e)).1,
        congrArg (shiftPlane _).map (hf (.inl e)).2⟩
    · exact ⟨congrArg (shiftPlane _).map (hf (.inr e)).1,
        congrArg (shiftPlane _).map (hf (.inr e)).2⟩
  · exact congrArg ((-c, 0) + ·) (h.chart_left (neg_add_mem_diagramSupport hx))
  · exact congrArg ((-c, 0) + ·) (h.chart_right (neg_add_mem_diagramSupport hx))

end FurtherTheory.TreeChart

end
