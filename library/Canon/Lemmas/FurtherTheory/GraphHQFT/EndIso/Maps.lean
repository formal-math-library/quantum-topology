/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurfaceMaps
import Canon.Lemmas.HQFT.CobordismEnds

/-!
# Maps of a coloured `G`-cobordism that are given on its ends

Homotopies of the maps of both ends of a coloured `G`-cobordism extend.  For a map of the cobordism,
paths to the base point can be prescribed on the ends and in front of the strata.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_homotopyRel`: homotopies on the ends extend.
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_path`: the paths.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold unitInterval ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The middle of the parallel copy of a stratum is not on the boundary. -/
theorem copy_notMem_boundary (e : Γ.Stratum) :
    (Γ.copy e : W.W) ∉ (𝓡∂ (2 + 1)).boundary W.W := fun h => by
  obtain ⟨F, U, -, hU, -, -, H⟩ := Γ.exists_isThick e
  have hm : (1 / 2, 1 / 2, 1) ∈ U := hU ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨b, -, hb⟩ := (H _ ⟨hm, fun _ => by norm_num, fun _ => by norm_num⟩).2.1.1 h
  cases b <;> norm_num [level] at hb

/-- The middles of the parallel copies of the strata are different. -/
theorem copy_injective : Function.Injective Γ.copy := fun e e' h => by
  have h : Γ.thick e (1 / 2, 1 / 2, 1) = Γ.thick e' (1 / 2, 1 / 2, 1) := congrArg Subtype.val h
  have hm : ((1 / 2, 1 / 2, 1) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have hl : ∀ (r : Fin Γ.arcs) c, Γ.arc r (1 / 2, 1 / 2, 1) ≠ Γ.coupon c (1 / 2, 1 / 2, 1) :=
    fun r c h => by
      obtain ⟨b, -, -, hb⟩ := Γ.arc_coupon r c _ hm _ hm h
      cases b <;> norm_num [level] at hb
  rcases e with r | c <;> rcases e' with r' | c'
  · by_contra hr
    exact (Γ.arc_disjoint r r' fun h => hr (congrArg _ h)).ne_of_mem (mem_image_of_mem _ hm)
      (mem_image_of_mem _ hm) h
  · exact (hl r c' h).elim
  · exact (hl r' c h.symm).elim
  · by_contra hr
    exact (Γ.coupon_disjoint c c' fun h => hr (congrArg _ h)).ne_of_mem (mem_image_of_mem _ hm)
      (mem_image_of_mem _ hm) h

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- The restriction of a map to an end is homotopic to any map in the homotopy class of the end. -/
theorem ColouredSurface.EndIso.homotopicRel {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)
    (g : P.mapClass.Rep) (h : M.mapClass.Rep) :
    (g.1.1.comp f.offMarks).HomotopicRel h.1.1 (Subtype.val ⁻¹' M.basepoints) :=
  Quotient.exact ((congrArg (BasedMap.HomotopyClass.comap f.offMarks
    fun _ hm => .inl (f.toFun_mem_boundaryPoints hm)) g.2).trans (f.comap_mapClass.trans h.2.symm))

namespace ColouredCobordism

variable (P : ColouredCobordism M N)

/-- **Homotopies on the ends extend**: homotopies of the restrictions of a map to both ends are
restrictions of a homotopy of the map. -/
theorem exists_homotopyRel (g : P.mapClass.Rep) {a : C(↥M.marksᶜ, X)} {b : C(↥N.marksᶜ, X)}
    (H : (g.1.1.comp P.source.offMarks).HomotopyRel a (Subtype.val ⁻¹' M.basepoints))
    (K : (g.1.1.comp P.target.offMarks).HomotopyRel b (Subtype.val ⁻¹' N.basepoints)) :
    ∃ (g' : P.mapClass.Rep) (L : g.1.1.HomotopyRel g'.1.1
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))),
      (∀ t m, L (t, P.source.offMarks m) = H (t, m)) ∧
        ∀ t m, L (t, P.target.offMarks m) = K (t, m) := by
  let i : M.M ⊕ N.M → P.space.W := Sum.elim P.source.toFun P.target.toFun
  have hi : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i := P.source.contMDiff.sumElim P.target.contMDiff
  have hb : ∀ m, i m ∈ (𝓡∂ (2 + 1)).boundary P.space.W :=
    Sum.rec P.source.mem_boundary P.target.mem_boundary
  obtain ⟨c, hc, hci, hc₀⟩ := Manifold.exists_collar_of_embedding hi
    (P.source.injective.sumElim P.target.injective fun _ _ =>
      P.disjoint_range.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩) hb (by
    rintro (m | m)
    · exact (mfderiv_sumElim_inl ((hi _).mdifferentiableAt (by simp))).symm ▸
        P.source.injective_mfderiv m
    · exact (mfderiv_sumElim_inr ((hi _).mdifferentiableAt (by simp))).symm ▸
        P.target.injective_mfderiv m)
  have := Manifold.metrizableSpace (𝓡 2) (M.M ⊕ N.M)
  have hK := P.graph.isClosed_support
  -- both surfaces off the marked points
  let φ : ↥M.marksᶜ ⊕ ↥N.marksᶜ → {m // i m ∉ P.graph.support} :=
    Sum.elim (fun m => ⟨.inl m, (P.source.offMarks m).2⟩)
      fun m => ⟨.inr m, (P.target.offMarks m).2⟩
  have hs := (hK.isOpen_compl.preimage hi.continuous).isOpenEmbedding_subtypeVal
  have hφ : IsHomeomorph φ := by
    refine ⟨by fun_prop, isOpenMap_sum.2 ⟨hs.isOpenMap_iff.2 ?_, hs.isOpenMap_iff.2 ?_⟩, ?_, ?_⟩
    · exact isOpenMap_inl.comp M.finite_marks.isClosed.isOpen_compl.isOpenMap_subtype_val
    · exact isOpenMap_inr.comp N.finite_marks.isClosed.isOpen_compl.isOpenMap_subtype_val
    · rintro (m | m) (n | n) h
      · exact congrArg _ (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
      · exact (Sum.inl_ne_inr (congrArg Subtype.val h)).elim
      · exact (Sum.inr_ne_inl (congrArg Subtype.val h)).elim
      · exact congrArg _ (Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)))
    · rintro ⟨m | m, h⟩
      · exact ⟨.inl ⟨m, fun hm => h ((P.source.mem_marks m).2 hm)⟩, rfl⟩
      · exact ⟨.inr ⟨m, fun hm => h ((P.target.mem_marks m).2 hm)⟩, rfl⟩
  let e := hφ.homeomorph
  let E : I × (↥M.marksᶜ ⊕ ↥N.marksᶜ) → X :=
    fun z => Sum.elim (fun m => H (z.1, m)) (fun m => K (z.1, m)) z.2
  have hE : Continuous E := ((H.continuous.sumElim K.continuous).comp
    Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t, m | m⟩ <;> rfl)
  let f : C({m // i m ∉ P.graph.support}, X) := g.1.1.comp
    ⟨fun m => ⟨i m, m.2⟩, (hi.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let F : f.HomotopyRel ⟨fun m => E (1, e.symm m), by fun_prop⟩
      {m | Sum.elim (· ∈ M.basepoints) (· ∈ N.basepoints) m.1} :=
    { toFun := fun z => E (z.1, e.symm z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun m => by
        obtain ⟨m | m, rfl⟩ := e.surjective m
        · exact (congrArg (fun m => E (0, m)) (e.symm_apply_apply _)).trans (H.apply_zero m)
        · exact (congrArg (fun m => E (0, m)) (e.symm_apply_apply _)).trans (K.apply_zero m)
      map_one_left := fun _ => rfl
      prop' := fun t m hm => by
        obtain ⟨m | m, rfl⟩ := e.surjective m
        · exact (congrArg (fun m => E (t, m)) (e.symm_apply_apply _)).trans (H.eq_fst t hm)
        · exact (congrArg (fun m => E (t, m)) (e.symm_apply_apply _)).trans (K.eq_fst t hm) }
  obtain ⟨g', L, hL⟩ := exists_homotopyRel_end P.space hc hci hc₀ hK (g := g.1.1) (fun _ => rfl) F
    (A := P.points) fun p hp => (GGraph.disjoint_points hp (range_subset_iff.2 hb)).imp id .inr
  have hp : Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points) ⊆ {w : ↥P.graph.supportᶜ |
      (w : P.space.W) ∈ (fun m : {m // i m ∉ P.graph.support} => i m.1) ''
        {m | Sum.elim (· ∈ M.basepoints) (· ∈ N.basepoints) m.1} ∪ P.points} := by
    rintro ⟨_, hw⟩ ((⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) | h)
    · obtain ⟨m, hm, rfl⟩ := P.source.image_basepoints.symm.subset h
      exact .inl ⟨⟨.inl m, hw⟩, hm, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := P.target.image_basepoints.symm.subset h
      exact .inl ⟨⟨.inr m, hw⟩, hm, rfl⟩
    · exact .inr h
  exact ⟨GGraph.movedRep g L hp, ⟨L.toHomotopy, fun t w hw => L.eq_fst t (hp hw)⟩,
    fun t m => (hL t (e (.inl m))).trans (congrArg (fun m => E (t, m)) (e.symm_apply_apply _)),
    fun t m => (hL t (e (.inr m))).trans (congrArg (fun m => E (t, m)) (e.symm_apply_apply _))⟩

/-- Paths to the base point can be prescribed on the ends and in front of the strata. -/
theorem exists_path [PathConnectedSpace X] {g : P.mapClass.Rep} {a : ↥M.marksᶜ → X}
    {b : ↥N.marksᶜ → X} (hs : ∀ m, g.1.1 (P.source.offMarks m) = a m)
    (ht : ∀ m, g.1.1 (P.target.offMarks m) = b m) (α : ∀ m, Path (a m) x) (β : ∀ m, Path (b m) x)
    {p : P.graph.Stratum → P.Point} (t : ∀ e, P.Track (p e) e) (w : ↥P.graph.supportᶜ) :
    ∃ η : Path (g.1.1 w) x, (∀ m, P.source.offMarks m = w → ∀ s, η s = α m s) ∧
      (∀ m, P.target.offMarks m = w → ∀ s, η s = β m s) ∧
      ∀ e (h : P.graph.copy e = w), Path.Homotopic.Quotient.mk η =
        (GGraph.image g (t e)).symm.cast (congrArg g.1.1 h.symm) rfl := by
  have hd : ∀ m n, P.source.offMarks m ≠ P.target.offMarks n := fun m n e =>
    P.disjoint_range.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ (congrArg Subtype.val e)
  by_cases h₁ : w ∈ range P.source.offMarks
  · obtain ⟨m, rfl⟩ := h₁
    refine ⟨(α m).cast (hs m) rfl, fun m' e s => ?_, fun n e => (hd m n e.symm).elim,
      fun c e => (P.graph.copy_notMem_boundary c (e ▸ P.source.mem_boundary m)).elim⟩
    obtain rfl : m' = m := Subtype.ext (P.source.injective (congrArg Subtype.val e))
    rfl
  by_cases h₂ : w ∈ range P.target.offMarks
  · obtain ⟨m, rfl⟩ := h₂
    refine ⟨(β m).cast (ht m) rfl, fun n e => (hd n m e).elim, fun m' e s => ?_,
      fun c e => (P.graph.copy_notMem_boundary c (e ▸ P.target.mem_boundary m)).elim⟩
    obtain rfl : m' = m := Subtype.ext (P.target.injective (congrArg Subtype.val e))
    rfl
  by_cases h₃ : w ∈ range P.graph.copy
  · obtain ⟨c, rfl⟩ := h₃
    obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (GGraph.image g (t c)).symm
    refine ⟨η, fun m e => (h₁ ⟨m, e⟩).elim, fun m e => (h₂ ⟨m, e⟩).elim, fun c' e => ?_⟩
    obtain rfl := P.graph.copy_injective e
    exact hη.trans (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  exact ⟨(PathConnectedSpace.joined _ _).somePath, fun m e => (h₁ ⟨m, e⟩).elim,
    fun m e => (h₂ ⟨m, e⟩).elim, fun c e => (h₃ ⟨c, e⟩).elim⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
