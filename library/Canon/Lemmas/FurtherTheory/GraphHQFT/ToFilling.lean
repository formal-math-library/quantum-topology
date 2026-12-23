/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# Fillings with their arcs named by the inputs

In an upright graph each arc starts at one input of a coupon and ends at one output.  So the arcs
can be named by the inputs, and a colouring given along one track of each stratum by colours and
morphisms makes the graph of a filling into a filling in the sense of
`FieldTheoryResults.SurgeryHQFT.Filling`.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.byInputs`: an upright graph with its arcs named by
  the inputs.
* `FurtherTheory.GraphHQFT.MappedGraph.toFilling`: a filling with its arcs named by the inputs,
  whose colours and morphisms along a system of tracks are given.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (IsBoxEmbedding LiesAlong meridianLoop)

/-- A thick stratum in the interior. -/
theorem IsThick.isBoxEmbedding {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W}
    (h : IsThick W ∅ f) : IsBoxEmbedding W f := by
  have hw : within ∅ = univ := eq_univ_of_forall fun _ => ⟨fun h => h.elim, fun h => h.elim⟩
  obtain ⟨U, hU, hb, hs, hi, H⟩ := h
  rw [hw, inter_univ] at hs hi H
  have hI : ∀ p ∈ U, f p ∈ (𝓡∂ (2 + 1)).interior W.W := fun p hp => by
    rw [← ModelWithCorners.compl_boundary]
    intro hm
    obtain ⟨e, he, -⟩ := (H p hp).2.1.1 hm
    exact he
  exact ⟨U, hU, hb, hs, hi, hI, fun p hp =>
    preservesAt_swap_iff.1 ((H p hp).2.2 (hI p hp))⟩

namespace RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

/-- The output at which the arc that starts at an input ends. -/
def perm : Equiv.Perm ((c : Fin Γ.coupons) × Fin (Γ.legs c false).length) :=
  (h.legEquiv false).trans <| (h.legEquiv true).symm.trans <|
    Equiv.sigmaCongrRight fun c => finCongr (h.2 c).1

/-- The arc that ends at an output. -/
theorem legEquiv_false_perm_symm (c : Fin Γ.coupons) (i : Fin (Γ.legs c true).length) :
    h.legEquiv false (h.perm.symm ⟨c, i.cast (h.2 c).1⟩) = ((Γ.legs c true).get i).1 := by
  have : h.perm.symm ⟨c, i.cast (h.2 c).1⟩ = (h.legEquiv false).symm (h.legEquiv true ⟨c, i⟩) := rfl
  rw [this, Equiv.apply_symm_apply]
  rfl

/-- An upright graph with its arcs named by the inputs at which they start. -/
def byInputs : FieldTheoryResults.SurgeryHQFT.RibbonGraph W where
  coupons := Γ.coupons
  size c := (Γ.legs c false).length
  size_pos c := (h.2 c).2
  perm := h.perm
  coupon := Γ.coupon
  arc a := Γ.arc (h.legEquiv false a)
  isBoxEmbedding_coupon c := (Γ.isThick_coupon c).isBoxEmbedding
  isBoxEmbedding_arc a := by
    have he : {e | ∀ c top, (h.legEquiv false a, e) ∉ Γ.legs c top} = ∅ :=
      eq_empty_of_forall_notMem fun e he => by
        obtain ⟨c, hc⟩ := h.1 (h.legEquiv false a) e
        exact he c _ hc
    exact (he ▸ Γ.isThick_arc (h.legEquiv false a)).isBoxEmbedding
  arc_start a := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon a.1 false a.2
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have := H s hs z hz t ht
    rw [h.end_eq (List.get_mem (Γ.legs a.1 false) a.2)] at this
    refine Eq.trans (Eq.trans ?_ this) ?_
    · simp [level, RibbonGraph.IsUpright.legEquiv]
    · simp [joint, level]
  arc_end a := by
    obtain ⟨⟨c, i⟩, rfl⟩ := h.perm.symm.surjective a
    obtain ⟨i, rfl⟩ : ∃ j : Fin (Γ.legs c true).length, i = j.cast (h.2 c).1 :=
      ⟨i.cast (h.2 c).1.symm, rfl⟩
    rw [Equiv.apply_symm_apply, h.legEquiv_false_perm_symm]
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c true i
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have := H s hs z hz t ht
    rw [h.end_eq (List.get_mem (Γ.legs c true) i)] at this
    simpa [joint, level, (h.2 c).1] using this
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint a a' ha := Γ.arc_disjoint _ _ ((h.legEquiv false).injective.ne ha)
  arc_coupon a c p hp q hq e := by
    obtain ⟨t, top, hm, ht⟩ := Γ.arc_coupon _ c p hp q hq e
    obtain rfl := h.end_eq hm
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    cases top
    · refine .inl ⟨by simpa [level] using ht, ?_⟩
      have hi : ((Γ.legs c false).get i).1 = h.legEquiv false a := by rw [hi]
      have : h.legEquiv false ⟨c, i⟩ = h.legEquiv false a := hi
      exact congrArg Sigma.fst ((h.legEquiv false).injective this)
    · refine .inr ⟨by simpa [level] using ht, ?_⟩
      have : h.legEquiv false (h.perm.symm ⟨c, i.cast (h.2 c).1⟩) = h.legEquiv false a := by
        have hi : ((Γ.legs c true).get i).1 = h.legEquiv false a := by rw [hi]
        rw [h.legEquiv_false_perm_symm, hi]
      rw [← (h.legEquiv false).injective this, Equiv.apply_symm_apply]

/-- The points of the graph. -/
theorem support_byInputs : h.byInputs.support = Γ.support := by
  refine congrArg (_ ∪ ·) ?_
  exact (h.legEquiv false).surjective.iUnion_comp fun r => Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

/-- The complement of the graph, for both ways to name the arcs. -/
def complement : ↥h.byInputs.supportᶜ ≃ₜ ↥Γ.supportᶜ :=
  .setCongr (congrArg _ h.support_byInputs)

end RibbonGraph.IsUpright

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (e : Γ.Stratum)

/-- The straight path in the unit square. -/
def squarePath (a b : unitSquare) : Path a b where
  toFun s := ⟨AffineMap.lineMap a.1 b.1 (s : ℝ),
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).lineMap_mem a.2 b.2 s.2⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem copyPath_eq (a b : unitSquare) :
    Γ.copyPath e a b = (squarePath a b).map (Γ.continuous_copyPoint e) := rfl

instance : SimplyConnectedSpace unitSquare :=
  haveI : ContractibleSpace unitSquare :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).contractibleSpace ⟨centre.1, centre.2⟩
  inferInstance

/-- Straight paths in the parallel copy of a stratum. -/
theorem mk_copyPath_trans (a b c : unitSquare) :
    (Path.Homotopic.Quotient.mk (Γ.copyPath e a b)).trans (.mk (Γ.copyPath e b c)) =
      .mk (Γ.copyPath e a c) := by
  have h := SimplyConnectedSpace.paths_homotopic ((squarePath a b).trans (squarePath b c))
    (squarePath a c)
  have := h.map ⟨_, Γ.continuous_copyPoint e⟩
  rw [Path.map_trans] at this
  exact Path.Homotopic.Quotient.eq.2 this

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A loop seen from the other end of a path. -/
theorem mk_trans_loop {Y : Type*} [TopologicalSpace Y] {a b c : Y} {A : Path a c}
    {τ : Path.Homotopic.Quotient a b} {q : Path b c} (h : .mk A = τ.trans (.mk q)) (l : Path b b) :
    Path.Homotopic.Quotient.mk (A.trans ((q.symm.trans l).trans q.symm.symm)) =
      (τ.trans (.mk l)).trans (.mk q) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.symm_symm, h,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk q), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A path followed by a constant one. -/
theorem mk_trans_const {Y : Type*} [TopologicalSpace Y] {a b c : Y} (p : Path a b) (q : Path b c)
    (h : ∀ s, q s = c) : (Path.Homotopic.Quotient.mk p).trans (.mk q) =
      .mk (p.cast rfl ((h 0).symm.trans q.source)) := by
  obtain rfl : b = c := q.source.symm.trans (h 0)
  obtain rfl : q = Path.refl b := Path.ext (funext h)
  exact Path.Homotopic.Quotient.trans_refl _

namespace MappedGraph

variable {P : MappedGraph X x} (hP : P.graph.IsUpright)

/-- The map of an upright graph with its arcs named by the inputs. -/
def mapByInputs : C(↥hP.byInputs.supportᶜ, X) :=
  P.map.comp ⟨hP.complement, hP.complement.continuous⟩

theorem exists_mapByInputs {w : P.space.W} (w' : ↥P.graph.supportᶜ) (h : (w' : P.space.W) = w) :
    ∃ h : w ∈ hP.byInputs.supportᶜ, P.map w' = mapByInputs hP ⟨w, h⟩ := by
  subst h
  exact ⟨fun h => w'.2 (hP.support_byInputs.subset h), rfl⟩

/-- The path along the parallel copy from the middle of an arc to its start. -/
def startPath (r : Fin P.graph.arcs) :
    Path (P.map (P.graph.copy (.inl r)))
      (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true))) :=
  (P.graph.copyPath (.inl r) RibbonGraph.centre (RibbonGraph.endPlace true)).map P.map.continuous

variable {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}

variable (τ σ) in
/-- The classes of a system of tracks are those of paths to the starts of the arcs and to the
middles of the coupons. -/
theorem exists_paths :
    (∃ A : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true))),
      ∀ r, .mk (A r) = (τ r).trans (.mk (startPath r))) ∧
    ∃ T : ∀ c, Path x (P.map (P.graph.copy (.inr c))), ∀ c, .mk (T c) = σ c :=
  ⟨⟨_, fun _ => Quotient.out_eq _⟩, ⟨_, fun _ => Quotient.out_eq _⟩⟩

variable {A : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (τ r).trans (.mk (startPath r)))
  {T : ∀ c, Path x (P.map (P.graph.copy (.inr c)))} (hT : ∀ c, .mk (T c) = σ c)
  (φ : FundamentalGroup.Concat X x ≃* G)

include hA in
/-- The degree of an arc along its track. -/
theorem degree_byInputs (a : hP.byInputs.Arc) :
    ∃ (y : X) (p : Path (mapByInputs hP (hP.byInputs.arcBase a)) y) (l : Path y y),
      LiesAlong (mapByInputs hP) (fun s => hP.byInputs.arc a (1 / 2, 1 - s / 2, 1)) p ∧
      LiesAlong (mapByInputs hP) (fun s => hP.byInputs.arc a (meridianLoop s)) l ∧
      φ (FundamentalGroup.Concat.mk (((A (hP.legEquiv false a)).trans
        ((p.trans l).trans p.symm)).trans (A (hP.legEquiv false a)).symm)) =
          imageDegree φ (τ (hP.legEquiv false a)) := by
  refine ⟨P.map (P.graph.copy (.inl (hP.legEquiv false a))), (startPath (hP.legEquiv false a)).symm,
    (P.graph.meridian (hP.legEquiv false a)).map P.map.continuous, fun s => ?_, fun s => ?_, ?_⟩
  · refine exists_mapByInputs hP _ (congrArg (P.graph.arc (hP.legEquiv false a)) ?_)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.endPlace]
    · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.endPlace, level]
      ring
  · exact exists_mapByInputs hP _ rfl
  · rw [imageDegree, ← quot_trans φ _ _ (.mk (startPath (hP.legEquiv false a)))]
    exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
      (congrArg₂ Path.Homotopic.Quotient.trans (mk_trans_loop (hA (hP.legEquiv false a)) _)
        (congrArg Path.Homotopic.Quotient.symm (hA (hP.legEquiv false a))))

include hA hT in
/-- The element of a path from a coupon to an arc along the tracks. -/
theorem elem_byInputs (c : Fin P.graph.coupons) (a : hP.byInputs.Arc)
    (p : Path (mapByInputs hP (hP.byInputs.couponBase c)) (mapByInputs hP (hP.byInputs.arcBase a)))
    {δ : Path.Homotopic.Quotient (P.map (P.graph.copy (.inr c)))
      (P.map (P.graph.copyPoint (.inl (hP.legEquiv false a)) (RibbonGraph.endPlace true)))}
    (h : .mk p = δ) :
    φ (FundamentalGroup.Concat.mk (((T c).trans p).trans (A (hP.legEquiv false a)).symm)) =
      quot φ ((σ c).trans δ) ((τ (hP.legEquiv false a)).trans
        (.mk (startPath (hP.legEquiv false a)))) := by
  subst h
  have key : ∀ {y z : X} {A : Path x y} {B : Path x z} {α : Path.Homotopic.Quotient x y}
      {β : Path.Homotopic.Quotient x z} (p : Path y z), .mk A = α → .mk B = β →
      Path.Homotopic.Quotient.mk ((A.trans p).trans B.symm) = (α.trans (.mk p)).trans β.symm := by
    rintro y z A B _ _ p rfl rfl
    rfl
  exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (key p (hT c) (hA (hP.legEquiv false a)))

/-- The path from the place of a leg on a coupon to the start of the arc. -/
theorem exists_startPath (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (P.graph.legs c top).length) {r : Fin P.graph.arcs}
    (h : (P.graph.legs c top).get i = (r, !top)) :
    ∃ q : Path (P.map (P.graph.copyPoint (.inr c) (RibbonGraph.legPlace i top)))
        (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true))),
      (∀ s, q s = P.map (P.graph.copyPath (.inl r) (RibbonGraph.endPlace !top)
        (RibbonGraph.endPlace true) s)) ∧
      quot φ ((σ c).trans (((Path.Homotopic.Quotient.mk
          (P.graph.copyPath (.inr c) RibbonGraph.centre (RibbonGraph.legPlace i top))).map
            P.map).trans (.mk q))) ((τ r).trans (.mk (startPath r))) =
        quot φ (imageLeg (σ c) top i) (τ _) := by
  obtain ⟨rfl, he⟩ := Prod.ext_iff.1 h
  have he : ((P.graph.legs c top).get i).2 = !top := he
  have h₀ := P.graph.copyPoint_endPlace c top i
  have key : ∀ {a b c d w : ↥P.graph.supportᶜ} (hw : w = b) (p : Path a w) (u : Path b c)
      (s : Path c d) (v : Path b d), (Path.Homotopic.Quotient.mk u).trans (.mk s) = .mk v →
      ((Path.Homotopic.Quotient.mk (p.trans (u.cast hw rfl))).map P.map).trans
          (.mk (s.map P.map.continuous)) =
        ((Path.Homotopic.Quotient.mk p).map P.map).trans
          (.mk ((v.map P.map.continuous).cast (congrArg P.map hw) rfl)) := by
    rintro a b c d _ rfl p u s v h
    have hv : Path.Homotopic.Quotient.mk (v.map P.map.continuous) =
        (Path.Homotopic.Quotient.mk (u.map P.map.continuous)).trans
          (.mk (s.map P.map.continuous)) := by
      have h' := (Path.Homotopic.Quotient.eq.1 h).symm.map P.map
      rw [Path.map_trans] at h'
      exact Path.Homotopic.Quotient.eq.2 h'
    have hp : (Path.Homotopic.Quotient.mk (p.trans u)).map P.map =
        (Path.Homotopic.Quotient.mk (p.map P.map.continuous)).trans
          (.mk (u.map P.map.continuous)) :=
      congrArg Path.Homotopic.Quotient.mk (Path.map_trans p u P.map.continuous)
    refine Eq.trans ?_ (congrArg (Path.Homotopic.Quotient.trans _) hv.symm)
    exact (congrArg (Path.Homotopic.Quotient.trans · _) hp).trans
      (Path.Homotopic.Quotient.trans_assoc _ _ _)
  have hk := key h₀ (P.graph.copyPath (.inr c) RibbonGraph.centre (RibbonGraph.legPlace i top))
    (P.graph.copyPath (.inl _) (RibbonGraph.endPlace ((P.graph.legs c top).get i).2)
      RibbonGraph.centre)
    (P.graph.copyPath (.inl _) RibbonGraph.centre (RibbonGraph.endPlace true)) _
    (P.graph.mk_copyPath_trans _ _ _ _)
  refine ⟨((P.graph.copyPath (.inl _) (RibbonGraph.endPlace ((P.graph.legs c top).get i).2)
    (RibbonGraph.endPlace true)).map P.map.continuous).cast (congrArg P.map h₀) rfl, fun s => ?_,
    ?_⟩
  · rw [← he]
    rfl
  · rw [← hk, imageLeg, ← quot_trans φ _ _ (.mk (startPath ((P.graph.legs c top).get i).1)),
      Path.Homotopic.Quotient.trans_assoc]
    rfl

variable (σ) (U : Fin P.graph.arcs → C)

/-- The object of the bottom of a coupon is that of the row of its inputs. -/
def inputsIso (c : Fin P.graph.coupons) : systemObj φ S τ U (σ c) false ≅
    rowObj S (fun a : hP.byInputs.Arc => U (hP.legEquiv false a))
      (List.ofFn fun i : Fin (P.graph.legs c false).length =>
        (quot φ (imageLeg (σ c) false i) (τ _), ⟨c, i⟩)) :=
  rowIso S _ rfl fun i => eqToIso (by
    rw [hP.end_eq (List.get_mem (P.graph.legs c false) i)]
    rfl)

/-- The object of the top of a coupon is that of the row of its outputs. -/
def outputsIso (c : Fin P.graph.coupons) : systemObj φ S τ U (σ c) true ≅
    rowObj S (fun a => U (hP.legEquiv false a))
      (List.ofFn fun j : Fin (P.graph.legs c false).length =>
        (quot φ (imageLeg (σ c) true (j.cast (hP.2 c).1.symm)) (τ _),
          hP.byInputs.perm.symm ⟨c, j⟩)) :=
  rowIso S _ (hP.2 c).1 fun i => eqToIso (by
    rw [hP.end_eq (List.get_mem (P.graph.legs c true) i)]
    exact congrArg (fun r => (S.action.F _).obj (U r)) (hP.legEquiv_false_perm_symm c i).symm)

variable {σ U} (hU : ∀ r, S.grading.component (imageDegree φ (τ r)) (U r))
  (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true)

/-- The colouring of an upright graph, with its arcs named by the inputs, that has given colours and
morphisms along a system of tracks in the target. -/
def colouringByInputs : FieldTheoryResults.SurgeryHQFT.Colouring S φ hP.byInputs (mapByInputs hP) where
  arcTrack a := A (hP.legEquiv false a)
  couponTrack := T
  degree a := imageDegree φ (τ (hP.legEquiv false a))
  degree_eq := degree_byInputs hP hA φ
  colour a := U (hP.legEquiv false a)
  colour_mem a := hU (hP.legEquiv false a)
  inElem c i := quot φ (imageLeg (σ c) false i) (τ _)
  inElem_eq c i := by
    have h : (P.graph.legs c false).get i = (hP.legEquiv false ⟨c, i⟩, !false) :=
      Prod.ext rfl (hP.end_eq (List.get_mem (P.graph.legs c false) i))
    obtain ⟨q, hq, he⟩ := exists_startPath (τ := τ) (σ := σ) φ c false i h
    have hc : ∀ s, q s = P.map (P.graph.copyPoint (.inl (hP.legEquiv false ⟨c, i⟩))
        (RibbonGraph.endPlace true)) := fun s => by
      rw [hq, RibbonGraph.copyPath_eq]
      refine congrArg (fun a => P.map (P.graph.copyPoint _ a)) (Subtype.ext ?_)
      exact AffineMap.lineMap_same_apply _ _
    refine ⟨((P.graph.copyPath (.inr c) RibbonGraph.centre (RibbonGraph.legPlace i false)).map
      P.map.continuous).cast rfl ((hc 0).symm.trans q.source), fun s => ?_, ?_⟩
    · refine exists_mapByInputs hP _ (congrArg (P.graph.coupon c) ?_)
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace]
        ring
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace, level]
        ring
    · refine (elem_byInputs hP hA hT φ _ _ _ ?_).trans he
      exact (mk_trans_const _ q hc).symm
  outElem c j := quot φ (imageLeg (σ c) true (j.cast (hP.2 c).1.symm)) (τ _)
  outElem_eq c j := by
    have h : (P.graph.legs c true).get (j.cast (hP.2 c).1.symm) =
        (hP.legEquiv false (hP.perm.symm ⟨c, j⟩), !true) :=
      Prod.ext (hP.legEquiv_false_perm_symm c (j.cast (hP.2 c).1.symm)).symm
        (hP.end_eq (List.get_mem (P.graph.legs c true) _))
    obtain ⟨q, hq, he⟩ := exists_startPath (τ := τ) (σ := σ) φ c true (j.cast (hP.2 c).1.symm) h
    refine ⟨_, (P.graph.copyPath (.inr c) RibbonGraph.centre
      (RibbonGraph.legPlace (j.cast (hP.2 c).1.symm) true)).map P.map.continuous, q,
      fun s => ?_, fun s => ?_, ?_⟩
    · refine exists_mapByInputs hP _ (congrArg (P.graph.coupon c) ?_)
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace]
        have hl : (P.graph.legs c true).length = hP.byInputs.size c := (hP.2 c).1
        change (s : ℝ) * (FieldTheoryResults.SurgeryHQFT.portPlace (P.graph.legs c true).length (j : ℕ) 2⁻¹ -
          2⁻¹) + 2⁻¹ = _
        rw [hl]
        ring
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace, level]
        ring
    · obtain ⟨h', e⟩ := exists_mapByInputs hP (P.graph.copyPath (.inl _)
        (RibbonGraph.endPlace !true) (RibbonGraph.endPlace true) s) (congrArg (P.graph.arc _)
          (show _ = ((1 / 2 : ℝ), (s : ℝ), (1 : ℝ)) from Prod.ext (by
            simp [AffineMap.lineMap_apply, RibbonGraph.endPlace]) (Prod.ext (by
              simp [AffineMap.lineMap_apply, RibbonGraph.endPlace, level]) rfl)))
      exact ⟨h', (hq s).trans e⟩
    · refine (elem_byInputs hP hA hT φ _ _ _ ?_).trans he
      exact Path.Homotopic.Quotient.mk_trans _ _
  hom c := (inputsIso hP σ φ U c).inv ≫ m c ≫ (outputsIso hP σ φ U c).hom

variable (hF : P.IsFilling)

/-- A filling of an X-surface, with its arcs named by the inputs, that has given colours and
morphisms along a system of tracks in the target. -/
def toFilling : FieldTheoryResults.SurgeryHQFT.Filling S φ where
  bare := P.bare
  isEmpty₀ := hF.1
  graph := hF.2.byInputs
  map := mapByInputs hF.2
  map_basepoint p hp _ := P.map_basepoint _ (.inl (.inr ⟨p, hp, rfl⟩))
  colouring := colouringByInputs hF.2 hA hT φ hU m

end MappedGraph

end FurtherTheory.GraphHQFT
