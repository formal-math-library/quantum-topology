/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingImage
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfInputs

/-!
# Fillings as coloured graphs

A ribbon graph whose arcs are named by the inputs of the coupons is an upright ribbon graph, and a
colouring of it given by tracks gives colours and morphisms along a system of tracks.  So a filling
in the sense of `FieldTheoryResults.SurgeryHQFT.Filling`, whose graph misses the closed components of the
manifold, is a coloured graph.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.ofFilling`: a filling as a coloured graph.

* `FurtherTheory.GraphHQFT.MappedGraph.graphImageOfFilling`: with the arcs named by the inputs
  again, and with its own tracks, its graph is the one from the beginning.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (LiesAlong portPlace)

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : FieldTheoryResults.SurgeryHQFT.RibbonGraph W)

theorem isUpright_ofInputs : (ofInputs Γ).IsUpright := by
  refine ⟨fun r e => ?_, fun c => ⟨?_, ?_⟩⟩
  · cases e with
    | true => exact ⟨_, mem_legsOfInputs_false.2 ⟨rfl, rfl⟩⟩
    | false => exact ⟨_, mem_legsOfInputs_true.2 ⟨rfl, rfl⟩⟩
  · exact (length_legsOfInputs c true).trans (length_legsOfInputs c false).symm
  · exact (Γ.size_pos c).trans_eq (length_legsOfInputs c false).symm

theorem legEquiv_ofInputs_false
    (a : (c : Fin Γ.coupons) × Fin ((ofInputs Γ).legs c false).length) :
    finSigmaFinEquiv.symm ((isUpright_ofInputs Γ).legEquiv false a) =
      (⟨a.1, a.2.cast (length_legsOfInputs a.1 false)⟩ : Γ.Arc) :=
  (congrArg (fun l => finSigmaFinEquiv.symm l.1) (get_legsOfInputs_false a.1 a.2)).trans
    (finSigmaFinEquiv.symm_apply_apply _)

theorem legEquiv_ofInputs_true
    (a : (c : Fin Γ.coupons) × Fin ((ofInputs Γ).legs c true).length) :
    finSigmaFinEquiv.symm ((isUpright_ofInputs Γ).legEquiv true a) =
      Γ.perm.symm ⟨a.1, a.2.cast (length_legsOfInputs a.1 true)⟩ :=
  (congrArg (fun l => finSigmaFinEquiv.symm l.1) (get_legsOfInputs_true a.1 a.2)).trans
    (finSigmaFinEquiv.symm_apply_apply _)

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The `G`-graph of a filling whose graph misses the closed components of the manifold. -/
def MappedGraph.ofFilling (P : FieldTheoryResults.SurgeryHQFT.Filling S φ) (hP : ∀ w ∈ P.graph.support,
    ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.bare.W)) : MappedGraph X x where
  space := P.bare.toCobordism
  graph := .ofInputs P.graph
  points := ∅
  point_mem _ h := h.elim
  existsUnique_point w hw h := (hP w (RibbonGraph.support_ofInputs P.graph ▸ hw) h).elim
  map := P.map.comp ⟨fun w => ⟨w, by rw [← RibbonGraph.support_ofInputs]; exact w.2⟩, by fun_prop⟩
  map_basepoint := by
    rintro ⟨p, hp'⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp)
    · exact (P.isEmpty₀.false m).elim
    · exact P.map_basepoint m hm _
    · exact hp.elim
  mapClass := _
  mk_map := rfl

namespace MappedGraph

variable (P : FieldTheoryResults.SurgeryHQFT.Filling S φ) (hP : ∀ w ∈ P.graph.support,
    ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.bare.W))

theorem isFilling_ofFilling : (ofFilling P hP).IsFilling :=
  ⟨P.isEmpty₀, RibbonGraph.isUpright_ofInputs P.graph⟩

/-- The track of an arc, in the target, to its start. -/
def startTrack (r : Fin (ofFilling P hP).graph.arcs) :
    Path x ((ofFilling P hP).map
      ((ofFilling P hP).graph.copyPoint (.inl r) (RibbonGraph.endPlace true))) :=
  P.colouring.arcTrack (finSigmaFinEquiv.symm r)

/-- The track of an arc, in the target, to its middle. -/
def arcClass (r : Fin (ofFilling P hP).graph.arcs) :
    Path.Homotopic.Quotient x ((ofFilling P hP).map ((ofFilling P hP).graph.copy (.inl r))) :=
  (Path.Homotopic.Quotient.mk (startTrack P hP r)).trans (.symm (.mk (startPath r)))

theorem mk_startTrack (r : Fin (ofFilling P hP).graph.arcs) :
    .mk (startTrack P hP r) = (arcClass P hP r).trans (.mk (startPath r)) := by
  rw [arcClass, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The track of a coupon, in the target. -/
def couponTrack (c : Fin (ofFilling P hP).graph.coupons) :
    Path x ((ofFilling P hP).map ((ofFilling P hP).graph.copy (.inr c))) :=
  P.colouring.couponTrack c

theorem eq_of_liesAlong {W : Type} [TopologicalSpace W] {Ω : Set W} {g : C(↥Ωᶜ, X)} {γ : ℝ → W}
    {a b : X} {p q : Path a b} (hp : LiesAlong g γ p) (hq : LiesAlong g γ q) : p = q :=
  Path.ext (funext fun s => by
    obtain ⟨h, e⟩ := hp s
    obtain ⟨h', e'⟩ := hq s
    rw [e, e'])

theorem imageDegree_arcClass (r : Fin (ofFilling P hP).graph.arcs) :
    imageDegree φ (arcClass P hP r) = P.colouring.degree (finSigmaFinEquiv.symm r) := by
  obtain ⟨y, p, l, hp, hl, h⟩ := P.colouring.degree_eq (finSigmaFinEquiv.symm r)
  have hy : y = (ofFilling P hP).map ((ofFilling P hP).graph.copy (.inl r)) := by
    obtain ⟨h₁, e⟩ := hp 1
    rw [← p.target, e]
    refine congrArg P.map (Subtype.ext ?_)
    simp only [RibbonGraph.copyPoint, RibbonGraph.centre, RibbonGraph.thick, Sum.elim_inl]
    norm_num
    rfl
  subst hy
  obtain rfl : p = (startPath r).symm := by
    refine eq_of_liesAlong hp fun s => ⟨(hp s).1, congrArg P.map (Subtype.ext ?_)⟩
    change P.graph.arc _ _ = P.graph.arc _ _
    simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.endPlace, level]
    ring_nf
  obtain rfl : l = ((ofFilling P hP).graph.meridian r).map (ofFilling P hP).map.continuous :=
    eq_of_liesAlong hl fun s => ⟨(hl s).1, rfl⟩
  rw [← h, imageDegree, ← quot_trans φ _ _ (.mk (startPath r)), ← mk_startTrack]
  exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (congrArg (Path.Homotopic.Quotient.trans · _)
      (mk_trans_loop (mk_startTrack P hP r)
        (((ofFilling P hP).graph.meridian r).map (ofFilling P hP).map.continuous)).symm)

/-- The element from the track of a coupon to that of an arc on one of its bases. -/
theorem quot_imageLeg_eq (c : Fin (ofFilling P hP).graph.coupons) (top : Bool)
    (i : Fin ((ofFilling P hP).graph.legs c top).length) {r : Fin (ofFilling P hP).graph.arcs}
    (h : ((ofFilling P hP).graph.legs c top).get i = (r, !top)) :
    ∃ q : Path ((ofFilling P hP).map ((ofFilling P hP).graph.copyPoint (.inr c)
          (RibbonGraph.legPlace i top)))
        ((ofFilling P hP).map
          ((ofFilling P hP).graph.copyPoint (.inl r) (RibbonGraph.endPlace true))),
      (∀ s, q s = (ofFilling P hP).map ((ofFilling P hP).graph.copyPath (.inl r)
        (RibbonGraph.endPlace !top) (RibbonGraph.endPlace true) s)) ∧
      quot φ (imageLeg (.mk (couponTrack P hP c)) top i) (arcClass P hP _) =
        φ (FundamentalGroup.Concat.mk (((couponTrack P hP c).trans
          ((((ofFilling P hP).graph.copyPath (.inr c) RibbonGraph.centre
            (RibbonGraph.legPlace i top)).map (ofFilling P hP).map.continuous).trans q)).trans
              (startTrack P hP r).symm)) := by
  obtain ⟨q, hq, he⟩ := exists_startPath (τ := arcClass P hP)
    (σ := fun c => .mk (couponTrack P hP c)) φ c top i h
  refine ⟨q, hq, he.symm.trans ?_⟩
  rw [← mk_startTrack]
  rfl

theorem lineMap_legPlace {n : ℕ} (i : Fin n) (top : Bool) (s : ℝ) :
    AffineMap.lineMap (RibbonGraph.centre : ℝ × ℝ) (RibbonGraph.legPlace i top : ℝ × ℝ) s =
      ((1 - s) / 2 + s * portPlace n i (1 / 2), (1 - s) / 2 + s * level top) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace, vsub_eq_sub,
      vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> ring

theorem mk_couponTrack_trans (c : Fin P.graph.coupons) {a : P.graph.Arc}
    {r : Fin (ofFilling P hP).graph.arcs} (hr : finSigmaFinEquiv.symm r = a)
    {p : Path (P.map (P.graph.couponBase c)) (P.map (P.graph.arcBase a))}
    {p' : Path ((ofFilling P hP).map ((ofFilling P hP).graph.copy (.inr c))) ((ofFilling P hP).map
      ((ofFilling P hP).graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
    (h : ∀ s, p' s = p s) :
    FundamentalGroup.Concat.mk
        (((couponTrack P hP c).trans p').trans (startTrack P hP r).symm) =
      .mk (((P.colouring.couponTrack c).trans p).trans (P.colouring.arcTrack a).symm) := by
  subst hr
  obtain rfl : p' = p := Path.ext (funext h)
  rfl

theorem quot_imageLeg_false (c : Fin P.graph.coupons)
    (i : Fin ((ofFilling P hP).graph.legs c false).length) :
    quot φ (imageLeg (.mk (couponTrack P hP c)) false i) (arcClass P hP _) =
      P.colouring.inElem c (i.cast (RibbonGraph.length_legsOfInputs c false)) := by
  obtain ⟨q, hq, he⟩ := quot_imageLeg_eq P hP c false i (RibbonGraph.get_legsOfInputs_false c i)
  obtain ⟨p, hp, h⟩ := P.colouring.inElem_eq c (i.cast (RibbonGraph.length_legsOfInputs c false))
  have hc : ∀ s, q s = (ofFilling P hP).map ((ofFilling P hP).graph.copyPoint _
      (RibbonGraph.endPlace true)) := fun s => by
    rw [hq, RibbonGraph.copyPath_eq]
    refine congrArg (fun a => (ofFilling P hP).map ((ofFilling P hP).graph.copyPoint _ a))
      (Subtype.ext ?_)
    exact AffineMap.lineMap_same_apply _ _
  rw [he, ← h]
  refine congrArg φ ?_
  refine Eq.trans (congrArg (fun t => MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.trans (.mk (couponTrack P hP c)) t)
      (.mk (startTrack P hP _).symm)))) (mk_trans_const _ q hc)) ?_
  refine mk_couponTrack_trans P hP c (finSigmaFinEquiv.symm_apply_apply _) fun s => ?_
  obtain ⟨h', e⟩ := hp s
  rw [e]
  refine congrArg P.map (Subtype.ext (congrArg (P.graph.coupon c) ?_))
  have hs := lineMap_legPlace i false s
  refine Prod.ext ((congrArg Prod.fst hs).trans ?_) (Prod.ext ((congrArg Prod.snd hs).trans ?_) rfl)
  · exact congrArg (fun n => (1 - (s : ℝ)) / 2 + s * portPlace n i (1 / 2))
      (RibbonGraph.length_legsOfInputs c false)
  · simp [level]

theorem quot_imageLeg_true (c : Fin P.graph.coupons)
    (i : Fin ((ofFilling P hP).graph.legs c true).length) :
    quot φ (imageLeg (.mk (couponTrack P hP c)) true i) (arcClass P hP _) =
      P.colouring.outElem c (i.cast (RibbonGraph.length_legsOfInputs c true)) := by
  obtain ⟨q, hq, he⟩ := quot_imageLeg_eq P hP c true i (RibbonGraph.get_legsOfInputs_true c i)
  obtain ⟨y, p, p', hp, hp', h⟩ :=
    P.colouring.outElem_eq c (i.cast (RibbonGraph.length_legsOfInputs c true))
  rw [he, ← h]
  refine congrArg φ (mk_couponTrack_trans P hP c (finSigmaFinEquiv.symm_apply_apply _) fun s => ?_)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · obtain ⟨h', e⟩ := hp ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, ‹_›⟩⟩
    rw [e]
    refine congrArg P.map (Subtype.ext (congrArg (P.graph.coupon c) ?_))
    have hs := lineMap_legPlace i true (2 * s)
    refine Prod.ext ((congrArg Prod.fst hs).trans ?_)
      (Prod.ext ((congrArg Prod.snd hs).trans ?_) rfl)
    · exact congrArg (fun n => (1 - (2 * s : ℝ)) / 2 + (2 * s) * portPlace n i (1 / 2))
        (RibbonGraph.length_legsOfInputs c true)
    · simp [level]
      ring
  · obtain ⟨h', e⟩ := hp' ⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 ‹_›).le, s.2.2⟩⟩
    rw [e, hq]
    refine congrArg P.map (Subtype.ext ((congrArg (fun a => P.graph.arc a _)
      (finSigmaFinEquiv.symm_apply_apply _)).trans (congrArg (P.graph.arc _) ?_)))
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp [AffineMap.lineMap_apply, RibbonGraph.endPlace, level]

/-- The colour of an arc along its track. -/
def arcColour (r : Fin (ofFilling P hP).graph.arcs) : C :=
  P.colouring.colour (finSigmaFinEquiv.symm r)

theorem arcColour_mem (r : Fin (ofFilling P hP).graph.arcs) :
    S.grading.component (imageDegree φ (arcClass P hP r)) (arcColour P hP r) := by
  rw [imageDegree_arcClass]
  exact P.colouring.colour_mem _

variable [RightRigidCategory C]

omit [Preadditive C] [Linear k C] in
theorem signed_congr {S : GroupAction G C} {ε : Bool} {g g' : G} {Y Y' : C} (hε : ε = true)
    (hg : g = g') (hY : Y = Y') : signed ε ((S.F g).obj Y) = (S.F g').obj Y' := by
  subst hε hg hY
  rfl

theorem systemObj_false_eq (c : Fin P.graph.coupons) :
    systemObj φ S (arcClass P hP) (arcColour P hP) (.mk (couponTrack P hP c)) false =
      rowObj S P.colouring.colour (P.colouring.inputs c) :=
  (rowIso_eqToIso S P.colouring.colour (RibbonGraph.length_legsOfInputs c false)
    (l := fun i => (P.colouring.inElem c i, ⟨c, i⟩)) fun i =>
      have hg := RibbonGraph.get_legsOfInputs_false c i
      signed_congr (congrArg (fun l => l.2 != false) hg) (quot_imageLeg_false P hP c i)
        (congrArg P.colouring.colour ((congrArg (fun l => finSigmaFinEquiv.symm l.1) hg).trans
          (finSigmaFinEquiv.symm_apply_apply _)))).choose

theorem systemObj_true_eq (c : Fin P.graph.coupons) :
    systemObj φ S (arcClass P hP) (arcColour P hP) (.mk (couponTrack P hP c)) true =
      rowObj S P.colouring.colour (P.colouring.outputs c) :=
  (rowIso_eqToIso S P.colouring.colour (RibbonGraph.length_legsOfInputs c true)
    (l := fun i => (P.colouring.outElem c i, P.graph.perm.symm ⟨c, i⟩)) fun i =>
      have hg := RibbonGraph.get_legsOfInputs_true c i
      signed_congr (congrArg (fun l => l.2 != true) hg) (quot_imageLeg_true P hP c i)
        (congrArg P.colouring.colour ((congrArg (fun l => finSigmaFinEquiv.symm l.1) hg).trans
          (finSigmaFinEquiv.symm_apply_apply _)))).choose

/-- The morphism of a coupon along its track. -/
def couponHom (c : Fin P.graph.coupons) :
    systemObj φ S (arcClass P hP) (arcColour P hP) (.mk (couponTrack P hP c)) false ⟶
      systemObj φ S (arcClass P hP) (arcColour P hP) (.mk (couponTrack P hP c)) true :=
  eqToHom (systemObj_false_eq P hP c) ≫ P.colouring.hom c ≫
    eqToHom (systemObj_true_eq P hP c).symm

/-- With the arcs named by the inputs again, and with its own tracks, the graph of a filling is
the one from the beginning. -/
def graphImageOfFilling :
    (toFilling (mk_startTrack P hP) (fun _ => rfl) φ (arcColour_mem P hP) (couponHom P hP)
      (isFilling_ofFilling P hP)).GraphImage P id where
  index c := c
  index_injective := Function.injective_id
  size_eq c := RibbonGraph.length_legsOfInputs (Γ := P.graph) c false
  perm_eq a := by
    have h := RibbonGraph.isUpright_ofInputs P.graph
    obtain ⟨⟨c, i⟩, rfl⟩ := h.perm.symm.surjective a
    obtain ⟨i, rfl⟩ : ∃ i' : Fin ((RibbonGraph.ofInputs P.graph).legs c true).length,
        i'.cast (h.2 c).1 = i := ⟨i.cast (h.2 c).1.symm, rfl⟩
    refine (congrArg P.graph.perm (RibbonGraph.legEquiv_ofInputs_false P.graph _).symm).trans ?_
    refine (congrArg (fun r => P.graph.perm (finSigmaFinEquiv.symm r))
      (h.legEquiv_false_perm_symm c i)).trans ?_
    refine (congrArg P.graph.perm (RibbonGraph.legEquiv_ofInputs_true P.graph ⟨c, i⟩)).trans ?_
    refine (P.graph.perm.apply_symm_apply _).trans ?_
    exact congrArg (fun b : (c : Fin P.graph.coupons) ×
        Fin ((RibbonGraph.ofInputs P.graph).legs c false).length =>
      (⟨b.1, b.2.cast (RibbonGraph.length_legsOfInputs b.1 false)⟩ : P.graph.Arc))
      (h.perm.apply_symm_apply ⟨c, i.cast (h.2 c).1⟩).symm
  coupon_eq _ _ _ := rfl
  arc_eq a p _ := congrArg (P.graph.arc · p) (RibbonGraph.legEquiv_ofInputs_false P.graph a).symm
  map_eq w h h' := rfl
  arcTrack_eq a s := by
    have key : ∀ b b' : P.graph.Arc, b = b' →
        P.colouring.arcTrack b s = P.colouring.arcTrack b' s := by
      rintro b _ rfl
      rfl
    exact key _ _ (RibbonGraph.legEquiv_ofInputs_false P.graph a).symm
  couponTrack_eq _ _ := rfl
  colour_eq a := congrArg P.colouring.colour (RibbonGraph.legEquiv_ofInputs_false P.graph a).symm
  hom_eq c := by
    have key : ∀ {A B A' B' D E : C} (f : A ⟶ B) (hA : A' = A) (hB : B = B') (i : A' ≅ D)
        (o : B' ≅ E) (_ : ∃ e, i = eqToIso e) (_ : ∃ e, o = eqToIso e), ∃ h h',
          f = eqToHom h ≫ (i.inv ≫ (eqToHom hA ≫ f ≫ eqToHom hB) ≫ o.hom) ≫ eqToHom h' := by
      rintro A B _ _ _ _ f rfl rfl _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, by simp⟩
    exact key (P.colouring.hom c) _ _ _ _ (rowIso_eqToIso ..) (rowIso_eqToIso ..)

end MappedGraph

/-- **A filling as a coloured graph**, if its graph misses the closed components of the manifold. -/
def ColouredMappedGraph.ofFilling [RightRigidCategory C] (P : FieldTheoryResults.SurgeryHQFT.Filling S φ)
    (hP : ∀ w ∈ P.graph.support,
      ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.bare.W)) :
        ColouredMappedGraph S φ :=
  ⟨.ofFilling P hP, .ofSystem φ S (MappedGraph.arcClass P hP) (MappedGraph.arcColour P hP)
    (MappedGraph.arcColour_mem P hP) (fun c => .mk (MappedGraph.couponTrack P hP c))
    (MappedGraph.couponHom P hP)⟩

end FurtherTheory.GraphHQFT
