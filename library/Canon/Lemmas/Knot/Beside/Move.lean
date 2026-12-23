/-
Frames moved by turns about the axis of projection and translations.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Lemmas.Knot.Beside.FrameFacts
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory

/-!
# Moved frames

A turn of space about the axis of projection followed by a translation carries a frame to a frame
of the same code, and a plane record to a plane record.  The track of such motions is a planar
isotopy.

## Main definitions and results

* `Diagram.PlaneDiagram.moved`, `Knot.Frame.move`: the moved diagram and frame.
* `Knot.Frame.isPlanarIsotopy_move`: the track of a path of motions.
* `BarNatan.OrientedTangleDiagram.IsPlaneRecord.move`: the moved frame keeps its plane record.
-/

open scoped Manifold ContDiff Topology
open Set Filter Diagram

noncomputable section

namespace Diagram

/-- A rotation of the plane, as a linear map. -/
def planeRotL (θ : ℝ) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := planeRot θ
      map_add' := fun x y => by ext i; fin_cases i <;> simp [planeRot] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [planeRot] <;> ring }

theorem planeRotL_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : planeRotL θ x = planeRot θ x := rfl

theorem planeRotL_injective (θ : ℝ) : Function.Injective (planeRotL θ) :=
  (planeRotDiffeo θ).injective

theorem planeDet_planeRot (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planeDet (planeRot θ x) (planeRot θ y) = planeDet x y := by
  simp only [planeRot, planeDet]
  simp
  linear_combination (x 0 * y 1 - x 1 * y 0) * Real.sin_sq_add_cos_sq θ

namespace PlaneDiagram

variable {n : ℕ} (D : PlaneDiagram n) (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2))

theorem deriv_planeRot_add (i : Fin n) (t : ℝ) :
    deriv (fun s => planeRot θ (D i s) + w) t = planeRot θ (deriv (D i) t) :=
  (((planeRotL θ).hasFDerivAt.comp_hasDerivAt t
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt).add_const w).deriv

theorem planeRot_add_eq_iff {x y : EuclideanSpace ℝ (Fin 2)} : 
    planeRot θ x + w = planeRot θ y + w ↔ x = y :=
  ⟨fun h => planeRotL_injective θ (add_right_cancel h), fun h => h ▸ rfl⟩

/-- A diagram rotated and translated. -/
def moved : PlaneDiagram n where
  toFun i t := planeRot θ (D i t) + w
  contDiff' i := (((planeRotL θ).contDiff.comp (D.contDiff i)).add contDiff_const)
  periodic' i t := by simp only [D.periodic i t]
  deriv_ne_zero' i t := by
    rw [deriv_planeRot_add]
    exact fun h => D.deriv_ne_zero i t
      (planeRotL_injective θ (h.trans (map_zero (planeRotL θ)).symm))
  transversal' i j s t e hne := by
    have h := (D.transversal ((planeRot_add_eq_iff θ w).1 e) hne).map'
      (planeRotL θ).toLinearMap (LinearMap.ker_eq_bot.2 (planeRotL_injective θ))
    rw [deriv_planeRot_add, deriv_planeRot_add]
    have he : (![planeRot θ (deriv (D i) s), planeRot θ (deriv (D j) t)] : Fin 2 →
      (EuclideanSpace ℝ (Fin 2))) =
        (planeRotL θ).toLinearMap ∘ ![deriv (D i) s, deriv (D j) t] := by
      ext k
      fin_cases k <;> rfl
    rw [he]
    exact h
  no_triple' i j k s t u e e' :=
    D.no_triple ((planeRot_add_eq_iff θ w).1 e) ((planeRot_add_eq_iff θ w).1 e')
  IsOver := D.IsOver
  isOver_periodic' := D.isOver_periodic
  isOver_crossing' i s ho := by
    obtain ⟨j, t, e, hne⟩ := D.isOver_crossing ho
    exact ⟨j, t, by rw [e], hne⟩
  isOver_xor' i j s t e hne := D.isOver_xor ((planeRot_add_eq_iff θ w).1 e) hne

@[simp] theorem moved_apply (i : Fin n) (t : ℝ) : D.moved θ w i t = planeRot θ (D i t) + w := rfl

@[simp] theorem isOver_moved : (D.moved θ w).IsOver = D.IsOver := rfl

theorem deriv_moved (i : Fin n) (t : ℝ) :
    deriv (D.moved θ w i) t = planeRot θ (deriv (D i) t) := deriv_planeRot_add D θ w i t

theorem crossings_moved :
    (D.moved θ w).crossings = (fun x => planeRot θ x + w) '' D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, e, e', hne⟩
    exact ⟨D i s, ⟨i, j, s, t, rfl, (planeRot_add_eq_iff θ w).1 (e'.trans e.symm), hne⟩, e⟩
  · rintro ⟨x, ⟨i, j, s, t, e, e', hne⟩, rfl⟩
    exact ⟨i, j, s, t, by rw [moved_apply, e], by rw [moved_apply, e'], hne⟩

theorem moved_mem_crossings_iff (i : Fin n) (t : ℝ) :
    D.moved θ w i t ∈ (D.moved θ w).crossings ↔ D i t ∈ D.crossings := by
  rw [crossings_moved, moved_apply]
  exact ⟨fun ⟨x, hx, e⟩ => (planeRot_add_eq_iff θ w).1 e ▸ hx, fun h => ⟨_, h, rfl⟩⟩

end PlaneDiagram

end Diagram

namespace Knot

open Lasagna.GlTwo (turn)

/-- A turn about the axis of projection, followed by a translation. -/
def spaceMove (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := turn θ x + v

theorem vertProj_spaceMove (θ : ℝ) (v x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (spaceMove θ v x) = planeRot θ (vertProj x) + vertProj v := by
  ext i
  fin_cases i <;> simp [spaceMove, turn, vertProj, planeRot]

theorem spaceMove_apply_two (θ : ℝ) (v x : EuclideanSpace ℝ (Fin 3)) :
    spaceMove θ v x 2 = x 2 + v 2 := by
  simp [spaceMove, turn]

theorem spaceMove_injective (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (spaceMove θ v) := by
  intro x y h
  have h2 := congrArg (· 2) h
  simp only [spaceMove_apply_two, add_left_inj] at h2
  have hp := (PlaneDiagram.planeRot_add_eq_iff θ (vertProj v)).1
    (by rw [← vertProj_spaceMove, ← vertProj_spaceMove, h] : planeRot θ (vertProj x) + vertProj v =
      planeRot θ (vertProj y) + vertProj v)
  ext i
  fin_cases i
  · simpa [vertProj] using congrArg (· 0) hp
  · simpa [vertProj] using congrArg (· 1) hp
  · exact h2

/-- Motions depend smoothly on angle, vector and point. -/
theorem contDiff_spaceMove :
    ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) =>
      spaceMove p.1 p.2.1 p.2.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) =>
    p.2.2 i := fun i =>
    (contDiff_euclidean.1 (contDiff_snd.comp contDiff_snd)) i
  have hc : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) =>
    Real.cos p.1 :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) =>
    Real.sin p.1 :=
    Real.contDiff_sin.comp contDiff_fst
  refine ContDiff.add ?_ (contDiff_fst.comp contDiff_snd)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc.mul (h 0)).sub (hs.mul (h 1))
  · exact (hs.mul (h 0)).add (hc.mul (h 1))
  · exact h 2

/-- A turn about the axis of projection, as a linear map. -/
def turnL (θ : ℝ) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := turn θ
      map_add' := fun x y => by ext i; fin_cases i <;> simp [turn] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [turn] <;> ring }

theorem deriv_spaceMove_comp_ne_zero {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin n) (t : ℝ) : deriv (fun s => spaceMove θ v (L i s)) t ≠ 0 := by
  have hL : HasDerivAt (L i) (deriv (L i) t) t :=
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  have hd : HasDerivAt (fun s => turnL θ (L i s) + v) (turnL θ (deriv (L i) t)) t :=
    (HasFDerivAt.comp_hasDerivAt t (turnL θ).hasFDerivAt hL).add_const v
  intro h
  refine L.deriv_ne_zero i t (spaceMove_injective θ 0 ?_)
  show turnL θ (deriv (L i) t) + 0 = turnL θ 0 + 0
  rw [map_zero, ← hd.deriv]
  exact congrArg (· + (0 : EuclideanSpace ℝ (Fin 3))) h

/-- The image of a link under a motion. -/
def Link.move {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (fun i t => spaceMove θ v (L i t))
    (fun i => contDiff_spaceMove.comp (f := fun t : ℝ => (θ, v, L i t))
      (contDiff_const.prodMk (contDiff_const.prodMk (L.contDiff i))))
    (fun i t => congrArg (spaceMove θ v) (L.periodic i t))
    (deriv_spaceMove_comp_ne_zero L θ v)
    (fun _ _ _ _ e => L.injective (spaceMove_injective θ v e))

theorem Link.move_apply {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    n) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : ℝ) :
    L.move θ v i t = spaceMove θ v (L i t) := rfl

theorem Link.carrier_move {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (L.move θ v).carrier = spaceMove θ v '' L.carrier := by
  ext x
  simp [Link.carrier, Link.move_apply]

namespace Frame

variable {X : Σ P : PD, P.Orientation} (F : Frame X) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3))

theorem isProjectionOf_move :
    (F.diagram.moved θ (vertProj v)).IsProjectionOf (F.link.move θ v) := by
  refine ⟨fun i t => ?_, fun i j s t e hne => ?_⟩
  · rw [Link.move_apply, vertProj_spaceMove, PlaneDiagram.moved_apply, F.isProjectionOf.1]
  · rw [Link.move_apply, Link.move_apply, spaceMove_apply_two, spaceMove_apply_two,
      add_lt_add_iff_right]
    exact F.isProjectionOf.2 i j s t ((PlaneDiagram.planeRot_add_eq_iff θ _).1 e) hne

/-- A marked diagram stays marked when moved. -/
theorem isMarking_moved (w : EuclideanSpace ℝ (Fin 2)) :
    X.1.IsMarking X.2 (F.diagram.moved θ w) F.comp F.par := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := F.isMarking
  have hinj : Function.Injective fun x => planeRot θ x + w := fun x y =>
    (PlaneDiagram.planeRot_add_eq_iff θ w).1
  refine ⟨h1, fun c => ⟨by simp only [PlaneDiagram.moved_apply, (h2 c).1], (h2 c).2⟩, h3,
    fun c => ?_, ?_, fun d hd => ?_, h7.trans (Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      forall_congr' fun t => not_congr (F.diagram.moved_mem_crossings_iff θ w i t).symm))⟩
  · rw [PlaneDiagram.deriv_moved, PlaneDiagram.deriv_moved, planeDet_planeRot]
    exact h4 c
  · rw [PlaneDiagram.crossings_moved]
    exact (hinj.injOn.bijOn_image (s := F.diagram.crossings)).comp h5
  · obtain ⟨δ, hδ, hs, hfree⟩ := h6 d hd
    exact ⟨δ, hδ, hs, fun r hr => mt (F.diagram.moved_mem_crossings_iff θ w _ _).1 (hfree r hr)⟩

/-- The frame moved by a turn and a translation. -/
@[simps n link diagram comp par]
def move : Frame X where
  n := F.n
  link := F.link.move θ v
  diagram := F.diagram.moved θ (vertProj v)
  isProjectionOf := F.isProjectionOf_move θ v
  comp := F.comp
  par := F.par
  isMarking := F.isMarking_moved θ (vertProj v)
  loop := F.loop.trans (Equiv.subtypeEquivRight fun i => forall_congr' fun t =>
    not_congr (F.diagram.moved_mem_crossings_iff θ (vertProj v) i t).symm)

theorem move_loop (j : Fin X.1.loops) : ((F.move θ v).loop j).1 = (F.loop j).1 := rfl

/-- A path of motions keeps every dart. -/
theorem carriesDart_move_iff {a : ℝ → ℝ} {b : ℝ → (EuclideanSpace ℝ (Fin 3))}
    (d d' : X.1.Dart) :
    CarriesDart F (F.move θ v) (fun t => F.link.move (a t) (b t)) (Equiv.refl _) d d' ↔
      d' = d := by
  rw [← carriesDart_still_iff F F (Φ := fun _ => F.link) (e := Equiv.refl _)
    (fun _ _ i r => (F.isProjectionOf.1 i r).symm) (fun _ => rfl) (fun _ => rfl) d d']
  have hv : ∀ t i r j r', vertProj (F.link.move (a t) (b t) i r) =
      vertProj (F.link.move (a t) (b t) j r') ↔ vertProj (F.link i r) = vertProj (F.link j r') :=
    fun t i r j r' => by
      simp only [Link.move_apply, vertProj_spaceMove, PlaneDiagram.planeRot_add_eq_iff]
  simp only [CarriesDart, move_comp, move_par, hv]
  rfl

/-- The track of a path of motions from the identity is a planar isotopy to the moved frame. -/
theorem isPlanarIsotopy_move {a : ℝ → ℝ} {b : ℝ → (EuclideanSpace ℝ (Fin 3))} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha1 : a 1 = θ) (hb1 : b 1 = v)
    (I : LinkCobordism F.link (F.move θ v).link)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ I.carrier ↔
      x ∈ spaceMove (a t) (b t) '' F.link.carrier) :
    IsPlanarIsotopy F (F.move θ v) I := by
  refine ⟨fun t => F.link.move (a t) (b t), Equiv.refl _, ⟨fun i => ?_, ?_, fun i r => ?_,
    fun t ht x => ?_⟩, fun t _ => ⟨_, F.isProjectionOf_move (a t) (b t)⟩, fun d d' => ?_,
    fun j j' => ?_, fun j d' => ⟨False.elim, fun h => F.comp_ne_loopComponent d' j h⟩,
    fun d j' => ⟨False.elim, fun h => F.comp_ne_loopComponent d j' h.symm⟩⟩
  · exact contDiff_spaceMove.comp (f := fun p : ℝ × ℝ => (a p.1, b p.1, F.link i p.2))
      ((ha.comp contDiff_fst).prodMk
        ((hb.comp contDiff_fst).prodMk ((F.link.contDiff i).comp contDiff_snd)))
  · refine Link.ext fun i r => ?_
    show spaceMove (a 0) (b 0) (F.link i r) = _
    rw [ha0, hb0]
    ext k
    fin_cases k <;> simp [spaceMove, turn]
  · show spaceMove (a 1) (b 1) (F.link i r) = spaceMove θ v (F.link i r)
    rw [ha1, hb1]
  · rw [hI t ht x, Link.carrier_move]
  · rw [carriesDart_move_iff F θ v]
    exact eq_comm
  · constructor
    · rintro rfl
      rfl
    · intro h
      exact (F.loop.injective (Subtype.ext h)).symm

end Frame

end Knot

namespace BarNatan.OrientedTangleDiagram

open Bornology

variable {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}

/-- A rotation and a translation of the plane, as a homeomorphism. -/
def planeMoveHomeo (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : (EuclideanSpace ℝ (Fin 2)) ≃ₜ
    (EuclideanSpace ℝ (Fin 2)) :=
  (planeRotDiffeo θ).toHomeomorph.trans (Homeomorph.addRight w)

theorem planeMoveHomeo_apply (θ : ℝ) (w x : EuclideanSpace ℝ (Fin 2)) : planeMoveHomeo θ w x =
    planeRot θ x + w := rfl

theorem leftOf_planeRot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Knot.Frame.leftOf (planeRot θ x) = planeRot θ (Knot.Frame.leftOf x) := by
  ext i
  fin_cases i <;> simp [Knot.Frame.leftOf, planeRot] <;> ring

/-- A moved frame keeps its plane records. -/
theorem IsPlaneRecord.move (h : X.IsPlaneRecord F) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    X.IsPlaneRecord (F.move θ v) := by
  obtain ⟨C, hinj, hcomp, hcov, hb, hd, hl⟩ := h
  set g := planeMoveHomeo θ (vertProj v) with hg
  have hK : (⋃ i, range ((F.move θ v).diagram i)) = g '' ⋃ i, range (F.diagram i) := by
    rw [image_iUnion]
    exact iUnion_congr fun i => by rw [← range_comp]; rfl
  have hKc : (g '' ⋃ i, range (F.diagram i))ᶜ = g '' (⋃ i, range (F.diagram i))ᶜ :=
    (g.image_compl _).symm
  have hsmul : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)), planeRot θ (c • x) = c • planeRot θ x :=
    fun c x =>
    map_smul (planeRotL θ) c x
  have hadd : ∀ x y : EuclideanSpace ℝ (Fin 2), planeRot θ (x + y) = planeRot θ x + planeRot θ y :=
    map_add (planeRotL θ)
  have hsub : ∀ x y : EuclideanSpace ℝ (Fin 2), planeRot θ (x - y) = planeRot θ x - planeRot θ y :=
    map_sub (planeRotL θ)
  refine ⟨fun r => g '' C r, fun r r' e => hinj (g.injective.image_injective e), fun r => ?_,
    ?_, ?_, fun c p => ?_, fun l t => ?_⟩
  · obtain ⟨q, hq, hC⟩ := hcomp r
    refine ⟨g q, ?_, ?_⟩
    · rw [hK, g.injective.mem_set_image]; exact hq
    · show g '' C r = _
      rw [hC, hK, hKc, g.image_connectedComponentIn hq]
  · rw [hK, hKc, ← image_iUnion]
    exact image_mono hcov
  · intro hbd
    refine hb ?_
    have h := (hbd.isCompact_closure.image g.symm.continuous).isBounded
    refine h.subset fun x hx => ⟨g x, subset_closure ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩
  · filter_upwards [hd c p] with r hr
    filter_upwards [hr] with ε hε
    refine ⟨_, hε, ?_⟩
    simp only [g, planeMoveHomeo_apply, Knot.Frame.move_diagram, Knot.Frame.move_comp,
      Knot.Frame.move_par, PlaneDiagram.moved_apply, PlaneDiagram.deriv_moved, ← hsmul,
      leftOf_planeRot, hsub]
    abel
  · obtain ⟨hev, r, hr, hsides, hclo⟩ := hl l t
    refine ⟨?_, r, hr, hsides, ?_⟩
    · filter_upwards [hev] with ε hε
      refine ⟨_, hε, ?_⟩
      show planeRot θ (_ + ε • _) + vertProj v =
        F.diagram.moved θ (vertProj v) (F.loop l).1 t +
          ε • Knot.Frame.leftOf (deriv (F.diagram.moved θ (vertProj v) (F.loop l).1) t)
      simp only [PlaneDiagram.moved_apply, PlaneDiagram.deriv_moved, leftOf_planeRot, hadd, hsmul]
      abel
    · rw [← g.image_closure]
      exact ⟨_, hclo, rfl⟩

end BarNatan.OrientedTangleDiagram

end
