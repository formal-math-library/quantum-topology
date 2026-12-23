import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.SharedLemmasB.Proofs.CobordismsWithEnds
import Canon.Lemmas.Links.Proofs.BarNatan.ArcCodeComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLoops

/-!
# Smoothings in the holes of a planar diagram

Smoothings placed into the holes of a planar diagram join its arcs to a smoothing of the big disc.
The library forms it in two ways: `BarNatan.ArcDiagram.smoothing` follows the curves of a wiring
diagram through the seams, and `Canon.ArcCode.fillSmoothing` glues the pairings of a code. The arcs
of the results are the same, and their circles correspond.

## Main results

* `Published.Links.HoleSmoothings.matching_eq`: the arcs are the same.
* `Published.Links.HoleSmoothings.circleEquiv`: the circles correspond.
-/

open Function Canon BarNatan.ArcDiagram SharedLemmasB.CobordismsWithEnds
open Published.Links.PlanarArcDiagram
open Canon.BarNatan (Step orbitSet)

namespace Published.Links.HoleSmoothings

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (O : ∀ i, BarNatan.Smoothing (k i))

/-- The marked points of a diagram with smoothings in its holes. -/
abbrev Place (k : Fin d → ℕ) (l : ℕ) : Type :=
  SubstEnd (Fin d) k l (fun _ => Fin 0) fun _ i => i.elim0

/-- The curves made of arcs of the diagram and of the smoothings, as classes of marked points. -/
abbrev curves : Setoid (Place k l) :=
  BarNatan.curveSetoid (substArc_involutive (wiring D) fun i => (O i).toArcDiagram)
    substSeam_involutive

/-- The smoothings in the other form. -/
abbrev others (i : Fin d) : Canon.BarNatan.Smoothing (k i) :=
  other (O i)

/-- A marked point of the diagram among all marked points. -/
def place (x : ArcCode.Point k l) : Place k l :=
  .inl (pointEquiv k l x)

/-- The marked point of the diagram at a marked point. -/
def point : Place k l → ArcCode.Point k l
  | .inl x => (pointEquiv k l).symm x
  | .inr ⟨i, .inl p⟩ => .inl ⟨i, p⟩
  | .inr ⟨_, .inr y⟩ => y.1.elim0

theorem point_place (x : ArcCode.Point k l) : point (place x) = x :=
  (pointEquiv k l).symm_apply_apply x

theorem curves_place_point (z : Place k l) : curves D O z (place (point z)) := by
  rcases z with x | ⟨i, p | y⟩
  · rw [point, place, Equiv.apply_symm_apply]
  · exact (curves D O).symm (BarNatan.curveSetoid_seam _ _ (.inr ⟨i, .inl p⟩ : Place k l))
  · exact y.1.elim0

/-- Two marked points lie on one curve in both forms or in none. -/
theorem curves_iff (x y : ArcCode.Point k l) : curves D O (place x) (place y) ↔
    Relation.EqvGen (Step [ArcCode.holePartner (others O), D.arc]) x y := by
  constructor
  · intro h
    have h1 := BarNatan.apply_eq_of_curveSetoid
      (substArc_involutive (wiring D) fun i => (O i).toArcDiagram) substSeam_involutive
      (fun z => (Quotient.mk (Relation.EqvGen.setoid
        (Step [ArcCode.holePartner (others O), D.arc])) (point z))) (fun z => ?_) (fun z => ?_) h
    · rw [point_place, point_place] at h1
      exact Quotient.exact h1
    · rcases z with z | ⟨i, p | y⟩
      · obtain ⟨x, rfl⟩ := (pointEquiv k l).surjective z
        refine Quotient.sound (.symm _ _ (.rel _ _ ⟨D.arc, by simp, ?_⟩))
        change _ = (pointEquiv k l).symm ((wiring D).pair _)
        rw [wiring_pair, Equiv.symm_apply_apply]
        exact congrArg D.arc ((pointEquiv k l).symm_apply_apply x)
      · exact Quotient.sound (.symm _ _ (.rel _ _
          ⟨ArcCode.holePartner (others O), by simp, rfl⟩))
      · exact y.1.elim0
    · rcases z with (q | ⟨i, p⟩) | ⟨i, p | y⟩
      · rfl
      · rfl
      · rfl
      · exact y.1.elim0
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨σ, hσ, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · rcases x with ⟨i, p⟩ | q
        · exact (curves D O).trans
            ((curves D O).symm (BarNatan.curveSetoid_seam _ _ (place (.inl ⟨i, p⟩))))
            ((curves D O).trans ((curves D O).symm (BarNatan.curveSetoid_arc _ _ _))
              ((curves D O).symm (BarNatan.curveSetoid_seam _ _
                (.inr ⟨i, .inl ((O i).pair p)⟩ : Place k l))))
        · exact (curves D O).refl _
      · have h1 := (curves D O).symm (BarNatan.curveSetoid_arc
          (substArc_involutive (wiring D) fun i => (O i).toArcDiagram) substSeam_involutive
          (place x))
        rw [place, place, ← wiring_pair]
        exact h1
    | refl x => exact (curves D O).refl _
    | symm x y _ ih => exact (curves D O).symm ih
    | trans x y z _ _ ih ih' => exact (curves D O).trans ih ih'

/-- The wiring diagram of a code is planar. -/
theorem isDrawable : (wiring D).IsDrawable :=
  (isPlanarPairing_iff (wiring_pair D)).1 D.isPlanar

/-- The arcs of the two smoothings of the big disc are the same. -/
theorem pair_eq (q : Fin l) : ((wiring D).smoothing O).pair q = D.rimEnd (others O) q := by
  have ha := substArc_involutive (wiring D) fun i => (O i).toArcDiagram
  have h1 := (curves_iff D O (.inr q) (.inr (D.rimEnd (others O) q))).2
    ((D.eqvGen_inr_iff (others O)).2 (.inr rfl))
  rcases BarNatan.eq_or_eq_through_of_curveSetoid ha substSeam_involutive
    (z := place (Sum.inr q)) (y := place (Sum.inr (D.rimEnd (others O) q))) rfl rfl h1 with h | h
  · exact absurd (Sum.inl_injective (Sum.inl_injective h)) (D.rimEnd_ne (others O) q)
  · refine ((isDrawable D).smoothing_pair O q).trans
      (Sum.inl_injective (Sum.inl_injective (Eq.trans ?_ h.symm)))
    exact (through_inl_inl (wiring D) O q).symm

/-- The arcs of the two smoothings of the big disc are the same, as planar matchings. -/
theorem matching_eq : (D.fillSmoothing (others O)).matching =
    (other ((wiring D).smoothing O)).matching := by
  refine PlanarMatching.ext (funext ?_)
  rintro (q | q)
  · exact q.elim0
  · exact congrArg Sum.inr (pair_eq D O q).symm

/-- The closed curves made of arcs of the diagram and of the smoothings are loops of the code. -/
theorem exists_loop (γ : (wiring D).SubstLoop fun i => (O i).toArcDiagram) :
    ∃ C, ∀ x, x ∈ D.loopPoints (others O) C ↔ Quotient.mk (curves D O) (place x) = γ.1 := by
  obtain ⟨x, hx⟩ : ∃ x, Quotient.mk (curves D O) (place x) = γ.1 :=
    ⟨point γ.1.out, (Quotient.sound ((curves D O).symm (curves_place_point D O _))).trans
      (Quotient.out_eq _)⟩
  have h (y : ArcCode.Point k l) :
      y ∈ orbitSet [ArcCode.holePartner (others O), D.arc] x ↔
        Quotient.mk (curves D O) (place y) = γ.1 := by
    rw [BarNatan.mem_orbitSet, ← curves_iff, ← hx]
    exact ⟨fun h => Quotient.sound ((curves D O).symm h),
      fun h => (curves D O).symm (Quotient.exact h)⟩
  obtain ⟨C, hC⟩ := ArcCode.exists_loopPoints_eq (D := D) (S := others O) (x := x)
    fun o ho => γ.2 _ ((h _).1 ho) rfl
  exact ⟨C, fun x => hC ▸ h x⟩

/-- The loop of the code that a closed curve is. -/
noncomputable def loopOf (γ : (wiring D).SubstLoop fun i => (O i).toArcDiagram) :
    D.HoleLoop (others O) :=
  (exists_loop D O γ).choose

/-- A marked point lies on a closed curve in both forms or in none. -/
theorem mem_loopPoints_loopOf (γ : (wiring D).SubstLoop fun i => (O i).toArcDiagram)
    (x : ArcCode.Point k l) : x ∈ D.loopPoints (others O) (loopOf D O γ) ↔
      Quotient.mk (curves D O) (place x) = γ.1 :=
  (exists_loop D O γ).choose_spec x

theorem loopOf_bijective : Bijective (loopOf D O) := by
  refine ⟨fun γ γ' h => ?_, fun C => ?_⟩
  · obtain ⟨x, hx⟩ := ArcCode.loopPoints_nonempty (loopOf D O γ)
    exact Subtype.ext (((mem_loopPoints_loopOf D O γ x).1 hx).symm.trans
      ((mem_loopPoints_loopOf D O γ' x).1 (h ▸ hx)))
  · obtain ⟨x, hx⟩ := ArcCode.loopPoints_nonempty C
    have h1 (y : ArcCode.Point k l) : y ∈ D.loopPoints (others O) C ↔
        curves D O (place x) (place y) := by
      rw [ArcCode.loopPoints_eq_orbitSet hx, BarNatan.mem_orbitSet, curves_iff]
    refine ⟨⟨Quotient.mk _ (place x), fun z hz hs => ?_⟩, ArcCode.loopPoints_injective ?_⟩
    · obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hs
      exact ArcCode.inr_notMem_loopPoints C q ((h1 _).2 ((curves D O).symm (Quotient.exact hz)))
    · ext y
      refine (mem_loopPoints_loopOf D O _ y).trans (Iff.trans ?_ (h1 y).symm)
      exact ⟨fun h => (curves D O).symm (Quotient.exact h),
        fun h => Quotient.sound ((curves D O).symm h)⟩

/-- The closed curves made of arcs of the diagram and of the smoothings, in the two forms. -/
noncomputable def loopEquiv : ((wiring D).SubstLoop fun i => (O i).toArcDiagram) ≃
    D.HoleLoop (others O) :=
  .ofBijective (loopOf D O) (loopOf_bijective D O)

/-- The circles of the two smoothings of the big disc correspond. -/
noncomputable def circleEquiv : ((wiring D).smoothing O).Loop ≃
    (D.fillSmoothing (others O)).Circle :=
  (Equiv.sumComm _ _).trans ((Equiv.sumAssoc _ _ _).trans
    ((Equiv.refl _).sumCongr ((loopEquiv D O).sumCongr (Equiv.refl _))))

end Published.Links.HoleSmoothings
