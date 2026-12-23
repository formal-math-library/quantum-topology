/-
The proportion of the state sums is the same on all diagrams of a link.
-/
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Vogel.BraidForm
import Canon.Lemmas.Diagram.Vogel.Reduction
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Lescop.BigonComponents
import Canon.Lemmas.Lescop.ClosureSums
import Canon.Lemmas.Lescop.TopSumMarkov
import Canon.Lemmas.PLMarkov.Assembly
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The state sums of the diagrams of one link

Vogel's moves lead from a diagram to a closed braid and keep the state sums at the old arcs.  On
a closed braid all sums are one factor times `x - x⁻¹`, and this factor does not change under
Markov moves that respect the components.  So two diagrams of one link with two components or
more have corresponding components with one common factor.

## Main results

* `Lescop.exists_componentEquiv_hasFactor`
* `Lescop.exists_componentEquiv_potentialSum_mul_eq`: the same in domains, without quotients.
-/

noncomputable section

universe u

namespace Lescop

open Diagram Diagram.PD LinkPoly
open scoped Manifold

/-- All state sums of a diagram are `r` times `x - x⁻¹` for the variable `x` of the arc. -/
def HasFactor {R : Type*} [CommRing R] (D : PD) (o : D.Orientation) (x : D.Component → Rˣ)
    (r : R) : Prop :=
  ∀ b : D.Dart ⊕ Fin D.loops, potentialSum D o (fun d => x (D.componentOf d)) b =
    r * ((x (Sum.elim D.componentOf D.loopComponent b) : R) -
      ((x (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Rˣ))

/-- A bijection of the components under which the sums of one diagram are among those of
another carries the factor along. -/
theorem HasFactor.of_componentEquiv {R : Type*} [CommRing R] {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (ε : D.Component ≃ D'.Component) {x : D.Component → Rˣ}
    (hsum : ∀ b : D.Dart ⊕ Fin D.loops, ∃ b' : D'.Dart ⊕ Fin D'.loops,
      Sum.elim D'.componentOf D'.loopComponent b' =
          ε (Sum.elim D.componentOf D.loopComponent b) ∧
        potentialSum D' o' (fun d => x (ε.symm (D'.componentOf d))) b' =
          potentialSum D o (fun d => x (D.componentOf d)) b)
    {r : R} (h : HasFactor D' o' (x ∘ ε.symm) r) : HasFactor D o x r := by
  intro b
  obtain ⟨b', hb, hb'⟩ := hsum b
  rw [← hb']
  refine (h b').trans ?_
  simp [hb]

/-- A step of Vogel's algorithm carries the factor back. -/
theorem exists_componentEquiv_of_isVogelStep {X Y : Σ D : PD, D.Orientation}
    (h : IsVogelStep X Y) : ∃ ε : X.1.Component ≃ Y.1.Component,
      ∀ (R : Type u) [CommRing R] (x : X.1.Component → Rˣ) (r : R),
        HasFactor Y.1 Y.2 (x ∘ ε.symm) r → HasFactor X.1 X.2 x r := by
  obtain ⟨D, o⟩ := X
  obtain ⟨a, e, ov, hd, rfl⟩ := h
  have hxy := hd.ne_edge
  have hface := hd.face_eq
  refine ⟨Equiv.ofBijective _ (bigonComponentMap_bijective ov hxy hface), fun R _ x r hr => ?_⟩
  set ψ := Equiv.ofBijective _ (bigonComponentMap_bijective ov hxy hface)
  refine hr.of_componentEquiv ψ fun b => ?_
  rcases b with b | k
  · refine ⟨Sum.inl (liftDart (liftDart b)), rfl, ?_⟩
    obtain ⟨hq0, hp1, hq1, hp0⟩ := componentOf_bigon ov hxy hface
    have hx : ∀ d, ψ.symm ((D.insertBigon a (D.edge e) ov hxy hface).componentOf
        (liftDart (liftDart d))) = D.componentOf d := fun d =>
      ψ.symm_apply_apply (D.componentOf d)
    refine potentialSum_insertBigon ov ?_ ?_ hxy hface o ?_ _ _
      (fun d => congrArg x (hx d)) ?_ ?_ ?_ ?_ b
    · rw [D.edge_edge]
      exact fun h => hd.2.2 (h ▸ Equiv.Perm.SameCycle.refl _ _)
    · rw [D.edge_edge]
      exact hd.1
    · rw [o.out_edge, hd.2.1]
    all_goals refine congrArg x ?_
    · rw [hq0, hx]
    · rw [hp1, hx]
    · rw [hq1, hx]
    · rw [hp0, hx]
  · refine ⟨Sum.inr k, rfl, ?_⟩
    have hD : D.numCrossings ≠ 0 := fun h => (Fin.cast h a.1).elim0
    simp [potentialSum, hD]

/-- A diagram of a link with two components or more has, at all values of the variables, the
factor of a labelled closed braid isotopic to the link. -/
theorem exists_closedBraid_hasFactor {k : ℕ} (hk : 2 ≤ k) {D : PD} {o : D.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : D.IsDiagramOf o L) :
    ∃ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (f : Fin k → Fin (n + 1))
      (B : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (lab : Fin (n + 1) → Fin k) (e : D.Component ≃ Fin k),
      _root_.Braid.IsClosedBraidFrom w f B ∧ B.IsotopicB L ∧
        (∀ q, lab (_root_.Braid.strandPerm w q) = lab q) ∧ (∀ c, lab (f c) = c) ∧
        ∀ (K : Type u) [Field K] (φ : Fin k → Kˣ), (∀ c, (φ c : K) - (φ c : K)⁻¹ ≠ 0) →
          HasFactor D o (φ ∘ e) (topRatio φ ⟨n + 1, w, lab⟩) := by
  obtain ⟨Y, hXY, hY, -⟩ := PD.exists_vogel_chain ⟨D, o⟩
  have key : ∀ Z, Relation.ReflTransGen PD.IsVogelStep ⟨D, o⟩ Z →
      (∃ M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        Z.1.IsDiagramOf Z.2 M ∧ M.Equivalent L) ∧
      ∃ ε : D.Component ≃ Z.1.Component,
        ∀ (R : Type u) [CommRing R] (x : D.Component → Rˣ) (r : R),
          HasFactor Z.1 Z.2 (x ∘ ε.symm) r → HasFactor D o x r := by
    intro Z hZ
    induction hZ with
    | refl => exact ⟨⟨L, h, .refl L⟩, Equiv.refl _, fun R _ x r hr => hr⟩
    | @tail A C _ hstep ih =>
      obtain ⟨⟨M, hM, hML⟩, ε, hε⟩ := ih
      obtain ⟨k', M', hM'⟩ := C.1.exists_isDiagramOf C.2
      obtain rfl : k' = k := by
        rw [← hM'.numComponents_eq, ← hstep.numComponents_eq, hM.numComponents_eq]
      obtain ⟨η, hη⟩ := exists_componentEquiv_of_isVogelStep.{u} hstep
      exact ⟨⟨M', hM', (hstep.equivalent hM hM').symm.trans hML⟩, ε.trans η,
        fun R _ x r hr => hε R x r (hη R (x ∘ ε.symm) r hr)⟩
  obtain ⟨⟨M, hM, hML⟩, ε, hε⟩ := key Y hXY
  obtain ⟨w, hw⟩ := PD.exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  have hc := hM.of_isoCarrying hw
  obtain ⟨N, hN⟩ : ∃ N, Y.1.numCircles (Y.1.seifertResolution Y.2) = N + 1 := by
    obtain ⟨B, f, -⟩ := _root_.Braid.ClosedBraid.exists_isClosedBraid_of_card w
      hc.toSphere.card_component
    exact Nat.exists_eq_succ_of_ne_zero (f ⟨0, by omega⟩).pos.ne'
  revert w
  rw [hN]
  intro w hw hc
  obtain ⟨B, hB⟩ := _root_.Braid.ClosedBraid.exists_isClosedBraid_of_card w
    hc.toSphere.card_component
  obtain ⟨σ, hσ⟩ := (hB.isDiagramOf.equivalent hc).trans hML
  obtain ⟨f, hf⟩ := hB.reindex σ
  have hcard : 2 ≤ Fintype.card (_root_.Braid.closureDiagram w).Component := by
    rw [hc.toSphere.card_component]
    exact hk
  obtain ⟨labD, hsurj, hlab, hcol⟩ := exists_componentLabel (R := ℚ) w
  set g : Fin (N + 1) → Fin k := fun q => (hf.1 q).exists.choose
  have hgspec : ∀ q, (_root_.Braid.strandPerm w).SameCycle (f (g q)) q := fun q =>
    (hf.1 q).exists.choose_spec
  have hgf : ∀ p q, g p = g q ↔ (_root_.Braid.strandPerm w).SameCycle p q := fun p q =>
    ⟨fun e => (hgspec p).symm.trans (e ▸ hgspec q),
      fun e => (hf.1 q).unique ((hgspec p).trans e) (hgspec q)⟩
  have hgc : ∀ c, g (f c) = c := fun c =>
    (hf.1 (f c)).unique (hgspec _) (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨e, r, hv, hout'⟩ := hw.exists_isIsoVia
  have hout : ∀ d, (_root_.Braid.closureOrientation w).out (hv.dartEquiv d) = Y.2.out d :=
    fun d => by rw [hout', hv.mapOrientation_out]
  have hconst : ∀ q, g (_root_.Braid.strandPerm w q) = g q := fun q =>
    (hgf _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set ζ : (_root_.Braid.closureDiagram w).Component ≃ Fin k := Equiv.ofBijective
    (fun a => g (Function.surjInv hsurj a))
    ⟨fun a b he => by
        rw [← Function.surjInv_eq hsurj a, ← Function.surjInv_eq hsurj b]
        exact (hlab _ _).2 ((hgf _ _).1 he),
      fun c => ⟨labD (f c), ((hgf _ _).2 ((hlab _ _).1
        (Function.surjInv_eq hsurj (labD (f c))))).trans (hgc c)⟩⟩
  have hζ : ∀ p, ζ (labD p) = g p := fun p =>
    (hgf _ _).2 ((hlab _ _).1 (Function.surjInv_eq hsurj (labD p)))
  -- the labels colour the darts at all values of the variables
  have hcomp : ∀ (R : Type u) [CommRing R] (X : (_root_.Braid.closureDiagram w).Component → Rˣ),
      coloursAfter w (X ∘ labD) = X ∘ labD ∧
        IsColouring w (X ∘ labD) fun d => X ((_root_.Braid.closureDiagram w).componentOf d) := by
    intro R _ X
    let num : (_root_.Braid.closureDiagram w).Component → ℚˣ := fun a =>
      Units.mk0 (((Fintype.equivFin _ a).val : ℚ) + 1) (by positivity)
    have hnum : Function.Injective num := fun a b hab => by
      simpa [num, Fin.val_inj] using hab
    obtain ⟨-, hc⟩ := hcol num
    refine ⟨coloursAfter_comp_of_forall X fun q => (hlab _ _).2
      (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)), fun j => ?_⟩
    obtain ⟨h2, h1, h0, h3⟩ := hc j
    simp only [coloursAfter_eq, Function.comp_apply, hnum.eq_iff] at h2 h1 h0 h3 ⊢
    exact ⟨congrArg X h2, congrArg X h1, congrArg X h0, congrArg X h3⟩
  refine ⟨N, w, f, B.reindex σ, g, ε.trans ((componentEquiv hv).trans ζ), hf, hσ, hconst, hgc,
    fun K _ φ hφ => hε K _ _ (HasFactor.of_componentEquiv
      (o' := _root_.Braid.closureOrientation w) (componentEquiv hv) (fun b =>
      ⟨Sum.map hv.dartEquiv (finCongr hv.loops_eq) b, by rcases b with b | i <;> rfl, ?_⟩) ?_)⟩
  · rw [potentialSum_dartEquiv hv hout _ fun d => by rw [PD.componentOf_opp]]
    congr 1
    funext d
    simp [← componentEquiv_componentOf hv]
  -- the closed braid
  set X : (_root_.Braid.closureDiagram w).Component → Kˣ := φ ∘ ζ with hX
  have hXr : ((φ ∘ ε.trans ((componentEquiv hv).trans ζ)) ∘ ε.symm) ∘ (componentEquiv hv).symm =
      X := by
    funext a
    simp [X]
  rw [hXr]
  have hT : X ∘ labD = φ ∘ g := by
    funext p
    simp [X, hζ]
  intro b
  by_cases hl : (_root_.Braid.closureDiagram w).loops = 0
  · rcases b with b | i
    swap
    · exact (Fin.cast hl i).elim0
    obtain ⟨hc1, hc2⟩ := hcomp K X
    have hkey := potentialSum_mul_eq hc1 hc2 b
    rw [hT, show X (labD (Fin.last N)) = φ (g (Fin.last N)) from congrArg φ (hζ _),
      Units.val_inv_eq_inv_val (φ (g (Fin.last N)))] at hkey
    rw [topRatio, div_mul_eq_mul_div, eq_div_iff (hφ _)]
    exact hkey
  · refine (potentialSum_eq_zero_of_loops hcard hl _ b).trans ?_
    have hN0 : 0 < N := by
      have := Fintype.card_le_of_surjective labD hsurj
      rw [Fintype.card_fin] at this
      omega
    rw [topRatio, topSum_eq_zero_of_loops hN0 hl, zero_div, zero_mul]

/-- **Two diagrams of one link with two components or more have corresponding components with one
common factor**, at all values of the variables in a field. -/
theorem exists_componentEquiv_hasFactor {k : ℕ} (hk : 2 ≤ k) {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L') (hLL' : L.IsotopicB L') :
    ∃ ε : D.Component ≃ D'.Component, ∀ (K : Type u) [Field K] (x : D.Component → Kˣ),
      (∀ a, (x a : K) - (x a : K)⁻¹ ≠ 0) →
        ∃ r, HasFactor D o x r ∧ HasFactor D' o' (x ∘ ε.symm) r := by
  obtain ⟨m, w, f, B, lab, e, hf, hB, hlab, hlabf, hfac⟩ := exists_closedBraid_hasFactor.{u} hk h
  obtain ⟨m', w', f', B', lab', e', hf', hB', hlab', hlabf', hfac'⟩ :=
    exists_closedBraid_hasFactor.{u} hk h'
  have hM := _root_.Braid.lMarkovEquiv_of_isotopic_closedBraids hf hf'
    ((hB.trans hLL').trans hB'.symm) hlab hlabf hlab' hlabf'
  refine ⟨e.trans e'.symm, fun K _ x hx => ?_⟩
  have hφ : ∀ c, ((x (e.symm c) : K)) - (x (e.symm c) : K)⁻¹ ≠ 0 := fun c => hx _
  refine ⟨topRatio (x ∘ e.symm) ⟨m + 1, w, lab⟩, ?_, ?_⟩
  · simpa [Function.comp_def] using hfac K (x ∘ e.symm) hφ
  · rw [topRatio_eq_of_lMarkovEquiv (x ∘ e.symm) hφ w w' lab lab' hlab hM]
    exact hfac' K (x ∘ e.symm) hφ

/-- **Two diagrams of one link with two components or more have proportional state sums**, at
all values of the variables in a domain that differ from their inverses. -/
theorem exists_componentEquiv_potentialSum_mul_eq {k : ℕ} (hk : 2 ≤ k) {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : D.IsDiagramOfSphere o L) (h' : D'.IsDiagramOfSphere o' L') (hLL' : L.IsotopicB L') :
    ∃ ε : D.Component ≃ D'.Component, ∀ (R : Type u) [CommRing R] [IsDomain R]
      (x : D.Component → Rˣ), (∀ a, (x a : R) - ((x a)⁻¹ : Rˣ) ≠ 0) →
      ∀ (b : D.Dart ⊕ Fin D.loops) (b' : D'.Dart ⊕ Fin D'.loops),
        potentialSum D o (fun d => x (D.componentOf d)) b *
            ((x (ε.symm (Sum.elim D'.componentOf D'.loopComponent b')) : R) -
              ((x (ε.symm (Sum.elim D'.componentOf D'.loopComponent b')))⁻¹ : Rˣ)) =
          potentialSum D' o' (fun d => x (ε.symm (D'.componentOf d))) b' *
            ((x (Sum.elim D.componentOf D.loopComponent b) : R) -
              ((x (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Rˣ)) := by
  obtain ⟨L₀, hL, hD⟩ := h
  obtain ⟨L₁, hL', hD'⟩ := h'
  obtain ⟨ε, hε⟩ := exists_componentEquiv_hasFactor.{u} hk hD hD'
    (Knot.Link.isotopic_of_isotopic_toSphere ((hL.symm.trans hLL').trans hL'))
  refine ⟨ε, fun R _ _ x hx b b' => ?_⟩
  set F := algebraMap R (FractionRing R)
  have hinj : Function.Injective F := IsFractionRing.injective _ _
  let y : D.Component → (FractionRing R)ˣ := fun a => Units.map F.toMonoidHom (x a)
  have hy : ∀ a, F ((x a : R) - ((x a)⁻¹ : Rˣ)) =
      (y a : FractionRing R) - ((y a)⁻¹ : (FractionRing R)ˣ) := fun a => by
    rw [map_sub, ← map_inv]
    rfl
  obtain ⟨r, hr, hr'⟩ := hε (FractionRing R) y fun a h0 => hx a (hinj (by
    rw [hy, map_zero, Units.val_inv_eq_inv_val, h0]))
  apply hinj
  have e1 : F (potentialSum D o (fun d => x (D.componentOf d)) b) = _ :=
    (map_potentialSum_hom F D o _ b).trans (hr b)
  have e2 : F (potentialSum D' o' (fun d => x (ε.symm (D'.componentOf d))) b') = _ :=
    (map_potentialSum_hom F D' o' _ b').trans (hr' b')
  rw [map_mul, map_mul, e1, e2, hy, hy]
  simp only [Function.comp_apply]
  ring

end Lescop

end
