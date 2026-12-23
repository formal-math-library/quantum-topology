import Canon.Lemmas.Diagram.MarkedChart
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Basic
import Canon.Lemmas.Skein.MarkedReidemeister.Basic
import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings

/-!
# Marked diagrams with marked corners and with marked pairs of corners

The proofs use marked diagrams `Canon.MarkedDiagram` of curves of period one, at each double point
of which a pair of opposite corners is marked.  The official marked diagrams
`Diagram.MarkedDiagram` have curves of period `2π` and one marked corner at each vertex.  Joining
every marked corner with the opposite corner turns the second into the first; every marked diagram
of the proofs arises in this way, and two official diagrams give the same one exactly when at every
vertex their marked corners are equal or opposite.

## Main definitions and results

* `Published2.Links.MarkedDiagram.toPeriodOne`: the diagram of the proofs given by an official one.
* `Published2.Links.MarkedDiagram.toPeriodOne_eq_iff`: two official diagrams give the same one
  exactly when they are flip equivalent.
* `Published2.Links.MarkedDiagram.exists_toPeriodOne_eq`: all diagrams of the proofs arise.
-/

noncomputable section

open scoped Manifold ContDiff Real

namespace Published2.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The velocity of a curve run through with another speed. -/
theorem curveVelocity_comp_mul {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (c t : ℝ) :
    (Canon.curveVelocity J (fun u => γ (c * u)) t : E) =
      c • (mfderiv 𝓘(ℝ, ℝ) J γ (c * t) (1 : ℝ) : E) := by
  have h := ((hγ.mdifferentiable (by simp)) (c * t)).hasMFDerivAt.comp t
    ((hasDerivAt_id t).const_mul c).hasFDerivAt.hasMFDerivAt
  have key : ∀ L : ℝ →L[ℝ] E,
      (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (c * 1))) 1 = c • L 1 := fun L => by
    rw [← map_smul]
    simp
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) h.mfderiv).trans (key (mfderiv 𝓘(ℝ, ℝ) J γ (c * t)))

/-- Multiples of two linearly independent vectors are linearly independent. -/
private theorem linearIndependent_smul_pair {u v : E} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![a • u, b • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  rw [smul_smul, smul_smul] at hst
  obtain ⟨h₁, h₂⟩ := h _ _ hst
  exact ⟨(mul_eq_zero.1 h₁).resolve_right ha, (mul_eq_zero.1 h₂).resolve_right hb⟩

/-- The curves of a marked diagram take the same value at parameters of the same point. -/
theorem apply_eq_of_sameParam {n : ℕ} (D : Diagram.MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : Diagram.SameParam i j s t) : D i s = D j t := by
  obtain ⟨rfl, k, hk⟩ := h
  rw [sub_eq_iff_eq_add'.1 hk]
  exact (D.periodic i).int_mul k t

/-- Two marked diagrams have equal or opposite marked corners exactly when they have the same curves
and every vertex has the same sign in both. -/
theorem flipEquivalent_iff {n : ℕ} {D D' : Diagram.MarkedDiagram J F n} :
    D.FlipEquivalent D' ↔ (∀ i s, D' i s = D i s) ∧
      ∀ i j s t, D i s = D j t → ¬ Diagram.SameParam i j s t →
        ((D'.IsAhead i s ↔ D'.IsAhead j t) ↔ (D.IsAhead i s ↔ D.IsAhead j t)) := by
  classical
  have key : ∀ a a' b b' : Bool, ((a' ↔ a) ∧ (b' ↔ b) ∨ (a' ↔ ¬ a) ∧ (b' ↔ ¬ b)) ↔
      ((a' ↔ b') ↔ (a ↔ b)) := by decide
  refine and_congr_right fun _ => forall₄_congr fun i j s t => forall₂_congr fun _ _ => ?_
  simpa only [decide_eq_true_eq] using key (decide (D.IsAhead i s)) (decide (D'.IsAhead i s))
    (decide (D.IsAhead j t)) (decide (D'.IsAhead j t))

variable [IsManifold J ∞ F] [T2Space F] {n : ℕ}

open Published2.Links.PlaneDiagram (sameParam_iff sameParam_inv_iff)

/-- An official marked diagram, read with period one and with the marked corner of every vertex
joined by the opposite corner. -/
def toPeriodOne (D : Diagram.MarkedDiagram J F n) : Canon.MarkedDiagram J F where
  numComponents := n
  curve i t := D i (2 * π * t)
  IsMarked p q := (D p.1 (2 * π * p.2) = D q.1 (2 * π * q.2) ∧ ¬ Canon.SameParam p q) ∧
    (D.IsAhead p.1 (2 * π * p.2) ↔ D.IsAhead q.1 (2 * π * q.2))
  finrank_eq := D.finrank_eq_two'
  smooth i := (D.contMDiff i).comp (contDiff_const.mul contDiff_id).contMDiff
  periodic i t := by
    change D i (2 * π * (t + 1)) = _
    rw [mul_add, mul_one, D.periodic i]
  velocity_ne_zero i t := by
    rw [curveVelocity_comp_mul (D.contMDiff i)]
    refine smul_ne_zero (M := E) (by positivity) fun h => D.mfderiv_ne_zero' i (2 * π * t) ?_
    exact ContinuousLinearMap.ext_ring h
  isInteriorPoint i t := D.interior' i _
  no_triple p q r h h' := by
    rcases D.no_triple h (h.symm.trans h') with h | h | h
    · exact .inl (sameParam_iff.2 h)
    · exact .inr (.inr (sameParam_iff.2 h))
    · exact .inr (.inl (sameParam_iff.2 h))
  transverse p q h hne := by
    rw [curveVelocity_comp_mul (D.contMDiff p.1), curveVelocity_comp_mul (D.contMDiff q.1)]
    exact linearIndependent_smul_pair (by positivity) (by positivity)
      (D.transversal h fun h' => hne (sameParam_iff.2 h'))
  marked_symm p q h := ⟨⟨h.1.1.symm, fun h' => h.1.2 h'.symm⟩, h.2.symm⟩
  marked_congr p q p' q' hp hq h := by
    refine ⟨⟨?_, fun h' => h.1.2 (hp.trans (h'.trans hq.symm))⟩, ?_⟩
    · rw [← apply_eq_of_sameParam D (sameParam_iff.1 hp),
        ← apply_eq_of_sameParam D (sameParam_iff.1 hq)]
      exact h.1.1
    · rw [← D.isAhead_iff_of_sameParam (sameParam_iff.1 hp),
        ← D.isAhead_iff_of_sameParam (sameParam_iff.1 hq)]
      exact h.2
  marked_double p q h := h.1

/-- Two marked diagrams of the proofs with the same number of curves, the same curves and the same
marked corners are equal. -/
theorem periodOne_ext {C C' : Canon.MarkedDiagram J F} (h : C.numComponents = n)
    (h' : C'.numComponents = n)
    (hc : ∀ (i : Fin n) t, C.curve (i.cast h.symm) t = C'.curve (i.cast h'.symm) t)
    (hm : ∀ p q : Fin n × ℝ, C.IsMarked (p.1.cast h.symm, p.2) (q.1.cast h.symm, q.2) ↔
      C'.IsMarked (p.1.cast h'.symm, p.2) (q.1.cast h'.symm, q.2)) : C = C' := by
  obtain ⟨m, c, o, _⟩ := C
  obtain ⟨m', c', o', _⟩ := C'
  change m = n at h
  change m' = n at h'
  subst h
  subst h'
  obtain rfl : c = c' := funext fun i => funext fun t => hc i t
  obtain rfl : o = o' := funext fun p => funext fun q => propext (hm p q)
  rfl

/-- Two official marked diagrams give the same marked diagram of the proofs exactly when they have
the same curves and, at every vertex, equal or opposite marked corners. -/
theorem toPeriodOne_eq_iff {D D' : Diagram.MarkedDiagram J F n} :
    toPeriodOne D = toPeriodOne D' ↔ D.FlipEquivalent D' := by
  have ht : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  constructor
  · intro h
    obtain ⟨-, hc, hm⟩ := Canon.MarkedDiagram.mk.inj h
    replace hc : ∀ i t, D' i t = D i t := fun i t => by
      have := congrFun (congrFun (eq_of_heq hc) i) ((2 * π)⁻¹ * t)
      rw [ht] at this
      exact this.symm
    refine flipEquivalent_iff.2 ⟨hc, fun i j s t hv hne => ?_⟩
    have key := congrFun (congrFun (eq_of_heq hm) (i, (2 * π)⁻¹ * s)) (j, (2 * π)⁻¹ * t)
    simp only [ht, sameParam_inv_iff, hc, hv, hne, not_false_eq_true, and_self, true_and,
      eq_iff_iff] at key
    exact key.symm
  · intro h
    obtain ⟨hc, hm⟩ := flipEquivalent_iff.1 h
    refine periodOne_ext (C := toPeriodOne D) (C' := toPeriodOne D') rfl rfl
      (fun i t => (hc i _).symm) fun p q => ?_
    change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
    rw [hc, hc]
    exact and_congr_right fun hd => (hm _ _ _ _ hd.1 fun h => hd.2 (sameParam_iff.2 h)).symm

/-- Every marked diagram of the proofs is given by an official one: of the two marked corners at
every double point one is chosen. -/
theorem exists_toPeriodOne_eq (C : Canon.MarkedDiagram J F) :
    ∃ D : Diagram.MarkedDiagram J F C.numComponents, toPeriodOne D = C := by
  have ht : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity)
  -- a chosen branch at every point of the curves
  obtain ⟨r, hr, hr'⟩ : ∃ r : Fin C.numComponents × ℝ → Fin C.numComponents × ℝ,
      (∀ p, C.curve (r p).1 (r p).2 = C.curve p.1 p.2) ∧
        ∀ p q, C.curve p.1 p.2 = C.curve q.1 q.2 → r p = r q := by
    let c : Fin C.numComponents × ℝ → F := fun p => C.curve p.1 p.2
    let R : Set.range c → Fin C.numComponents × ℝ := fun x => x.2.choose
    have hR : ∀ x, c (R x) = x := fun x => x.2.choose_spec
    exact ⟨fun p => R ⟨c p, p, rfl⟩, fun p => hR _, fun p q h => congrArg R (Subtype.ext h)⟩
  let A : Fin C.numComponents × ℝ → Prop := fun p =>
    (∃ q, C.IsDouble p q) ∧ (Canon.SameParam (r p) p ∨ C.IsMarked (r p) p)
  have hA : ∀ {p p'}, Canon.SameParam p p' → A p → A p' := by
    rintro p p' hp ⟨⟨q, hq, hne⟩, h⟩
    have e := C.curve_eq_of_sameParam hp
    refine ⟨⟨q, e.symm.trans hq, fun h' => hne (hp.trans h')⟩, ?_⟩
    rw [← hr' p p' e]
    exact h.imp (·.trans hp) (C.marked_congr _ _ _ _ ⟨rfl, 0, by simp⟩ hp)
  -- the chosen branch decides the marked pairs of corners
  have key : ∀ p q, (C.curve p.1 p.2 = C.curve q.1 q.2 ∧ ¬ Canon.SameParam p q) ∧ (A p ↔ A q) ↔
      C.IsMarked p q := fun p q => by
    rw [← and_iff_right_of_imp (C.marked_double p q)]
    refine and_congr_right fun ⟨hd, hne⟩ => ?_
    have hp : A p ↔ Canon.SameParam (r p) p ∨ C.IsMarked (r p) p :=
      and_iff_right ⟨q, hd, hne⟩
    have hq : A q ↔ Canon.SameParam (r p) q ∨ C.IsMarked (r p) q := by
      rw [hr' p q hd]
      exact and_iff_right ⟨p, hd.symm, fun h => hne h.symm⟩
    rw [hp, hq]
    rcases C.no_triple (r p) p q (hr p) ((hr p).trans hd) with h | h | h
    · have h₁ : ¬ Canon.SameParam (r p) q := fun h' => hne (h.symm.trans h')
      have h₂ : C.IsMarked (r p) q ↔ C.IsMarked p q :=
        ⟨C.marked_congr _ _ _ _ h ⟨rfl, 0, by simp⟩,
          C.marked_congr _ _ _ _ h.symm ⟨rfl, 0, by simp⟩⟩
      simp only [h, h₁, h₂, true_or, false_or, true_iff]
    · have h₁ : ¬ Canon.SameParam (r p) p := fun h' => hne (h'.symm.trans h)
      have h₂ : C.IsMarked (r p) p ↔ C.IsMarked p q :=
        ⟨fun h' => C.marked_symm _ _ (C.marked_congr _ _ _ _ h ⟨rfl, 0, by simp⟩ h'),
          fun h' => C.marked_congr _ _ _ _ h.symm ⟨rfl, 0, by simp⟩ (C.marked_symm _ _ h')⟩
      simp only [h, h₁, h₂, true_or, false_or, iff_true]
    · exact absurd h hne
  let D : Diagram.MarkedDiagram J F C.numComponents :=
    { toFun := fun i t => C.curve i ((2 * π)⁻¹ * t)
      finrank_eq_two' := C.finrank_eq
      contMDiff' := fun i => (C.smooth i).comp (contDiff_const.mul contDiff_id).contMDiff
      periodic' := fun i t => by
        change C.curve i ((2 * π)⁻¹ * (t + 2 * π)) = _
        rw [mul_add, inv_mul_cancel₀ (by positivity), C.periodic i]
      interior' := fun i t => C.isInteriorPoint i _
      mfderiv_ne_zero' := fun i t h => by
        refine smul_ne_zero (M := E) (by positivity : (2 * π)⁻¹ ≠ 0)
          (C.velocity_ne_zero i ((2 * π)⁻¹ * t)) ?_
        exact (curveVelocity_comp_mul (C.smooth i) (2 * π)⁻¹ t).symm.trans
          (congrArg (fun L : ℝ →L[ℝ] E => L 1) h)
      transversal' := fun i j s t h hne =>
        (congrArg₂ (fun u v : E => LinearIndependent ℝ ![u, v])
          (curveVelocity_comp_mul (C.smooth i) (2 * π)⁻¹ s)
          (curveVelocity_comp_mul (C.smooth j) (2 * π)⁻¹ t)).mpr
          (linearIndependent_smul_pair (by positivity) (by positivity)
            (C.transverse (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) h
              fun h' => hne (sameParam_inv_iff.1 h')))
      no_triple' := fun i j k s t u h h' => by
        rcases C.no_triple (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) (k, (2 * π)⁻¹ * u) h
          (h.trans h') with h | h | h
        · exact .inl (sameParam_inv_iff.1 h)
        · exact .inr (.inr (sameParam_inv_iff.1 h))
        · exact .inr (.inl (sameParam_inv_iff.1 h))
      IsAhead := fun i t => A (i, (2 * π)⁻¹ * t)
      isAhead_periodic' := fun i t => by
        have h : Canon.SameParam (i, (2 * π)⁻¹ * t) (i, (2 * π)⁻¹ * (t + 2 * π)) :=
          ⟨rfl, 1, by rw [mul_add, inv_mul_cancel₀ (by positivity)]; simp⟩
        exact ⟨hA h.symm, hA h⟩
      isAhead_crossing' := fun i s h => by
        obtain ⟨⟨q, hq, hne⟩, -⟩ := h
        refine ⟨q.1, 2 * π * q.2, ?_, fun h' => hne ?_⟩
        · rw [ht]
          exact hq
        · have h₃ := sameParam_inv_iff.2 h'
          rwa [ht] at h₃ }
  refine ⟨D, periodOne_ext (C := toPeriodOne D) (C' := C) rfl rfl (fun i t => ?_) fun p q => ?_⟩
  · change C.curve i ((2 * π)⁻¹ * (2 * π * t)) = C.curve i t
    rw [ht]
  · change (C.curve p.1 ((2 * π)⁻¹ * (2 * π * p.2)) = C.curve q.1 ((2 * π)⁻¹ * (2 * π * q.2)) ∧
      ¬ Canon.SameParam p q) ∧ (A (p.1, (2 * π)⁻¹ * (2 * π * p.2)) ↔
        A (q.1, (2 * π)⁻¹ * (2 * π * q.2))) ↔ C.IsMarked p q
    rw [ht, ht]
    exact key p q

end Published2.Links.MarkedDiagram
