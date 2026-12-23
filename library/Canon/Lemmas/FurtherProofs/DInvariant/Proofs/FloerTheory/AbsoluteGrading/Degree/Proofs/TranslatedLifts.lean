import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleIdentity
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Uniqueness

/-!
# The lifts of a translate

The domain of a class of triangles jumps across each circle by the passages of its edge, and the
periodic domain of a translation by whole turns.  So lifts of the translate that start as those of
the class end the coefficients of the domain many turns after them.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_angle_off`: a circle has points off
  two other families.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_lifts_translate`: the lifts. -/

open Set Function Filter Metric HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis.IND
  HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.Surgery

open scoped Manifold Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

omit [Nonempty S] in
/-- **A circle has points off the others.** -/
theorem exists_angle_off {g : Fin d → Circle → S} {h : Fin 2 → Fin d → Circle → S}
    (hg : IsCurveFamily g) (hh : ∀ i, IsCurveFamily (h i)) (hx : ∀ i, Crosses g (h i))
    (k : Fin d) : ∃ θ : ℝ, ∀ i l, g k (Circle.exp θ) ∉ range (h i l) := by
  have hfin : {t : Circle | ∃ i l, g k t ∈ range (h i l)}.Finite := by
    rw [show {t : Circle | ∃ i l, g k t ∈ range (h i l)} =
      ⋃ i, ⋃ l, Prod.fst '' {q : Circle × Circle | g k q.1 = h i l q.2} from Set.ext fun t => by
        simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, exists_and_right,
          exists_eq_right, mem_range]
        exact exists_congr fun i => exists_congr fun l => exists_congr fun u =>
          ⟨Eq.symm, Eq.symm⟩]
    exact finite_iUnion fun i => finite_iUnion fun l =>
      (finite_crossings hg (hh i) (hx i) k l).image _
  have : Infinite Circle :=
    Infinite.of_injective (fun n : ℕ => Circle.exp (1 / ((n : ℝ) + 1))) fun m n e => by
      have h1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := fun n => ⟨by positivity, by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
      have hπ := Real.pi_gt_three
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 e
      have hj0 : (j : ℝ) < 1 := by nlinarith [(h1 m).2, (h1 n).1]
      have hj1 : (-1 : ℝ) < j := by nlinarith [(h1 m).1, (h1 n).2]
      obtain rfl : j = 0 := by
        have h2 : j < 1 := by exact_mod_cast hj0
        have h3 : -1 < j := by exact_mod_cast hj1
        omega
      simpa using hj
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  exact ⟨θ, fun i l hm => ht ⟨i, l, hm⟩⟩

omit [Nonempty S] in
/-- The lifts of one edge, started at a given angle. -/
theorem exists_lift_start {g : Fin d → Circle → S} (hg : IsCurveFamily g)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hedge : ∀ t ∈ Icc t₀ t₁, diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ g))
    {θ : Fin d → ℝ} (hθ : SymmetricProductSpace.mk (fun k => g k (Circle.exp (θ k))) =
      diskExtension u (Complex.exp (t₀ * Complex.I))) :
    ∃ v, IsBoundaryLift g u t₀ t₁ v ∧ (fun k => v k t₀) = θ := by
  obtain ⟨v₀, hv₀⟩ := exists_isBoundaryLift hg hedge
  exact exists_lift_through hg hv₀ (left_mem_Icc.2 ht) hθ

variable {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- **The lifts of a translate** end the coefficients of the domain many turns later. -/
theorem exists_lifts_translate (hT : IsPointedTriple a b c z)
    {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u')
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (htr : IsTranslatedBy (Quot.mk _ ⟨u, hu⟩ :
        TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
      (Quot.mk _ ⟨u', hu'⟩) P)
    {va vc vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hvc : IsBoundaryLift c u (π / 2) π vc) (hvb : IsBoundaryLift b u π (3 * π / 2) vb) :
    ∃ va' vc' vb' : Fin d → ℝ → ℝ, IsBoundaryLift a u' (-(π / 2)) (π / 2) va' ∧
      IsBoundaryLift c u' (π / 2) π vc' ∧ IsBoundaryLift b u' π (3 * π / 2) vb' ∧
      (fun k => va' k (-(π / 2))) = (fun k => va k (-(π / 2))) ∧
      (fun k => vc' k (π / 2)) = (fun k => vc k (π / 2)) ∧
      (fun k => vb' k π) = (fun k => vb k π) ∧
      (fun k => va' k (π / 2)) = (fun k => va k (π / 2) + ja k * (2 * π)) ∧
      (fun k => vc' k π) = (fun k => vc k π + jc k * (2 * π)) ∧
      (fun k => vb' k (3 * π / 2)) = fun k => vb k (3 * π / 2) + jb k * (2 * π) := by
  classical
  obtain ⟨-, ha₀, hb₀, hc₀, hab, hac, hbc, -⟩ := hT
  have ha := ha₀.isCurveFamily
  have hb := hb₀.isCurveFamily
  have hc := hc₀.isCurveFamily
  have hπ := Real.pi_pos
  obtain ⟨hux, huy, huv⟩ := diskExtension_vertices hu
  obtain ⟨hux', huy', huv'⟩ := diskExtension_vertices hu'
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu'
  obtain ⟨va', hva', ea⟩ := exists_lift_start (t₀ := -(π / 2)) (t₁ := π / 2) ha (by linarith) (hedge 0 (by omega))
    (θ := fun k => va k (-(π / 2)))
    ((hva.2 _ (left_mem_Icc.2 (by linarith))).trans
      (((congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hux).trans
        ((congrArg (diskExtension u') exp_neg_pi_div_two_mul_I).trans hux').symm))
  obtain ⟨vc', hvc', ec⟩ := exists_lift_start (t₀ := π / 2) (t₁ := π) hc (by linarith) (hedge 1 (by omega))
    (θ := fun k => vc k (π / 2))
    ((hvc.2 _ (left_mem_Icc.2 (by linarith))).trans
      (((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans huv).trans
        ((congrArg (diskExtension u') exp_pi_div_two_mul_I').trans huv').symm))
  obtain ⟨vb', hvb', eb⟩ := exists_lift_start (t₀ := π) (t₁ := 3 * π / 2) hb (by linarith) (hedge 2 (by omega))
    (θ := fun k => vb k π)
    ((hvb.2 _ (left_mem_Icc.2 (by linarith))).trans
      (((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans huy).trans
        ((congrArg (diskExtension u') Complex.exp_pi_mul_I).trans huy').symm))
  refine ⟨va', vc', vb', hva', hvc', hvb', ea, ec, eb, ?_⟩
  -- the two domains
  obtain ⟨K, hK⟩ := htr
  set f : S → ℤ := fun p => if h : p ∈ offTriple a b c then (hK p h).choose else 0
  have hoff : ∀ {p}, (∀ i < 3, ∀ k, p ∉ range (Polygon.triangleFamilies a b c i k)) →
      p ∈ offTriple a b c := fun hw => by
    rintro ((h | h) | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [hw 0 (by omega) k hk, hw 2 (by omega) k hk, hw 1 (by omega) k hk]
  set V : ℕ → Fin d → ℝ → ℝ := fun i => match i with
    | 0 => va | 1 => vc | _ => vb
  set V' : ℕ → Fin d → ℝ → ℝ := fun i => match i with
    | 0 => va' | 1 => vc' | _ => vb'
  have hfam : ∀ i < 3, IsCurveFamily (Polygon.triangleFamilies a b c i) := fun i hi =>
    match i, hi with
    | 0, _ => ha
    | 1, _ => hc
    | 2, _ => hb
  have hlift : ∀ i < 3, IsBoundaryLift (Polygon.triangleFamilies a b c i) u
      (Polygon.triangleTimes i) (Polygon.triangleTimes (i + 1)) (V i) := fun i hi =>
    match i, hi with
    | 0, _ => hva
    | 1, _ => hvc
    | 2, _ => hvb
  have hlift' : ∀ i < 3, IsBoundaryLift (Polygon.triangleFamilies a b c i) u'
      (Polygon.triangleTimes i) (Polygon.triangleTimes (i + 1)) (V' i) := fun i hi =>
    match i, hi with
    | 0, _ => hva'
    | 1, _ => hvc'
    | 2, _ => hvb'
  have hw : ∀ {p}, p ∈ offTriple a b c →
      (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k) := fun hp =>
    ⟨fun k h => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  -- an edge ends the coefficient later
  have hends : ∀ i₀ < 3, ∀ k θ (j : ℤ), (∀ i < 3, i ≠ i₀ → ∀ l,
      Polygon.triangleFamilies a b c i₀ k (Circle.exp θ) ∉
        range (Polygon.triangleFamilies a b c i l)) →
      HasJump P (Polygon.triangleFamilies a b c i₀ k) θ j →
      FloerAnalysis.crossCount θ (V' i₀ k (Polygon.triangleTimes i₀))
          (V' i₀ k (Polygon.triangleTimes (i₀ + 1))) =
        FloerAnalysis.crossCount θ (V i₀ k (Polygon.triangleTimes i₀))
          (V i₀ k (Polygon.triangleTimes (i₀ + 1))) + j := fun i₀ hi₀ k θ j hp hj => by
    have h₁ := hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le
      Polygon.triangleTimes_three hfam hlift (f := f) (fun p hp => by
        obtain ⟨q₁, q₂, q₃⟩ := hw (hoff hp)
        refine (isTriangleMultiplicity_mk_iff q₁ q₂ q₃ hu).1 ?_
        simp only [f, dif_pos (hoff hp)]
        exact (hK p (hoff hp)).choose_spec.1) hi₀ k θ hp
    have h₂ := hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le
      Polygon.triangleTimes_three hfam hlift' (f := fun p => f p + P p + K) (fun p hp => by
        obtain ⟨q₁, q₂, q₃⟩ := hw (hoff hp)
        refine (isTriangleMultiplicity_mk_iff q₁ q₂ q₃ hu').1 ?_
        simp only [f, dif_pos (hoff hp)]
        exact (hK p (hoff hp)).choose_spec.2) hi₀ k θ hp
    have h₃ := (h₁.add hj).add (hasJump_const (c := Polygon.triangleFamilies a b c i₀ k) (θ := θ) K)
    rw [add_zero] at h₃
    exact h₂.unique h₃
  -- the turns at the ends
  have hturn : ∀ {g : Fin d → Circle → S} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
      {t₀ t₁ : ℝ} {vg wg : Fin d → ℝ → ℝ}, IsCurveFamily g → t₀ ≤ t₁ →
      IsBoundaryLift g u t₀ t₁ vg → IsBoundaryLift g w t₀ t₁ wg →
      diskExtension w (Complex.exp (t₁ * Complex.I)) =
        diskExtension u (Complex.exp (t₁ * Complex.I)) →
      (fun k => wg k t₀) = (fun k => vg k t₀) → ∀ (j : Fin d → ℤ),
      (∀ k, ∃ θ, FloerAnalysis.crossCount θ (wg k t₀) (wg k t₁) = FloerAnalysis.crossCount θ (vg k t₀) (vg k t₁) + j k) →
      (fun k => wg k t₁) = fun k => vg k t₁ + j k * (2 * π) := by
    intro g w t₀ t₁ vg wg hg ht hvg hwg hend hstart j hj
    obtain ⟨m, hm⟩ := exists_turns_of_mk_eq hg (θ := fun k => vg k t₁) (θ' := fun k => wg k t₁)
      ((hwg.2 _ (right_mem_Icc.2 ht)).trans (hend.trans (hvg.2 _ (right_mem_Icc.2 ht)).symm))
    rw [hm]
    funext k
    obtain ⟨θ, e⟩ := hj k
    rw [congrFun hstart k, congrFun hm k, crossCount_add_int_mul] at e
    rw [add_left_cancel e]
  have hoth : ∀ {g : Fin d → Circle → S} {T : Set S} {k : Fin d} {θ : ℝ}, IsCurveFamily g →
      g k (Circle.exp θ) ∉ T → g k (Circle.exp θ) ∉ otherCircles g T k := by
    rintro g T k θ hg hT (hm | hm)
    · exact hT hm
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
      exact disjoint_left.1 (hg.disjoint (Ne.symm hj)) (mem_range_self _) hm
  obtain ⟨-, -, hja, hjb, hjc⟩ := hP
  refine ⟨hturn ha (by linarith) hva hva' ?_ ea ja fun k => ?_,
    hturn hc (by linarith) hvc hvc' ?_ ec jc fun k => ?_,
    hturn hb (by linarith) hvb hvb' ?_ eb jb fun k => ?_⟩
  · rw [(congrArg (diskExtension u') exp_pi_div_two_mul_I').trans huv',
      (congrArg (diskExtension u) exp_pi_div_two_mul_I').trans huv]
  · obtain ⟨θ, hθ⟩ := exists_angle_off ha (h := ![b, c])
      (Fin.forall_fin_two.2 ⟨hb, hc⟩) (Fin.forall_fin_two.2 ⟨hab.crosses, hac.crosses⟩) k
    exact ⟨θ, hends 0 (by omega) k θ _ (fun i hi hne l => match i, hi, hne with
      | 1, _, _ => hθ 1 l
      | 2, _, _ => hθ 0 l) (Translates.hasJump_of_hasCircleJump (hja k) (hoth ha fun h =>
        h.elim (fun h => (mem_iUnion.1 h).elim (hθ 0)) fun h => (mem_iUnion.1 h).elim (hθ 1)))⟩
  · rw [(congrArg (diskExtension u') Complex.exp_pi_mul_I).trans huy',
      (congrArg (diskExtension u) Complex.exp_pi_mul_I).trans huy]
  · obtain ⟨θ, hθ⟩ := exists_angle_off hc (h := ![a, b]) (Fin.forall_fin_two.2 ⟨ha, hb⟩)
      (Fin.forall_fin_two.2 ⟨MOV.crosses_symm hac.crosses, MOV.crosses_symm hbc.crosses⟩) k
    exact ⟨θ, hends 1 (by omega) k θ _ (fun i hi hne l => match i, hi, hne with
      | 0, _, _ => hθ 0 l
      | 2, _, _ => hθ 1 l) (Translates.hasJump_of_hasCircleJump (hjc k) (hoth hc fun h =>
        h.elim (fun h => (mem_iUnion.1 h).elim (hθ 0)) fun h => (mem_iUnion.1 h).elim (hθ 1)))⟩
  · rw [(congrArg (diskExtension u') exp_three_pi_div_two_mul_I).trans hux',
      (congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hux]
  · obtain ⟨θ, hθ⟩ := exists_angle_off hb (h := ![a, c]) (Fin.forall_fin_two.2 ⟨ha, hc⟩)
      (Fin.forall_fin_two.2 ⟨MOV.crosses_symm hab.crosses, hbc.crosses⟩) k
    exact ⟨θ, hends 2 (by omega) k θ _ (fun i hi hne l => match i, hi, hne with
      | 0, _, _ => hθ 0 l
      | 1, _, _ => hθ 1 l
      | 2, _, h => absurd rfl h) (Translates.hasJump_of_hasCircleJump (hjb k) (hoth hb fun h =>
        h.elim (fun h => (mem_iUnion.1 h).elim (hθ 0)) fun h => (mem_iUnion.1 h).elim (hθ 1)))⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
