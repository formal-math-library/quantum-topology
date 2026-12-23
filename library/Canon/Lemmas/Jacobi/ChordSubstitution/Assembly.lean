/-
The comparison of the configuration space series with the Kontsevich integral, from the value on
closed braids in a thin ring.
-/
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Braid.LinkingMatrixSelf
import Canon.Lemmas.Braid.WeightedExponent
import Canon.Lemmas.Jacobi.ChordSubstitution.FullTwist
import Canon.Lemmas.Jacobi.ChordSubstitution.KontsevichValue
import Canon.Lemmas.Jacobi.ChordSubstitution.MapChord
import Canon.Lemmas.Jacobi.ChordSubstitution.RealSeries

/-!
# The comparison from the value on closed braids in a thin ring

A knot in a thin ring around an unknot is a closed braid `γ` with `m` full twists added.  Suppose
that on it the corrected series of configuration space integrals, times `exp ((e + n² m) α / 2)`,
is the closure of the image of `γ` under a substituted associator times a series `u` on all
strands, `e` the exponent sum of `γ` and `n` its number of strands.  The twists move into `u`.
The trivial braid on one strand and the two crossings on two strands close to the unknot.  These
three values fix `u` and `α`: they are the images of the inverse zigzag and of one chord.  The
closure of a braid to a knot does not see the twist between two associators, so the corrected
series is the image of the Kontsevich integral.

## Main results

* `Jacobi.eq_inverse_zigzag_of_crossing_values`: the three values fix `u` and the anomaly.
* `Jacobi.anomaly_eq_and_comparison_of_ring_value`: the comparison from the value on closed braids.
* `Jacobi.exists_comparison_of_braid_values`: the comparison from the elements on two and three
  strands and the value on closed braids.
-/

open scoped Manifold

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion Braid

section algebra

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
  {Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}

/-- Below the first term of the image the argument vanishes, and the first terms agree. -/
theorem IsPerChordSubstitution.component_of_forall_lt (hΦ : IsPerChordSubstitution k β Φ)
    (hβ : IsTwoLegged k β) (hβ1 : component _ 1 β = of k _ SmallDiagram.strut) {d : ℕ}
    {z : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hz : ∀ e < d, component _ e (Φ z) = 0) :
    (∀ e < d, component _ e z = 0) ∧ component _ d (Φ z) = component _ d z := by
  have key : ∀ m ≤ d, z ∈ degreeGE _ m := by
    intro m
    induction m with
    | zero => intro _; rw [degreeGE_zero]; exact Submodule.mem_top
    | succ m ih =>
      intro hm
      have hzm := ih (Nat.le_of_succ_le hm)
      refine mem_degreeGE.mpr fun e he => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | rfl
      · exact mem_degreeGE.mp hzm e h
      · rw [← hΦ.component_eq_of_mem_degreeGE hβ hβ1 hzm]
        exact hz e hm
  exact ⟨mem_degreeGE.mp (key d le_rfl), hΦ.component_eq_of_mem_degreeGE hβ hβ1 (key d le_rfl)⟩

variable {a : CompletedChordAlgebra k (Fin 2)}

/-- **Uniqueness.**  If a series `r` on one strand with constant term `1` gives the image of
`closure r` times `exp (± α/2 + t (α - θ'))` at the images of the two crossings, `θ'` the image of
one chord, it is the inverse zigzag of every associator, and `α = θ'`. -/
theorem eq_inverse_zigzag_of_crossing_values (hΦ : IsPerChordSubstitution k β Φ)
    (hβ : IsTwoLegged k β) (hβ1 : component _ 1 β = of k _ SmallDiagram.strut) (h : IsChordValue a)
    (hlink : ∀ y, Φ (closedOfStrand k y) = closedOfStrand k (subst h y))
    {Ψ : CompletedChordAlgebra k (Fin 3)} (hΨ : IsAssociator k Ψ)
    {r : CompletedChordAlgebra k (Fin 1)}
    {α : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hr : component (ChordAlgebra.degreePart k (Fin 1)) 0 r = 1) (hα : component _ 0 α = 0)
    (t : k)
    (hpos : Φ (crossingClosure k (rMatrix k (0 : Fin 2) 1).val r) =
      Φ (closedOfStrand k r) * exp ((2 : k)⁻¹ • α +
        t • (α - Φ (closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))))))
    (hneg : Φ (crossingClosure k ((rMatrix k (0 : Fin 2) 1)⁻¹).val r) =
      Φ (closedOfStrand k r) * exp (-(2 : k)⁻¹ • α +
        t • (α - Φ (closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0)))))) :
    r = Ring.inverse (zigzag k Ψ) ∧
      α = Φ (closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))) := by
  have hone : ∀ y, component (ChordAlgebra.degreePart k (Fin 1)) 0 y = 1 →
      component _ 0 (Φ (closedOfStrand k y)) = 1 := fun y hy => by
    rw [hΦ.component_eq_of_mem_degreeGE hβ hβ1 (by rw [degreeGE_zero]; exact Submodule.mem_top),
      component_closedOfStrand, hy, ofChordSpace_closure_one]
  obtain ⟨e, eα⟩ := eq_and_eq_of_leading_map (cabling k 2)
    (fun _ hd _ hb hfix => eq_zero_of_cabling_eq_self le_rfl hd hb hfix) (Φ ∘ₗ closedOfStrand k)
    (Φ ∘ₗ crossingClosure k (rMatrix k (0 : Fin 2) 1).val)
    (Φ ∘ₗ crossingClosure k ((rMatrix k (0 : Fin 2) 1)⁻¹).val) (fun d y hy => by
      obtain ⟨hlow, hd⟩ := hΦ.component_of_forall_lt hβ hβ1 hy
      have key : ∀ A : CompletedChordAlgebra k (Fin 2),
          component (ChordAlgebra.degreePart k (Fin 2)) 0 A = 1 →
          component _ d (Φ (crossingClosure k A y)) =
            cabling k 2 (component _ d (Φ (closedOfStrand k y))) := fun A hA => by
        have hcl : crossingClosure k A y ∈ degreeGE _ d := mem_degreeGE.mpr fun e he => by
          rw [component_crossingClosure_of_forall_lt hA (fun i hi => hlow i (hi.trans he))
            injective_ofChordSpace_closure, hlow e he, map_zero]
        rw [hΦ.component_eq_of_mem_degreeGE hβ hβ1 hcl, hd,
          component_crossingClosure_of_forall_lt hA hlow injective_ofChordSpace_closure]
      exact ⟨key _ (component_zero_exp _), key _ (component_zero_exp _)⟩)
    (v := r) (ν := Ring.inverse (zigzag k Ψ))
    (θ := Φ (closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))))
    (by
      rw [hΦ.component_eq_of_mem_degreeGE hβ hβ1 (by rw [degreeGE_zero]; exact Submodule.mem_top),
        component_closedOfStrand, component_zero_ofDiagram_chord, map_zero, map_zero])
    hα (hone _ (component_zero_inverse_zigzag hΨ)) (hone _ hr)
    ((congrArg Φ (crossingClosure_rMatrix_inverse_zigzag hΨ)).trans
      (map_closedOfStrand_mul_exp_chord h hlink _ _))
    ((congrArg Φ (crossingClosure_rMatrix_inv_inverse_zigzag hΨ)).trans
      (map_closedOfStrand_mul_exp_chord h hlink _ _))
    t hpos hneg
  exact ⟨closedOfStrand_injective
    ((hΦ.bijective hβ.component_zero (hβ1.trans (one_smul k _).symm) one_ne_zero).1 e), eα⟩

end algebra

variable {a : CompletedChordAlgebra ℂ (Fin 2)} {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
  {β : GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
  {Φ : GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle)) →ₗ[ℂ]
    GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle))}

/-- The circle with one chord is the closed strand with one chord. -/
theorem ofHomogeneous_theta_eq_closedOfStrand :
    ofHomogeneous _ 1 ⟨_, ofChordSpace_theta_mem ℂ⟩ =
      closedOfStrand ℂ (ofDiagram ℂ (StrandChord.Diagram.chord (0 : Fin 1) 0)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_closedOfStrand]
  unfold ofDiagram
  rw [component_ofHomogeneous, component_ofHomogeneous]
  simp only [StrandChord.Diagram.degree_chord]
  split_ifs
  · rw [ChordAlgebra.closure_of ℂ (fun s => by simp [Fin.fin_one_eq_zero s])]
    refine congrArg (fun D => ofChordSpace ℂ (ChordDiagram.Space.of ℂ D)) ?_
    congr 1
    funext i
    rw [StrandChord.Diagram.closureWord_chord_diag, Fin.fin_one_eq_zero i]
    rfl
  · rw [map_zero, map_zero]

/-- The writhe of one crossing. -/
theorem linkingMatrix_singleton (b : Bool) :
    ReshetikhinTuraev.linkingMatrix ([((0 : Fin (2 - 1)), b)] : List (Fin (2 - 1) × Bool))
        (ReshetikhinTuraev.Component.mk _ ((![0] : Fin 1 → Fin 2) 0))
        (ReshetikhinTuraev.Component.mk _ ((![0] : Fin 1 → Fin 2) 0)) =
      if b then 1 else -1 := by
  rw [linkingMatrix_self_eq_weightedExponent (ClosedBraid.existsUnique_sameCycle_singleton b)
    (lab := fun _ => 0) (fun _ => rfl) (fun c => Subsingleton.elim _ c) 0]
  cases b <;> rfl

/-- **The comparison from the value on knots in a thin ring.**  Let `m` be a number of full
twists.  If for every braid `γ` and every closed braid `C` of a word of `γ` times the `m`-th power
of the full twist the corrected series times `exp ((e + n² m) α / 2)`, `e` the exponent sum of
`γ` and `n` its number of strands, is on a knot isotopic to `C` the closure of the image of `γ`
under a substituted associator times a series `u` on all strands, then the anomaly is the image of
one chord and the corrected series of every knot is the image of its Kontsevich integral. -/
theorem anomaly_eq_and_comparison_of_ring_value (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 1 a =
      ChordAlgebra.of ℂ (Fin 2) (StrandChord.Diagram.chord 0 1))
    (hΨ : IsAssociator ℂ Ψ) (hΦ : IsPerChordSubstitution ℂ β Φ) (hβ : IsTwoLegged ℂ β)
    (hβ1 : component _ 1 β = of ℂ _ SmallDiagram.strut)
    (hlink : ∀ y, Φ (closedOfStrand ℂ y) = closedOfStrand ℂ (subst h y))
    {u : CompletedChordAlgebra ℂ (Fin 1)}
    (hu : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1) (m : ℤ)
    (hring : ∀ (N : ℕ) (γ : BraidGroup (N + 1)) (w : List (Fin (N + 1 - 1) × Bool))
      (f : Fin 1 → Fin (N + 1))
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom w f C →
      BraidGroup.mk (N + 1) (FreeGroup.mk w) = γ * dualGarside (N + 1) ^ ((N + 1 : ℤ) * m) →
      ∃ K, K.IsotopicB C ∧
        anomalyCorrectedSeries ℂ K * exp ((((Multiplicative.toAdd
            (BraidGroup.exponentSum (N + 1) γ) + (N + 1) ^ 2 * m : ℤ) : ℂ) / 2) •
              bottTaubesAnomaly ℂ) =
          braidClosure ℂ (BraidGroup.toPerm (N + 1) γ) (f 0)
            (subst h ((braidRep hΨ (N + 1) γ).left).val * pull ℂ (fun _ => some 0) u)) :
    bottTaubesAnomaly ℂ =
        Φ (closedOfStrand ℂ (ofDiagram ℂ (StrandChord.Diagram.chord (0 : Fin 1) 0))) ∧
      ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
          Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) := by
  obtain ⟨r, rfl⟩ := (subst_bijective (ι := Fin 1) h h1).2 u
  have hr : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 r = 1 :=
    (component_subst_of_mem_degreeGE h h1 (n := 0)
      (by rw [degreeGE_zero]; exact Submodule.mem_top)).symm.trans hu
  set θ₀ := ofDiagram ℂ (StrandChord.Diagram.chord (0 : Fin 1) 0) with hθ₀
  set α := bottTaubesAnomaly ℂ with hαdef
  set θ' := Φ (closedOfStrand ℂ θ₀) with hθ'
  -- the series of the base with its twists taken off
  set y := r * exp (algebraMap ℚ ℂ (((-m : ℤ) : ℚ) / 2) • θ₀) with hy
  have hy0 : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 y = 1 := by
    rw [hy, component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hr,
      component_zero_exp, one_mul]
  have hα₀ : component _ 0 α = 0 := by
    rw [hαdef, component_apply]
    exact (PowerSeries.coeff_mk _ _).trans (bottTaubesAnomalyTerm_zero ℂ)
  have hθ'₀ : component _ 0 θ' = 0 := by
    rw [hθ', hΦ.component_eq_of_mem_degreeGE hβ hβ1 (by
        rw [degreeGE_zero]; exact Submodule.mem_top), component_closedOfStrand, hθ₀,
      component_zero_ofDiagram_chord, map_zero, map_zero]
  have hexp : ∀ c d : ℂ, ∀ x z, component _ 0 x = 0 → component _ 0 z = 0 →
      exp (c • x) * exp (d • z) =
        exp (c • x + d • z : GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle))) :=
    fun c d x z hx hz => (exp_add (by rw [map_smul, hx, smul_zero])
      (by rw [map_smul, hz, smul_zero]) (Commute.all _ _)).symm
  -- the value on the closed braid of a word
  have hval : ∀ (N : ℕ) (w : List (Fin (N + 1 - 1) × Bool)) (f : Fin 1 → Fin (N + 1))
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom w f C →
        anomalyCorrectedSeries ℂ C * exp (((ReshetikhinTuraev.linkingMatrix w
            (ReshetikhinTuraev.Component.mk w (f 0))
            (ReshetikhinTuraev.Component.mk w (f 0)) : ℂ) / 2) • α +
              ((m : ℂ) * (N + 1) / 2) • (α - θ')) =
          Φ (braidClosure ℂ (BraidGroup.toPerm (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w)))
            (f 0) (((braidRep hΨ (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w))).left).val *
              pull ℂ (fun _ => some 0) y)) ∧
        ∀ x, x ∈ List.iterate
          (⇑(BraidGroup.toPerm (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w)))⁻¹) (f 0)
          (Fintype.card (Fin (N + 1))) := by
    intro N w f C hC
    have hs := Equiv.Perm.mem_iterate_of_sameCycle fun x => by
      have := Kontsevich.sameCycle_of_isClosedBraidFrom hC x
      rwa [strandPerm_eq_toPerm_inv] at this
    refine ⟨?_, hs⟩
    set g := BraidGroup.mk (N + 1) (FreeGroup.mk w) with hg
    obtain ⟨K, hK, hkey⟩ := hring N (g * dualGarside (N + 1) ^ ((N + 1 : ℤ) * -m)) w f C hC
      (by rw [mul_assoc, ← zpow_add, mul_neg, neg_add_cancel, zpow_zero, mul_one])
    have he : Multiplicative.toAdd (BraidGroup.exponentSum (N + 1)
          (g * dualGarside (N + 1) ^ ((N + 1 : ℤ) * -m))) + (N + 1) ^ 2 * m =
        ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f 0))
          (ReshetikhinTuraev.Component.mk w (f 0)) + m * (N + 1) := by
      rw [map_mul, toAdd_mul, toAdd_exponentSum_dualGarside_zpow,
        linkingMatrix_self_eq_weightedExponent hC.1 (lab := fun _ => (0 : Fin 1)) (fun _ => rfl)
          (fun d => (Subsingleton.elim d 0).symm),
        weightedExponent_one_eq_exponentSum _ (fun x y => if_pos
          ⟨Subsingleton.elim x 0, Subsingleton.elim y 0⟩), ← hg, Nat.add_sub_cancel]
      ring
    rw [← anomalyCorrectedSeries_congr_of_isotopicB ℂ hK]
    rw [he, BraidRep.toPerm_mul_dualGarside_zpow, pull_subst h, ← map_mul (subst h),
      ← map_braidClosure h hlink hs, BraidRep.val_left_braidRep_mul_dualGarside_zpow,
      show ((-m : ℤ) : ℂ) = algebraMap ℚ ℂ ((-m : ℤ) : ℚ) by simp,
      map_braidClosure_mul_exp_allChords h hlink hs, ← hθ₀, ← hθ', ← hy] at hkey
    have hq : -(algebraMap ℚ ℂ (((-m : ℤ) : ℚ) / 2)) * ((N + 1 : ℕ) : ℂ) =
        (m : ℂ) * (N + 1) / 2 := by
      simp; ring
    rw [hq] at hkey
    calc anomalyCorrectedSeries ℂ K * exp (((ReshetikhinTuraev.linkingMatrix w
          (ReshetikhinTuraev.Component.mk w (f 0))
          (ReshetikhinTuraev.Component.mk w (f 0)) : ℂ) / 2) • α +
            ((m : ℂ) * (N + 1) / 2) • (α - θ'))
        = anomalyCorrectedSeries ℂ K * exp ((((ReshetikhinTuraev.linkingMatrix w
            (ReshetikhinTuraev.Component.mk w (f 0))
            (ReshetikhinTuraev.Component.mk w (f 0)) + m * (N + 1) : ℤ) : ℂ) / 2) • α) *
              exp ((-((m : ℂ) * (N + 1) / 2)) • θ') := by
          rw [mul_assoc, hexp _ _ _ _ hα₀ hθ'₀]
          congr 2
          push_cast
          module
      _ = _ := by
          rw [hkey, mul_assoc, hexp _ _ _ _ hθ'₀ hθ'₀, ← add_smul, add_neg_cancel, zero_smul,
            exp_zero, mul_one]
  -- the unknot
  obtain ⟨f₁, hC₁⟩ := ClosedBraid.isClosedBraid_nil_unknot
  have hO : anomalyCorrectedSeries ℂ Knot.unknot * exp (((m : ℂ) / 2) • (α - θ')) =
      Φ (closedOfStrand ℂ y) := by
    have e := (hval 0 [] f₁ Knot.unknot hC₁).1
    have em : BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))) = 1 := map_one _
    rw [linkingMatrix_self_nil hC₁.1 0, Int.cast_zero, zero_div, zero_smul, zero_add,
      Nat.cast_zero, zero_add, mul_one, em, map_one, map_one, SemidirectProduct.one_left,
      Units.val_one, one_mul, Fin.fin_one_eq_zero (f₁ 0), braidClosure_one,
      show (fun _ : Fin 1 => some (0 : Fin 1)) = some from
        funext fun c => congrArg some (Fin.fin_one_eq_zero c).symm, pull_some] at e
    exact e
  -- the two crossings
  have hcross : ∀ b : Bool, Φ (crossingClosure ℂ (if b then (rMatrix ℂ (0 : Fin 2) 1).val
      else ((rMatrix ℂ (0 : Fin 2) 1)⁻¹).val) y) = Φ (closedOfStrand ℂ y) *
        exp ((if b then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) • α + ((m : ℂ) / 2) • (α - θ')) := by
    intro b
    obtain ⟨C, hC, hU⟩ := ClosedBraid.exists_isClosedBraidFrom_singleton_isotopicB_unknot b
    have e := (hval 1 _ _ C hC).1
    have hperm : BraidGroup.toPerm 2 (BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), b)])) =
        finRotate 2 := by
      rw [← inv_inj, ← strandPerm_eq_toPerm_inv, ClosedBraid.strandPerm_singleton]
      decide
    have hletter : ((braidRep hΨ 2
        (BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), b)]))).left).val =
        if b then (rMatrix ℂ (0 : Fin 2) 1).val else ((rMatrix ℂ (0 : Fin 2) 1)⁻¹).val := by
      have e1 : BraidGroup.mk 2 (FreeGroup.mk ([] : List (Fin (2 - 1) × Bool))) = 1 := map_one _
      rw [BraidRep.val_left_braidRep_mk_cons 2 hΨ 0 b [], e1, map_one]
      simp [letter_two hΨ b]
    rw [linkingMatrix_singleton, hperm, hletter, show ((![0] : Fin 1 → Fin 2) 0) = 0 from rfl,
      ← anomalyCorrectedSeries_congr_of_isotopicB ℂ hU, ← crossingClosure_eq_braidClosure] at e
    have h0 : ∀ c : ℂ, component _ 0 (c • α + ((m : ℂ) / 2) • (α - θ')) = 0 := fun c => by
      simp [component_apply] at hα₀ hθ'₀ ⊢
      simp [hα₀, hθ'₀]
    rw [← e, ← hO, mul_assoc, ← exp_add (by simpa using h0 0) (h0 _) (Commute.all _ _)]
    congr 2
    cases b <;> simp [neg_div] <;> module
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  have hA := isAssociator_evalChords hφ
  obtain ⟨hyν, hα⟩ := eq_inverse_zigzag_of_crossing_values hΦ hβ hβ1 h hlink hA hy0 hα₀
    ((m : ℂ) / 2) (by simpa using hcross true) (by simpa using hcross false)
  refine ⟨hα, fun K K' hKK' hK' => ?_⟩
  obtain ⟨n, w, f, C, e, hC, hK'C, he, hkey⟩ := exists_kontsevich_closedBraid K' hK'
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := (f 0).isLt; omega⟩
  obtain ⟨hring', hs⟩ := hval N w f C hC
  rw [← anomalyCorrectedSeries_congr_of_isotopicB ℂ (hKK'.trans hK'C), ← he,
    show α - θ' = 0 from sub_eq_zero.mpr hα, smul_zero, add_zero] at hring'
  have hX : braidClosure ℂ (BraidGroup.toPerm (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w)))
      (f 0) (((braidRep hΨ (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w))).left).val *
        pull ℂ (fun _ => some 0) y) =
      ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0) *
        exp (((e : ℂ) / 2) • closedOfStrand ℂ θ₀) := by
    refine GradedCompletion.ext fun d => ?_
    rw [hθ₀, ← ofHomogeneous_theta_eq_closedOfStrand, component_braidClosure,
      hkey _ hA (isComulSquare_evalChords ℂ 1 hφ.groupLike)
        (component_one_evalChords ℂ 1 hφ.component_one) (f 0) d, hyν,
      BraidRep.closurePerm_component_braidRep_mul_congr hA hΨ
        (fun x => commute_pull_const ℂ 0 _ x)]
  obtain ⟨p, -, hgl⟩ := exists_braidClosure_eq_closedOfStrand_glue (k := ℂ) hs
  rw [hX] at hring'
  rw [hgl] at hX
  have hcancel : ∀ z : GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle)),
      component _ 0 z = 0 → exp (((e : ℂ) / 2) • z) * exp (-((e : ℂ) / 2) • z) = 1 := fun z hz => by
    rw [hexp _ _ _ _ hz hz, ← add_smul, add_neg_cancel, zero_smul, exp_zero]
  have hθ₁ : component _ 0 (closedOfStrand ℂ θ₀) = 0 := by
    rw [component_closedOfStrand, hθ₀, component_zero_ofDiagram_chord, map_zero, map_zero]
  have hZ := (congrArg (· * exp (-((e : ℂ) / 2) • closedOfStrand ℂ θ₀)) hX).trans
    ((mul_assoc _ _ _).trans (by rw [hcancel _ hθ₁, mul_one]))
  have e1 := (congrArg Φ hZ).symm
  rw [hθ₀, map_closedOfStrand_mul_exp_chord h hlink, ← hθ₀, hX, ← hθ', ← hring'] at e1
  rw [e1, show θ' = α from hα.symm, mul_assoc, hcancel _ hα₀, mul_one]

/-- **The comparison from the elements on two and three strands.**  Let `a` be a symmetric
element on two strands with the chord as first term and `Φc` an element on three strands with
strong invertibility, skew symmetry, the pentagon and the hexagon with crossing `exp (a / 2)`.
Let the substitution of a two-legged `β` for chords be on closed strands that of `a`, and let the
corrected series on knots in a thin ring be given, for an associator `Ψ` with image `Φc`, by the
image of the braid, a number `m` of full twists and a series `u`.  Then `β`
symmetrizes to the anomaly and the corrected series is the substituted Kontsevich integral. -/
theorem exists_comparison_of_braid_values {Φc : CompletedChordAlgebra ℂ (Fin 3)}
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 1 a =
      ChordAlgebra.of ℂ (Fin 2) (StrandChord.Diagram.chord 0 1))
    (h0 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 0 a = 0)
    (hsym : pull ℂ ![some 1, some 0] a = a)
    (hd : ∀ i : Fin 3, delete ℂ i Φc = 1) (hs : Φc * permute ℂ (Equiv.swap 0 2) Φc = 1)
    (hs' : permute ℂ (Equiv.swap 0 2) Φc * Φc = 1)
    (hp : addStrand ℂ 0 Φc * double ℂ 1 Φc * addStrand ℂ 3 Φc = double ℂ 2 Φc * double ℂ 0 Φc)
    (hh : permute ℂ (finRotate 3) Φc *
          double ℂ 1 (exp (algebraMap ℚ ℂ 2⁻¹ • a)) * Φc =
        exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 2) a) *
          permute ℂ (Equiv.swap 0 1) Φc *
          exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 1) a))
    (hβ : IsTwoLegged ℂ β) (hβ1 : component _ 1 β = of ℂ _ SmallDiagram.strut)
    (hlink : ∀ (h : IsChordValue a) Φ', IsPerChordSubstitution ℂ β Φ' →
      ∀ y, Φ' (closedOfStrand ℂ y) = closedOfStrand ℂ (subst h y))
    {u : CompletedChordAlgebra ℂ (Fin 1)}
    (hu : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1) (m : ℤ)
    (hring : ∀ (h : IsChordValue a) (Ψ : CompletedChordAlgebra ℂ (Fin 3)) (hΨ : IsAssociator ℂ Ψ),
      subst h Ψ = Φc → ∀ (N : ℕ) (γ : BraidGroup (N + 1)) (w : List (Fin (N + 1 - 1) × Bool))
        (f : Fin 1 → Fin (N + 1))
        (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        IsClosedBraidFrom w f C →
        BraidGroup.mk (N + 1) (FreeGroup.mk w) = γ * dualGarside (N + 1) ^ ((N + 1 : ℤ) * m) →
        ∃ K, K.IsotopicB C ∧
          anomalyCorrectedSeries ℂ K * exp ((((Multiplicative.toAdd
              (BraidGroup.exponentSum (N + 1) γ) + (N + 1) ^ 2 * m : ℤ) : ℂ) / 2) •
                bottTaubesAnomaly ℂ) =
            braidClosure ℂ (BraidGroup.toPerm (N + 1) γ) (f 0)
              (subst h ((braidRep hΨ (N + 1) γ).left).val * pull ℂ (fun _ => some 0) u)) :
    ∃ β : GradedCompletion (degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
      ∀ Φ, IsPerChordSubstitution ℂ β Φ →
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
            Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  obtain ⟨h, Ψ, hΨ, rfl⟩ := exists_isAssociator_subst_eq h1 h0 hsym
    (isAssociator_evalChords hφ) hd hs hs' hp hh
  have key : ∀ Φ', IsPerChordSubstitution ℂ β Φ' → _ := fun Φ' hΦ' =>
    anomaly_eq_and_comparison_of_ring_value h h1 hΨ hΦ' hβ hβ1 (hlink h Φ' hΦ') hu m
      (hring h Ψ hΨ rfl)
  obtain ⟨Φ₁, hΦ₁⟩ := exists_isPerChordSubstitution hβ
  exact ⟨β, hβ, by rw [(key Φ₁ hΦ₁).1, hΦ₁.map_closedOfStrand_chord hβ],
    fun Φ' hΦ' => (key Φ' hΦ').2⟩

end Jacobi

end
