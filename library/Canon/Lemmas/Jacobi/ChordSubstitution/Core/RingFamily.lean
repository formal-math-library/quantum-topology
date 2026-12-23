/-
The limit at the polygons of words from the rings of words.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Core.RingLaps
import Canon.Lemmas.Jacobi.Ring.BaseSeries
import Canon.Lemmas.Jacobi.Ring.SumSeries

/-!
# The limit at the polygons of words

Every closed braid of one cycle is realised in thin rings around one retraced unknot by the polygon
of a word of the braid less the turns of the ring.  If the integrals of diagrams in thin rings tend
to the sums over placed pieces on the laps, the series of these rings tends to the closure of the
holonomy of the word times the series of the base, whose first term is half the turns of the
chord.

## Main results

* `Jacobi.ThinRing.braidClosure_chordImage_cable`: naming the strands by a bijection.
* `Jacobi.ThinRing.exists_ring_limit`: the limit.
-/

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Jacobi.ThinRing

open Strands Braid BraidGroup StrandChord GradedCompletion
open Convergence (Config)

/-- Along a bijection of the strands the closure is that along the conjugate permutation. -/
theorem braidClosure_chordImage_cable {n : ℕ} (e τ : Equiv.Perm (Fin n)) (x₀ x₁ : Fin n)
    (y : StrandSeries n) (v : CompletedChordAlgebra ℂ (Fin 1)) :
    braidClosure ℂ (e⁻¹ * τ * e) x₀
        (chordImage ℂ (Fin n) (cable (fun k => some (e k)) y) *
          CompletedChordAlgebra.pull ℂ (fun _ => some 0) v) =
      braidClosure ℂ τ x₁
        (chordImage ℂ (Fin n) y * CompletedChordAlgebra.pull ℂ (fun _ => some 0) v) := by
  set z := chordImage ℂ (Fin n) y * CompletedChordAlgebra.pull ℂ (fun _ => some 0) v with hz
  have hp : chordImage ℂ (Fin n) (cable (fun k => some (e k)) y) *
      CompletedChordAlgebra.pull ℂ (fun _ => some 0) v =
        CompletedChordAlgebra.pull ℂ (fun k => some (e k)) z := by
    rw [hz, map_mul, CompletedChordAlgebra.pull_pull, pull_chordImage]
    rfl
  refine GradedCompletion.ext fun d => ?_
  rw [hp, component_braidClosure, component_braidClosure, CompletedChordAlgebra.component_pull]
  have key := ChordAlgebra.closurePerm_mul_comm ℂ e⁻¹ (τ * e) x₀ x₁ 1
    (component (ChordAlgebra.degreePart ℂ (Fin n)) d z)
  rw [one_mul, map_one, mul_one, ← mul_assoc, mul_assoc τ, mul_inv_cancel, mul_one] at key
  exact congrArg _ key

/-- **The limit at the polygons of words.** -/
theorem exists_ring_limit
    (hfam : ∀ R : RingData,
      IsDensityFamily (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)))
        (movingPieceParameter (n := R.laps)))
    (hcircle : ∀ (R : RingData) (d : ℕ), ∀ s ∈ Finset.range (2 * d + 1),
      ∀ D : Diagram (Fin (2 * d - s)) (Fin s), D.IsLoopFree → D.IsLegLinked →
        Tendsto (fun ε => D.knotConfigurationIntegral (ringCurve R ε)) (𝓝[>] (0 : ℝ))
          (𝓝 (circleSum (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)))
            (movingPieceParameter (n := R.laps)) 0 (2 * Real.pi)
            (fun _ _ (c : Config _ _) => c.1) (baseDensity R.base) increasingSet
            (List.finRange R.laps) d D))) :
    ∃ (m : ℤ) (u : CompletedChordAlgebra ℂ (Fin 1)),
      component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1 ∧
      component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 u =
        ((m : ℂ) / 2) • ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
        (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        IsClosedBraidFrom w f C →
        ∃ (L : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (w' : List (Fin (n - 1) × Bool)),
          BraidGroup.mk n (FreeGroup.mk w') =
            BraidGroup.mk n (FreeGroup.mk w) * dualGarside n ^ ((n : ℤ) * -m) ∧
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsotopicB (L ε)) ∧
          ∀ (d : ℕ) (ℓ : Module.Dual ℂ (ClosedSpace ℂ)),
            Tendsto (fun ε => ℓ (component _ d (knotConfigurationSeries ℂ (L ε)))) (𝓝[>] (0 : ℝ))
              (𝓝 (ℓ (component _ d
                (braidClosure ℂ (toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
                  (chordImage ℂ (Fin n) (halfTurnWord n w') *
                    CompletedChordAlgebra.pull ℂ (fun _ => some 0) u))))) := by
  obtain ⟨K, φ, V, N, δ, m, hφ, hφp, hV, hN, horth, htan, hδ, hδπ, hflat, hgauss, hring⟩ :=
    exists_ring_family
  refine ⟨m, chordImage ℂ (Fin 1) (macroSeries (baseDensity (K 0)) increasingSet),
    component_zero_chordImage_baseSeries K, by
      rw [component_one_chordImage_baseSeries K, hgauss]
      push_cast
      rfl, fun n w f C hC => ?_⟩
  obtain ⟨w', hw', hwp, R, hbase, hlaps, hshift, L, hL⟩ := hring n w f C hC
  subst hlaps
  have : NeZero R.laps := ⟨R.laps_pos.ne'⟩
  refine ⟨L, w', hw', hL.mono fun ε h => h.2, fun d ℓ => ?_⟩
  have hπ := Real.pi_pos
  have hlen : (0 : ℝ) < w'.length + 1 := by positivity
  set a := δ / (w'.length + 1) * w'.length with ha
  have ha0 : 0 ≤ a := by positivity
  have haδ : a < δ := by
    rw [ha, div_mul_eq_mul_div, div_lt_iff₀ hlen]
    nlinarith
  -- the straight part of the base
  have hd0 : deriv (K 0) 0 ≠ 0 := K.deriv_ne_zero 0 0
  have hderiv : ∀ u, |u| < δ → deriv R.base u = ‖deriv (K 0) 0‖ • V (φ 0) := fun u hu => by
    have hlin : ∀ᶠ v in 𝓝 u, R.base v = K 0 0 + v • deriv (K 0) 0 := by
      filter_upwards [(continuous_abs.tendsto u).eventually (gt_mem_nhds hu)] with v hv
      rw [hbase]
      exact (hflat v hv.le).2
    rw [Filter.EventuallyEq.deriv_eq hlin, deriv_const_add,
      deriv_smul_const differentiableAt_fun_id, deriv_id'', one_smul,
      ← htan 0, Knot.unitTangent, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hd0), one_smul]
  have hspeed : ∀ u, deriv R.base u = ‖deriv R.base u‖ • V (φ u) := fun u => by
    rw [hbase, ← htan u, Knot.unitTangent, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 u)), one_smul]
  -- the laps in the order of the circle
  have hcyc : ∀ x y, (strandPerm w').SameCycle x y := fun x y => by
    obtain ⟨c, hc, -⟩ := hC.1 x
    obtain ⟨c', hc', -⟩ := hC.1 y
    rw [Subsingleton.elim c 0] at hc
    rw [Subsingleton.elim c' 0] at hc'
    exact hwp ▸ hc.symm.trans hc'
  have hpow : ∀ k, Function.Injective fun i : Fin R.laps =>
      (strandPerm w' ^ i.val) (k : Fin R.laps) := fun k i j hij => by
    refine Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := strandPerm w') (x := k)
      ?_ ?_ (by simpa only [Equiv.Perm.iterate_eq_pow] using hij)) <;>
      rw [Set.mem_Iio, minimalPeriod_eq_of_forall_sameCycle hcyc k]
    · exact i.isLt
    · exact j.isLt
  set e := Equiv.ofBijective _ ((Finite.injective_iff_bijective).1 (hpow (f 0))) with he
  have hstep : ∀ i : ℕ, ∀ hi : i < R.laps, (e⁻¹ * strandPerm w' * e)^[i] 0 = ⟨i, hi⟩ := by
    intro i hi
    have hconj : (e⁻¹ * strandPerm w' * e) ^ i = e⁻¹ * strandPerm w' ^ i * e := by
      nth_rw 2 4 [← inv_inv e]
      exact conj_pow
    rw [← Equiv.Perm.coe_pow, hconj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    apply e.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    simp [he]
  set σ := (e⁻¹ * strandPerm w' * e)⁻¹ with hσ
  have horder : List.iterate (⇑σ⁻¹) 0 (Fintype.card (Fin R.laps)) = List.finRange R.laps := by
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    rw [List.getElem_iterate, List.getElem_finRange, hσ, inv_inv, hstep i (by simpa using hi)]
    rfl
  have hσmem : ∀ i, i ∈ List.iterate (⇑σ⁻¹) 0 (Fintype.card (Fin R.laps)) := fun i => by
    rw [horder]; exact List.mem_finRange i
  -- the series of the pieces
  have hH := pieceSeries_laps R hφp horth hδ hδπ (norm_pos_iff.2 hd0)
    (fun u hu => (hflat u hu).1) hderiv w' (f 0) hshift (hfam R)
    (iterated_eq_zero_of_retraced_frame hφ hV hN horth (by linarith)
      ((hflat a (abs_le.2 ⟨by linarith, haδ.le⟩)).1.trans (by simpa using (hφp 0).symm))
      (Ioo_subset_Ioo ha0 le_rfl)
      ((contDiff_infty_iff_deriv.1 R.base_smooth).2.differentiable (by simp)).differentiableOn
      (fun u _ => R.base_immersed u) (fun u _ => hspeed u) (h := hfam R) fun k => by
        refine ⟨![(((strandPerm w') ((strandPerm w' ^ k.val) (f 0))).val : ℝ), 0],
          fun u hu => ?_⟩
        have hn : ((R.laps : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
        have hper : ∀ (i : ℕ) (c : Fin R.laps), Polygon.feetLoop w' δ c (u + i * (2 * Real.pi)) =
            Polygon.feetLoop w' δ ((strandPerm w' ^ i) c) u := by
          intro i
          induction i with
          | zero => simp
          | succ i ih =>
            intro c
            rw [show u + ((i + 1 : ℕ) : ℝ) * (2 * Real.pi) = u + i * (2 * Real.pi) + 2 * Real.pi by
              push_cast; ring, Polygon.feetLoop_add_two_pi, ih, pow_succ]
            rfl
        rw [lapLine, hshift, show (R.laps : ℝ) * ((u + 2 * Real.pi * (k : ℕ)) / R.laps) =
            u + (k : ℕ) * (2 * Real.pi) by field_simp, hper, hφp.nat_mul k u,
          Polygon.feetLoop_of_mem_Ico w' δ _ ⟨by linarith [hu.1], hu.2⟩,
          Polygon.turnPath_of_length_le w' _ (by
            rw [le_div_iff₀ hδ]
            have h1 := hu.1
            rw [div_mul_eq_mul_div, div_lt_iff₀ hlen] at h1
            linarith)]
        simp [frameFeet])
  -- the limit along the laps
  have hsf : ∀ t s : ℕ, SigmaFinite (volume : Measure (Config t s)) := fun t s => by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hlim := tendsto_component_knotConfigurationSeries (𝓝[>] (0 : ℝ)) L (hfam R)
    (Y := fun t s => Config t s) (key := fun _ _ (c : Config _ _) => c.1)
    (F := baseDensity (K 0)) (R := increasingSet)
    (fun _ _ l => (measurable_pi_apply l).comp measurable_fst) measurableSet_increasingSet
    (integrable_baseDensity K) σ 0 hσmem
    (H := pieceSeries _ (movingPieceParameter (n := R.laps)) 0 (2 * Real.pi))
    (component_pieceSeries _ _ 0 (2 * Real.pi)) d
    (fun s hs D hD hD' => by
      rw [horder, ← hbase]
      refine (hcircle R d s hs D hD hD').congr' (hL.mono fun ε h => ?_)
      exact congrArg D.knotConfigurationIntegral (funext h.1).symm) ℓ
  have hτ : toPerm R.laps (BraidGroup.mk R.laps (FreeGroup.mk w)) = (strandPerm w')⁻¹ := by
    rw [hwp, strandPerm_eq_toPerm_inv, inv_inv]
  rw [hH, show (fun k : Fin R.laps => some ((strandPerm w' ^ k.val) (f 0))) =
      fun k => some (e k) from rfl,
    show σ = e⁻¹ * (strandPerm w')⁻¹ * e by rw [hσ]; group,
    braidClosure_chordImage_cable e _ 0 (f 0), ← hτ] at hlim
  exact hlim

end Jacobi.ThinRing

end
