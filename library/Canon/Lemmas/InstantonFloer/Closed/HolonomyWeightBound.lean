/-
The pointwise estimate on smooth functions of the transports.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeight

/-!
# The pointwise estimate

A smooth function of the transports round the loops, and its derivatives along a direction `b` of
connections, have derivatives in time and disc that are bounded after scaling by `ε`, wherever
`ε ^ i` times the integrals over the loops of the derivatives of order `i` and `i - 1` of the
connection are bounded.

## Main results

* `InstantonFloer.Closed.exists_norm_iteratedFDeriv_comp_loopArg_le`: the estimate.
-/

open Set
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}
  {q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M}

/-- Time and disc. -/
private abbrev P : Type := ℝ × EuclideanSpace ℝ (Fin 2)

/-- The transports of the weight along a line of connections are smooth. -/
theorem contDiff_loopArg_line
    (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k)) (L : ℝ) (j : Fin l)
    {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      loopArg e L q j (A + p.1 • b) p.2 := by
  have h := (contDiff_loopArg_family e hq L j (n := 1) hA (b := fun _ => b) fun _ => hb).comp
    (f := fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => ((fun _ : Fin 1 => p.1), p.2))
    ((contDiff_pi.2 fun _ => contDiff_fst).prodMk contDiff_snd)
  simpa [Function.comp_def] using h

/-- **The pointwise estimate.**  Where `ε ^ i` times the loop integrals of the orders `i` and
`i - 1` of `A`, `1 ≤ i ≤ m`, are at most `1` and those of `b`, `i ≤ m`, at most `B`, the
derivatives of order at most `m` of the `n`-th derivative along `b` of a smooth function of the
transports are bounded by `ε ^ (-i)` times a constant. -/
theorem exists_norm_iteratedFDeriv_comp_loopArg_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) → G} (hF : ContDiff ℝ ∞ F)
    (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k)) {L : ℝ}
    (hL : 2 * Real.pi + 1 ≤ L) (j : Fin l) (m n : ℕ) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A b : Form M) (x : ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ), IsConnection A →
      IsConnection b → |x.1| ≤ L - 1 → 0 < ε →
      (∀ k i, 1 ≤ i → i ≤ m →
        ε ^ i * (LinearTransport.loopIntegral L i (loopPullback e (q k) A) x.2 +
          LinearTransport.loopIntegral L (i - 1) (loopPullback e (q k) A) x.2) ≤ 1) →
      (∀ k i, i ≤ m →
        ε ^ i * (LinearTransport.loopIntegral L i (loopPullback e (q k) b) x.2 +
          LinearTransport.loopIntegral L (i - 1) (loopPullback e (q k) b) x.2) ≤ B) →
      ∀ i ≤ m, ε ^ i * ‖iteratedFDeriv ℝ i
        (fun z => _root_.iteratedDeriv n (fun s : ℝ => F (loopArg e L q j (A + s • b) z)) 0) x‖ ≤
          C := by
  choose Cf hCf0 hCf using fun k =>
    LinearTransport.exists_norm_iteratedFDeriv_fromBase_le (Y := EuclideanSpace ℝ (Fin 2)) L m k B
  set B' : ℝ := ∑ k ∈ Finset.range (n + 1), Cf k with hB'
  have hB'0 : 0 ≤ B' := Finset.sum_nonneg fun k _ => hCf0 k
  obtain ⟨C, hC0, hC⟩ :=
    LineJets.exists_norm_iteratedFDeriv_iteratedDeriv_comp_le
      (Z := ℝ × EuclideanSpace ℝ (Fin 2)) n m B' F hF
  refine ⟨C, hC0, fun A b x ε hA hb hx hε hAε hbε i hi => ?_⟩
  set v : ℝ × P → (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) := fun p =>
    loopArg e L q j (A + p.1 • b) (x + ε • p.2) with hv
  have hsm := contDiff_loopArg_line e hq L j hA hb
  have hvc : ContDiff ℝ ∞ v := by
    have h := hsm.comp (f := fun p : ℝ × P => (p.1, x + ε • p.2)) (by fun_prop)
    exact h
  have hx' := abs_le.1 hx
  -- the transport along one loop to a time, fixed or that of the point
  have hbase : ∀ (k : Fin l) (τ : ℝ), 1 ≤ τ + L → τ ≤ L → ∀ r ≤ n, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z : P => _root_.iteratedDeriv r (fun s : ℝ =>
        LinearTransport.fromBase L (loopPullback e (q k) (A + s • b)) ((τ, x.2) + ε • z)) 0) 0‖ ≤
          B' := by
    intro k τ h1 h2 r hr i hi
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => hCf0 k)
      (Finset.mem_range.2 (by omega : r < n + 1)))
    have h := hCf r (loopPullback e (q k) A) (loopPullback e (q k) b) (τ, x.2) ε
      (contDiff_loopPullback e (hq k) hA) (re_loopPullback e hA) (contDiff_loopPullback e (hq k) hb)
      h1 h2 (by simpa [abs_of_pos hε] using hAε k) (by simpa [abs_of_pos hε] using hbε k) i hi
    simpa only [loopPullback_add_smul] using h
  have hline : ∀ k, ContDiff ℝ ∞ fun p : ℝ × P =>
      LinearTransport.fromBase L (loopPullback e (q k) (A + p.1 • b)) p.2 := fun k =>
    (contDiff_loopArg_line e hq L k hA hb).fst.fst
  set pr : P →L[ℝ] P :=
    (0 : P →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))) with hpr
  have hprn : ‖pr‖ ≤ 1 := pr.opNorm_le_bound zero_le_one fun z => by
    simp [hpr, Prod.norm_def]
  have hfix : ∀ (k : Fin l) (τ : ℝ), 1 ≤ τ + L → τ ≤ L → ∀ r ≤ n, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z : P => _root_.iteratedDeriv r (fun s : ℝ =>
        LinearTransport.fromBase L (loopPullback e (q k) (A + s • b))
          (τ, (x + ε • z).2)) 0) 0‖ ≤ B' := by
    intro k τ h1 h2 r hr i hi
    have hg : ContDiff ℝ ∞ fun z : P => _root_.iteratedDeriv r (fun s : ℝ =>
        LinearTransport.fromBase L (loopPullback e (q k) (A + s • b)) ((τ, x.2) + ε • z)) 0 :=
      (LineJets.contDiff_iteratedDeriv_slice
        ((hline k).comp (f := fun p : ℝ × P => (p.1, (τ, x.2) + ε • p.2)) (by fun_prop)) r).comp
          (contDiff_const.prodMk contDiff_id)
    rw [show (fun z : P => _root_.iteratedDeriv r (fun s : ℝ =>
        LinearTransport.fromBase L (loopPullback e (q k) (A + s • b)) (τ, (x + ε • z).2)) 0) =
      (fun z : P => _root_.iteratedDeriv r (fun s : ℝ =>
        LinearTransport.fromBase L (loopPullback e (q k) (A + s • b)) ((τ, x.2) + ε • z)) 0) ∘ pr
      from funext fun z => by simp [hpr, Prod.smul_def],
      pr.iteratedFDeriv_comp_right (hg.of_le (mod_cast le_top)) 0 le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hprn)).trans ?_
    rw [map_zero]
    exact hbase k τ h1 h2 r hr i hi
  have hproj : ∀ (π : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) →L[ℝ] ℍ[ℝ]) (r i : ℕ)
      (u : Fin i → P), π (iteratedFDeriv ℝ i
        (fun z => _root_.iteratedDeriv r (fun s => v (s, z)) 0) 0 u) =
      iteratedFDeriv ℝ i (fun z => _root_.iteratedDeriv r (fun s => π (v (s, z))) 0) 0 u := by
    intro π r i u
    have h1 : (fun z => _root_.iteratedDeriv r (fun s => π (v (s, z))) 0) =
        π ∘ fun z => _root_.iteratedDeriv r (fun s => v (s, z)) 0 := funext fun z => by
      simp only [iteratedDeriv_eq_iteratedFDeriv, Function.comp_apply]
      exact congrFun (congrArg DFunLike.coe (π.iteratedFDeriv_comp_left
        (f := fun s => v (s, z)) (hvc.comp (by fun_prop)).contDiffAt
          (mod_cast le_top : (r : WithTop ℕ∞) ≤ ∞))) _
    have h2 : ContDiff ℝ ∞ fun z => _root_.iteratedDeriv r (fun s => v (s, z)) 0 :=
      (LineJets.contDiff_iteratedDeriv_slice hvc r).comp (contDiff_const.prodMk contDiff_id)
    rw [h1, π.iteratedFDeriv_comp_left h2.contDiffAt (mod_cast le_top : (i : WithTop ℕ∞) ≤ ∞)]
    rfl
  have hjets : ∀ r ≤ n, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z => _root_.iteratedDeriv r (fun s => v (s, z)) 0) 0‖ ≤ B' := by
    intro r hr i hi
    refine ContinuousMultilinearMap.opNorm_le_bound hB'0 fun u => ?_
    set T := iteratedFDeriv ℝ i (fun z => _root_.iteratedDeriv r (fun s => v (s, z)) 0) 0 u with hT
    have hp : 0 ≤ B' * ∏ a, ‖u a‖ := by positivity
    have key : ∀ (π : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) →L[ℝ] ℍ[ℝ]) {g : P → ℝ → ℍ[ℝ]},
        (∀ z s, π (v (s, z)) = g z s) →
        ‖iteratedFDeriv ℝ i (fun z => _root_.iteratedDeriv r (g z) 0) 0‖ ≤ B' →
        ‖π T‖ ≤ B' * ∏ a, ‖u a‖ := fun π g he hb => by
      rw [hT, hproj π r i u]
      simp only [he]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hb (by positivity))
    set H1 := ContinuousLinearMap.fst ℝ (ℍ[ℝ] × ℍ[ℝ]) (Fin l → ℍ[ℝ] × ℍ[ℝ])
    set H2 := ContinuousLinearMap.snd ℝ (ℍ[ℝ] × ℍ[ℝ]) (Fin l → ℍ[ℝ] × ℍ[ℝ])
    set p1 := ContinuousLinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]
    set p2 := ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]
    refine max_le (max_le ?_ ?_) ((pi_norm_le_iff_of_nonneg hp).2 fun k => max_le ?_ ?_)
    · refine key (p1.comp H1) (fun z s => rfl) ?_
      have h := hbase j x.1 (by linarith) (by linarith) r hr i hi
      exact h
    · exact key (p2.comp H1) (fun z s => rfl) (hfix j 0 (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) r hr i hi)
    · exact key (p1.comp ((ContinuousLinearMap.proj k).comp H2)) (fun z s => rfl)
        (hfix k (2 * Real.pi) (by linarith [Real.pi_pos]) (by linarith) r hr i hi)
    · exact key (p2.comp ((ContinuousLinearMap.proj k).comp H2)) (fun z s => rfl)
        (hfix k 0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) r hr i hi)
  have h := hC v 0 hvc hjets i hi
  have hfc : ContDiff ℝ ∞ fun z : P =>
      _root_.iteratedDeriv n (fun s : ℝ => F (loopArg e L q j (A + s • b) z)) 0 :=
    (LineJets.contDiff_iteratedDeriv_slice (hF.comp hsm) n).comp
      (contDiff_const.prodMk contDiff_id)
  have hscale := LineJets.iteratedFDeriv_comp_homothety hfc x ε i
  simp only [hv] at h
  rw [hscale, norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le i)] at h
  exact h

end InstantonFloer.Closed
