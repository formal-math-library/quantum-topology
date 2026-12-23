/-
The values of knots whose projections have curls.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.CrossingSquare
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.LoopSign
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.MaxMoves
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.Termination
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# The values of knots whose projections have curls

The value of a knot at a point of decorated space has the size `2 cosh (l / 2)`, where `l` is the
length of the projection.  Its sign is `(-1) ^ n`, where `n` is the greatest number of curls that
can be cut off one after another, plus one for a null-homotopic projection.

## Main results

* `FurtherTheory.RogerYang.IsGeneric.isCrossingLoop`: the lifts of closed curves in general
  position.
* `FurtherTheory.RogerYang.IsGeneric.knotValue_eq_neg_one_pow_mul`: the value of a knot with curls.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller Skein Skein.FrameSign
open Skein.KRel Skein.RogerYang Skein.RogerYang.Classical

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- An immersed closed curve does not come back in small steps. -/
theorem exists_forall_ne_of_immersed {γ : ℝ → Sbar} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0) (hper : Function.Periodic γ 1) :
    ∃ ε > 0, ∀ t, ∀ δ ∈ Ioc 0 ε, γ (t + δ) ≠ γ t := by
  choose U hU hinj using fun t => Manifold.exists_nhds_injOn_of_mfderiv_ne_zero
    ((hγ t).of_le (by simp)) (hd t)
  obtain ⟨ε, hε, h⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun t => interior (U t)) (fun _ => isOpen_interior)
    fun t _ => mem_iUnion.2 ⟨t, mem_interior_iff_mem_nhds.2 (hU t)⟩
  refine ⟨ε / 2, half_pos hε, fun t δ hδ e => ?_⟩
  obtain ⟨i, hi⟩ := h (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hfr : ∀ x, γ (x - ⌊t⌋) = γ x := fun x => by
    rw [← mul_one (⌊t⌋ : ℝ), hper.sub_int_mul_eq]
  have hmem : Int.fract t + δ ∈ Metric.ball (Int.fract t) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ.1]
    linarith [hδ.2]
  have := hinj i (interior_subset (hi hmem)) (interior_subset (hi (Metric.mem_ball_self hε)))
    (by rw [Int.fract, sub_add_eq_add_sub, hfr, hfr, e])
  linarith [hδ.1]

/-- Two different times of one period are different parameters of a closed core. -/
theorem not_sameParam_inl {n m : ℕ} {i : Fin n} {s t : ℝ} (h : s < t) (h' : t < s + 1) :
    ¬ SameParam (Sum.inl i : Fin n ⊕ Fin m) (.inl i) s t := by
  rintro ⟨-, rfl | ⟨-, z, rfl⟩⟩
  · exact h.false
  · have h1 : (0 : ℝ) < z := by linarith
    have h2 : (z : ℝ) < 1 := by linarith
    norm_cast at h1 h2
    omega

variable [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {p : ℍ → S}
  {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {i : Fin n} {l : C(ℝ, ℍ)}

/-- **The lifts of closed curves in general position** cross themselves in double points. -/
theorem IsGeneric.isCrossingLoop (hgen : IsGeneric V K) (hK : IsShadow V K) (hι : IsOpenEmbedding ι)
    (hp : IsLocalHomeomorph p) (hl : ∀ s, ι (p (l s)) = K (.inl i) s) {M : SL(2, ℝ)}
    (hM : ∀ t, l (t + 1) = M • l t) : IsCrossingLoop M l where
  continuous := l.continuous
  map_add_one := hM
  exists_step := by
    obtain ⟨ε, hε, h⟩ :=
      exists_forall_ne_of_immersed (hK.contMDiff i) (hK.mfderiv_ne i) (hK.periodic i)
    exact ⟨ε, hε, fun t δ hδ e => h t δ hδ (by rw [← hl, ← hl, e])⟩
  crossing s t hst hts e := hgen.exists_isCrossingSquare hK hι hp (κ := .inl i)
    l.continuous.continuousOn (fun u _ => hl u) (by simp) (by simp) e (not_sameParam_inl hst hts)
  double s t u hst htu hus e e' := by
    rcases hgen.double (.inl i) (.inl i) s (mem_univ _) t (mem_univ _) (by rw [← hl, ← hl, e])
      (not_sameParam_inl hst (htu.trans hus)) (hK.notMem i s) (.inl i) u (mem_univ _)
      (by rw [← hl, ← hl, e']) with h | h
    · exact not_sameParam_inl (hst.trans htu) hus h.symm
    · exact not_sameParam_inl htu (by linarith) h.symm

variable [T2Space S] {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {D : ℍ × Manifold.PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Ψ : ℍ × Manifold.PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}
  {hpA : IsFiniteAreaUniformization p} {x : DecoratedSpace ι} {f : C(Circle, S)}

open Classical in
/-- **The value of a knot with curls.**  Let the projection of a knot with vertical framing be in
general position.  The value of the knot is twice the hyperbolic cosine of half the length of the
projection, with the sign `(-1) ^ n`: here `n` is the greatest number of curls that can be taken off
one after another, plus one for a null-homotopic projection. -/
theorem IsGeneric.knotValue_eq_neg_one_pow_mul (hD : IsDirectionTransfer ι p D)
    (hΨ : IsSpinor ι j N p D Ψ) (hΓ : IsSpinGroup ι j N p (spinLifts ι p Ψ))
    (hι : IsOpenEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hN : Continuous N) (hx : FiniteAreaSpace.mk p hpA = x.forget)
    (hgen : IsGeneric (range ι)ᶜ K) (hK : IsShadow (range ι)ᶜ K) {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam (range ι)ᶜ c a)
    (hc : ∀ s t, |t| ≤ 1 → (c i (s, t)).1 = K (.inl i) s)
    (hf : ∀ s : ℝ, ι (f (Circle.exp (2 * Real.pi * s))) = K (.inl i) s) :
    knotValue ι j N p (spinLifts ι p Ψ) (c i) =
      (-1) ^ (maxMoves (loopCurl ι) (K (.inl i)) + if IsNullPart ι (K (.inl i)) 0 1 then 1 else 0) *
        ((2 * Real.cosh (FiniteAreaSpace.lengthFunction f x.forget / 2) : ℝ) : ℂ) := by
  obtain ⟨⟨hs, hper, himm, -⟩, -⟩ := h
  have hu := hΓ.isUniformization
  have hcov := isCoveringMap_of_orbits _ p hu.2.1 hu.2.2.1 hu.2.2.2
  have hc0 : ∀ s, (c i (s, 0)).1 = K (.inl i) s := fun s => hc s 0 (by simp)
  obtain ⟨l, M, hM, hl, hlM⟩ := exists_lift_loop hΓ hι.isEmbedding (hK.contMDiff i).continuous
    (hK.periodic i) fun s => not_not.1 (hK.notMem i s)
  have hMl : M • l 0 = l 1 := by rw [← hlM, zero_add]
  have hval := knotValue_eq hΓ hι.injective (fun s => (hl s).trans (hc0 s).symm) hM hMl
  rw [bandLoop_of_vertical hτ hN (hs i) (hper i) (fun s => himm i s 0 (by simp))
    fun s t ht => (hc s t ht).trans (hc0 s).symm] at hval
  obtain ⟨σ, hval, hsec⟩ : ∃ σ : ℤˣ, knotValue ι j N p (spinLifts ι p Ψ) (c i) =
      ((σ : ℤ) : ℂ) * ((M 0 0 + M 1 1 : ℝ) : ℂ) ∧ IsSecantLift l (signMatrix σ * M) :=
    ⟨_, hval, (hΨ.eventually_isFrameLiftOn_secantDir hD hι.injective rfl hu
      (fun s => (c i (s, 0)).1)
      (contMDiff_fst.comp ((hs i).comp (contDiff_id.prodMk contDiff_const).contMDiff))
      (fun s => mfderiv_core_ne_zero ((hs i).mdifferentiableAt (by simp))
        (fun t ht => (hc s t ht).trans (hc0 s).symm) (himm i s 0 (by simp)))
      (fun s => congrArg Prod.fst (hper i s 0)) l M (fun s => (hl s).trans (hc0 s).symm) hM hMl).2⟩
  -- the sign of the lift
  have hloop := hgen.isCrossingLoop hK hι hu.2.2.1 hl hlM
  obtain ⟨q, hq, hlen, hmax⟩ := exists_longest_loopCuts hι.injective hcov hloop hl
    (hgen.bddAbove_loopCurl hK ι i)
  rw [← hq] at hloop hmax hsec
  obtain ⟨k₁, k₂⟩ := hloop.eq_and_two_le_of_longest q hmax hsec
  rw [trace_signMatrix_mul] at k₂
  have hnull : IsNullPart ι (K (.inl i)) 0 1 ↔ l 0 = l 1 :=
    exists_nullhomotopic_iff hι.injective hcov zero_le_one l.continuous.continuousOn fun u _ => hl u
  have hone : ∀ z : ℍ, M • z = z → M = 1 := fun z hz =>
    hΓ.eq_of_smul_eq hM (one_mem _) (hz.trans (one_smul _ z).symm)
  rw [← hlen, ← norm_knotValue hΓ hι.isEmbedding hx fun s => (hf s).trans (hc0 s).symm, hval,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  set v := ((σ : ℤ) : ℝ) * (M 0 0 + M 1 1) with hv
  set k := q.length + if IsNullPart ι (K (.inl i)) 0 1 then 1 else 0 with hk
  have hpos : 0 ≤ (-1) ^ k * v := by
    rw [hk]
    split_ifs with h01
    · rw [hnull] at h01
      have hM1 : M = 1 := hone (l 0) (hMl.trans h01.symm)
      rw [hv, ← trace_signMatrix_mul, k₁ fun z => by rw [hM1, one_smul]]
      rcases Nat.even_or_odd (q.length + 1) with h2 | h2 <;> simp [h2.neg_one_pow]
    · rw [hnull] at h01
      exact zero_le_two.trans (k₂ fun z hz => h01 (by rw [← hMl, hone z hz, one_smul]))
  clear_value v
  have habs : |v| = (-1) ^ k * v := by
    rw [← abs_of_nonneg hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]
  push_cast
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end FurtherTheory.RogerYang
