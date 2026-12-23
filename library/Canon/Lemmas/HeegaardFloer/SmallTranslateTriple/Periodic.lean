/-
The periodic domains of the triple of a small translate and its number of a class of triangles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Extension
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# Periodic domains of a small translate

A circle crosses its translate once in each direction, so every intersection number and the
signature are zero.  A periodic domain is one of the two first families plus one of a translate
pair of index zero.  So, when the periodic classes of disks of the first end have index twice
their multiplicity at the basepoint, the Chern class of every class of triangles vanishes on all
domains and the number `(c₁² - 2 χ - 3 σ) / 4` is zero.

## Main results

* `FloerAnalysis.IsPointedTriple.isTripleSignature_zero`: no signature without crossings.
* `FloerAnalysis.SmallTranslate.IsSetting.hasTriangleShift_zero`: the number of a class.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A common point of two of three families is on the others of one. -/
theorem notMem_otherCircles_iff {g : Fin d → Circle → S} {T : Set S}
    (hg : Pairwise (Function.onFun Disjoint (range ∘ g))) {i : Fin d} {u : Circle} :
    g i u ∉ otherCircles g T i ↔ g i u ∉ T := by
  refine ⟨fun h hT => h (Or.inl hT), fun h hm => ?_⟩
  rcases hm with hm | hm
  · exact h hm
  · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (hg (Ne.symm hj)) (mem_range_self u) hm

/-- **A periodic domain without boundary vanishes** off the circles. -/
theorem IsPointedTriple.eq_zero_of_boundary_zero (h : IsPointedTriple a b c z) {P : S → ℤ}
    (hP : HasPeriodicBoundary a b c z P 0 0 0) : ∀ p ∈ offTriple a b c, P p = 0 := by
  have := h.1.connectedSpace
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := h
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  have hc' := hc.isCurveFamily
  set C : Fin 3 → Fin d → Circle → S := ![a, b, c] with hCdef
  have hU : (⋃ i, Manifold3.circleSet (C i)) =
      Manifold3.circleSet a ∪ Manifold3.circleSet b ∪ Manifold3.circleSet c := by
    ext p
    simp only [hCdef, mem_iUnion, mem_union, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    simp [or_assoc]
  set A := Manifold3.circleSet a
  set B := Manifold3.circleSet b
  set E := Manifold3.circleSet c
  set Z : Set S := A ∩ B ∪ A ∩ E ∪ B ∩ E with hZ
  have hZf : Z.Finite := ((finite_curves_inter ha' hb' hab.crosses).union
    (finite_curves_inter ha' hc' hac.crosses)).union (finite_curves_inter hb' hc' hbc.crosses)
  have hz : z ∉ A ∪ B ∪ E := fun h => h.elim (fun h => h.elim ha.2.2.2 hb.2.2.2) hc.2.2.2
  intro p hp
  refine HS.eq_zero_of_hasJump_zero (C := C) (fun i => ?_) hZf (fun i i' hii => ?_) (g := P)
    (by rw [hU]; exact hP.1) (fun i k θ hk => ?_) (y₀ := z) (by rw [hU]; exact hz) ?_ hP.2.1 p
    (fun hm => hm.elim (fun hm => hp (hU ▸ hm)) fun hm => hp ?_)
  · fin_cases i <;> assumption
  · intro q ⟨hq, hq'⟩
    fin_cases i <;> fin_cases i' <;> simp [hCdef] at hii hq hq' <;>
      simp [hZ, A, B, E, hq, hq']
  · have hT : ∀ {g : Fin d → Circle → S} {T : Set S} {j : Fin d → ℤ},
        Pairwise (Function.onFun Disjoint (range ∘ g)) → (j = 0) →
        (∀ i, HasCircleJump P (otherCircles g T i) (g i) (j i)) →
        g k (Circle.exp θ) ∉ T → HasJump P (g k) θ 0 := fun hg hj hJ hgT => by
      subst hj
      exact Translates.hasJump_of_hasCircleJump (hJ k) ((notMem_otherCircles_iff hg).2 hgT)
    have hm : ∀ g : Fin d → Circle → S, g k (Circle.exp θ) ∈ Manifold3.circleSet g :=
      fun g => mem_iUnion.2 ⟨k, mem_range_self _⟩
    fin_cases i <;> simp [hCdef] at hk ⊢
    · exact hT ha.2.1 rfl hP.2.2.1 fun h => hk (by
        rcases h with h | h <;> simp [hZ, A, B, E, hm a, h])
    · exact hT hb.2.1 rfl hP.2.2.2.1 fun h => hk (by
        rcases h with h | h <;> simp [hZ, A, B, E, hm b, h])
    · exact hT hc.2.1 rfl hP.2.2.2.2 fun h => hk (by
        rcases h with h | h <;> simp [hZ, A, B, E, hm c, h])
  · exact fun hm => hz (by rcases hm with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ <;> simp [h])
  · rcases hm with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ <;> simp [A, B, h]

/-- **Finitely many periodic domains span all of them.** -/
theorem IsPointedTriple.exists_spanning (h : IsPointedTriple a b c z) :
    ∃ (N : ℕ) (P : Fin N → S → ℤ), (∀ i, IsTriplyPeriodicDomain a b c z (P i)) ∧
      ∀ R, IsTriplyPeriodicDomain a b c z R →
        ∃ r : Fin N → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ i, r i * P i p := by
  have hzero : HasPeriodicBoundary a b c z 0 0 0 0 :=
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _⟩
  let V : Submodule ℤ ((Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) :=
    { carrier := {J | ∃ P, HasPeriodicBoundary a b c z P J.1 J.2.1 J.2.2}
      add_mem' := fun {J K} ⟨P, hP⟩ ⟨Q, hQ⟩ =>
        ⟨_, by simpa only [one_smul, Prod.fst_add, Prod.snd_add] using hP.combination 1 1 hQ⟩
      zero_mem' := ⟨0, hzero⟩
      smul_mem' := fun m J ⟨P, hP⟩ => ⟨_, by
        simpa only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd] using hP.combination m 0 hP⟩ }
  obtain ⟨N, J, hJ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  have hmem : ∀ i, ∃ P, HasPeriodicBoundary a b c z P (J i).1 (J i).2.1 (J i).2.2 := fun i =>
    show J i ∈ V from hJ ▸ Submodule.subset_span (mem_range_self i)
  choose P hP using hmem
  refine ⟨N, P, fun i => ⟨_, _, _, hP i⟩, fun R ⟨ja, jb, jc, hR⟩ => ?_⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
    (show (ja, jb, jc) ∈ Submodule.span ℤ (range J) from hJ.symm ▸ ⟨R, hR⟩)
  have hd := hR.combination 1 (-1) (HasPeriodicBoundary.sum r hP)
  refine ⟨r, fun p hp => ?_⟩
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg (fun q => q.2.1) hr
  have h3 := congrArg (fun q => q.2.2) hr
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] at h1 h2 h3
  have e := h.eq_zero_of_boundary_zero (P := _) (by
    convert hd using 1 <;> funext j <;> simp [← h1, ← h2, ← h3, Finset.sum_apply]) p hp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul] at e
  linarith

/-- **No signature without crossings.** -/
theorem IsPointedTriple.isTripleSignature_zero (h : IsPointedTriple a b c z)
    (h0 : ∀ i j, algebraicIntersection (b i) (c j) = 0) : IsTripleSignature a b c z 0 := by
  obtain ⟨N, P, hP, hspan⟩ := h.exists_spanning
  refine ⟨N, P, 0, hP, fun R hR => ?_, fun i j => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hspan R hR
    exact ⟨1, r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩
  · obtain ⟨ja, jb, jc, hi⟩ := hP i
    obtain ⟨ja', jb', jc', hj⟩ := hP j
    exact ⟨_, _, _, _, _, _, hi, hj, by simp [h0]⟩
  · have hp : (Multiset.replicate N (0 : ℝ)).filter (fun x => 0 < x) = 0 :=
      Multiset.filter_eq_nil.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx]
    have hn : (Multiset.replicate N (0 : ℝ)).filter (fun x => x < 0) = 0 :=
      Multiset.filter_eq_nil.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx]
    simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly_zero,
      Multiset.nsmul_singleton, hp, hn]

namespace SmallTranslate

open Isotopy (IsBand IsBandFamily bandCurve bandDeriv wave)

/-- The velocity of the graph of a small wave. -/
theorem velocity_bandCurve {K : Set S} {G : Fin d → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {w : ℝ × ℝ} (hw : |w.1| + |w.2| < 1) (j : Fin d) (s : ℝ) :
    velocity (bandCurve G w j) (Circle.exp s) =
      bandDeriv (G j) (s, wave w s) (1, wave (-w.2, w.1) s) :=
  (hG.isBand j).velocity_eq ((hG.isCurveFamily_bandCurve hw).contMDiff j)
    ((hasDerivAt_id s).prodMk (Isotopy.hasDerivAt_wave w s))
    (Eventually.of_forall fun r => hG.bandCurve_exp hw j r)

namespace IsSetting

variable {G : Fin d → ℝ × ℝ → S} {L : Fin d → Fin d → Set ℝ} {φ η : ℝ}
  (hS : IsSetting a b z G L φ)

include hS

/-- **A circle crosses its translate once in each direction.** -/
theorem algebraicIntersection_translate (hη : 0 < η) (hη' : η ≤ 1 / 16) (i j : Fin d) :
    algebraicIntersection (b i) (bandCurve G (shift η φ) j) = 0 := by
  have hv := (abs_shift_le hη.le φ).trans_lt (by linarith : 2 * η < 1)
  unfold algebraicIntersection
  rcases eq_or_ne i j with rfl | hij
  · have hset : {p : Circle × Circle | b i p.1 = bandCurve G (shift η φ) i p.2} =
        {(Circle.exp φ, Circle.exp φ), (Circle.exp (φ + π), Circle.exp (φ + π))} := by
      refine Subset.antisymm ?_ ?_
      · rintro ⟨u, u'⟩ he
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u'
        rw [mem_ofPred_eq, hS.upper_exp, hS.translate_exp hη.le hη'] at he
        obtain ⟨-, h0, k, rfl⟩ := hS.exists_eq_of_upper_eq_translate hη hη' he
        have hk : Circle.exp (t + k * (2 * π)) = Circle.exp t :=
          Circle.exp_eq_exp.2 ⟨k, rfl⟩
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
        rcases Int.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · refine Or.inl ?_
          have : Circle.exp t = Circle.exp φ := Circle.exp_eq_exp.2 ⟨l, by push_cast at hm; linarith⟩
          simp [hk, this]
        · refine Or.inr ?_
          have : Circle.exp t = Circle.exp (φ + π) :=
            Circle.exp_eq_exp.2 ⟨l, by push_cast at hm; linarith⟩
          simp [hk, this]
      · rintro _ (rfl | rfl)
        · simp [mem_ofPred_eq, hS.upper_exp, hS.translate_exp hη.le hη']
        · show b i (Circle.exp (φ + π)) = bandCurve G (shift η φ) i (Circle.exp (φ + π))
          rw [hS.upper_exp, hS.translate_exp hη.le hη']
          simp
    have hne : (Circle.exp φ, Circle.exp φ) ≠ (Circle.exp (φ + π), Circle.exp (φ + π)) := fun e => by
      apply hS.corner_ne i
      rw [← hS.upper_exp, ← hS.upper_exp,
        show Circle.exp φ = Circle.exp (φ + π) from (congrArg Prod.fst e :)]
    rw [hset, finsum_mem_pair hne]
    have key : ∀ s : ℝ, wave (shift η φ) s = 0 →
        ((starRingEnd ℂ) (velocity (b i) (Circle.exp s)) *
          velocity (bandCurve G (shift η φ) i) (Circle.exp s)).im =
        wave (-(shift η φ).2, (shift η φ).1) s *
          signedArea (bandDeriv (G i) (s, 0) ((1 : ℝ), (0 : ℝ)))
            (bandDeriv (G i) (s, 0) ((0 : ℝ), (1 : ℝ))) := by
      intro s hs
      rw [← hS.core, velocity_bandCurve hS.bands (by simp) i s,
        velocity_bandCurve hS.bands hv i s, hs]
      simp only [Isotopy.wave, Prod.fst_zero, Prod.snd_zero, neg_zero, zero_mul, add_zero]
      rw [show ∀ u w : ℂ, ((starRingEnd ℂ) u * w).im = signedArea u w from fun u w => by
          simp [signedArea]; exact rfl, Isotopy.signedArea_map]
      simp
    have h1 := key φ (by simp [wave_shift])
    have h2 := key (φ + π) (by simp [wave_shift])
    have hd1 : wave (-(shift η φ).2, (shift η φ).1) φ = η := by
      simp [Isotopy.wave, shift]
      linear_combination η * Real.sin_sq_add_cos_sq φ
    have hd2 : wave (-(shift η φ).2, (shift η φ).1) (φ + π) = -η := by
      rw [Isotopy.wave, Real.sin_add_pi, Real.cos_add_pi]
      simp [shift]
      linear_combination -η * Real.sin_sq_add_cos_sq φ
    rw [hd1] at h1
    rw [hd2] at h2
    simp only [crossingSign, h1, h2]
    rcases Surgery.forall_pos_or_forall_neg (hS.bands.isBand i) with h | h
    · rw [sign_pos (mul_pos hη (h _ (by simp))),
        sign_neg (mul_neg_of_neg_of_pos (neg_lt_zero.2 hη) (h _ (by simp)))]
      rfl
    · rw [sign_neg (mul_neg_of_pos_of_neg hη (h _ (by simp))),
        sign_pos (mul_pos_of_neg_of_neg (neg_lt_zero.2 hη) (h _ (by simp)))]
      rfl
  · rw [show {p : Circle × Circle | b i p.1 = bandCurve G (shift η φ) j p.2} = ∅ from
      eq_empty_of_forall_notMem fun ⟨u, u'⟩ he => ?_, finsum_mem_empty]
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u'
    rw [mem_ofPred_eq, hS.upper_exp, hS.translate_exp hη.le hη'] at he
    exact hij (hS.exists_eq_of_upper_eq_translate hη hη' he).1

variable [Nonempty S]

/-- **Periodic domains keep the shifted index.**  When the periodic classes of disks of the first
two families at `x` have index twice their multiplicity at `z`, every periodic domain of the
triple moves a class of triangles from `x` to a class of the same shifted index. -/
theorem exists_isTranslatedBy_hasShiftedIndex
    {c : Fin d → Circle → S} (hcdef : c = bandCurve G (shift η φ))
    (hT : IsPointedTriple a b c z) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    {x θ v : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x θ v)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b (c) z P) {F : ℤ}
    (hF : HasShiftedIndex z ψ F) :
    ∃ ψ', IsTranslatedBy ψ ψ' P ∧ HasShiftedIndex z ψ' F := by
  have hv := (abs_shift_le hη.le φ).trans_lt (by linarith : 2 * η < 1)
  obtain ⟨ja, jb, jc, hb'⟩ := hP
  have hmult : ∀ {p : S}, p ∈ offTriple a b c →
      (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k) := fun hp =>
    ⟨fun k h => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have : IsEmpty (Fin d) := by subst hd; exact Fin.isEmpty'
    rw [Subsingleton.elim ja 0, Subsingleton.elim jb 0, Subsingleton.elim jc 0] at hb'
    refine ⟨ψ, ⟨0, fun p hp => ?_⟩, hF⟩
    obtain ⟨hpa, hpb, hpc⟩ := hmult hp
    obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (p := p) (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hpa hpb hpc ψ
    exact ⟨m, hm, by rwa [hT.eq_zero_of_boundary_zero hb' p hp, add_zero, add_zero]⟩
  have := hT.1.compactSpace
  have := hT.1.connectedSpace
  obtain ⟨hType, ha, hb, hc, hab, hac, hbc, -⟩ := hT
  have hA := ha.isCurveFamily
  have hB := hb.isCurveFamily
  have hC := hc.isCurveFamily
  set A := Manifold3.circleSet a
  set B := Manifold3.circleSet b
  set E := Manifold3.circleSet c
  -- the class of the translate pair
  obtain ⟨φT, fT, hfT, hμT, hout, hjT, hjT'⟩ :
      ∃ (φT : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (fT : S → ℤ),
        IsDomain (range ∘ b) (range ∘ c) φT fT ∧ IsMaslovIndex (range ∘ b) (range ∘ c) φT 0 ∧
        (∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → fT p = 0) ∧
        (∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump fT (b k) t (-jc k)) ∧
        ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump fT (c k) t (- -jc k) := by
    have hb0 := hS.core
    subst hb0 hcdef
    exact hS.bands.exists_periodicClass (by simp) hv (Ne.symm (shift_ne_zero hη φ)) hθ.1 hθ.2 _
  have hzG : fT z = 0 := hout z fun i q hq e => hS.bands.notMem i q hq e
  have hoffBC : ∀ p, p ∉ B → p ∉ E → p ∈ offCurves (range ∘ b) (range ∘ c) := fun p h₁ h₂ h =>
    h.elim h₁ h₂
  have hcl : IsClosed (A ∪ B ∪ E) :=
    ((isClosed_circleSet hA).union (isClosed_circleSet hB)).union (isClosed_circleSet hC)
  set P₀ : S → ℤ := P - fT with hP₀
  have hloc : ∀ y ∈ offTriple a b c, ∀ᶠ w in 𝓝 y, P₀ w = P₀ y := fun y hy => by
    filter_upwards [HS.eventually_eq_of_components hcl hb'.1 hy, hfT.eventually_eq hB hC
      (hoffBC y (fun h => hy (Or.inl (Or.inr h))) fun h => hy (Or.inr h))] with w h₁ h₂
    simp [hP₀, h₁, h₂]
  obtain ⟨g, hgP, hg⟩ := exists_extension hA hB hC hloc fun k t ht => by
    have h₁ := Translates.hasJump_of_hasCircleJump (hb'.2.2.2.2 k)
      ((notMem_otherCircles_iff hc.2.1).2 ht)
    have h₂ := h₁.sub (hjT' k t fun j hj => ht (Or.inr (mem_iUnion.2 ⟨j, hj⟩)))
    simpa using h₂
  have hja : ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump g (a k) t (ja k) :=
    fun k t ht => hasJump_extension hA (isClosed_circleSet hB) (isClosed_circleSet hC)
      (finite_curves_inter hA hC hac.crosses) (fun y h₁ h₂ => hg y fun h => h.elim h₁ h₂)
      (fun y h₁ h₂ h₃ => hgP fun h => h.elim (fun h => h.elim h₁ h₂) h₃) (P := P₀) (fun s h₁ h₂ => by
        have hP := Translates.hasJump_of_hasCircleJump (hb'.2.2.1 k)
          ((notMem_otherCircles_iff ha.2.1).2 fun h => h.elim h₁ h₂)
        have hT : HasJump fT (a k) s 0 := by
          have ev := (tendsto_sidePoint (a k) s).eventually
            (hfT.eventually_eq hB hC (hoffBC _ h₁ h₂))
          have hneg : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) :=
            Continuous.tendsto' (by fun_prop) _ _ neg_zero
          filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds (hneg.eventually ev)]
            with e e₁ e₂
          rw [e₁, e₂, sub_self]
        simpa using hP.sub hT) fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact ht j hj
  have hjb : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) →
      HasJump g (b k) t (jb k + jc k) :=
    fun k t ht => hasJump_extension hB (isClosed_circleSet hA) (isClosed_circleSet hC)
      (finite_curves_inter hB hC hbc.crosses) (fun y h₁ h₂ => hg y fun h => h.elim h₂ h₁)
      (fun y h₁ h₂ h₃ => hgP fun h => h.elim (fun h => h.elim h₂ h₁) h₃) (P := P₀) (fun s h₁ h₂ => by
        have hP := Translates.hasJump_of_hasCircleJump (hb'.2.2.2.1 k)
          ((notMem_otherCircles_iff hb.2.1).2 fun h => h.elim h₁ h₂)
        simpa [sub_neg_eq_add] using
          hP.sub (hjT k s fun j hj => h₂ (mem_iUnion.2 ⟨j, hj⟩))) fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact ht j hj
  -- the class of the first pair
  obtain ⟨p, hp, hpx⟩ := hx.1
  obtain ⟨q, hq, hqx⟩ := hx.2
  choose s hs using fun k => (hp k)
  choose s' hs' using fun k => (hq k)
  choose s₀ hs₀ using fun k => Circle.exp_surjective (s k)
  choose s₀' hs₀' using fun k => Circle.exp_surjective (s' k)
  have hturn : ∀ (w : Fin d → ℝ) (j : Fin d → ℤ) (e : Fin d → Circle → S),
      (fun k => e k (Circle.exp (w k + j k * (2 * π)))) = fun k => e k (Circle.exp (w k)) :=
    fun w j e => funext fun k => congrArg (e k) (Circle.exp_eq_exp.2 ⟨j k, rfl⟩)
  have hs1 : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s₀ k))) = x := by
    rw [← hpx]; simp only [hs₀, hs]
  have hs2 : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s₀' k))) = x := by
    rw [← hqx]; simp only [hs₀', hs']
  have hgab : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ w in 𝓝 p, g w = g p := hg
  obtain ⟨φ₀, k₀, hφ₀⟩ : ∃ (φ₀ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (k₀ : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ₀ fun p => g p + k₀ := by
    have key : ∀ {d : ℕ}, d = 1 → Surface.IsOfType S d 0 0 → ∀ {a b : Fin d → Circle → S},
        IsCurveFamily a → IsCurveFamily b → Crosses a b → ∀ {x : SymmetricProductSpace S d}
        {s t s' t' : Fin d → ℝ},
        SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x →
        SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = x →
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = x →
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x →
        (∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ w in 𝓝 p, g w = g p) →
        (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
          HasJump g (a k) θ (crossCount θ (s k) (t k))) →
        (∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
          HasJump g (b k) θ (crossCount θ (s' k) (t' k))) →
        ∃ (φ₀ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (k₀ : ℤ),
          IsDomain (range ∘ a) (range ∘ b) φ₀ fun p => g p + k₀ := by
      intro d hd hS a b ha hb hab x s t s' t' h₁ h₂ h₃ h₄ h₅ h₆ h₇
      subst hd
      exact exists_isDomain_add_of_smallGenus hS le_rfl ha hb hab h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hja' : ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump g (a k) t
        (crossCount t (s₀ k) (s₀ k + ja k * (2 * π))) := fun k t ht => by
      rw [DomainDetermines.crossCount_add_int_mul]; exact hja k t ht
    have hjb' : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump g (b k) t
        (crossCount t (s₀' k) (s₀' k + (jb + jc) k * (2 * π))) := fun k t ht => by
      rw [DomainDetermines.crossCount_add_int_mul]; exact hjb k t ht
    rcases Nat.lt_or_ge 1 d with h2 | h1
    · obtain ⟨φ₀, hφ₀⟩ := exists_isDomain_of_jumps hA hB hab.crosses h2 hs1
        ((congrArg _ (hturn s₀ ja a)).trans hs1) hs2
        ((congrArg _ (hturn s₀' (jb + jc) b)).trans hs2) hgab hja' hjb'
      exact ⟨φ₀, 0, hφ₀.congr fun p _ => (add_zero _).symm⟩
    · exact key (by omega) hType hA hB hab.crosses hs1 ((congrArg _ (hturn s₀ ja a)).trans hs1)
        hs2 ((congrArg _ (hturn s₀' (jb + jc) b)).trans hs2) hgab hja' hjb'
  -- the class
  obtain ⟨μ, n, hμ, hn, rfl⟩ := hF
  have hz3 : z ∈ offTriple a b c := fun h => h.elim
    (fun h => h.elim ha.2.2.2 hb.2.2.2) hc.2.2.2
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hA hB hab.crosses φ₀
  have hoffAB : ∀ p ∈ offTriple a b c, p ∈ offCurves (range ∘ a) (range ∘ b) := fun p hp h =>
    hp (Or.inl h)
  have hm₀ := fun p hp => (hφ₀ p (hoffAB p hp) _).2 rfl
  have hmT := fun p (hp : p ∈ offTriple a b c) => (hfT p
    (hoffBC p (fun h => hp (Or.inl (Or.inr h))) fun h => hp (Or.inr h)) _).2 rfl
  have h2 := h0 φ₀ μ₀ _ hμ₀ (hm₀ z hz3)
  refine ⟨spliceFirst φ₀ (spliceSecond φT ψ), ⟨k₀, fun p hp => ?_⟩, μ₀ + (0 + μ),
    g z + k₀ + (fT z + n), Polygon.isTriangleIndex_spliceFirst hA hB hC hab.crosses hbc.crosses
      hac.crosses hμ₀ (Polygon.isTriangleIndex_spliceSecond hA hB hC hab.crosses hbc.crosses
        hac.crosses hμT hμ), ?_, by rw [h2, hzG]; ring⟩
  · obtain ⟨hpa, hpb, hpc⟩ := hmult hp
    obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (p := p) (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hpa hpb hpc ψ
    refine ⟨m, hm, ?_⟩
    have := isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm₀ p hp)
      (isTriangleMultiplicity_spliceSecond hpa hpb hpc (hmT p hp) hm)
    simp only [show g p = P p - fT p from hgP hp] at this
    rwa [
      show P p - fT p + k₀ + (fT p + m) = m + P p + k₀ by ring] at this
  · obtain ⟨hpa, hpb, hpc⟩ := hmult hz3
    exact isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm₀ z hz3)
      (isTriangleMultiplicity_spliceSecond hpa hpb hpc (hmT z hz3) hn)

/-- **The number of a class of triangles of a small translate is zero.** -/
theorem hasTriangleShift_zero (hT : IsTwoHandleTriple a b (bandCurve G (shift η φ)) z 0)
    (hη : 0 < η) (hη' : η ≤ 1 / 16)
    {x θ v : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ bandCurve G (shift η φ)))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ bandCurve G (shift η φ))) x θ v) :
    HasTriangleShift z 0 ψ 0 := by
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hT.1
  have hsum := hT.1.isTripleSignature_zero (hS.algebraicIntersection_translate hη hη')
  have hzero : HasPeriodicBoundary a b (bandCurve G (shift η φ)) z 0 0 0 0 :=
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _⟩
  refine ⟨hT, 0, 0, ⟨0, 1, 0, one_pos, ⟨_, _, _, _, _, _, hzero, hzero, by simp⟩,
    fun P hP => ⟨0, ?_, ?_⟩, by simp⟩, hsum, by simp⟩
  · obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha.isCurveFamily hb.isCurveFamily
      hc.isCurveFamily hab.crosses hbc.crosses hac.crosses ψ
    obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (p := z) (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ bandCurve G (shift η φ)) (fun k h => ha.2.2.2 (mem_iUnion.2 ⟨k, h⟩))
      (fun k h => hb.2.2.2 (mem_iUnion.2 ⟨k, h⟩)) (fun k h => hc.2.2.2 (mem_iUnion.2 ⟨k, h⟩)) ψ
    have hF : HasShiftedIndex z ψ (μ - 2 * n) := ⟨μ, n, hμ, hn, rfl⟩
    obtain ⟨ψ₁, h₁, hF₁⟩ :=
      hS.exists_isTranslatedBy_hasShiftedIndex rfl hT.1 hη hη' hx hθ h0 ψ hP hF
    obtain ⟨ψ₂, h₂, hF₂⟩ :=
      hS.exists_isTranslatedBy_hasShiftedIndex rfl hT.1 hη hη' hx hθ h0 ψ hP.neg hF
    exact ⟨ψ₁, ψ₂, _, _, h₁, h₂, hF₁, hF₂, by ring⟩
  · obtain ⟨ja, jb, jc, hP⟩ := hP
    exact ⟨_, _, _, _, _, _, hzero, hP, by simp⟩

end IsSetting

end SmallTranslate

end FloerAnalysis

end
