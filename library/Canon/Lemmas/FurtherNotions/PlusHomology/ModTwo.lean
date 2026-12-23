/-
Homology over the integers and over the field with two elements.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

/-!
# Reduction of homology modulo two

A differential over the integers whose square is zero and its reduction modulo two have homology
groups with a map between them that carries the class of a cycle to the class of its reduction.  It
commutes with `U`, and its kernel are the doubled classes.

## Main results

* `FurtherNotions.PlusHomology.exists_reduction`: the map for two endomorphisms and their reductions.
* `FurtherNotions.PlusHomology.exists_plusReduction`: the map for the complexes `CF⁺`.
* `FurtherNotions.PlusHomology.count_cast_eq_levelCount`: where the disks of index one have signs, the
  signed counts of a diagram reduce to its counts modulo two.
-/

open scoped Manifold ContDiff Polynomial

namespace FurtherNotions.PlusHomology

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis

section Reduction

variable {B : Type*}

/-- Reduction of chains modulo two. -/
noncomputable abbrev mapTwo (B : Type*) : (B →₀ ℤ) →+ (B →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

/-- Every chain modulo two is a reduction. -/
theorem mapTwo_surjective : Function.Surjective (mapTwo B) :=
  Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective

/-- The chains that reduce to zero are the doubled ones. -/
theorem exists_of_mapTwo_eq_zero {v : B →₀ ℤ} (h : mapTwo B v = 0) : ∃ w, w + w = v := by
  refine ⟨v.mapRange (· / 2) rfl, Finsupp.ext fun b => ?_⟩
  have hb : ((v b : ℤ) : ZMod 2) = 0 := by simpa using DFunLike.congr_fun h b
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hb
  simp only [Finsupp.add_apply, Finsupp.mapRange_apply]
  omega

variable {U δ : Module.End ℤ (B →₀ ℤ)} {U₂ δ₂ : Module.End (ZMod 2) (B →₀ ZMod 2)}

/-- **Reduction of homology modulo two**: classes reduce to classes, compatibly with `U`, and those
that reduce to zero are the doubled ones. -/
theorem exists_reduction (h : Commute U δ) (h₂ : Commute U₂ δ₂)
    (hU : ∀ v, mapTwo B (U v) = U₂ (mapTwo B v)) (hδ : ∀ v, mapTwo B (δ v) = δ₂ (mapTwo B v))
    (hsq : ∀ v, δ (δ v) = 0) :
    ∃ f : polynomialHomology U δ →+ polynomialHomology U₂ δ₂,
      (∀ v, f ((Polynomial.X : ℤ[X]) • v) = (Polynomial.X : (ZMod 2)[X]) • f v) ∧
      ∀ v, f v = 0 ↔ ∃ w, w + w = v := by
  have hz : ∀ {v}, δ v = 0 → δ₂ (mapTwo B v) = 0 := fun hv => by rw [← hδ, hv, map_zero]
  obtain ⟨f, hf⟩ : ∃ f : polynomialHomology U δ →+ polynomialHomology U₂ δ₂,
      ∀ v (hv : δ v = 0), f (cycleClass h v hv) = cycleClass h₂ (mapTwo B v) (hz hv) := by
    choose r hr hrv using exists_cycleClass_eq h
    have key : ∀ a v (hv : δ v = 0), cycleClass h v hv = a →
        cycleClass h₂ (mapTwo B (r a)) (hz (hr a)) = cycleClass h₂ (mapTwo B v) (hz hv) := by
      rintro _ v hv rfl
      obtain ⟨u, hu⟩ := (cycleClass_eq_zero h (v := r (cycleClass h v hv) - v)
        (hv := by rw [map_sub, hr, hv, sub_zero])).1 (sub_eq_zero.2 (hrv (cycleClass h v hv)) :)
      exact cycleClass_eq h₂ ⟨mapTwo B u, by rw [← hδ, hu, map_sub]⟩
    refine ⟨AddMonoidHom.mk' (fun a => cycleClass h₂ (mapTwo B (r a)) (hz (hr a))) fun a b => ?_,
      fun v hv => key _ v hv rfl⟩
    refine (key (a + b) (r a + r b) (by rw [map_add, hr, hr, add_zero])
      (congrArg₂ (· + ·) (hrv a) (hrv b) :)).trans ?_
    have e : ∀ (w : B →₀ ZMod 2) (hw : δ₂ w = 0), w = mapTwo B (r a) + mapTwo B (r b) →
        cycleClass h₂ w hw = cycleClass h₂ (mapTwo B (r a)) (hz (hr a)) +
          cycleClass h₂ (mapTwo B (r b)) (hz (hr b)) := by
      rintro _ hw rfl
      rfl
    exact e _ _ (map_add _ _ _)
  refine ⟨f, fun a => ?_, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass, hf, hf,
      FloerAnalysis.PolynomialHomology.X_smul_cycleClass]
    congr 1
    exact hU v
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    rw [hf, cycleClass_eq_zero] at ha
    obtain ⟨u, hu⟩ := ha
    obtain ⟨u, rfl⟩ := mapTwo_surjective u
    obtain ⟨w, hw⟩ := exists_of_mapTwo_eq_zero (v := v - δ u) (by rw [map_sub, hδ, hu, sub_self])
    have hw₀ : δ w = 0 := by
      have h2 : δ w + δ w = 0 := by rw [← map_add, hw, map_sub, hv, hsq, sub_zero]
      ext b
      have := DFunLike.congr_fun h2 b
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega
    refine ⟨cycleClass h w hw₀, (?_ : cycleClass h (w + w) (by rw [map_add, hw₀, add_zero]) = _)⟩
    exact cycleClass_eq h ⟨-u, by rw [hw, map_neg, sub_sub_cancel_left]⟩
  · rintro ⟨w, rfl⟩
    rw [map_add, ← two_smul ((ZMod 2)[X]) (f w), show (2 : (ZMod 2)[X]) = 0 from
      CharTwo.two_eq_zero, zero_smul]

end Reduction

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ} {c : G → G → ℤ → R}

private theorem mem_plus {i : ℤ} : i ∈ Flavour.plus.levels ↔ 0 ≤ i := Iff.rfl

/-- A coordinate of the differential on a generator. -/
private theorem differential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- A coordinate of the differential of `CF⁺` on a generator. -/
private theorem differential_plus_single_apply [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (x : G) (i : Flavour.plus.levels) (r : R) (y : G) (k : Flavour.plus.levels) :
    levelDifferential c Flavour.plus.levels (Finsupp.single (x, i) r) (y, k) =
      r * c x y ((i : ℤ) - k) := by
  refine differential_single_apply (fun x y i _ => ?_) x i r y k
  refine (Set.finite_Icc 0 i).subset fun k hk => ⟨mem_plus.1 hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- A coordinate of `U` on `CF⁺`. -/
private theorem lowerLevel_plus_apply (v : G × Flavour.plus.levels →₀ R) (x : G)
    (k : Flavour.plus.levels) :
    lowerLevel R G Flavour.plus.levels v (x, k) =
      v (x, ⟨(k : ℤ) + 1, mem_plus.2 (add_nonneg (mem_plus.1 k.2) zero_le_one)⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases h : (i : ℤ) - 1 ∈ Flavour.plus.levels
    · rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
        Finsupp.single_apply]
      refine if_congr ?_ rfl rfl
      simp only [Prod.mk.injEq, Subtype.ext_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · rw [dif_neg h, smul_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg]
      intro e
      have h1 : (i : ℤ) = k + 1 := congrArg (fun p : G × Flavour.plus.levels => (p.2 : ℤ)) e
      have h2 := mem_plus.1 k.2
      exact h (mem_plus.2 (by omega))

/-- `U` commutes with the differential of `CF⁺`. -/
private theorem commute_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (S := Module.End R (G × Flavour.plus.levels →₀ R))
      (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  refine (commute_iff_eq _ _).2 (LinearMap.ext fun v => ?_)
  change lowerLevel R G Flavour.plus.levels (levelDifferential c Flavour.plus.levels v) =
    levelDifferential c Flavour.plus.levels (lowerLevel R G Flavour.plus.levels v)
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hk := mem_plus.1 k.2
    rw [lowerLevel_plus_apply, differential_plus_single_apply hneg]
    by_cases h : (i : ℤ) - 1 ∈ Flavour.plus.levels
    · have e : lowerLevel R G Flavour.plus.levels (Finsupp.single (x, i) r) =
          Finsupp.single (x, ⟨(i : ℤ) - 1, h⟩) r := by
        simp only [lowerLevel, Finsupp.linearCombination_single]
        rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact (congrArg (fun n => r * c x y n)
        (show (i : ℤ) - (k + 1) = i - 1 - k by omega)).trans
          (differential_plus_single_apply hneg x ⟨(i : ℤ) - 1, h⟩ r y k).symm
    · have e : lowerLevel R G Flavour.plus.levels (Finsupp.single (x, i) r) = 0 := by
        simp only [lowerLevel, Finsupp.linearCombination_single]
        rw [dif_neg h, smul_zero]
      have hi : ¬ 0 ≤ (i : ℤ) - 1 := fun h' => h (mem_plus.2 h')
      rw [e, map_zero, Finsupp.zero_apply]
      exact (congrArg (fun s => r * s)
        (hneg x y _ (show (i : ℤ) - (k + 1) < 0 by omega))).trans (mul_zero r)

end Levels

/-- The differential of `CF⁺` has square zero when that of `CF^∞` has. -/
theorem levelDifferential_plus_apply_apply {R G : Type*} [CommRing R] [Finite G] {c : G → G → ℤ → R}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) (v : G × Flavour.plus.levels →₀ R) :
    levelDifferential c Flavour.plus.levels (levelDifferential c Flavour.plus.levels v) = 0 := by
  classical
  have hi : ∀ i : ℤ, i ∈ Flavour.infinity.levels := fun _ => trivial
  have hfin : ∀ x y, ∀ i ∈ Flavour.infinity.levels,
      {k | k ∈ Flavour.infinity.levels ∧ c x y (i - k) ≠ 0}.Finite := fun x y i _ =>
    ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩
  have hinj : Function.Injective fun p : G × Flavour.plus.levels =>
      ((p.1, ⟨p.2, hi p.2⟩) : G × Flavour.infinity.levels) := fun p q e =>
    Prod.ext (congrArg Prod.fst e :)
      (Subtype.ext (congrArg (fun s : G × Flavour.infinity.levels => (s.2 : ℤ)) e :))
  obtain ⟨π, hπ⟩ : ∃ π : (G × Flavour.infinity.levels →₀ R) →ₗ[R] (G × Flavour.plus.levels →₀ R),
      ∀ u x k, π u (x, k) = u (x, ⟨k, hi k⟩) :=
    ⟨Finsupp.lcomapDomain _ hinj, fun _ _ _ => rfl⟩
  have hc : ∀ u, π (levelDifferential c Flavour.infinity.levels u) =
      levelDifferential c Flavour.plus.levels (π u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p r =>
      obtain ⟨x, i⟩ := p
      refine Finsupp.ext fun ⟨y, k⟩ => ?_
      have hk := mem_plus.1 k.2
      rw [hπ, differential_single_apply hfin]
      rcases lt_or_ge (i : ℤ) 0 with h | h
      · have e : π (Finsupp.single (x, i) r) = 0 := by
          refine Finsupp.ext fun ⟨u, j⟩ => ?_
          rw [hπ, Finsupp.zero_apply, Finsupp.single_apply, if_neg]
          intro e'
          have h1 : (i : ℤ) = j :=
            congrArg (fun p : G × Flavour.infinity.levels => (p.2 : ℤ)) e'
          have h2 := mem_plus.1 j.2
          omega
        rw [e, map_zero, Finsupp.zero_apply]
        exact (congrArg (fun s => r * s)
          (hneg x y _ (show (i : ℤ) - k < 0 by omega))).trans (mul_zero r)
      · have e : π (Finsupp.single (x, i) r) =
            Finsupp.single (x, ⟨(i : ℤ), mem_plus.2 h⟩) r := by
          refine Finsupp.ext fun ⟨u, j⟩ => ?_
          rw [hπ, Finsupp.single_apply, Finsupp.single_apply]
          refine if_congr ?_ rfl rfl
          simp only [Prod.mk.injEq, Subtype.ext_iff]
        rw [e]
        exact (differential_plus_single_apply hneg x ⟨(i : ℤ), mem_plus.2 h⟩ r y k).symm
  obtain ⟨u, rfl⟩ : ∃ u, π u = v :=
    ⟨Finsupp.mapDomain _ v, Finsupp.ext fun ⟨x, k⟩ =>
      (hπ _ x k).trans (Finsupp.mapDomain_apply hinj v (x, k))⟩
  rw [← hc, ← hc, hsq, map_zero]

/-- **Reduction of `HF⁺` modulo two**: where the coefficients over the field with two elements are
the reductions of integral ones, there is a map from the homology over the integers, compatible with
`U`, whose kernel are the doubled classes. -/
theorem exists_plusReduction {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) :
    ∃ f : levelHomology c Flavour.plus.levels →+ levelHomology c₂ Flavour.plus.levels,
      (∀ v, f ((Polynomial.X : ℤ[X]) • v) = (Polynomial.X : (ZMod 2)[X]) • f v) ∧
      ∀ v, f v = 0 ↔ ∃ w, w + w = v := by
  have hneg₂ : ∀ x y n, n < 0 → c₂ x y n = 0 := fun x y n hn => by
    rw [← hc, hneg x y n hn, Int.cast_zero]
  refine exists_reduction (commute_plus hneg) (commute_plus hneg₂) (fun v => ?_) (fun v => ?_)
    (levelDifferential_plus_apply_apply hf hneg hsq)
  · refine Finsupp.ext fun ⟨x, k⟩ => ?_
    simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      lowerLevel_plus_apply]
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p r =>
      obtain ⟨x, i⟩ := p
      refine Finsupp.ext fun ⟨y, k⟩ => ?_
      simp [differential_plus_single_apply hneg, differential_plus_single_apply hneg₂, hc]

open AnalyticDiagram.integralHomology in
/-- **The signed counts reduce to the counts modulo two** where the disks of index one have signs
and lie in finitely many classes. -/
theorem count_cast_eq_levelCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {q : (Fin d → S) → X} {a b : Fin d → Set S} {z : S} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {x y : X} {w : WhitneyClass (torus.model q a) (torus.model q b) x y →
      Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ}
    (hs : ∀ φ, HasClassMaslovIndex q a b φ 1 →
      ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ,
        w φ O = 1 ∨ w φ O = -1)
    (hfin : {φ | HasClassMaslovIndex q a b φ 1 ∧ (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J
      (torus.model q a) (torus.model q b) x y φ).Nonempty}.Finite) (n : ℤ) :
    ((count q a b z J x y w n : ℤ) : ZMod 2) = levelCount q a b z J x y n := by
  classical
  unfold count levelCount diskCount
  by_cases hn : n < 0
  · simp [hn]
  rw [if_neg hn, if_neg hn]
  refine ((Int.castAddHom (ZMod 2)).map_finsum (hfin.subset fun φ hφ => ?_)).trans
    (finsum_congr fun φ => ?_)
  · by_contra he
    apply hφ
    split_ifs with hc
    · refine finsum_mem_eq_zero_of_forall_eq_zero fun O hO => absurd ⟨(hc.1 1).2 rfl, O, hO⟩ he
    · rfl
  by_cases hc : IsCounted q a b z φ n
  swap
  · rw [if_neg hc, if_neg fun h => hc ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, h.2.2⟩]
    simp
  have h1 := (hc.1 1).2 rfl
  rw [if_pos hc, if_pos ⟨h1, fun μ => (hc.1 μ).1, hc.2⟩, Int.coe_castAddHom]
  set M := unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ
  rcases M.finite_or_infinite with hf | hf
  · beta_reduce
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Int.cast_sum,
      Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun O hO => ?_, Finset.sum_const,
      nsmul_one, Set.ncard_eq_toFinset_card M hf]
    rcases hs φ h1 O (hf.mem_toFinset.1 hO) with e | e <;> rw [e] <;> decide
  · beta_reduce
    rw [hf.ncard, finsum_mem_eq_zero_of_infinite, Int.cast_zero, Nat.cast_zero]
    refine hf.mono fun O hO => ⟨hO, ?_⟩
    rcases hs φ h1 O hO with e | e <;> simp [Function.mem_support, e]

end FurtherNotions.PlusHomology
