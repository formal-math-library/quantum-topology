/-
Lemmas only: the sign of a replacement, read at an upper system with one generator.
-/
import Canon.Lemmas.Homology.EulerPoincare
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.JoinedPairs

/-!
# The sign of a replacement by a test

Let the lower system `b` be replaced by a joined one `b'`.  If an upper system has one common point
with `b`, whose sign is the sum of the signs of its common points with `b'`, then the replacement
keeps the signs of the generators that carry homology.

## Main results

* `FurtherNotions.KnotFloer.finsum_negOnePow_nonneg`: counts for homology in one degree.
* `FurtherNotions.KnotFloer.hasHat_iff`: hat homology by the hat differential.
* `FurtherNotions.KnotFloer.sign_eq_one`: the test.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels HeegaardFloer.MaslovParity
  FurtherProofs.FloerNaturality Finsupp
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open Module (finrank finrank_zero_iff)

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **Homology in one degree.**  If the homology of a complex with finitely many graded generators
lies in degree zero, the alternating count of the generators is not negative. -/
theorem finsum_negOnePow_nonneg {G k : Type*} [Finite G] [Field k] {M : G → ℤ}
    {d : Module.End k (G →₀ k)} (hdd : ∀ z, d (d z) = 0)
    (hd : ∀ x, d (single x 1) ∈ supported k k {y | M y = M x - 1})
    (h : ∀ e ≠ 0, ∀ z ∈ supported k k {x | M x = e}, d z = 0 → z ∈ LinearMap.range d) :
    0 ≤ ∑ᶠ x, ((M x).negOnePow : ℤ) := by
  classical
  have := Fintype.ofFinite G
  let P : ℤ → Unit → Submodule k (G →₀ k) := fun i _ => supported k k {x | M x = -i}
  have hdP : ∀ e v, supportedPart {y | M y = e - 1} (d v) = d (supportedPart {x | M x = e} v) :=
    fun e v => by
      simpa [sub_eq_add_neg] using SignedKnotFloer.supportedPart_of_homogeneous (N' := M) (c := -1)
        (by simpa [sub_eq_add_neg] using hd) e v
  have hrank : ∀ p : ℤ × Unit, finrank k (P p.1 p.2) = Nat.card {x : G // (-M x, ()) = p} :=
    fun p => by
      have e : {x : G | M x = -p.1} = {x : G | (-M x, ()) = p} := by
        ext x
        simp only [mem_ofPred_eq, Prod.ext_iff, and_true]
        omega
      refine ((supportedEquivFinsupp {x : G | M x = -p.1}).finrank_eq.trans ?_).trans
        (congrArg (fun s : Set G => Nat.card s) e)
      rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have hfin' : ∀ i j, Module.Finite k (P i j) := fun i j =>
    Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hfin : (Function.support fun p : ℤ × Unit => finrank k (P p.1 p.2)).Finite := by
    refine (finite_range fun x : G => (-M x, ())).subset fun p hp => ?_
    rw [Function.mem_support, hrank] at hp
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_ne_zero.1 hp).1
    exact ⟨x, hx⟩
  have key := EulerPoincare.finsum_negOnePow_finrank_subquotient d P (fun i j x _ => hdd x)
    (fun i j x hx => by
      rw [← supportedPart_eq_self hx, ← hdP, show -i - 1 = -(i + 1) by ring]
      exact supportedPart_mem _ _) hfin fun _ => (1 : ℤ)
  have h₂ := EulerPoincare.finsum_card_fiber_smul (fun x : G => (-M x, ()))
    fun p : ℤ × Unit => (p.1.negOnePow : ℤ)
  simp only [hrank, smul_eq_mul, mul_one, Int.negOnePow_neg, nsmul_eq_mul] at key h₂
  rw [finsum_eq_sum_of_fintype, ← h₂]
  refine (finsum_nonneg fun p => ?_).trans_eq (key.trans (finsum_congr fun p => mul_comm _ _))
  by_cases hp : p.1 = 0
  · exact mul_nonneg (by rw [hp, Int.negOnePow_zero]; decide) (Int.natCast_nonneg _)
  · refine (mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 (finrank_zero_iff.2
      (Submodule.Quotient.subsingleton_iff.2
        (Submodule.comap_subtype_eq_top.2 fun c hc => ?_))))).ge
    obtain ⟨u, hu⟩ := h (-p.1) (neg_ne_zero.2 hp) c hc.2 hc.1
    refine ⟨supportedPart {x | M x = -(p.1 - 1)} u, supportedPart_mem _ _, ?_⟩
    rw [← hdP, hu, show -(p.1 - 1) - 1 = -p.1 by ring]
    exact supportedPart_eq_self hc.2

section Diagram

variable {E : PointedDiagram} {δ : PointedDegree} {S : Set E.Generator} {r : ℚ}

/-- **Hat homology of all generators**, read at one regular path. -/
theorem hasHat_iff (hδ : IsMoveDegree δ) (hk : E.k = 1) (hE : E.IsAdmissible)
    (ht : ∀ x, IsTorsionAt E x) (hS : ∀ x, x ∈ S) {A : AnalyticData E} {J : PlusPath E}
    (hJ : IsPlusRegular A J) : HasHat δ E S r ↔ HasCycle (δ E) r (E.hatDifferential J) := by
  let m : Fin E.k := ⟨0, by omega⟩
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have := E.finite_generator
  have hSS : RespectsBlock (fun x y n => DiscLevels.count E.lower E.upper (E.w m) J x y n) S S :=
    fun x y _ _ => iff_of_true (hS x) (hS y)
  have hneg := fun x y n hn => DiscLevels.count_of_neg (α := E.lower) (β := E.upper) (z := E.w m)
    (J := J) x y (n := n) hn
  have hd := fun x y => MinusTriangle.levelCount_zero (a := range ∘ E.lower) (b := range ∘ E.upper)
    E.w m J x y
  have key : HasCycle (fun p : S × Flavour.hat.levels => δ E p.1.1) r
      (levelDifferential (setCount E m J S) Flavour.hat.levels) ↔
        HasCycle (δ E) r (E.hatDifferential J) := by
    have hmem : ∀ v : S × Flavour.hat.levels →₀ ZMod 2,
        hatPart S v ∈ supported (ZMod 2) (ZMod 2) {x | δ E x = r} ↔
          v ∈ supported (ZMod 2) (ZMod 2) {p | δ E p.1.1 = r} := fun v => by
      simp only [mem_supported']
      refine ⟨fun h ⟨x, i, hi⟩ hx => ?_, fun h x hx => ?_⟩
      · obtain rfl : i = 0 := hi
        exact (hatPart_apply x).symm.trans (h x hx)
      · exact (hatPart_apply ⟨x, hS x⟩).trans (h (⟨x, hS x⟩, ⟨0, rfl⟩) hx)
    constructor
    · rintro ⟨z, hz, hz0, hzr⟩
      refine ⟨hatPart S z, (hmem z).2 hz, ?_, fun h =>
        hzr ((hatPart_mem_range_iff hSS hneg hd).1 h)⟩
      exact (map_hatPart hSS hneg hd z).trans ((congrArg _ hz0).trans (map_zero _))
    · rintro ⟨t, ht, ht0, htr⟩
      obtain ⟨z, rfl⟩ := exists_hatPart_eq (S := S) (t := t) fun x _ => hS x
      refine ⟨z, (hmem z).1 ht, hatPart_injective ?_, fun h =>
        htr ((hatPart_mem_range_iff hSS hneg hd).2 h)⟩
      exact (map_hatPart hSS hneg hd z).symm.trans (ht0.trans (map_zero _).symm)
  rw [← key]
  exact ⟨fun h => h A J hJ m, hasHat_of_hasCycle hδ hk (fun x _ => ht x) hE
    (fun x y _ => iff_of_true (hS x) (hS y)) hJ⟩

/-- In a degree with homology there is a generator. -/
theorem HasHat.exists_eq (hk : E.k = 1) (h : HasHat δ E S r) : ∃ x ∈ S, δ E x = r := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData E
  obtain ⟨J, hJ⟩ := exists_isPlusRegular A
  obtain ⟨z, hz, -, hzr⟩ := h A J hJ ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := support_nonempty_iff.2 fun h0 : z = 0 => hzr (h0 ▸ zero_mem _)
  exact ⟨p.1, p.1.2, (mem_supported _ _).1 hz hp⟩

end Diagram

/-- **The test.**  Two diagrams have homology in the same degrees, up to one sign `ε` of the
generators.  If the first has one generator, whose sign is the sum of those of the second, `ε` is
`1`. -/
theorem sign_eq_one {D D' : PointedDiagram} {δ : PointedDegree} {ε : ℤˣ} (hδ : IsMoveDegree δ)
    (hk : D.k = 1) (hk' : D'.k = 1) (hA : D.IsAdmissible) (hA' : D'.IsAdmissible)
    (hc : ∀ q r η, HasHat δ D (signSet δ D q η) r ↔ HasHat δ D' (signSet δ D' q (ε * η)) r)
    {x₀ : D.Generator} (hone : ∀ x, x = x₀) (ht₀ : IsTorsionAt D x₀) (ht : ∀ y, IsTorsionAt D' y)
    (hjoin : ∀ x y, ∃ m, D'.HasDegreeDifference x y m)
    (hsum : ∑ᶠ y : D'.Generator, (torusSign D'.lower D'.upper y.1 : ℤ) =
      torusSign D.lower D.upper x₀.1) : ε = 1 := by
  obtain ⟨r, hr⟩ : ∃ r, δ D x₀ = r := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, torusSign D.lower D.upper x₀.1 = η := ⟨_, rfl⟩
  have hS : ∀ x, x ∈ signSet δ D r η := fun x => by
    rw [hone x]
    exact ⟨ht₀, 0, by simp [hr], by simp [hη]⟩
  -- homology of the first diagram
  have h₁ : HasHat δ D (signSet δ D r η) r := by
    obtain ⟨A⟩ := Diag.nonempty_analyticData D
    obtain ⟨J, hJ⟩ := exists_isPlusRegular A
    have h0 : D.hatDifferential J = 0 := lhom_ext' fun x => LinearMap.ext_ring <| by
      refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun y hy => ?_)
      have h := PointedDiagram.hasDegreeDifference_of_mem_support hy
      rw [hone x, hone y] at h
      have := ht₀ 1 h
      omega
    refine (hasHat_iff hδ hk hA (fun x => hone x ▸ ht₀) hS hJ).2
      ⟨single x₀ 1, single_mem_supported _ _ hr, by rw [h0]; rfl, fun h => ?_⟩
    rw [h0, LinearMap.range_zero, Submodule.mem_bot, single_eq_zero] at h
    exact one_ne_zero h
  -- all generators of the second one have the sign
  obtain ⟨y₀, hy₀, -⟩ := ((hc r r η).1 h₁).exists_eq hk'
  have hS' : ∀ y, y ∈ signSet δ D' r (ε * η) := fun y => by
    obtain ⟨m, hm⟩ := hjoin y₀ y
    exact mem_signSet_of_hasDegreeDifference hδ hk' hm hy₀
  choose _ M hM hs using hS'
  have := D'.finite_generator
  have := Fintype.ofFinite D'.Generator
  obtain ⟨A⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J, hJ, hJJ⟩ := INV.exists_and A.toNearlySymmetricData
    (holdsForGenericPath_isPlusRegular A) (MinusMoves.holdsForGenericPath_hatSquare D' hA' A)
  have key : 0 ≤ ∑ᶠ y, ((M y).negOnePow : ℤ) := by
    refine finsum_negOnePow_nonneg (d := D'.hatDifferential J) (LinearMap.congr_fun hJJ)
      (fun y => (mem_supported _ _).2 fun z hz => ?_)
      fun e he z hz hz0 => by_contra fun hzr => he ?_
    · have := hδ.classes D' hk' y z 1 (ht y) (PointedDiagram.hasDegreeDifference_of_mem_support hz)
      rw [hM y, hM z] at this
      have : (M y : ℚ) - M z = 1 := by push_cast at this; linarith
      have : M y - M z = 1 := by exact_mod_cast this
      simp only [mem_ofPred_eq]
      omega
    · have h₂ : HasHat δ D' (signSet δ D' r (ε * η)) (r + e) := by
        refine (hasHat_iff (S := signSet δ D' r (ε * η)) hδ hk' hA' ht
          (fun y => ⟨ht y, M y, hM y, hs y⟩) hJ).2
          ⟨z, supported_mono (fun y hy => ?_) hz, hz0, hzr⟩
        simp only [mem_ofPred_eq] at hy ⊢
        rw [hM y, hy]
      obtain ⟨x, -, hx⟩ := ((hc r (r + e) η).2 h₂).exists_eq hk
      rw [hone x, hr] at hx
      have : (e : ℚ) = 0 := by linarith
      exact_mod_cast this
  have h₃ : (ε * η : ℤ) * ∑ᶠ y, ((M y).negOnePow : ℤ) = η := by
    refine Eq.trans ?_ (hsum.trans (by rw [hη]))
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hs y]; simp
  rcases Int.units_eq_one_or ε with h | h
  · exact h
  · rcases Int.units_eq_one_or η with h' | h' <;> rw [h, h'] at h₃ <;> simp at h₃ <;> omega

end FurtherNotions.KnotFloer
