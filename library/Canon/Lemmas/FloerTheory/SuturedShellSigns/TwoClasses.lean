/-
Lemmas only: two classes of disks between two generators and their signs.
-/
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PointTwist
import Canon.Lemmas.FloerTheory.SuturedShellSigns.TwoPoints
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.Orientations.FramedTori
import Canon.Sutured.Floer

/-!
# Two classes between two generators

For a path let the counted classes with disks of a diagram with two generators `x`, `y` go from
`x` to `y` with multiplicity `0` or `1` at a point `p` and `0` at a point `q`, one orbit for each
value.  The signed count is the sum of two signs.  Where both are `1` or `-1`, the groups of a
system and of its twist by `p` and `q` are `ℤ ⊕ ℤ` and `ℤ/2`, in one order or the other.

## Main results

* `FloerTheory.SuturedShellSigns.signedCount_eq_add`: the signed count is the sum of the two signs.
* `FloerTheory.SuturedShellSigns.nonempty_homology_twist`: the two groups for one path.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FloerTheory.SuturedShellSigns

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- The orbits of the counted classes with multiplicity `k` at `p`. -/
def bigonOrbits {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path)
    (x y : D.Generator) (p : D.Surface) (k : ℤ) :
    Set (Set C(closedBall (0 : ℂ) 1, D.SymProduct)) :=
  {O | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y, D.IsCounted x y φ ∧
    (∃ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ f p = k) ∧
    O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) φ}

/-- The counted classes with disks go from `x` to `y`, with the multiplicities `0`, `1` at `p` and
`0` at `q`. -/
def HasTwoBigonClasses {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path)
    (x y : D.Generator) (p q : D.Surface) : Prop :=
  ∀ (a b : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a : D.SymProduct) b),
    D.IsCounted a b φ →
    (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (a : D.SymProduct) (b : D.SymProduct) φ).Nonempty →
    (a = x ∧ b = y) ∧ ∀ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (f p = 0 ∨ f p = 1) ∧ f q = 0

variable {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {J : T.Path}
  {x y : D.Generator} {p q : D.Surface}

/-- No count but that from `x` to `y`. -/
theorem signedCount_eq_zero (or : T.Orientations) (hJ : HasTwoBigonClasses J x y p q)
    (a b : D.Generator) (hab : ¬(a = x ∧ b = y)) :
    or.signedCount J.1 a b (D.IsCounted a b) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun φ => by
    by_cases h : D.IsCounted a b φ
    · rw [if_pos h]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun O hO => absurd (hJ a b φ h ⟨O, hO⟩).1 hab
    · exact if_neg h

/-- **The signed count is the sum of the two signs**, one for each value at `p`. -/
theorem signedCount_eq_add (hJ : HasTwoBigonClasses J x y p q)
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hone : ∀ k : ℤ, k = 0 ∨ k = 1 → (bigonOrbits J x y p k).ncard = 1) :
    ∃ (φ : ℤ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y) (O : ℤ → Set C(closedBall (0 : ℂ) 1, D.SymProduct)),
      (∀ k : ℤ, k = 0 ∨ k = 1 → D.IsCounted x y (φ k) ∧
        O k ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) (φ k) ∧
        PointTwist.parity p q (φ k) = (-1) ^ k) ∧
      ∀ or : T.Orientations, or.signedCount J.1 x y (D.IsCounted x y) =
        or.diskSign J.1 (φ 0) (O 0) + or.diskSign J.1 (φ 1) (O 1) := by
  classical
  have hex : ∀ k : ℤ, k = 0 ∨ k = 1 →
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y) (O : Set C(closedBall (0 : ℂ) 1, D.SymProduct)),
      bigonOrbits J x y p k = {O} ∧ D.IsCounted x y φ ∧
      (∃ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ f p = k) ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) φ := fun k hk => by
    obtain ⟨O, hO⟩ := ncard_eq_one.1 (hone k hk)
    obtain ⟨φ, h⟩ := hO.ge (mem_singleton O)
    exact ⟨φ, O, hO, h⟩
  obtain ⟨φ₀, O₀, hset₀, hc₀, ⟨f₀, hf₀, hf₀p⟩, hO₀⟩ := hex 0 (Or.inl rfl)
  obtain ⟨φ₁, O₁, hset₁, hc₁, ⟨f₁, hf₁, hf₁p⟩, hO₁⟩ := hex 1 (Or.inr rfl)
  refine ⟨fun k => if k = 0 then φ₀ else φ₁, fun k => if k = 0 then O₀ else O₁, ?_, fun or => ?_⟩
  · rintro k (rfl | rfl)
    · simp only [if_true]
      refine ⟨hc₀, hO₀, ?_⟩
      rw [PointTwist.parity_eq hp hq hf₀, hf₀p, ((hJ x y φ₀ hc₀ ⟨O₀, hO₀⟩).2 f₀ hf₀).2, sub_zero]
    · simp only [one_ne_zero, if_false]
      refine ⟨hc₁, hO₁, ?_⟩
      rw [PointTwist.parity_eq hp hq hf₁, hf₁p, ((hJ x y φ₁ hc₁ ⟨O₁, hO₁⟩).2 f₁ hf₁).2, sub_zero]
  simp only [if_true, one_ne_zero, if_false]
  have hne : φ₀ ≠ φ₁ := by
    rintro rfl
    have := hf₀.eqOn hf₁ hp
    omega
  have honly : ∀ ψ, D.IsCounted x y ψ → ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) ψ,
      (ψ = φ₀ ∧ O = O₀) ∨ (ψ = φ₁ ∧ O = O₁) := fun ψ hψ O hO => by
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    rcases ((hJ x y ψ hψ ⟨O, hO⟩).2 g hg).1 with e | e
    · obtain rfl : O = O₀ := hset₀.le ⟨ψ, hψ, ⟨g, hg, e⟩, hO⟩
      exact Or.inl ⟨FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli hO hO₀, rfl⟩
    · obtain rfl : O = O₁ := hset₁.le ⟨ψ, hψ, ⟨g, hg, e⟩, hO⟩
      exact Or.inr ⟨FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli hO hO₁, rfl⟩
  have key : ∀ ψ O, D.IsCounted x y ψ → O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) ψ →
      (ψ = φ₀ → O = O₀) ∧ (ψ = φ₁ → O = O₁) := fun ψ O hψ hO => by
    rcases honly ψ hψ O hO with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun h => absurd (h1.symm.trans h) hne⟩
    · exact ⟨fun h => absurd (h.symm.trans h1) hne, fun _ => h2⟩
  unfold CoherentOrientation.signedCount
  rw [finsum_eq_sum_of_support_subset _ (s := ({φ₀, φ₁} : Finset _)) fun ψ hψ => ?_,
    Finset.sum_pair hne, if_pos hc₀, if_pos hc₁,
    eq_singleton_iff_unique_mem.2 ⟨hO₀, fun O hO => (key φ₀ O hc₀ hO).1 rfl⟩, finsum_mem_singleton,
    eq_singleton_iff_unique_mem.2 ⟨hO₁, fun O hO => (key φ₁ O hc₁ hO).2 rfl⟩, finsum_mem_singleton]
  by_contra h
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    not_or] at h
  refine hψ ?_
  by_cases hc : D.IsCounted x y ψ
  · refine (if_pos hc).trans ?_
    refine finsum_mem_eq_zero_of_forall_eq_zero fun O hO => ?_
    rcases honly ψ hc O hO with ⟨e, -⟩ | ⟨e, -⟩ <;> [exact absurd e h.1; exact absurd e h.2]
  · exact if_neg hc

variable [PreconnectedSpace D.Surface] [T2Space D.SymProduct]

/-- **The two groups for one path**: of the system and its twist one gives `ℤ ⊕ ℤ`, the other
`ℤ/2`. -/
theorem nonempty_homology_twist (hxy : x ≠ y) (hgen : ∀ z : D.Generator, z = x ∨ z = y)
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hJ : HasTwoBigonClasses J x y p q)
    (hone : ∀ k : ℤ, k = 0 ∨ k = 1 → (bigonOrbits J x y p k).ncard = 1) (o₀ : T.Orientations)
    (hunit : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y), D.IsCounted x y φ →
      ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) φ,
        o₀.diskSign J.1 φ O = 1 ∨ o₀.diskSign J.1 φ O = -1) :
    let o₁ : T.Orientations := PointTwist.twist D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses hp hq o₀
    (Nonempty (T.homology J o₀ univ ≃+ ℤ × ℤ) ∧ Nonempty (T.homology J o₁ univ ≃+ ZMod 2)) ∨
      (Nonempty (T.homology J o₁ univ ≃+ ℤ × ℤ) ∧ Nonempty (T.homology J o₀ univ ≃+ ZMod 2)) := by
  intro o₁
  obtain ⟨φ, O, hφO, hsum⟩ := signedCount_eq_add hJ hp hq hone
  obtain ⟨hc₀, hO₀, hpar₀⟩ := hφO 0 (Or.inl rfl)
  obtain ⟨hc₁, hO₁, hpar₁⟩ := hφO 1 (Or.inr rfl)
  have h₀ := hunit (φ 0) hc₀ (O 0) hO₀
  have h₁ := hunit (φ 1) hc₁ (O 1) hO₁
  have ht₀ : o₁.diskSign J.1 (φ 0) (O 0) = o₀.diskSign J.1 (φ 0) (O 0) := by
    rw [PointTwist.diskSign_twist _ _ _ _ _ (by omega), hpar₀]
    simp
  have ht₁ : o₁.diskSign J.1 (φ 1) (O 1) = -o₀.diskSign J.1 (φ 1) (O 1) := by
    rw [PointTwist.diskSign_twist _ _ _ _ _ (by omega), hpar₁]
    simp
  have n₀ := hsum o₀
  have n₁ := hsum o₁
  rw [ht₀, ht₁] at n₁
  have hz := fun (or : T.Orientations) (a b : D.Generator) (h : ¬(a = x ∧ b = y)) =>
    signedCount_eq_zero or hJ a b h
  rcases em (o₀.diskSign J.1 (φ 0) (O 0) = o₀.diskSign J.1 (φ 1) (O 1)) with heq | hne
  · exact Or.inr ⟨TwoPoints.nonempty_homology_equiv_prod (o := o₁) (J := J.1) (P := D.IsCounted)
      hxy hgen (hz o₁) (by rw [n₁, heq]; ring),
      TwoPoints.nonempty_homology_equiv_zmod (o := o₀) (J := J.1) (P := D.IsCounted)
        hxy hgen (hz o₀) (by rw [n₀]; omega)⟩
  · exact Or.inl ⟨TwoPoints.nonempty_homology_equiv_prod (o := o₀) (J := J.1) (P := D.IsCounted)
      hxy hgen (hz o₀) (by rw [n₀]; omega),
      TwoPoints.nonempty_homology_equiv_zmod (o := o₁) (J := J.1) (P := D.IsCounted)
        hxy hgen (hz o₁) (by rw [n₁]; omega)⟩

end FloerTheory.SuturedShellSigns
