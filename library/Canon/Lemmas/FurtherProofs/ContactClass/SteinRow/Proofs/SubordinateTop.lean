/-
Lemmas only: the top generator of a table of lenses.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.LensCycle
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.FloerAnalysis.Naturality.TopGenerator

/-!
# The top generator of a table of lenses

Let the regions of a pair of families without the basepoint be lenses in pairs and let one
generator alone take the upper corner in every band.  For generic paths it is a cycle of every
multiplicity and, having the highest degree, the only chain that represents the top generator.

## Main results

* `FurtherProofs.ContactClass.eq_single_of_isTopGenerator`: the top generator.
* `FurtherProofs.ContactClass.holdsForGenericPath_count_eq_zero`: the cycle.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Degeneration (Disc)

noncomputable section

namespace FurtherProofs.ContactClass

/-- A chain of levels has no boundary at a pair that no coefficient reaches. -/
theorem levelDifferential_apply_eq_zero {R G : Type*} [CommRing R] {c : G → G → ℤ → R} {L : Set ℤ}
    {q : G × L} (h : ∀ x (i : L), c x q.1 (i - q.2) = 0) (u : G × L →₀ R) :
    levelDifferential c L u q = 0 := by
  classical
  rw [levelDifferential, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  refine finsum_induction (fun f : G × L →₀ R => f q = 0) rfl
    (fun f g hf hg => by rw [Finsupp.add_apply, hf, hg, add_zero]) fun p' => ?_
  rw [Finsupp.single_apply]
  split_ifs with hp
  · rw [hp]
    exact h _ _
  · rfl

variable {D : PointedDiagram} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C} {e : ι × Bool → C}

/-- **The index in a table of lenses** by the multiplicity at the basepoint. -/
theorem index_eq_lowerCount (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (m : Fin D.k) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n) :
    μ = (lowerCount T e y.1 : ℤ) - lowerCount T e x.1 + 2 * n := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine maslovIndex_eq_lowerCount hinj he hne hk (hchoice x) (hchoice y) hμ hf ?_
  rintro _ ⟨m', rfl⟩
  rw [Subsingleton.elim m' m]
  exact ((hf _ (D.w_notMem m) n).1 hn).symm

/-- **The top generator of a table of lenses** is the one generator of the upper corners, where this
is a cycle. -/
theorem eq_single_of_isTopGenerator (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (m : Fin D.k) {top : D.Generator}
    (htop : lowerCount T e top.1 = 0)
    (huniq : ∀ x : D.Generator, lowerCount T e x.1 = 0 → x = top)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hcyc : ∀ (y : D.Generator) n, DiscLevels.count D.lower D.upper (D.w m) J top y n = 0)
    {θ : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) J θ) :
    θ = Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1 := by
  have hidx := fun {x y : D.Generator} {φ μ n} => index_eq_lowerCount (x := x) (y := y) (φ := φ)
    (μ := μ) (n := n) hinj he hne hk hchoice m
  have htor : ∀ x, IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) x :=
    fun x φ μ n hμ hn => by simpa using hidx hμ hn
  obtain ⟨hone, M, d, hM, hhom, hcy, hbd, -, hhigh⟩ := hθ
  -- the degree is highest at the upper corners
  have hdeg : ∀ x : D.Generator, M top - M x = lowerCount T e x.1 := fun x => by
    obtain ⟨φ, μ, n, hμ, hn⟩ := hone top x (htor top) (htor x)
    rw [hM top x (htor top) (htor x) φ μ n hμ hn, hidx hμ hn, htop]
    simp
  set θ₁ : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2 :=
    Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1
  have hcyc₁ : nonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) (D.w m) J θ₁ = 0 := by
    rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single, one_smul]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    rw [Finsupp.single_eq_zero]
    exact hcyc _ _
  have hbd₁ : θ₁ ∉ LinearMap.range
      (nonPositiveDifferential (range ∘ D.lower) (range ∘ D.upper) (D.w m) J) := by
    rintro ⟨u, hu⟩
    have h := DFunLike.congr_fun hu (top, ⟨0, mem_Iic.2 le_rfl⟩)
    rw [nonPositiveDifferential, levelDifferential_apply_eq_zero fun x i => ?_] at h
    · simp [θ₁] at h
    rw [levelCount]
    split_ifs with hi
    · rfl
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => ?_
    have h1 := hidx hφ.1 ((hφ.2.2 _).2 rfl)
    have hi' : (i : ℤ) ≤ 0 := i.2
    simp only [htop] at h1
    omega
  have hle : M top ≤ d := by
    by_contra! hlt
    exact hbd₁ (hhigh _ θ₁ hlt (fun p hp => by
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
      exact ⟨htor _, by simp⟩) hcyc₁)
  have hsupp : ∀ p ∈ θ.support, p = (top, ⟨0, mem_Iic.2 le_rfl⟩) := by
    rintro ⟨x, k, hk0⟩ hp
    have h := (hhom _ hp).2
    have h' := hdeg x
    have hk0' : k ≤ 0 := hk0
    dsimp only at h
    obtain rfl : k = 0 := by omega
    obtain rfl := huniq x (by omega)
    rfl
  obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 fun p hp =>
    Finset.mem_singleton.2 (hsupp p hp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact hbd ⟨0, by simp⟩
  rw [Fin.eq_one_of_ne_zero r hr]
  rfl

open scoped Classical in
/-- **The generator of the upper corners is a cycle** of every multiplicity for generic paths. -/
theorem holdsForGenericPath_count_eq_zero (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (hd : Nonempty ι → 2 ≤ D.d)
    (hclosed : ∀ n, Nonempty (closure (T.region n) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (A : AnalyticData D) (m : Fin D.k) :
    A.HoldsForGenericPath fun J => ∀ top : D.Generator, lowerCount T e top.1 = 0 →
      ∀ y n, DiscLevels.count D.lower D.upper (D.w m) J top y n = 0 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨G, hG, hdense, hP⟩ := FloerTheory.TorsionNonvanishing.holdsForGenericPath_lensCycle.{0}
    hinj he hne hk hchoice hd hclosed A
  refine ⟨G, hG, hdense, fun J hJ top htop y n => ?_⟩
  obtain ⟨hfin, hq⟩ := hP J hJ top htop
  have hz := D.w_notMem m
  obtain ⟨hmult, -⟩ := hq 1 (fun _ => D.w m) (fun _ => hz) fun _ m' => by
    rw [Subsingleton.elim m' m]
    exact mem_connectedComponentIn hz
  have hsum := (hq 0 Fin.elim0 (fun i => i.elim0) fun i => i.elim0).2 (ZMod 2) Fin.elim0 y
  have := hfin y
  have hf : ∀ k, Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J.1 top y k) := fun _ =>
    Subtype.finite
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · exact DiscLevels.count_of_neg top y hn
  · have := Fintype.ofFinite (Disc D.lower D.upper J.1 top y)
    rw [DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hz
      le_rfl (hf 0), Nat.card_congr (Equiv.subtypeUnivEquiv fun t => hmult y t 0),
      Nat.card_eq_fintype_card]
    simpa [Weighted.discSum, Weighted.discWeight, Weighted.weight, finsum_eq_sum_of_fintype]
      using hsum
  · rw [DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hz
      hn.le (hf n)]
    have : IsEmpty (DiscLevels.LevelDisc D.lower D.upper (D.w m) J.1 top y n) :=
      ⟨fun t => hn.ne ((Degeneration.existsUnique_mult t.1.1.1 hz).unique (hmult y t.1 0) t.2)⟩
    simp

end FurtherProofs.ContactClass

end
