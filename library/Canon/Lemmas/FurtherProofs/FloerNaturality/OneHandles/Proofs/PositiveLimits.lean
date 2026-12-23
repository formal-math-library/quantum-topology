/-
Compactness in low index at a path whose non-constant discs have positive index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.FixedSurface

/-!
# Limits at a path whose discs have positive index

On a diagram with one basepoint let non-constant discs of a path of the data have index at least
one, between generators in a set that is closed under classes of discs; they need not be regular.
Let the discs of index at most one between two of these generators have bounded multiplicities.
Then such discs of paths that tend to the given one have, if they are not constant, translates of a
subsequence in one class that converge to a non-constant disc.

## Main definitions

* `FurtherProofs.FloerNaturality.IsPositivePath`: the condition on the path.
* `FurtherProofs.FloerNaturality.HasLowDiscBound`: the bound.

## Main results

* `FurtherProofs.FloerNaturality.IsPositivePath.exists_eventually_gradient_le`: no bubbles.
* `FurtherProofs.FloerNaturality.IsPositivePath.exists_tendsto_translate`: the limit.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram}

/-- Classes of discs do not leave the set `S` of generators, and the non-constant discs of the path
`J` between its members have index at least one. -/
structure IsPositivePath (S : Set D.Generator)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop where
  mem : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S
  one_le : ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', u z ≠ u z') → 1 ≤ μ

/-- The discs of index at most one from `x` to `y` of all paths of the data have multiplicities at
most `b` at the marked points. -/
def HasLowDiscBound (A : AnalyticData D) (x y : D.Generator) (b : ℕ) : Prop :=
  ∀ P, A.IsPath P → ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, ∀ z ∈ A.marked, ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ a → a ≤ (b : ℤ)

variable {A : AnalyticData D} {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {ι : Type*}
  {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

namespace IsPositivePath

variable [l.IsCountablyGenerated] (h : IsPositivePath S J₀) (hJ₀ : A.IsPath J₀)
  (hF : Tendsto F l (𝓝 J₀)) (hpath : ∀ᶠ i in l, A.IsPath (F i)) (hk : D.k = 1)

include h hJ₀ hF hpath hk

/-- **The gradient is bounded.**  The discs of index at most one from a generator of `S` with one
exponent at the marked points have, for paths near the limit, one bound on their gradient. -/
theorem exists_eventually_gradient_le {m : ℕ} {w : Fin m → D.Surface} (hw : range w = A.marked)
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x : D.Generator} (hx : x ∈ S) (y : D.Generator) (k : Fin m →₀ ℕ) :
    ∃ G : ℝ, ∀ᶠ i in l, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      exponent D.lower D.upper w φ = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (F i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
  have : Subsingleton (Fin D.k) := by
    rw [hk]
    infer_instance
  have H := isNearbyPaths_of_isPath hJ₀ hF hpath
  have hR := A.isTrivialisedFamily_refl
  have hE := empty_subset A.nearDiagonal
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hR hE hJ₀ T.contMDiff
  obtain ⟨b, hb⟩ := l.exists_antitone_basis
  by_contra! hcon
  have hcon' := fun n : ℕ => ((hcon n).and_eventually ((eventually_of_mem (hb.mem n)
    fun _ hq => hq).and (hC.and (H.isSmooth.and ((H.eventually_nonneg_domain hR hE).and
      H.eq_pullback))))).exists
  choose i hi hib hiC his hin hiV using hcon'
  choose φ μ hμ hμ1 hexp u hu P hP hbig using hi
  have hit : Tendsto i atTop l := hb.tendsto hib
  have hoff := A.mem_offCurves_of_range_eq hw
  have hnn : ∀ n j a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w j) (φ n) a →
      0 ≤ a := fun n j a ha => by
    obtain ⟨f, hf, hf0⟩ := hin n x y (φ n) (u n) (hu n)
    exact (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j)
  obtain ⟨V, V', hV, hV'⟩ := D.exists_dual_circleMaps ⟨0, by omega⟩
  obtain ⟨r, v, χ, ψ, c, hp0, hp1, hv, hc, hsum⟩ := A.exists_bubbled_chain_domain_of_pullbacks hR
    hE hJ₀ T ⟨0, by omega⟩ hV hV' (H.tendsto_param.comp hit) (H.tendsto_path.comp hit)
    hiV hu (fun n => (his n x y _ _ (hu n)).1)
    (fun n => A.multiplicity_congr_of_exponent hw (hnn n) (hnn 0) ((hexp n).trans (hexp 0).symm))
    (B := C * ((∑ j, k j : ℕ) : ℝ≥0))
    (fun n => by
      refine (hiC n x y (φ n) (u n) (hu n) (∑ j, k j) fun z hz a ha => ?_).trans_eq (by simp)
      obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := exponent_apply hoff (φ := φ n) ha
      rw [hexp n] at h1
      have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have h3 := hnn n j a ha
      omega)
    hP (tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop)
  have hmem : ∀ j, v j ∈ S := fun j => by
    induction j using Fin.induction with
    | zero => exact hp0 ▸ hx
    | succ j hj => exact h.mem _ hj _ ⟨ψ j⟩
  choose ν hν _ using fun j => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ j)
  have hnu : 0 ≤ ∑ j, ν j := Finset.sum_nonneg fun j _ => zero_le_one.trans
    (h.one_le _ (hmem _) _ (hmem _) _ _ (hν j) _ (hv j).1 (hv j).2)
  have he := D.index_eq_sum_add_of_chain (hμ 0) hp0 hp1 hν hsum
  rw [hk, Nat.cast_one, mul_one] at he
  have := hμ1 0
  omega

/-- **Compactness for one domain.**  Non-constant discs of index at most one with one exponent at
the marked points have translates of a subsequence in one class that converge to a non-constant
disc. -/
theorem exists_tendsto_translate_of_exponent {m : ℕ} {w : Fin m → D.Surface}
    (hw : range w = A.marked) {x y : D.Generator} (hx : x ∈ S) {k : Fin m →₀ ℕ} {i : ℕ → ι}
    (hi : Tendsto i atTop l) {φ : ℕ → Cls D.lower D.upper x y} {μ : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) (μ n)) (hμ1 : ∀ n, μ n ≤ 1)
    (hexp : ∀ n, exponent D.lower D.upper w (φ n) = k)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (F (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n)) (hne : ∀ n, ∃ z z', u n z ≠ u n z') :
    ∃ (σ : ℕ → ℕ) (ψ : Cls D.lower D.upper x y)
      (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      (∀ n, φ (σ n) = ψ) ∧ v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ ∧ (∃ z z', v₀ z ≠ v₀ z') ∧
      (∀ n, IsTranslate (u (σ n)) (v n)) ∧ Tendsto v atTop (𝓝 v₀) := by
  have H := isNearbyPaths_of_isPath hJ₀ hF hpath
  have hR := A.isTrivialisedFamily_refl
  have hE := empty_subset A.nearDiagonal
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hR hE hJ₀ T.contMDiff
  obtain ⟨G, hG⟩ := h.exists_eventually_gradient_le hJ₀ hF hpath hk hw T hx y k
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually (hC.and (hG.and (H.isSmooth.and
    (H.eventually_nonneg_domain hR hE)))))
  have hoff := A.mem_offCurves_of_range_eq hw
  have hB : ∀ n, dirichletIntegral (e ∘ stripForm (u (n + K))) univ ≤
      ENNReal.ofReal (C * ((∑ j, k j : ℕ) : ℝ≥0)) := fun n => by
    obtain ⟨hC', -, -, hnn⟩ := hK (n + K) le_add_self
    obtain ⟨f, hf, hf0⟩ := hnn x y _ _ (hu (n + K))
    refine (hC' x y _ _ (hu (n + K)) (∑ j, k j) fun z hz a ha => ?_).trans_eq (by simp)
    obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    have h1 := exponent_apply hoff (φ := φ (n + K)) ha
    rw [hexp] at h1
    have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h3 := (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j)
    omega
  have hsm := fun n => (hK (n + K) le_add_self).2.2.1 x y _ _ (hu (n + K))
  have hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u (n + K))) w‖ ^ 2) ≤ ENNReal.ofReal η :=
    fun η hη => by
      obtain ⟨r, hr, hrs⟩ := Persistence.exists_radius_small_energy_of_gradient_bound
        (W := EuclideanSpace ℝ (Fin N)) G hη
      exact ⟨r, hr, fun n z _ => hrs _ ((hK (n + K) le_add_self).2.1 _ _ (hμ _) (hμ1 _) (hexp _) _
        (hu (n + K))) z⟩
  have hiK : Tendsto (fun n => i (n + K)) atTop l := hi.comp (tendsto_add_atTop_nat K)
  -- a subsequence in one class
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => F (i (n + K))) (H.tendsto_path.comp hiK) (φ := fun n => φ (n + K))
    (u := fun n => u (n + K)) (fun n => hu _) (fun n => (hsm n).1) hB
    fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, Eventually.of_forall hr.2⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  set ρ : ℕ → ℕ := fun n => σ (n + L)
  have hρ : Tendsto ρ atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat L)
  have hφρ : ∀ n, φ (ρ n + K) = ψ := fun n => hL _ le_add_self
  have hμψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ (μ (ρ 0 + K)) := hφρ 0 ▸ hμ _
  have huρ : ∀ n, u (ρ n + K) ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (F (i (ρ n + K)))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ := fun n => hφρ n ▸ hu _
  have hchain := Persistence.hasChainSubseq A.toNearlySymmetricData hJ₀
    (J := fun n => F (i (ρ n + K))) (fun n => (hu _).1) (H.tendsto_path.comp (hiK.comp hρ)) T
    (u := fun n => u (ρ n + K)) (fun n => (huρ n).2.choose) (fun n => (huρ n).2.choose_spec.2)
    (fun n => (hsm (ρ n)).1)
    (fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, Eventually.of_forall fun n => hr.2 (ρ n)⟩)
    fun n => hB (ρ n)
  rcases exists_tendsto_translate_of_low h.mem
    (fun a ha b hb χ ν hν v hv hne' => h.one_le a ha b hb χ ν hν v hv hne') hJ₀.1 hx hμψ (hμ1 _)
    T.isClosedEmbedding.isEmbedding (fun n => (huρ n).2.choose)
    (fun n => (huρ n).2.choose_spec.1) hchain with hzero | ⟨σ', v, v₀, hσ', hv₀, hne₀, hv, hlim⟩
  · -- a disc without multiplicities is constant
    obtain ⟨f, hf⟩ := exists_isDomain ψ
    have h0 := (hK (ρ 0 + K) le_add_self).1 x y _ _ (huρ 0) 0 fun z hz a ha => by
      obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := (hf _ (hoff j) a).1 ha
      have h2 := (hf _ (hoff j) 0).1 (hzero _ (hoff j))
      omega
    rw [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h0
    have hconst := D.eq_const_of_dirichletIntegral_eq_zero T (huρ 0) (hsm _).1 h0
    obtain ⟨z, z', hz⟩ := hne (ρ 0 + K)
    exact absurd ((hconst z).trans (hconst z').symm) hz
  · exact ⟨fun n => σ (σ' n + L) + K, ψ, v, v₀, fun a b hab =>
      Nat.add_lt_add_right (hσ (Nat.add_lt_add_right (hσ' hab) L)) K, fun n => hφρ (σ' n), hv₀,
      hne₀, hv, hlim⟩

/-- **Compactness in low index.**  Let the discs of index at most one between two generators have
bounded multiplicities.  Then such discs, if they are not constant, have translates of a subsequence
in one class that converge to a non-constant disc. -/
theorem exists_tendsto_translate {x y : D.Generator} (hx : x ∈ S) {b : ℕ}
    (hb : HasLowDiscBound A x y b) {i : ℕ → ι} (hi : Tendsto i atTop l)
    {φ : ℕ → Cls D.lower D.upper x y} {μ : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) (μ n)) (hμ1 : ∀ n, μ n ≤ 1)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (F (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n)) (hne : ∀ n, ∃ z z', u n z ≠ u n z') :
    ∃ (σ : ℕ → ℕ) (ψ : Cls D.lower D.upper x y)
      (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      (∀ n, φ (σ n) = ψ) ∧ v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ ∧ (∃ z z', v₀ z ≠ v₀ z') ∧
      (∀ n, IsTranslate (u (σ n)) (v n)) ∧ Tendsto v atTop (𝓝 v₀) := by
  obtain ⟨m, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have hfin : {k : Fin m →₀ ℕ | ∀ j, k j ≤ b}.Finite :=
    Set.Finite.of_finite_image (f := fun k : Fin m →₀ ℕ => ⇑k)
      ((Set.Finite.pi fun _ : Fin m => finite_Iic b).subset (by
        rintro _ ⟨k, hk, rfl⟩ j -
        exact hk j)) DFunLike.coe_injective.injOn
  have hmem : ∀ᶠ n in atTop,
      exponent D.lower D.upper w (φ n) ∈ {k : Fin m →₀ ℕ | ∀ j, k j ≤ b} := by
    filter_upwards [hi.eventually hpath, hi.eventually ((isNearbyPaths_of_isPath hJ₀ hF
      hpath).eventually_nonneg_domain A.isTrivialisedFamily_refl (empty_subset _))] with n hn hn' j
    obtain ⟨f, hf, hf0⟩ := hn' x y _ _ (hu n)
    have h1 := (hf _ (hoff j) _).2 rfl
    have h2 := hb _ hn _ _ (hμ n) (hμ1 n) _ (hu n) (w j) (hw ▸ mem_range_self j) _ h1
    have h3 := exponent_apply hoff h1
    omega
  obtain ⟨k, hk'⟩ : ∃ k, ∃ᶠ n in atTop, exponent D.lower D.upper w (φ n) = k := by
    by_contra! hcon
    obtain ⟨n, hn, hn'⟩ := (hmem.and (hfin.eventually_all.2 fun k _ => hcon k)).exists
    exact hn' _ hn rfl
  obtain ⟨ρ, hρ, hρk⟩ := extraction_of_frequently_atTop hk'
  obtain ⟨σ, ψ, v, v₀, hσ, h'⟩ := h.exists_tendsto_translate_of_exponent hJ₀ hF hpath hk
    hw hx (hi.comp hρ.tendsto_atTop) (fun n => hμ (ρ n)) (fun n => hμ1 _) hρk (fun n => hu (ρ n))
    fun n => hne _
  exact ⟨ρ ∘ σ, ψ, v, v₀, hρ.comp hσ, h'⟩

end IsPositivePath

end FurtherProofs.FloerNaturality

end
