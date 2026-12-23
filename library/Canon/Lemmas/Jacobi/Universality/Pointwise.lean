/-
The pointwise bound on the density in the volume of a tree.
-/
import Canon.Lemmas.Jacobi.Universality.Sector
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.Universality.Integration
import Canon.Lemmas.Jacobi.Universality.Localisation
import Canon.Lemmas.Jacobi.Universality.PairBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The pointwise bound

The density times the volume of a closest tree is the product of the direction forms on its
frame, hence bounded.  Separate gains at the small weights, at the large weights and at the
centres combine to one gain in all weights with a smaller exponent, and integrated they give the
uniform bounds on the absolute integrals.

## Main results

* `Jacobi.Universality.Tree.abs_density_mul_volume`: the density on the frame.
* `Jacobi.Universality.uniformBounds_of_gains`: the uniform bounds from the gains.
-/

noncomputable section

open MeasureTheory

namespace Jacobi.Universality

/-- A number that gains a power of each of finitely many factors gains a smaller power of their
product. -/
theorem le_mul_prod_rpow {ι : Type*} [Fintype ι] {x A β : ℝ} {g : ι → ℝ} (hA : 0 ≤ A)
    (hg0 : ∀ i, 0 ≤ g i) (hx : x ≤ A) (h : ∀ i, x ≤ A * g i ^ β) (hβ : 0 ≤ β) :
    x ≤ A * ∏ i, g i ^ (β / Fintype.card ι) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simpa using hx
  | inr _ =>
    obtain ⟨i₀, -, hmin⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
    refine (h i₀).trans (mul_le_mul_of_nonneg_left ?_ hA)
    calc g i₀ ^ β = ∏ _i : ι, g i₀ ^ (β / Fintype.card ι) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_mul_natCast (hg0 i₀),
            div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
      _ ≤ _ := Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hg0 i₀) _) fun i _ =>
          Real.rpow_le_rpow (hg0 i₀) (hmin i (Finset.mem_univ i)) (by positivity)

variable {t s : ℕ} (S : Tree t s) {γ : ℝ → Space} {P : Finset ℝ} {r A β : ℝ}
  {c : (Fin s → ℝ) × (Fin t → Space)} {x : ℝ}

/-- The density times the volume is a multiple of the value on the frame. -/
theorem Tree.abs_density_mul_volume {η C : ℝ} (hb : CurveBounds γ P r η C)
    (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) (hS : S.Valid)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) :
    |D.knotConfigurationDensity T γ c| * S.volume γ P r c =
      ((2 : ℝ) ^ T.card)⁻¹ * |Convergence.pairForm (Convergence.pair_involutive D)
        (Convergence.mem_iff_pair_notMem hT)
        (fun h => Diagram.knotPosition γ c (Diagram.vertexOf (D.pair h)) -
          Diagram.knotPosition γ c (Diagram.vertexOf h))
        (fun h => ((Convergence.velocity γ c (Diagram.vertexOf (D.pair h)) -
          Convergence.velocity γ c (Diagram.vertexOf h) :
            (Fin s → ℝ) × (Fin t → Space) →L[ℝ] Space) :
            (Fin s → ℝ) × (Fin t → Space) →ₗ[ℝ] Space))
        (S.frame hS γ P r η c)| := by
  rw [pairForm_triangular _ _ _ _ Convergence.configBasis
    (fun a => S.index (Diagram.vertexOf a)) _ fun a a' h => ?_]
  · have hvol : ∏ a : HalfEdge (Fin t) (Fin s), S.weight γ P r c (Diagram.vertexOf a) =
        S.volume γ P r c := by
      simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Diagram.vertexOf, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Tree.volume]
    have hpos : 0 < S.volume γ P r c := by
      rw [← hvol]
      exact Finset.prod_pos fun a _ => Tree.weight_pos hS hb hinj _
    rw [Convergence.density_eq_pairForm D hT]
    simp only [abs_mul, Tree.frame_repr_self, hvol, abs_of_pos hpos,
      abs_of_pos (show (0 : ℝ) < ((2 : ℝ) ^ T.card)⁻¹ by positivity)]
    ring
  · by_contra hne
    push Not at hne
    exact h (Tree.frame_repr_eq_zero hS hne.1 hne.2)

/-- The rows of the frame are bounded by their differences. -/
theorem Tree.exists_norm_frame_le {η C : ℝ} (hb : CurveBounds γ P r η C)
    (D : Diagram (Fin t) (Fin s)) (hS : S.Valid)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (hc : S.IsClosest γ c)
    (h a : HalfEdge (Fin t) (Fin s)) : ∃ l : ℝ,
    ‖((Convergence.velocity γ c (Diagram.vertexOf (D.pair h)) -
          Convergence.velocity γ c (Diagram.vertexOf h) :
            (Fin s → ℝ) × (Fin t → Space) →L[ℝ] Space) :
            (Fin s → ℝ) × (Fin t → Space) →ₗ[ℝ] Space) (S.frame hS γ P r η c a) -
        l • (Diagram.knotPosition γ c (Diagram.vertexOf (D.pair h)) -
          Diagram.knotPosition γ c (Diagram.vertexOf h))‖ ≤
      Tree.frameConst t s η C * ‖Diagram.knotPosition γ c (Diagram.vertexOf (D.pair h)) -
        Diagram.knotPosition γ c (Diagram.vertexOf h)‖ :=
  ⟨0, by simpa [Tree.velocity_frame] using Tree.norm_frameVel_sub_le hS hb hinj hc a _ _⟩

/-- **The bound without gain.** -/
theorem Tree.abs_density_mul_volume_le {η C : ℝ} (hb : CurveBounds γ P r η C)
    (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) (hS : S.Valid)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (hc : S.IsClosest γ c) :
    |D.knotConfigurationDensity T γ c| * S.volume γ P r c ≤
      (Fintype.card (HalfEdge (Fin t) (Fin s))).factorial *
        max 1 (Tree.frameConst t s η C) ^ (2 * Fintype.card (HalfEdge (Fin t) (Fin s))) := by
  rw [S.abs_density_mul_volume hb D hT hS hinj]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans
    (abs_pairForm_le _ _ (S.exists_norm_frame_le hb D hS hinj hc))

/-- Separate gains at small and at large weights give the gain in all weights. -/
theorem Tree.le_mul_gain {η C : ℝ} (hb : CurveBounds γ P r η C) (hA : 0 ≤ A) (hx : x ≤ A)
    (hsmall : ∀ v, x ≤ A * min 1 (S.weight γ P r c v / r) ^ β)
    (hlarge : ∀ v, x ≤ A * min 1 (S.weight γ P r c v)⁻¹ ^ β) (hβ : 0 ≤ β) :
    x ≤ A * S.gain γ P r (β / (2 * (t + s) + 1 : ℕ)) c := by
  have hw := S.weight_nonneg γ P hb.r_pos c
  set g : Option ((Fin t ⊕ Fin s) ⊕ (Fin t ⊕ Fin s)) → ℝ := fun o => o.elim 1
    (Sum.elim (fun v => min 1 (S.weight γ P r c v / r))
      fun v => min 1 (S.weight γ P r c v)⁻¹)
  have h := le_mul_prod_rpow (g := g) hA (fun i => ?_) hx (fun i => ?_) hβ
  · have hc : Fintype.card (Option ((Fin t ⊕ Fin s) ⊕ (Fin t ⊕ Fin s))) = 2 * (t + s) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hc, Fintype.prod_option, Fintype.prod_sum_type (f := fun i => g (some i) ^ _)] at h
    simp only [g, Option.elim, Sum.elim_inl, Sum.elim_inr, Real.one_rpow, one_mul,
      ← Finset.prod_mul_distrib] at h
    refine h.trans (le_of_eq ?_)
    unfold Tree.gain
    congr 1
    refine Finset.prod_congr rfl fun v _ => (Real.mul_rpow ?_ ?_).symm
    · exact le_min zero_le_one (div_nonneg (hw v) hb.r_pos.le)
    · exact le_min zero_le_one (inv_nonneg.2 (hw v))
  · rcases i with _ | v | v <;> simp only [g, Option.elim, Sum.elim_inl, Sum.elim_inr]
    · exact zero_le_one
    · exact le_min zero_le_one (div_nonneg (hw v) hb.r_pos.le)
    · exact le_min zero_le_one (inv_nonneg.2 (hw v))
  · rcases i with _ | v | v <;> simp only [g, Option.elim, Sum.elim_inl, Sum.elim_inr]
    · simpa using hx
    · exact hsmall v
    · exact hlarge v

/-- The gain is at most one. -/
theorem Tree.gain_le_one {η C : ℝ} (hb : CurveBounds γ P r η C) (hβ : 0 ≤ β) :
    S.gain γ P r β c ≤ 1 :=
  Finset.prod_le_one
    (fun v _ => Real.rpow_nonneg (mul_nonneg
      (le_min zero_le_one (div_nonneg (S.weight_nonneg γ P hb.r_pos c v) hb.r_pos.le))
      (le_min zero_le_one
        (inv_nonneg.2 (S.weight_nonneg γ P hb.r_pos c v)))) _)
    fun v _ => Real.rpow_le_one (mul_nonneg
      (le_min zero_le_one (div_nonneg (S.weight_nonneg γ P hb.r_pos c v) hb.r_pos.le))
      (le_min zero_le_one
        (inv_nonneg.2 (S.weight_nonneg γ P hb.r_pos c v))))
      (mul_le_one₀ (min_le_left _ _) (le_min zero_le_one
        (inv_nonneg.2 (S.weight_nonneg γ P hb.r_pos c v)))
        (min_le_left _ _)) hβ

/-- A gain in all weights and a power of the radius give both, with half the exponents. -/
theorem Tree.le_mul_rpow_mul_gain {η C : ℝ} (hb : CurveBounds γ P r η C) (hA : 0 ≤ A)
    (hgain : x ≤ A * S.gain γ P r β c) (hr : x ≤ A * r ^ β) (hβ : 0 ≤ β) :
    x ≤ A * r ^ (β / 2) * S.gain γ P r (β / 2) c := by
  have hw := S.weight_nonneg γ P hb.r_pos c
  set f : Fin t ⊕ Fin s → ℝ := fun v =>
    min 1 (S.weight γ P r c v / r) * min 1 (S.weight γ P r c v)⁻¹
  have hf : ∀ v, 0 ≤ f v := fun v => mul_nonneg
    (le_min zero_le_one (div_nonneg (hw v) hb.r_pos.le)) (le_min zero_le_one (inv_nonneg.2 (hw v)))
  have hg : ∀ β, S.gain γ P r β c = (∏ v, f v) ^ β := fun β =>
    Real.finsetProd_rpow _ _ (fun v _ => hf v) β
  have hpos : (0 : ℝ) ≤ ∏ v, f v := Finset.prod_nonneg fun v _ => hf v
  have h := le_mul_prod_rpow (g := ![r, ∏ v, f v]) hA (fun i => ?_)
    (hgain.trans (mul_le_of_le_one_right hA (S.gain_le_one hb hβ))) (fun i => ?_) hβ
  · simpa [Fin.prod_univ_two, hg, mul_assoc] using h
  · fin_cases i
    · simpa using hb.r_pos.le
    · simpa using hpos
  · fin_cases i
    · simpa using hr
    · simpa [hg] using hgain

/-- **The uniform bounds from the gains.** -/
theorem uniformBounds_of_gains (D : Diagram (Fin t) (Fin s)) (hD : D.IsLegLinked)
    (hsmall : ∀ η C, ∃ C' β : ℝ, 0 < β ∧ ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ),
      CurveBounds γ P r η C → ∀ (S : Tree t s) (c : (Fin s → ℝ) × (Fin t → Space)), S.Valid →
        (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) →
        Function.Injective (Diagram.knotPosition γ c) → S.IsClosest γ c → ∀ v,
          |D.knotConfigurationDensity D.edgeTails γ c| * S.volume γ P r c ≤
            C' * min 1 (S.weight γ P r c v / r) ^ β)
    (hlarge : ∀ η C, ∃ C' β : ℝ, 0 < β ∧ ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ),
      CurveBounds γ P r η C → ∀ (S : Tree t s) (c : (Fin s → ℝ) × (Fin t → Space)), S.Valid →
        (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) →
        Function.Injective (Diagram.knotPosition γ c) → S.IsClosest γ c → ∀ v,
          |D.knotConfigurationDensity D.edgeTails γ c| * S.volume γ P r c ≤
            C' * min 1 (S.weight γ P r c v)⁻¹ ^ β)
    (hcentre : ∀ η C n, ∃ C' β : ℝ, 0 < β ∧ ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ),
      CurveBounds γ P r η C → ∀ (p : Fin n → Space) (ℓ : Fin n → Fin s),
        CentreBounds γ P p r η C → ¬ IsConfined D ℓ →
        ∀ (S : Tree t s) (c : (Fin s → ℝ) × (Fin t → Space)), S.Valid →
        (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) →
        Function.Injective (Diagram.knotPosition γ c) → S.IsClosest γ c →
        (∀ j, ‖γ (c.1 (ℓ j)) - p j‖ ≤ C * r) →
          |D.knotConfigurationDensity D.edgeTails γ c| * S.volume γ P r c ≤ C' * r ^ β) :
    UniformBounds D := by
  intro η C n m
  obtain ⟨C₁, β₁, hβ₁, h₁⟩ := hsmall η C
  obtain ⟨C₂, β₂, hβ₂, h₂⟩ := hlarge η C
  obtain ⟨C₃, β₃, hβ₃, h₃⟩ := hcentre η C n
  set A : ℝ := max ((Fintype.card (HalfEdge (Fin t) (Fin s))).factorial *
    max 1 (Tree.frameConst t s η C) ^ (2 * Fintype.card (HalfEdge (Fin t) (Fin s))))
    (max C₁ (max C₂ C₃))
  have hA : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
  set β₀ := min β₁ β₂ / (2 * (t + s) + 1 : ℕ)
  have hβ₀ : 0 < β₀ := div_pos (lt_min hβ₁ hβ₂) (by positivity)
  set β' := min β₀ β₃
  have hβ' : 0 < β' := lt_min hβ₀ hβ₃
  obtain ⟨K₁, hK₁, hi₁⟩ := exists_integrableOn_of_gain t s m hβ₀ η C
  obtain ⟨K₂, hK₂, hi₂⟩ := exists_integrableOn_of_gain t s m (half_pos hβ') η C
  refine ⟨A * (K₁ + K₂), t + s, β' / 2, half_pos hβ', fun γ P r hb hP => ?_⟩
  set f := D.knotConfigurationDensity D.edgeTails γ
  have hmem : ∀ c ∈ D.knotConfigurationDomain γ, (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) ∧
      Function.Injective (Diagram.knotPosition γ c) ∧
      ∃ S : Tree t s, S.Valid ∧ S.IsClosest γ c := fun c hc => by
    refine ⟨hc.1, hc.2.2, ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact ⟨⟨finSumFinEquiv.symm, id⟩, ⟨fun v => (isEmptyElim v), fun v => (isEmptyElim v),
          fun v => (isEmptyElim v)⟩, fun v => (isEmptyElim v)⟩
      · exact (hD ⟨0, ht⟩).choose.elim0
    · exact Tree.exists_tree γ hs c
  have hm : AEStronglyMeasurable f (volume.restrict (D.knotConfigurationDomain γ)) :=
    (Convergence.measurable_density hb.smooth D _).aestronglyMeasurable
  have hgain : ∀ c ∈ D.knotConfigurationDomain γ, ∀ S : Tree t s, S.Valid → S.IsClosest γ c →
      |f c| * S.volume γ P r c ≤ A * S.gain γ P r β₀ c := fun c hc S hS hcl => by
    have hw := S.weight_nonneg γ P hb.r_pos c
    refine S.le_mul_gain hb hA ((S.abs_density_mul_volume_le hb D
        (Invariance.isEdgeDirection_edgeTails D) hS hc.2.2 hcl).trans (le_max_left _ _))
      (fun v => (h₁ γ P r hb S c hS hc.1 hc.2.2 hcl v).trans ?_)
      (fun v => (h₂ γ P r hb S c hS hc.1 hc.2.2 hcl v).trans ?_) (lt_min hβ₁ hβ₂).le
    · have hpos : 0 < min 1 (S.weight γ P r c v / r) :=
        lt_min one_pos (div_pos (Tree.weight_pos hS hb hc.2.2 v) hb.r_pos)
      exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_ge hpos (min_le_left _ _) (min_le_left _ _))
        (Real.rpow_nonneg hpos.le _) hA
    · have hpos : 0 < min 1 (S.weight γ P r c v)⁻¹ :=
        lt_min one_pos (inv_pos.2 (Tree.weight_pos hS hb hc.2.2 v))
      exact mul_le_mul (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_ge hpos (min_le_left _ _) (min_le_right _ _))
        (Real.rpow_nonneg hpos.le _) hA
  have hΩ := measurableSet_domain D hb.smooth.continuous
  obtain ⟨hint, hall⟩ := hi₁ γ P r hb hP _ f A hA hΩ hm hmem hgain
  refine ⟨hint, hall.trans ?_, fun p ℓ hp hconf => ?_⟩
  · gcongr
    linarith
  have hE : MeasurableSet {c : (Fin s → ℝ) × (Fin t → Space) |
      ∀ j, ‖γ (c.1 (ℓ j)) - p j‖ ≤ C * r} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (isClosed_le (((hb.smooth.continuous.comp
      ((continuous_apply (ℓ j)).comp continuous_fst)).sub continuous_const).norm)
        continuous_const).measurableSet
  have hr := Real.rpow_nonneg hb.r_pos.le (β' / 2)
  refine ((hi₂ γ P r hb hP _ f (A * r ^ (β' / 2)) (mul_nonneg hA hr) (hΩ.inter hE)
    (hm.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
    (fun c hc => hmem c hc.1) fun c hc S hS hcl => ?_).2).trans ?_
  · refine S.le_mul_rpow_mul_gain hb hA ((hgain c hc.1 S hS hcl).trans ?_)
      ((h₃ γ P r hb p ℓ hp hconf S c hS hc.1.1 hc.1.2.2 hcl hc.2).trans ?_) hβ'.le
    · refine mul_le_mul_of_nonneg_left ?_ hA
      exact Finset.prod_le_prod (fun v _ => Real.rpow_nonneg (min_mul_min_nonneg hb.r_pos
        (S.weight_nonneg γ P hb.r_pos c v)) _) fun v _ => Real.rpow_le_rpow_of_exponent_ge
          (mul_pos (lt_min one_pos (div_pos (Tree.weight_pos hS hb hc.1.2.2 v) hb.r_pos))
            (lt_min one_pos (inv_pos.2 (Tree.weight_pos hS hb hc.1.2.2 v))))
          (mul_le_one₀ (min_le_left _ _) (le_min zero_le_one
            (inv_nonneg.2 (S.weight_nonneg γ P hb.r_pos c v))) (min_le_left _ _))
          (min_le_left _ _)
    · exact mul_le_mul (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_ge hb.r_pos hb.r_le (min_le_right _ _))
        (Real.rpow_nonneg hb.r_pos.le _) hA
  · rw [mul_assoc A, mul_comm (r ^ (β' / 2)) K₂, ← mul_assoc A]
    gcongr
    linarith

end Jacobi.Universality
