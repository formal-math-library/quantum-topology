/-
White and black intervals generate the identity defect.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.ConformalNet.TailAlgebra

/-!
# Nothing sits at the colour change of an identity defect

Let `c` be an interior point of an interval. What commutes with every subinterval missing `c`
commutes by continuity with the two pieces that end at `c`, and by strong additivity with the whole
interval. So the images of white and of black intervals, none of which contains the colour change,
generate the algebras of the identity defect of a conformal net.

## Main results

* `FurtherNotions.ConformalNets.commute_of_commute_away`: commutation away from a point suffices.
* `FurtherNotions.ConformalNets.isGeneratedBy_colours`: the colours generate the identity defect.
-/

open ConformalNet Filter Set Topology VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net} {D : Interval} {c : ℝ}

/-- An operator that commutes with the elements of every subinterval inside `K` commutes with those
of `K`, by continuity in the embedding. -/
theorem commute_of_commute_inside (hA : A.IsConformal) {K : Interval} (h₁ : D.lo ≤ K.lo)
    (h₂ : K.hi ≤ D.hi) (a : (A.alg D).space →L[ℂ] (A.alg D).space)
    (ha : ∀ (L : Interval) (h₁ : D.lo ≤ L.lo) (h₂ : L.hi ≤ D.hi), L.carrier ⊆ Ioo K.lo K.hi →
      ∀ z, a * (A.map (Interval.Emb.incl h₁ h₂) z).1 = (A.map (Interval.Emb.incl h₁ h₂) z).1 * a)
    (z : (A.alg K).Elements) :
    a * (A.map (Interval.Emb.incl h₁ h₂) z).1 = (A.map (Interval.Emb.incl h₁ h₂) z).1 * a := by
  obtain ⟨f, hf, hfr⟩ := Interval.exists_tendstoSmooth_inner h₁ h₂
  have hfa : ∀ n w, a * (A.map (f n) w).1 = (A.map (f n) w).1 * a := fun n w => by
    obtain ⟨p, q, hp, hpq, hq, hr⟩ := (f n).range_eq_Icc
    rw [← Interval.Emb.incl_comp_corestrict (f n) ⟨p, q, hpq⟩ hr.subset hp hq, A.map_comp]
    exact ha ⟨p, q, hpq⟩ hp hq (hr.symm.subset.trans (hfr n)) _
  have hlimit : ∀ ξ η, Tendsto (fun n => ⟪ξ, (A.map (f n) z).1 η⟫_ℂ) atTop
      (𝓝 ⟪ξ, (A.map (Interval.Emb.incl h₁ h₂) z).1 η⟫_ℂ) := by
    intro ξ η
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hr0 : 0 < max ‖z.1‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
    set r : ℂ := ((max ‖z.1‖ 1 : ℝ) : ℂ)
    have hz : ‖(r⁻¹ • z : (A.alg K).Elements).1‖ ≤ 1 := by
      show ‖r⁻¹ • z.1‖ ≤ 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        inv_mul_le_one₀ hr0]
      exact le_max_left _ _
    filter_upwards [hA.continuous f _ hf ξ η (ε / (2 * max ‖z.1‖ 1)) (by positivity)] with n hn
    have h := hn (r⁻¹ • z) hz
    rw [map_smul, map_smul] at h
    change ‖⟪ξ, r⁻¹ • (A.map (f n) z).1 η⟫_ℂ -
      ⟪ξ, r⁻¹ • (A.map (Interval.Emb.incl h₁ h₂) z).1 η⟫_ℂ‖ ≤ _ at h
    rw [inner_smul_right, inner_smul_right, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0] at h
    rw [dist_eq_norm]
    refine h.trans_lt ?_
    rw [show max ‖z.1‖ 1 * (ε / (2 * max ‖z.1‖ 1)) = ε / 2 by field_simp]
    linarith
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left a]
  refine tendsto_nhds_unique (hlimit (a.adjoint w) v) ((hlimit w (a v)).congr fun n => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun T : (A.alg D).space →L[ℂ] (A.alg D).space => ⟪w, T v⟫_ℂ) (hfa n z).symm

/-- **Commutation away from a point suffices**: an operator that commutes with every subinterval
missing the interior point `c` commutes with the whole interval. -/
theorem commute_of_commute_away (hA : A.IsConformal) (hc : D.lo < c) (hc' : c < D.hi)
    (a : (A.alg D).space →L[ℂ] (A.alg D).space)
    (ha : ∀ (L : Interval) (h₁ : D.lo ≤ L.lo) (h₂ : L.hi ≤ D.hi), c ∉ L.carrier → ∀ z,
      a * (A.map (Interval.Emb.incl h₁ h₂) z).1 = (A.map (Interval.Emb.incl h₁ h₂) z).1 * a)
    (x : (A.alg D).Elements) : a * x.1 = x.1 * a := by
  have hpiece : ∀ (K : Interval) (h₁ : D.lo ≤ K.lo) (h₂ : K.hi ≤ D.hi), c ∉ Ioo K.lo K.hi →
      ∀ z, ∀ t ∈ ({a, star a} : Set ((A.alg D).space →L[ℂ] (A.alg D).space)),
        Commute t ((A.alg D).alg.toStarSubalgebra.subtype
          (A.map (Interval.Emb.incl h₁ h₂) z)) := by
    intro K h₁ h₂ hcK z
    have h : ∀ z, a * (A.map (Interval.Emb.incl h₁ h₂) z).1 =
        (A.map (Interval.Emb.incl h₁ h₂) z).1 * a :=
      commute_of_commute_inside hA h₁ h₂ a fun L h₃ h₄ hL => ha L h₃ h₄ fun hcL => hcK (hL hcL)
    rintro t (rfl | rfl)
    · exact h z
    · have h' := congrArg star (h (star z))
      rw [star_mul, star_mul, A.map_star] at h'
      simp only [StarMemClass.coe_star, star_star] at h'
      exact h'.symm
  have hcov : (Interval.Emb.incl (I := D.initial hc) (J := D) (le_refl D.lo) hc'.le).range ∪
      (Interval.Emb.incl (I := D.final hc') (J := D) hc.le (le_refl D.hi)).range = D.carrier :=
    (congrArg₂ (· ∪ ·) (Net.range_eq_Icc_of_forall_eq _ fun _ => rfl)
      (Net.range_eq_Icc_of_forall_eq _ fun _ => rfl)).trans (Icc_union_Icc_eq_Icc hc.le hc'.le)
  exact hA.commute_of_pieces _ _ hcov (A.alg D).alg.toStarSubalgebra.subtype
    (isNormalMap_subtype _) (T := {a, star a}) (by rintro t (rfl | rfl) <;> simp)
    (hpiece _ _ _ fun h => lt_irrefl c h.2) (hpiece _ _ _ fun h => lt_irrefl c h.1) x a
    (Set.mem_insert a _)

/-- A subinterval missing the colour change is white or black, and its image in the identity defect
is that in the net. -/
theorem exists_colour_eq (I : BiInterval) {L : Interval} (h₁ : I.oriented.lo ≤ L.lo)
    (h₂ : L.hi ≤ I.oriented.hi) (h0 : (0 : ℝ) ∉ L.carrier) :
    (∃ g : BiInterval.WhiteEmb L I, I.toOriented.comp g.toEmb = Interval.Emb.incl h₁ h₂) ∨
      ∃ g : BiInterval.BlackEmb L I, I.toOriented.comp g.toEmb = Interval.Emb.incl h₁ h₂ := by
  let e : Interval.Emb L I.toInterval := I.ofOriented.comp (Interval.Emb.incl h₁ h₂)
  have he : I.toOriented.comp e = Interval.Emb.incl h₁ h₂ :=
    Interval.Emb.ext (funext fun t => Subtype.ext (I.sign_mul_sign_mul t))
  have hval : ∀ x, (e x : ℝ) = I.sign * x := fun _ => rfl
  rcases lt_or_ge L.hi 0 with h | h
  · have hx : ∀ x : L.carrier, (x : ℝ) < 0 := fun x => x.2.2.trans_lt h
    cases hp : I.positive
    · exact Or.inr ⟨⟨e, fun x => by
        show 0 < (e x : ℝ)
        rw [hval]
        simpa [BiInterval.sign, hp] using hx x⟩, he⟩
    · exact Or.inl ⟨⟨e, fun x => by
        show (e x : ℝ) < 0
        rw [hval]
        simpa [BiInterval.sign, hp] using hx x⟩, he⟩
  · have hlo : 0 < L.lo := not_le.1 fun hlo => h0 ⟨hlo, h⟩
    have hx : ∀ x : L.carrier, 0 < (x : ℝ) := fun x => hlo.trans_le x.2.1
    cases hp : I.positive
    · exact Or.inl ⟨⟨e, fun x => by
        show (e x : ℝ) < 0
        rw [hval]
        simpa [BiInterval.sign, hp] using hx x⟩, he⟩
    · exact Or.inr ⟨⟨e, fun x => by
        show 0 < (e x : ℝ)
        rw [hval]
        simpa [BiInterval.sign, hp] using hx x⟩, he⟩

/-- **The two colours generate the identity defect**: the images of the white and of the black
intervals, none of which contains the colour change, generate its algebras. -/
theorem isGeneratedBy_colours (hA : A.IsConformal) (I : BiInterval) :
    ((BicolouredNet.identity A).alg I).alg.IsGeneratedBy
      ((⋃ (K : Interval) (g : BiInterval.WhiteEmb K I),
          Set.range fun x => ((BicolouredNet.identity A).white g x).1) ∪
        ⋃ (K : Interval) (g : BiInterval.BlackEmb K I),
          Set.range fun x => ((BicolouredNet.identity A).black g x).1) := by
  refine ⟨?_, fun N hN x hx => ?_⟩
  · rintro _ (h | h) <;> simp only [mem_iUnion] at h <;> obtain ⟨K, g, y, rfl⟩ := h
    · exact ((BicolouredNet.identity A).white g y).2
    · exact ((BicolouredNet.identity A).black g y).2
  rw [← N.commutant_commutant]
  refine mem_commutant_iff.2 fun a ha => ?_
  have h0 : I.oriented.lo < 0 ∧ 0 < I.oriented.hi := by
    have := I.lo_neg
    have := I.hi_pos
    cases h : I.positive <;> simp [BiInterval.oriented, *]
  refine commute_of_commute_away hA h0.1 h0.2 a (fun L h₁ h₂ hL z => ?_) ⟨x, hx⟩
  rcases exists_colour_eq I h₁ h₂ hL with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact (mem_commutant_iff.1 ha _ (hN (Or.inl (mem_iUnion₂.2 ⟨L, g, z, by
      rw [← hg]
      rfl⟩)))).symm
  · exact (mem_commutant_iff.1 ha _ (hN (Or.inr (mem_iUnion₂.2 ⟨L, g, z, by
      rw [← hg]
      rfl⟩)))).symm

end FurtherNotions.ConformalNets
