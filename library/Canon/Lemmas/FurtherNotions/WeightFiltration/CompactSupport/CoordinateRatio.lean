/-
Quotients of homogeneous coordinates as functions on closed sets of pairs of subspaces.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ClosedInterior
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Quotient
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Scaling
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety

/-!
# Quotients of homogeneous coordinates

Functions that are near a point quotients of polynomials in the Plücker coordinates are continuous
there, and two of them that agree on a set agree on its Zariski closure.  The quotients of the
homogeneous coordinates of the image under a regular map to a projective space are such functions.

## Main definitions

* `FurtherNotions.WeightFiltration.coordRatio H i k`: the quotient of the homogeneous coordinates `k`
  and `i` of the point `H` of a projective space.

## Main results

* `FurtherNotions.WeightFiltration.IsQuotientAt.eq_of_eqOn`: quotients that agree on a set agree on its
  Zariski closure.
* `FurtherNotions.WeightFiltration.IsQuotientAt.continuousAt`: quotients are continuous.
* `FurtherNotions.WeightFiltration.isQuotientAt_coordRatio`: quotients of homogeneous coordinates.
-/

open Module MvPolynomial Module.Grassmannian Set FurtherTheory Topology

namespace FurtherNotions.WeightFiltration

section Quotient

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ} {D : Type*}
  {ι : D → Grassmannian K V a × Grassmannian K V b} {x : Grassmannian K V a × Grassmannian K V b}

/-- A polynomial in quotients is a quotient. -/
theorem isQuotientAt_eval {σ : Type*} {f : D → σ → K}
    (hf : ∀ s, IsQuotientAt ι (fun z => f z s) x) (p : MvPolynomial σ K) :
    IsQuotientAt ι (fun z => eval (f z) p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, fun _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p s hp => simpa only [map_mul, eval_X] using hp.mul (hf s)

/-- A function whose product with a quotient `u` that does not vanish at the point is a quotient is
a quotient. -/
theorem IsQuotientAt.of_mul_eq {f u w : D → K} {z₀ : D} (hu : IsQuotientAt ι u (ι z₀))
    (hw : IsQuotientAt ι w (ι z₀)) (h₀ : u z₀ ≠ 0) (h : ∀ z, u z * f z = w z) :
    IsQuotientAt ι f (ι z₀) := by
  obtain ⟨P, Q, hQ, hP⟩ := hu
  obtain ⟨P', Q', hQ', hP'⟩ := hw
  refine ⟨Q * P', P * Q', fun φ ψ hφ hψ => ?_, fun z φ ψ hφ hψ => ?_⟩
  · rw [map_mul, ← hP z₀ φ ψ hφ hψ]
    exact mul_ne_zero (mul_ne_zero (hQ φ ψ hφ hψ) h₀) (hQ' φ ψ hφ hψ)
  · rw [map_mul, map_mul, ← hP z φ ψ hφ hψ, ← hP' z φ ψ hφ hψ, ← h]
    ring

/-- Quotients that agree on a set agree on its Zariski closure. -/
theorem IsQuotientAt.eq_of_eqOn {f g : D → K} {z₀ : D} (hf : IsQuotientAt ι f (ι z₀))
    (hg : IsQuotientAt ι g (ι z₀)) {A : Set D} (hA : EqOn f g A)
    (h₀ : ∀ C, IsZariskiClosedPair C → ι '' A ⊆ C → ι z₀ ∈ C) : f z₀ = g z₀ := by
  obtain ⟨P, Q, hQ, hP⟩ := hf
  obtain ⟨P', Q', hQ', hP'⟩ := hg
  obtain ⟨φ, hφ⟩ := exists_isCoframe (ι z₀).1
  obtain ⟨ψ, hψ⟩ := exists_isCoframe (ι z₀).2
  have h := h₀ _ (isZariskiClosedPair_forall_eval_eq_zero (P * Q' - P' * Q))
    (image_subset_iff.2 fun z hz φ ψ hφ hψ => by
      rw [map_sub, map_mul, map_mul, ← hP z φ ψ hφ hψ, ← hP' z φ ψ hφ hψ, hA hz]
      ring) φ ψ hφ hψ
  rw [map_sub, map_mul, map_mul, ← hP z₀ φ ψ hφ hψ, ← hP' z₀ φ ψ hφ hψ] at h
  refine mul_left_cancel₀ (mul_ne_zero (hQ φ ψ hφ hψ) (hQ' φ ψ hφ hψ)) ?_
  linear_combination h

end Quotient

section Continuity

attribute [local instance] Grassmannian.classicalTopology

/-- Quotients are continuous for the classical topology. -/
theorem IsQuotientAt.continuousAt {n a b : ℕ} {D : Type*} [TopologicalSpace D]
    {ι : D → Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b} (hι : Continuous ι)
    {f : D → ℂ} {z₀ : D} (hf : IsQuotientAt ι f (ι z₀)) : ContinuousAt f z₀ := by
  obtain ⟨P, Q, hQ, hP⟩ := hf
  obtain ⟨N, σ, hN, h₀, hσ, hco⟩ := exists_section_pair (ι z₀)
  have hc : ∀ p, Continuous fun z =>
      eval (pairCoord (rowForm (σ (ι z) ∘ Sum.inl)) (rowForm (σ (ι z) ∘ Sum.inr))) p := fun p =>
    (differentiable_pairCoord_eval p).continuous.comp (hσ.comp hι)
  have hQ₀ := hQ _ _ (hco _ h₀).1 (hco _ h₀).2
  refine (((hc P).continuousAt.div (hc Q).continuousAt hQ₀)).congr ?_
  filter_upwards [(hN.preimage hι).mem_nhds h₀,
    (isOpen_ne_fun (hc Q) continuous_const).mem_nhds hQ₀] with z hz hQz
  rw [Pi.div_apply, div_eq_iff hQz, ← hP z _ _ (hco _ hz).1 (hco _ hz).2, mul_comm]

end Continuity

section Ratio

variable {n : ℕ} {H : Grassmannian ℂ (Fin n → ℂ) 1} {i : Fin n}

/-- The quotient of the homogeneous coordinates `k` and `i` of a point of a projective space; it is
`0` when the latter vanishes. -/
noncomputable def coordRatio (H : Grassmannian ℂ (Fin n → ℂ) 1) (i k : Fin n) : ℂ :=
  homogeneousCoord (exists_isCoframe H).choose k / homogeneousCoord (exists_isCoframe H).choose i

/-- The quotients of the homogeneous coordinates may be computed from any coframe of the point. -/
theorem coordRatio_eq {φ : Fin 1 → Dual ℂ (Fin n → ℂ)} (hφ : H.IsCoframe φ) (i k : Fin n) :
    coordRatio H i k = homogeneousCoord φ k / homogeneousCoord φ i := by
  obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul (exists_isCoframe H).choose_spec hφ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact homogeneousCoord_ne_zero hφ (by rw [hc, zero_smul])
  rw [hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc0,
    coordRatio]

/-- The quotient of a homogeneous coordinate by itself is `1` if it is not zero. -/
theorem coordRatio_self (h : coordRatio H i i ≠ 0) : coordRatio H i i = 1 :=
  div_self fun h0 => h (by rw [coordRatio, h0, div_zero])

/-- If the quotient of the coordinates `k` and `i` is not zero, neither is the coordinate `k`. -/
theorem coordRatio_self_ne_zero {k : Fin n} (h : coordRatio H i k ≠ 0) : coordRatio H k k ≠ 0 :=
  (div_self fun h0 => h (by rw [coordRatio, h0, zero_div])).trans_ne one_ne_zero

/-- The quotients are multiplied as such. -/
theorem coordRatio_mul_coordRatio (h : coordRatio H i i ≠ 0) (k l : Fin n) :
    coordRatio H k i * coordRatio H i l = coordRatio H k l := by
  have h0 : homogeneousCoord (exists_isCoframe H).choose i ≠ 0 := fun h0 =>
    h (by rw [coordRatio, h0, div_zero])
  rw [coordRatio, coordRatio, coordRatio]
  field_simp

/-- Some homogeneous coordinate is not zero. -/
theorem exists_coordRatio_ne_zero (H : Grassmannian ℂ (Fin n → ℂ) 1) :
    ∃ i, coordRatio H i i ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (homogeneousCoord_ne_zero (exists_isCoframe H).choose_spec)
  exact ⟨i, (div_self hi).trans_ne one_ne_zero⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- The quotients of the homogeneous coordinates of the image under a regular map are quotients of
polynomials. -/
theorem isQuotientAt_coordRatio {p : S → Grassmannian ℂ (Fin n → ℂ) 1} (hp : IsRegularMap p) {x : S}
    (h : coordRatio (p x) i i ≠ 0) (k : Fin n) :
    IsQuotientAt Subtype.val (fun y => coordRatio (p y) i k) x.1 := by
  obtain ⟨χ₀, Φ, hχ₀, hΦ⟩ := hp x
  let e : Fin n → Fin n → ℂ := fun i => Pi.single i 1
  refine ⟨Φ 0 (e i) * Φ 0 (e k), Φ 0 (e i) ^ 2, fun φ ψ hφ hψ => ?_, fun y φ ψ hφ hψ => ?_⟩
  · obtain ⟨χ, hχ, -, hχx⟩ := hΦ x φ ψ hφ hψ
    obtain ⟨c, hc, h'⟩ := hχx rfl 0
    rw [map_pow, ← hχ, h']
    refine pow_ne_zero _ (mul_ne_zero hc fun h0 => h ?_)
    rw [coordRatio_eq hχ₀, show homogeneousCoord χ₀ i = 0 from h0, div_zero]
  · obtain ⟨χ, hχ, hχ0, -⟩ := hΦ y φ ψ hφ hψ
    obtain ⟨θ, hθ⟩ := exists_isCoframe (p y)
    have hprop : ∀ v w, θ 0 v * χ 0 w = θ 0 w * χ 0 v := fun v w => by
      simpa [pluckerCoord] using pluckerCoord_mul_eq hθ hχ0 (fun _ => v) fun _ => w
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (homogeneousCoord_ne_zero hθ)
    rw [map_pow, map_mul, ← hχ, ← hχ]
    refine (congrArg (χ 0 (e i) ^ 2 * ·) (coordRatio_eq hθ i k)).trans ?_
    show χ 0 (e i) ^ 2 * (θ 0 (e k) / θ 0 (e i)) = _
    by_cases h0 : θ 0 (e i) = 0
    · have : χ 0 (e i) = 0 := by
        have := hprop (e l) (e i)
        rw [h0, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_left hl
      rw [this]
      ring
    · rw [← mul_div_assoc, div_eq_iff h0]
      linear_combination χ 0 (e i) * hprop (e k) (e i)

end Ratio

end FurtherNotions.WeightFiltration
