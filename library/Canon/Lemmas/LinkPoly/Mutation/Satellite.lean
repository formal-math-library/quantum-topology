/-
Jones polynomials of one pattern in zero-framed tubes of two knots.
-/
import Canon.Lemmas.Skein.Satellite.Bracket
import Canon.Lemmas.Skein.Satellite.PatternBand
import Canon.Lemmas.Knot.EuclideanTube
import Canon.Lemmas.Knot.TubeLinking
import Canon.Lemmas.LinkPoly.SatelliteJones
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# One pattern in two tubes

Let two knots of `ℝ³` have codes with one self-writhe and one multi-bracket in every colour.  Then
every pattern gives links with one Jones polynomial in zero-framed positive tubes of the two
knots: the bracket of the bands of the pattern is a linear function of the multi-brackets, and
the framings and linking numbers do not depend on the tube.

## Main results

* `Knot.Tube.jonesPolynomial_eq_of_multiBracketAt_eq`: the Jones polynomials agree.
-/

open Set Function Polynomial LaurentPolynomial Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Two curves of one band of a pattern have linking integrals that do not depend on the tube. -/
theorem gaussLinking_edgeCurve_map_eq (A : Tube K) (B : Tube K') (hA : 0 < A.coreFrameDet 0)
    (hB : 0 < B.coreFrameDet 0)
    (hA0 : linkingIntegral (K 0) (fun s => A 0 (s, 1)) = 0)
    (hB0 : linkingIntegral (K' 0) (fun s => B 0 (s, 1)) = 0) {m : ℕ}
    {a : Fin m → ℝ × ℝ → ℝ × ℂ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun i q => A 0 (a i q))
    (hb' : Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun i q => B 0 (a i q)) (i : Fin m) :
    GaussLinking.gaussLinking 1 (Skein.edgeCurve (fun i q => A 0 (a i q)) i 1)
        (Skein.edgeCurve (fun i q => A 0 (a i q)) i (-1)) =
      GaussLinking.gaussLinking 1 (Skein.edgeCurve (fun i q => B 0 (a i q)) i 1)
        (Skein.edgeCurve (fun i q => B 0 (a i q)) i (-1)) := by
  set τ : Fin 2 → ℝ := ![0, 1] with hτ
  have habs : ∀ j, |τ j| ≤ 1 := fun j => by fin_cases j <;> simp [hτ]
  have hτinj : Injective τ := fun j k h => by
    fin_cases j <;> fin_cases k <;> simp [hτ] at h ⊢
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hlink : ∀ {c : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      (hc : Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c),
      ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        ∀ j θ, S j θ = c i (θ / (2 * Real.pi), τ j) := fun {c} hc =>
    ⟨Link.ofContDiff (fun j θ => c i (θ / (2 * Real.pi), τ j))
      (fun j => (hc.contDiff i).comp ((contDiff_id.div_const _).prodMk contDiff_const))
      (fun j => (hc.levelLink (fun _ => τ j) fun _ => habs j).periodic i)
      (fun j θ => (hc.levelLink (fun _ => τ j) fun _ => habs j).deriv_ne_zero i θ)
      (fun j k s t h => by
        obtain ⟨-, hjk, -⟩ := hc.2.2.2.1 i i _ _ _ _ (habs j) (habs k) h
        obtain rfl := hτinj hjk
        exact ⟨rfl, ((hc.levelLink (fun _ => τ j) fun _ => habs j).injective
          (i := i) (j := i) h).2⟩), fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ := hlink hb
  obtain ⟨S', hS'⟩ := hlink hb'
  have key := linkingIntegral_apply_eq A B hA hB hA0 hB0 (S := S) (S' := S')
    (a := fun j θ => a i (θ / (2 * Real.pi), τ j))
    (fun j => (ha i).comp ((contDiff_id.div_const _).prodMk contDiff_const)) hS hS'
    (i := 0) (j := 1) (by decide)
  have hval : ∀ {c : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      (hc : Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c)
      {S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
      (_ : ∀ j θ, S j θ = c i (θ / (2 * Real.pi), τ j)),
      GaussLinking.gaussLinking 1 (Skein.edgeCurve c i 1) (Skein.edgeCurve c i (-1)) =
        linkingIntegral (S 0) (S 1) := fun {c} hc {S} hS => by
    rw [← hc.gaussLinking_edgeCurve_of_ne i (t := 0) (t' := 1) (by simp) (by simp) zero_ne_one]
    have h3 := GaussLinking.gaussLinking_comp_mul_left hpi (2 * Real.pi)
      (fun θ => coords3 (S 0 θ)) (fun θ => coords3 (S 1 θ))
    rw [div_self hpi] at h3
    have e : ∀ j, Skein.edgeCurve c i (τ j) = fun s => coords3 (S j (2 * Real.pi * s)) :=
      fun j => funext fun s => by
        rw [hS, Skein.edgeCurve, mul_div_cancel_left₀ _ hpi]
    rw [show Skein.edgeCurve c i 0 = _ from e 0, show Skein.edgeCurve c i 1 = _ from e 1, h3]
    rfl
  rw [hval hb hS, hval hb' hS', key]

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {D D' : PlaneDiagram 1}
  {comp : P.Dart → Fin 1} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin 1} {par' : P'.Dart → ℝ}

/-- **One pattern in two tubes gives one Jones polynomial.** -/
theorem jonesPolynomial_eq_of_multiBracketAt_eq (A : Tube K) (B : Tube K')
    (hA : 0 < A.coreFrameDet 0) (hB : 0 < B.coreFrameDet 0)
    (hA0 : linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0)
    (hB0 : linkingIntegral (fun t => B 0 (t, 0)) (fun t => B 0 (t, 1)) = 0)
    (hP : P.IsMarking o D comp par) (ε : P.Component ≃ Fin 1) (hD : D.IsProjectionOf K)
    (hP' : P'.IsMarking o' D' comp' par') (ε' : P'.Component ≃ Fin 1) (hD' : D'.IsProjectionOf K')
    (hw : LinkPoly.KauffmanDescent.selfWrithe P' = LinkPoly.KauffmanDescent.selfWrithe P)
    (hS : ∀ e : ℕ, LinkPoly.multiBracketAt (isUnit_T (R := ℤ) 1).unit P
        (fun _ => Chebyshev.S ℤ[T;T⁻¹] e) =
      LinkPoly.multiBracketAt (isUnit_T (R := ℤ) 1).unit P' fun _ => Chebyshev.S ℤ[T;T⁻¹] e)
    {m : ℕ} {Q : Fin (m + 1) → ℝ → ℝ × ℂ} (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    {C C' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    (hC : ∀ i s, C i s = A 0 (Q i s)) (hC' : ∀ i s, C' i s = B 0 (Q i s)) :
    C.jonesPolynomial = C'.jonesPolynomial := by
  obtain ⟨b, a, hb, ha, hba, haQ⟩ := Skein.Satellite.exists_patternBand A hQ C hC
  obtain ⟨T, hT, hTi, hTo, hTA⟩ :=
    A.exists_solidChart (A.preservesOrientation_euclidean hA)
  obtain ⟨T', hT', hTi', hTo', hTB⟩ :=
    B.exists_solidChart (B.preservesOrientation_euclidean hB)
  have hbA : ∀ i q, T (b i q) = A 0 (a i q) := fun i q => by
    rw [hba, hTA]
    congr 2
    apply Complex.ext <;> simp
  have hbB : ∀ i q, T' (b i q) = B 0 (a i q) := fun i q => by
    rw [hba, hTB]
    congr 2
    apply Complex.ext <;> simp
  have hbT := hb.comp_of_injOn hT hTi.injOn
    (fun x _ => Skein.injective_mfderiv_of_preserves hTo x)
    fun x _ => BoundarylessManifold.isInteriorPoint
  have hbT' := hb.comp_of_injOn hT' hTi'.injOn
    (fun x _ => Skein.injective_mfderiv_of_preserves hTo' x)
    fun x _ => BoundarylessManifold.isInteriorPoint
  simp only [hbA] at hbT
  simp only [hbB] at hbT'
  have hcoreA : linkingIntegral (K 0) (fun s => A 0 (s, 1)) = 0 := by
    rw [show (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => A 0 (t, 0) from
      funext fun t => (A.core 0 t).symm]
    exact hA0
  have hcoreB : linkingIntegral (K' 0) (fun s => B 0 (s, 1)) = 0 := by
    rw [show (K' 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => B 0 (t, 0) from
      funext fun t => (B.core 0 t).symm]
    exact hB0
  set A₀ : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hA₀
  let L : Skein.FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ) :=
    ⟨Skein.bandSet b, m + 1, b, hb, rfl⟩
  let LA : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Skein.bandSet fun i q => A 0 (a i q), m + 1, _, hbT, rfl⟩
  let LB : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Skein.bandSet fun i q => B 0 (a i q), m + 1, _, hbT', rfl⟩
  have hLA : (LA : Set (EuclideanSpace ℝ (Fin 3))) = T '' (L : Set _) := by
    show Skein.bandSet (fun i q => A 0 (a i q)) = T '' Skein.bandSet b
    simp only [← hbA]
    exact Skein.bandSet_comp T b
  have hLB : (LB : Set (EuclideanSpace ℝ (Fin 3))) = T' '' (L : Set _) := by
    show Skein.bandSet (fun i q => B 0 (a i q)) = T' '' Skein.bandSet b
    simp only [← hbB]
    exact Skein.bandSet_comp T' b
  refine Link.jonesPolynomial_eq_of_bracket_eq hbT hbT' (fun i s => by rw [hC, haQ])
    (fun i s => by rw [hC', haQ]) (L := LA) (L' := LB) rfl rfl ?_ ?_ ?_
  · -- framings
    have h1 := LA.framingIntegral_eq hbT rfl
    have h2 := LB.framingIntegral_eq hbT' rfl
    rw [Skein.framingIntegral, Finset.sum_congr rfl fun i _ =>
      gaussLinking_edgeCurve_map_eq A B hA hB hcoreA hcoreB ha hbT hbT' i] at h1
    rw [Skein.framingIntegral, h1] at h2
    exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) h2
  · -- linking numbers
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [Link.linkingNumber_of_ne _ hij.ne, Link.linkingNumber_of_ne _ hij.ne,
        linkingIntegral_apply_eq A B hA hB hcoreA hcoreB hQ hC hC' hij.ne]
    · rfl
  · rw [← Skein.SkeinModule.bracket_mk, ← Skein.SkeinModule.bracket_mk,
      ← Skein.SkeinModule.map_mk_of_coe_eq hT hTi hTo hLA,
      ← Skein.SkeinModule.map_mk_of_coe_eq hT' hTi' hTo' hLB]
    exact Skein.Satellite.bracket_map_eq_of_multiBracketAt_eq rfl A B hA0 hB0 hP ε hD hP' ε' hD'
      hw hS hT hTi hTo hTA hT' hTi' hTo' hTB _

end Knot.Tube
