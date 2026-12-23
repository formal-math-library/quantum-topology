/-
Integral functionals on the skein of the annulus which separate the closed braids.
-/
import Canon.Lemmas.Homfly.Annulus.TuraevClosure
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.TorusPlethysm.Basis
import Canon.Lemmas.FurtherProofs.SkeinCount.PlaneMultiple

/-!
# Values with parallel circles linked around a link

Link `j` parallel circles around a framed link in the thickened annulus and take the value of the
result in the plane.  On the class of a link this value lies in every ring that contains the
parameters and the value of the circle, and for generic parameters these functionals separate the
combinations of closed braids.

## Main results

* `SkeinCount.exists_linearMap_of_map`: extension of scalars for maps on the skein.
* `SkeinCount.exists_linkingFunctional_of_map`, `SkeinCount.exists_linkingFunctional_mem`: the
  functionals.
* `SkeinCount.eq_zero_of_linkingFunctional`: they separate the closed braids.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly Homfly.Annulus
open Braid (BraidGroup)

section Extension

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'} {x v : Rˣ} {z : R}
  {x' v' : R'ˣ} {z' : R'} {F : Set ℂ} {M : Type*} [AddCommGroup M] [Module R' M]

/-- **Extension of scalars**: a semilinear map on the skein over `R` comes from a linear map on the
skein over `R'`. -/
theorem exists_linearMap_of_map (h : ParamMap σ x v z x' v' z')
    (f : ClosedSkein F x v z →ₛₗ[σ] M) :
    ∃ g : ClosedSkein F x' v' z' →ₗ[R'] M,
      ∀ L, g (ClosedSkein.mk x' v' z' L) = f (ClosedSkein.mk x v z L) := by
  let e := fun q => f (ClosedSkein.proj F x v z (Finsupp.single q 1))
  have hs : ∀ (q : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅))) (r : R),
      Finsupp.linearCombination R' e (Finsupp.single q (σ r)) =
        f (ClosedSkein.proj F x v z (Finsupp.single q r)) := fun q r => by
    rw [Finsupp.linearCombination_single, ← LinearMap.map_smulₛₗ, ← map_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  have h0 : ∀ w ∈ skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪ circleRelators F v z,
      f (ClosedSkein.proj F x v z w) = 0 := fun w hw => by
    have h1 : ClosedSkein.proj F x v z w = ClosedSkein.proj F x v z 0 :=
      ClosedSkein.proj_eq_proj_iff.2 (Submodule.subset_span (by rwa [sub_zero]))
    rw [h1, map_zero, map_zero]
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R' e) (Submodule.span_le.2 ?_), fun L => ?_⟩
  · rintro w ((⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, rfl⟩ | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩) |
      ⟨φ, T, T', h1, h2, h3, h4, rfl⟩) <;> rw [SetLike.mem_coe, LinearMap.mem_ker]
    · refine Eq.trans ?_ (h0 _ (Or.inl (Or.inl ⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, rfl⟩)))
      simp only [map_sub, ← hs, h.map_inv_x, h.map_x, h.map_z]
    · refine Eq.trans ?_ (h0 _ (Or.inl (Or.inr ⟨φ, T, T', h1, h2, h3, h4, rfl⟩)))
      simp only [map_sub, ← hs, map_one, map_mul, h.map_x, h.map_inv_v]
    · refine Eq.trans ?_ (h0 _ (Or.inr ⟨φ, T, T', h1, h2, h3, h4, rfl⟩))
      simp only [map_sub, ← hs, h.map_v, h.map_inv_v, h.map_z]
  · show Finsupp.linearCombination R' e (Finsupp.single (Quot.mk _ L) 1) = _
    rw [← map_one σ, hs]
    rfl

end Extension

section Functional

variable {K : Type*} [Field K] {x v s : Kˣ} {z δ : K} {S : Subring K}

/-- **Values of parallel circles.**  If the maps `G j` on the skein over `R` link `j` parallel
circles around a link, then the values of the results in the plane are functionals over `K`, and on
the class of a link they lie in the image of `R`. -/
theorem exists_linkingFunctional_of_map {R : Type*} [CommRing R] {σ : R →+* K} {x' v' : Rˣ}
    {z' δ' : R} (hp : ParamMap σ x' v' z' x v z) (hδ : z' * δ' = ((v'⁻¹ : Rˣ) : R) - v')
    (hz : IsUnit z) (hzs : z = (s : K) - (s : K)⁻¹) (hv2 : (v : K) ^ 2 ≠ 1)
    {G : ℕ → ClosedSkein region x' v' z' →ₗ[R] ClosedSkein univ x' v' z'}
    (hG0 : ∀ j, G j (ClosedSkein.mk x' v' z' (ClosedLink.empty region)) =
      ClosedSkein.proj univ x' v' z' (Finsupp.single
        (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp) (1 : BraidGroup j)) 1))
    (hG : ∀ (j m : ℕ) (β : BraidGroup (m + 1)), G j (braidClosure x' v' z' β) =
      ClosedSkein.proj univ x' v' z' (Finsupp.single
        (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
          (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
            linkingBraid m j)) 1)) :
    ∃ g : ℕ → ClosedSkein region x v z →ₗ[K] K,
      (∀ j L, g j (ClosedSkein.mk x v z L) ∈ σ.range) ∧
      (∀ j, g j (ClosedSkein.mk x v z (ClosedLink.empty region)) = circleValue v s ^ j) ∧
      (∀ (m j : ℕ) (β : BraidGroup (m + 1)), g j (braidClosure x v z β) =
        skeinTrace x v s (m + j + 1) (SkeinAlgebra.ofBraid _ _
          (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
            linkingBraid m j))) ∧
      ∀ i j L L', G i (ClosedSkein.mk x' v' z' L) = G j (ClosedSkein.mk x' v' z' L') →
        g i (ClosedSkein.mk x v z L) = g j (ClosedSkein.mk x v z L') := by
  let V := planeValue (F := univ) x v hz
  have hV : ∀ b : ClosedSkein univ x' v' z', V (ClosedSkein.map hp b) ∈ σ.range := fun b => by
    induction b using ClosedSkein.induction_mk with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add b b' hb hb' => rw [map_add, map_add]; exact add_mem hb hb'
    | smul r L =>
      obtain ⟨c, hc, hL⟩ := exists_mem_mk_eq_smul_empty (S := σ.range) (δ := σ δ') ⟨_, hp.map_x⟩
        ⟨_, hp.map_inv_x⟩ ⟨_, hp.map_v⟩ ⟨_, hp.map_inv_v⟩ ⟨_, hp.map_z⟩ ⟨_, rfl⟩ hz
        (by rw [← hp.map_z, ← map_mul, hδ, map_sub, hp.map_v, hp.map_inv_v]) L
      rw [LinearMap.map_smulₛₗ, map_smul, ClosedSkein.map_mk, hL, map_smul, planeValue_empty,
        smul_eq_mul, smul_eq_mul, mul_one]
      exact mul_mem ⟨r, rfl⟩ hc
  choose g hg using fun j => exists_linearMap_of_map hp
    ((V.comp (ClosedSkein.map hp)).comp (G j) : ClosedSkein region x' v' z' →ₛₗ[σ] K)
  have hval : ∀ {n : ℕ} (β : BraidGroup n), V (ClosedSkein.map hp (ClosedSkein.proj univ x' v' z'
      (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp) β) 1))) =
        skeinTrace x v s n (SkeinAlgebra.ofBraid _ _ β) := fun β => by
    rw [ClosedSkein.map_proj, Finsupp.mapRange_single, map_one]
    exact map_value_braidClass hz (RingHom.id K) rfl rfl hzs hv2 V (planeValue_mk x v hz) β
  refine ⟨g, fun j L => hg j L ▸ hV _, fun j => ?_, fun m j β => ?_, fun i j L L' h => ?_⟩
  · rw [hg]
    show V (ClosedSkein.map hp (G j _)) = _
    rw [hG0, hval, map_one, skeinTrace_apply, map_one, HeckeAlgebraB.Induced.family_one, mul_one]
  · obtain ⟨L, hL⟩ := Quot.exists_rep (closureClass β)
    have h1 : braidClosure x v z β = ClosedSkein.mk x v z L := by rw [braidClosure, ← hL]; rfl
    have h2 : braidClosure x' v' z' β = ClosedSkein.mk x' v' z' L := by
      rw [braidClosure, ← hL]; rfl
    rw [h1, hg, ← h2]
    show V (ClosedSkein.map hp (G j _)) = _
    rw [hG, hval]
  · rw [hg, hg]
    exact congrArg (fun b => V (ClosedSkein.map hp b)) h

/-- **Parallel circles around a link.**  The functionals that link `j` parallel circles around a
framed link in the thickened annulus have values in every ring which contains the parameters and
the value of the circle. -/
theorem exists_linkingFunctional_mem (hx : (x : K) ∈ S) (hx' : ((x⁻¹ : Kˣ) : K) ∈ S)
    (hv : (v : K) ∈ S) (hv' : ((v⁻¹ : Kˣ) : K) ∈ S) (hzS : z ∈ S) (hδS : δ ∈ S) (hz : IsUnit z)
    (hδ : z * δ = ((v⁻¹ : Kˣ) : K) - v) (hzs : z = (s : K) - (s : K)⁻¹) (hv2 : (v : K) ^ 2 ≠ 1) :
    ∃ g : ℕ → ClosedSkein region x v z →ₗ[K] K,
      (∀ j L, g j (ClosedSkein.mk x v z L) ∈ S) ∧
      (∀ j, g j (ClosedSkein.mk x v z (ClosedLink.empty region)) = circleValue v s ^ j) ∧
      ∀ (m j : ℕ) (β : BraidGroup (m + 1)), g j (braidClosure x v z β) =
        skeinTrace x v s (m + j + 1) (SkeinAlgebra.ofBraid _ _
          (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
            linkingBraid m j)) := by
  let xS : Sˣ := ⟨⟨x, hx⟩, ⟨↑x⁻¹, hx'⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩
  let vS : Sˣ := ⟨⟨v, hv⟩, ⟨↑v⁻¹, hv'⟩, Subtype.ext v.mul_inv, Subtype.ext v.inv_mul⟩
  let zS : S := ⟨z, hzS⟩
  have hp : ParamMap S.subtype xS vS zS x v z := ⟨rfl, rfl, rfl⟩
  choose G hG0 hG using exists_linkingMap xS vS zS
  obtain ⟨g, h1, h2, h3, -⟩ := exists_linkingFunctional_of_map hp (δ' := ⟨δ, hδS⟩) (Subtype.ext hδ)
    hz hzs hv2 hG0 hG
  exact ⟨g, fun j L => by simpa using h1 j L, h2, h3⟩

variable {k : Subfield K} {g : ℕ → ClosedSkein region x v z →ₗ[K] K}

/-- **Parallel circles separate the closed braids** when the parameters are generic. -/
theorem eq_zero_of_linkingFunctional (hvt : Transcendental k (v : K))
    (hst : Transcendental ℤ (s : K)) (hxk : (x : K) ∈ k) (hsk : (s : K) ∈ k)
    (hg0 : ∀ j, g j (ClosedSkein.mk x v z (ClosedLink.empty region)) = circleValue v s ^ j)
    (hg : ∀ (m j : ℕ) (β : BraidGroup (m + 1)), g j (braidClosure x v z β) =
      skeinTrace x v s (m + j + 1) (SkeinAlgebra.ofBraid _ _
        (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β * linkingBraid m j)))
    {y : ClosedSkein region x v z} (hy : y ∈ ⨆ n, closureSpan x v z n) (h : ∀ j, g j y = 0) :
    y = 0 := by
  obtain ⟨f, -, -, -, hdeg, hrange⟩ := TorusPlethysm.exists_turaevMap x v z
  let A : ∀ n, Nat.Partition n → ℕ → K := fun n q j =>
    g j (f (q.parts.map fun i => (MvPolynomial.X (i - 1) : MvPolynomial ℕ K)).prod)
  have hAd : ∀ d : ℕ →₀ ℕ, A _ (exponentPartition d).2 =
      fun j => g j (f (MvPolynomial.monomial d 1)) := fun d => by
    rw [monomial_one_eq_prod]
    simp only [A, exponentPartition, Multiset.map_map, Function.comp_def, cycleWeight,
      Nat.add_sub_cancel]
  have hval : ∀ n (β : BraidGroup n) j,
      linkingValues x v s n (SkeinAlgebra.ofBraid _ _ β) j = g j (braidClosure x v z β) :=
    fun n β j => by
    rw [← closure_ofBraid]
    refine linkingValues_ofBraid (σ := RingHom.id K) (closure x v z) (?_) g hg0 (fun m j β => ?_)
      n β j
    · rw [← map_one (SkeinAlgebra.ofBraid _ _), closure_ofBraid, braidClosure_zero]
    · rw [closure_ofBraid, hg]
  have hsum : ∀ (P : MvPolynomial ℕ K) j, g j (f P) =
      ∑ d ∈ P.support, P.coeff d * A _ (exponentPartition d).2 j := fun P j => by
    conv_lhs => rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hAd, ← smul_eq_mul, ← map_smul, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one]
  have hA : ∀ n u, linkingValues x v s n u ∈ Submodule.span K (Set.range (A n)) := fun n u => by
    obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective K
      (skeinRel K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) u
    induction w using MonoidAlgebra.induction_on with
    | of β =>
      obtain ⟨P, hP, hPe⟩ : braidClosure x v z β ∈
          (MvPolynomial.weightedHomogeneousSubmodule K cycleWeight n).map f :=
        hdeg n ▸ Submodule.subset_span ⟨β, rfl⟩
      have e1 : linkingValues x v s n (SkeinAlgebra.ofBraid _ _ β) =
          ∑ d ∈ P.support, P.coeff d • A _ (exponentPartition d).2 := by
        funext j
        rw [hval, ← hPe, hsum, Finset.sum_apply]
        rfl
      refine e1 ▸ Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
      obtain rfl : (d.toMultiset.map cycleWeight).sum = n := by
        rw [← weight_eq_sum]
        exact hP (MvPolynomial.mem_support_iff.1 hd)
      exact Submodule.subset_span ⟨_, rfl⟩
    | add u w hu hw =>
      rw [map_add]
      exact ((linkingValues x v s n).map_add _ _).symm ▸ Submodule.add_mem _ hu hw
    | smul c u hu =>
      rw [map_smul]
      exact ((linkingValues x v s n).map_smul _ _).symm ▸ Submodule.smul_mem _ c hu
  have hind := (linearIndependent_of_linking_factor hvt hst hxk hsk (linkingValues x v s)
    (fun j => LinearMap.proj j) (fun j => by
      rw [LinearMap.proj_apply, ← map_one (SkeinAlgebra.ofBraid (x : K)⁻¹ _), hval,
        braidClosure_zero, hg0]) (fun m j u => rfl) A hA).comp _ exponentPartition_injective
  rw [← hrange] at hy
  obtain ⟨P, rfl⟩ := hy
  rw [show P = 0 from MvPolynomial.ext _ _ fun d => ?_, map_zero]
  by_contra hd
  refine hd (linearIndependent_iff'.1 hind P.support (fun d => P.coeff d) ?_ d
    (MvPolynomial.mem_support_iff.2 hd))
  funext j
  rw [Finset.sum_apply, Pi.zero_apply, ← h j, hsum]
  rfl

end Functional

/-- Let the coefficients in `U N` take a ring with the parameters and the value of the circle into
`W N`, where no element but zero lies in all the `W N`.  Then a combination of closed braids which
for every `N` is a sum of links with coefficients in `U N` is zero. -/
theorem eq_zero_of_forall_mem_closure {R : Type*} [CommRing R] {K : Type} [Field K] {σ : R →+* K}
    (hσ : Injective σ) {x v s : Rˣ} {z δ : R} {S : Subring R} (hx : (x : R) ∈ S)
    (hx' : ((x⁻¹ : Rˣ) : R) ∈ S) (hv : (v : R) ∈ S) (hv' : ((v⁻¹ : Rˣ) : R) ∈ S) (hzS : z ∈ S)
    (hδS : δ ∈ S) (hz : IsUnit z) (hδ : z * δ = ((v⁻¹ : Rˣ) : R) - v)
    (hzs : z = (s : R) - ((s⁻¹ : Rˣ) : R)) {k : Subfield K} (hvt : Transcendental k (σ v))
    (hst : Transcendental ℤ (σ s)) (hxk : σ x ∈ k) (hsk : σ s ∈ k) {U : ℤ → Set R}
    {W : ℤ → AddSubgroup R} (hUW : ∀ N, ∀ r ∈ U N, ∀ c ∈ S, r * c ∈ W N)
    (hW : ∀ r, (∀ N, r ∈ W N) → r = 0) {y : ClosedSkein region x v z}
    (hy : y ∈ ⨆ n, closureSpan x v z n)
    (h : ∀ N, y ∈ AddSubgroup.closure
      {w | ∃ (L : ClosedLink region) (r : R), r ∈ U N ∧ w = r • ClosedSkein.mk x v z L}) :
    y = 0 := by
  let x' : Kˣ := Units.map (σ : R →* K) x
  let v' : Kˣ := Units.map (σ : R →* K) v
  let s' : Kˣ := Units.map (σ : R →* K) s
  have hp : ParamMap σ x v z x' v' (σ z) := ⟨rfl, rfl, rfl⟩
  have hzs' : σ z = (s' : K) - (s' : K)⁻¹ := by
    rw [hzs, map_sub, ← Units.val_inv_eq_inv_val]
    rfl
  have hv2 : (v' : K) ^ 2 ≠ 1 := fun h => hvt ⟨Polynomial.X ^ 2 - 1,
    (Polynomial.monic_X_pow_sub_C (1 : k) two_ne_zero).ne_zero, by
      rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
      exact h⟩
  obtain ⟨g, hgS, hg0, hg⟩ := exists_linkingFunctional_mem (x := x') (v := v') (s := s')
    (S := S.map σ) ⟨_, hx, rfl⟩ ⟨_, hx', rfl⟩ ⟨_, hv, rfl⟩ ⟨_, hv', rfl⟩ ⟨_, hzS, rfl⟩
    ⟨_, hδS, rfl⟩ (hz.map σ) (by rw [← map_mul, hδ, map_sub]; rfl) hzs' hv2
  have hker : ∀ j, g j (ClosedSkein.map hp y) = 0 := fun j => by
    have hmem : ∀ N, ∀ w ∈ AddSubgroup.closure {w | ∃ (L : ClosedLink region) (r : R), r ∈ U N ∧
        w = r • ClosedSkein.mk x v z L}, ∃ r ∈ W N, σ r = g j (ClosedSkein.map hp w) :=
      fun N w hw => by
      induction hw using AddSubgroup.closure_induction with
      | mem w hw =>
        obtain ⟨L, r, hr, rfl⟩ := hw
        obtain ⟨c, hc, hcL⟩ := hgS j L
        exact ⟨r * c, hUW N r hr c hc, by
          rw [LinearMap.map_smulₛₗ, map_smul, ClosedSkein.map_mk, ← hcL, map_mul, smul_eq_mul]⟩
      | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero, map_zero]⟩
      | add a b _ _ ha hb =>
        obtain ⟨r, hr, hra⟩ := ha
        obtain ⟨r', hr', hrb⟩ := hb
        exact ⟨r + r', add_mem hr hr', by rw [map_add, map_add, map_add, hra, hrb]⟩
      | neg a _ ha =>
        obtain ⟨r, hr, hra⟩ := ha
        exact ⟨-r, neg_mem hr, by rw [map_neg, map_neg, map_neg, hra]⟩
    obtain ⟨r, -, hr⟩ := hmem 0 y (h 0)
    rw [← hr, hW r fun N => ?_, map_zero]
    obtain ⟨r', hr', he⟩ := hmem N y (h N)
    rwa [← hσ (he.trans hr.symm)]
  have hy' : ClosedSkein.map hp y ∈ ⨆ n, closureSpan x' v' (σ z) n := by
    refine (iSup_le fun n => Submodule.span_le.2 ?_ : ⨆ n, closureSpan x v z n ≤
      (⨆ n, closureSpan x' v' (σ z) n).comap (ClosedSkein.map hp)) hy
    rintro _ ⟨β, rfl⟩
    refine Submodule.mem_iSup_of_mem n ?_
    rw [map_braidClosure]
    exact Submodule.subset_span ⟨β, rfl⟩
  refine TorusPlethysm.injOn_map_iSup_closureSpan hp hσ (fun f hmul hf1 hX =>
    polynomialMap_closure_injective hmul hf1 hX (hz.map σ) (φ := RingHom.id K) injective_id rfl rfl
      hzs' hvt hst hxk hsk) hy (zero_mem _) ?_
  rw [map_zero]
  exact eq_zero_of_linkingFunctional hvt hst hxk hsk hg0 hg hy' hker

end SkeinCount
