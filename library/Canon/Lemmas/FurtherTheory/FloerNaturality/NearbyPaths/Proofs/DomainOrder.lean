/-
On a strongly admissible diagram larger domains have larger index.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.TuplePairing

/-!
# The index is monotone in the domain

For two classes with the same ends the difference of the domains, made zero at the basepoint by
adding the difference `m` of the multiplicities there, pairs with the first Chern class to the
difference of the indices plus `2 m`.  So on a strongly admissible diagram a class whose domain is
nowhere less than that of another class with the same ends has larger index, unless the domains
agree off the circles.  By Dickson's lemma the classes of bounded index whose domains are nowhere
negative then have finitely many domains (Ozsváth and Szabó, Holomorphic disks, Lemma 4.14, for one
index at a time).

## Main definitions

* `FurtherTheory.FloerNaturality.HasDomainOrder D S`: this property of a set of generators.

## Main results

* `FurtherTheory.FloerNaturality.hasChernPairing_sub`: the pairing.
* `FurtherTheory.FloerNaturality.hasDomainOrder_of_isStronglyAdmissible`: strongly admissible
  diagrams.
* `FurtherTheory.FloerNaturality.HasDomainOrder.finite_exponent`: the finiteness.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- Between generators of `S`, when a class has a domain that is off the circles nowhere less than
that of another and its index is not larger, then the domains agree there. -/
def HasDomainOrder (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (φ φ' : Cls D.lower D.upper x y) (f f' : D.Surface → ℤ) (μ μ' : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ' →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' → μ' ≤ μ →
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ f' q) →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = f' q

/-- **Finitely many domains.**  The classes of index at most `M` between two generators of `S`
that are not negative at the marked points have finitely many exponents there. -/
theorem HasDomainOrder.finite_exponent {D : PointedDiagram} {S : Set D.Generator}
    (h : HasDomainOrder D S) (A : AnalyticData D) {l : ℕ} {w : Fin l → D.Surface}
    (hw : range w = A.marked) {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S) (M : ℤ) :
    {k | ∃ (φ : Cls D.lower D.upper x y) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ μ ≤ M ∧
      (∀ i a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ a → 0 ≤ a) ∧
      exponent D.lower D.upper w φ = k}.Finite := by
  let T : Set ((Fin l → ℕ) × ℕ) := {q | ∃ φ : Cls D.lower D.upper x y,
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ (M - q.2) ∧
    (∀ i a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ a → 0 ≤ a) ∧
    ⇑(exponent D.lower D.upper w φ) = q.1}
  have hT : T.Finite := by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro ⟨_, n⟩ ⟨φ, hμ, hpos, rfl⟩ ⟨_, n'⟩ ⟨φ', hμ', hpos', rfl⟩ hne ⟨hle, hn⟩
    obtain ⟨f, f', hf, hf', hff, heq⟩ := A.exists_isDomain_le_of_exponent_le hw hpos hpos' hle
    have hn' : n ≤ n' := hn
    have hEq := h x hx y hy φ φ' f f' _ _ hμ hμ' hf hf' (by dsimp only; omega) hff
    have hind := D.isMaslovIndex_eq_of_eqOn hμ hμ' hf hf' hEq
    dsimp only at hind
    exact hne (Prod.ext (congrArg (fun k : Fin l →₀ ℕ => ⇑k) (heq hEq))
      (show n = n' by omega))
  refine Set.Finite.of_finite_image (f := fun k : Fin l →₀ ℕ => ⇑k)
    ((hT.image Prod.fst).subset ?_) DFunLike.coe_injective.injOn
  rintro _ ⟨_, ⟨φ, μ, hμ, hM, hpos, rfl⟩, rfl⟩
  exact ⟨(_, (M - μ).toNat), ⟨φ, by
    dsimp only
    rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel], hpos, rfl⟩, rfl⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
  {s : Manifold.VectorFieldClass (𝓡 3) M}

include hd

/-- A domain that is periodic and zero at the basepoint pairs with the first Chern class to its
Euler measure plus twice its point measure at a generator of the structure. -/
theorem exists_hasChernPairing {x : D.Generator} (hx : x ∈ D.spinGenerators s)
    {P : D.Surface → ℤ} (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P) :
    ∃ K : ℤ, HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s K ∧
      (K : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
        2 * pointMeasure (range ∘ D.lower) (range ∘ D.upper) P x.1 := by
  have hD := D.isDiagram.isPointed
  have : ConnectedSpace M := hD.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he, ho⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame o
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩
  have hι := D.isDiagram.complexStructure
  set E := AnalyticBridge.pointed D hd
  obtain ⟨p, hpx, hp⟩ := hx
  obtain ⟨⟨a, ha', hax⟩, b, hb', hbx⟩ := x.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hpx.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b a).1 (hbx.trans hax.symm)
  have hp' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ a) s := by
    rw [show a = p ∘ π.symm from funext fun k => by simp [hπ]]
    exact SpinClass.isGeneratorSpinClass_comp_perm π.symm hp
  obtain ⟨w, hw, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp'
  obtain ⟨K, hK, hKe⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_hasChernPairing_tuple (n := D.genus)
      hD he ho
    hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab E.contMDiff_lower
    E.contMDiff_upper hw τ ha' (fun k => by simpa [hτ] using hb' (τ k)) hv hball hP
  exact ⟨K, hvs ▸ hK, by rw [hKe, ← hax, IND.pointMeasure_mk]⟩

omit [CompactSpace M] hd in
/-- The difference of two domains of classes with the same ends, made zero at the basepoint, is
periodic. -/
theorem isPeriodicDomain_sub_add {x y : D.Generator} {φ φ' : Cls D.lower D.upper x y}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      {D.basepoint} fun p => f p - f' p + (f' D.basepoint - f D.basepoint) := by
  obtain ⟨ha, hb, -⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := IsDomain.isPeriodicDomain_sub ha.isClosed_range hb.isClosed_range hf' hf
    (B := ∅) (by simp)
  refine ⟨fun p hp q hq => ?_, fun q hq => ?_, fun p hp c hc q hq => ?_⟩
  · have h := h₁ p hp q hq
    simp only [Pi.sub_apply] at h
    simp only [h]
  · rw [mem_singleton_iff] at hq
    rw [hq]
    ring
  · have h' := h₃ p hp c hc q hq
    rw [Manifold3.sum_neg_one_pow_mul_quarter fun k => (f - f') (q k)] at h'
    simp only [Pi.sub_apply] at h'
    rw [Manifold3.sum_neg_one_pow_mul_quarter fun k =>
      f (q k) - f' (q k) + (f' D.basepoint - f D.basepoint)]
    linarith

/-- **The pairing of a difference of domains.**  For two classes with the same ends in the
structure `s`, the difference of the domains, zero at the basepoint, pairs with the first Chern
class to the difference of the indices plus twice that of the multiplicities there. -/
theorem hasChernPairing_sub {x y : D.Generator} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s) {φ φ' : Cls D.lower D.upper x y} {f f' : D.Surface → ℤ}
    {μ μ' : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') :
    HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i)
      (extend D.inclusion (fun p => f p - f' p + (f' D.basepoint - f D.basepoint)) 0) s
      (μ - μ' + 2 * (f' D.basepoint - f D.basepoint)) := by
  set E := AnalyticBridge.pointed D hd
  set m := f' D.basepoint - f D.basepoint
  set P : D.Surface → ℤ := fun p => f p - f' p + m
  have hP := isPeriodicDomain_sub_add D hf hf'
  obtain ⟨K, hK, hKx⟩ := exists_hasChernPairing D hd hx hP
  obtain ⟨L, hL, hLy⟩ := exists_hasChernPairing D hd hy hP
  have hKL := SpinAdmissible.hasChernPairing_unique D.isDiagram.isPointed hK hL
  have ha : IsCurveFamily D.lower := E.isCurveFamily_lower
  have hb : IsCurveFamily D.upper := E.isCurveFamily_upper
  have hab : Crosses D.lower D.upper := E.crosses
  have hS : Surface.IsOfType D.Surface D.genus 0 0 := E.isOfType
  have : ConnectedSpace D.Surface := hS.connectedSpace
  have : CompactSpace D.Surface := hS.compactSpace
  have hχ : (AlgebraicTopology.eulerCharacteristic D.Surface : ℚ) = 2 - 2 * D.genus := by
    rw [hS.eulerCharacteristic_eq_of_punctured]
    push_cast
    ring
  let eu : (D.Surface → ℤ) → ℚ := eulerMeasure (range ∘ D.lower) (range ∘ D.upper)
  let pt : (D.Surface → ℤ) → D.Generator → ℚ := fun g z =>
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) g z.1
  have hreg : ∀ {χ : Cls D.lower D.upper x y} {g : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) χ g →
      ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ q ∈ R, g q = regionValue g R :=
    fun hg R hR q hq => hg.eqOn_region ha.isClosed_range hb.isClosed_range hR hq
  have hsub : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ q ∈ R,
      (f - f') q = regionValue (f - f') R := fun R hR q hq => by
    have hne : R.Nonempty := ⟨q, hq⟩
    rw [regionValue, dif_pos hne, Pi.sub_apply, Pi.sub_apply, hreg hf R hR q hq,
      hreg hf' R hR q hq, hreg hf R hR _ hne.some_mem, hreg hf' R hR _ hne.some_mem]
  have e₁ : (μ : ℚ) = eu f + pt f x + pt f y := E.maslovIndex_eq_measures x y hμ hf
  have e₂ : (μ' : ℚ) = eu f' + pt f' x + pt f' y := E.maslovIndex_eq_measures x y hμ' hf'
  have e₃ : eu P = eu f - eu f' + m * (2 - 2 * D.genus) :=
    (eulerMeasure_add_const ha hb hab E.contMDiff_lower E.contMDiff_upper hsub m).trans (by
      rw [eulerMeasure_sub ha hb hab E.contMDiff_lower E.contMDiff_upper (hreg hf) (hreg hf'), hχ])
  have e₄ : ∀ z, pt P z = pt f z - pt f' z + D.genus * m := fun z =>
    (pointMeasure_add_const (f - f') m fun p => E.isCrossing_of_mem_points z).trans
      (congrArg (· + (D.genus : ℚ) * m) (pointMeasure_sub _ _ f f' z.1))
  have hKm : (K : ℚ) = ((μ - μ' + 2 * m : ℤ) : ℚ) := by
    have h₁ : (K : ℚ) = eu P + 2 * pt P x := hKx
    have h₂ : (K : ℚ) = eu P + 2 * pt P y := hKL ▸ hLy
    push_cast
    linear_combination (h₁ + h₂) / 2 + e₃ + e₄ x + e₄ y - e₁ + e₂
  rwa [Int.cast_inj.1 hKm] at hK

/-- **Strongly admissible diagrams have a domain order** on the generators of the structure. -/
theorem hasDomainOrder_of_isStronglyAdmissible
    (hs : IsStronglyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s) :
    HasDomainOrder (AnalyticBridge.pointed D hd) (D.spinGenerators s) := by
  intro x hx y hy φ φ' f f' μ μ' hμ hμ' hf hf' hle hff q hq
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)
  have hK := hasChernPairing_sub D hd hx hy hμ hμ' hf hf'
  have hP := isPeriodicDomain_sub_add D hf hf'
  set m := f' D.basepoint - f D.basepoint
  set P : D.Surface → ℤ := fun p => f p - f' p + m
  have hm : 0 ≤ m := sub_nonneg.2 (hff _ hz)
  -- twice the domain has an even pairing
  have hP2 := SpinAdmissible.isPeriodicDomain_add hP hP
  obtain ⟨L, hL, -⟩ := exists_hasChernPairing D hd hx hP2
  have hadd : extend D.inclusion (fun p => P p + P p) 0 = fun y => extend D.inclusion P 0 y +
      extend D.inclusion P 0 y := by
    funext y
    by_cases h : ∃ p, D.inclusion p = y
    · obtain ⟨p, rfl⟩ := h
      have hinj := D.isDiagram.complexStructure.isEmbedding.injective
      simp only [hinj.extend_apply]
    · simp [extend_apply' _ _ _ h]
  have hLK := SpinAdmissible.hasChernPairing_add D.isDiagram.isPointed hK hK (hadd ▸ hL)
  have hzero := AnalyticBridge.eq_zero_of_le_of_isStronglyAdmissible hs hP2
    (μ - μ' + 2 * m).toNat (by rwa [Int.toNat_of_nonneg (by omega), two_mul, ← hLK]) fun p hp => by
      have h := hff p hp.2
      rw [Int.toNat_of_nonneg (by omega)]
      simp only [P]
      omega
  have hshift : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f' p = f p + m :=
    fun p hp => by
      have h := hzero p ⟨mem_univ _, hp⟩
      simp only [P] at h
      omega
  have hind := (AnalyticBridge.pointed D hd).isMaslovIndex_eq_add hμ hμ' hf hf' hshift
  rw [show (AnalyticBridge.pointed D hd).k = 1 from rfl] at hind
  have h := hshift q hq
  push_cast at hind
  omega

end FurtherTheory.FloerNaturality
