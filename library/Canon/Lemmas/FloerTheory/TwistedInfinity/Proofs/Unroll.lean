/-
Lemmas only: the totally twisted complex from its matrix over Laurent polynomials.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Coordinates
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Split
import Canon.Lemmas.FloerTheory.TwistedInfinity.Unrolled
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.TwistedQuotient

/-!
# The totally twisted complex from its matrix

The basis of the totally twisted complex `CF^∞` consists of the generators with a level and a
normalised domain.  When differences of multiplicities are coordinates on the periodic domains, such
a triple is a generator, a monomial in these coordinates and a degree of the parity of the
generator, so the complex unrolls the matrix of the signed discs over the Laurent polynomials
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Section 8).

## Main results

* `FloerTheory.TwistedInfinity.AreCoordinatesAt.classShift_eq`: coordinates determine the domains.
* `FloerTheory.TwistedInfinity.hasLaurentHomology_of_hasOneLine`: the homology is `ℤ[U, U⁻¹]`.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}

/-- The multiplicity of a juxtaposition at a point off the circles is the sum. -/
theorem classMultiplicity_juxtapose {x y v : Gen α β} (φ : Cls α β x y) (ψ : Cls α β y v) {r : S}
    (hr : r ∈ offCurves (range ∘ α) (range ∘ β)) :
    classMultiplicity (juxtapose φ ψ : Cls α β x v) r =
      classMultiplicity φ r + classMultiplicity ψ r :=
  classMultiplicity_eq (isDomain_juxtapose x.2 y.2 v.2 (isDomain_classMultiplicity φ)
    (isDomain_classMultiplicity ψ)) hr

/-- The value of a normalised domain off the circles. -/
theorem classShift_apply {x y : Gen α β} (w : S) (φ : Cls α β x y) {r : S}
    (hr : r ∈ offCurves (range ∘ α) (range ∘ β)) :
    (classShift w φ).2 r = classMultiplicity φ r - classMultiplicity φ w :=
  if_pos hr

variable (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hαβ : CurveFamily.Crosses α β) {w z : S}
  (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) (hz : z ∈ offCurves (range ∘ α) (range ∘ β))

include hα hβ hαβ hz in
/-- The index of the classes from a generator to another is twice the multiplicity at a point, up to
a constant, when this holds for the loops. -/
theorem exists_index_eq {x₀ : Gen α β}
    (ht : ∀ (ψ : Cls α β x₀ x₀) (μ : ℤ), IsMaslovIndex (range ∘ α) (range ∘ β) ψ μ →
      μ = 2 * classMultiplicity ψ z) {y : Gen α β} (hy : Nonempty (Cls α β x₀ y)) :
    ∃ m : ℤ, ∀ (φ : Cls α β x₀ y) (μ : ℤ), IsMaslovIndex (range ∘ α) (range ∘ β) φ μ →
      μ = 2 * classMultiplicity φ z - m := by
  obtain ⟨c⟩ := hy
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ c
  obtain ⟨η, -, -, hη, hην⟩ := exists_inverse_class hα hβ hαβ x₀.2 y.2 c
  refine ⟨2 * classMultiplicity c z - ν, fun φ μ hμ => ?_⟩
  have h1 := ht (juxtapose φ η) (μ + -ν)
    ((isMaslovIndex_juxtapose hα hβ hαβ x₀.2 y.2 x₀.2 hμ (hην ν hν) _).2 rfl)
  rw [classMultiplicity_juxtapose (φ : Cls α β x₀ y) (η : Cls α β y x₀) hz,
    classMultiplicity_eq (hη _ (isDomain_classMultiplicity c)) hz, Pi.neg_apply] at h1
  linarith

include hα hβ hαβ hw in
/-- Coordinates determine the normalised domain of a class. -/
theorem AreCoordinatesAt.classShift_eq {x₀ y : Gen α β} {b : ℕ} {p q : Fin b → S}
    (hp : ∀ i, p i ∈ offCurves (range ∘ α) (range ∘ β))
    (hq : ∀ i, q i ∈ offCurves (range ∘ α) (range ∘ β)) (hpq : AreCoordinatesAt p q x₀)
    {φ φ' : Cls α β x₀ y} (h : ∀ i, (classShift w φ).2 (q i) - (classShift w φ).2 (p i) =
      (classShift w φ').2 (q i) - (classShift w φ').2 (p i)) :
    (classShift w φ).2 = (classShift w φ').2 := by
  obtain ⟨η, -⟩ := exists_inverse_class hα hβ hαβ x₀.2 y.2 φ
  obtain ⟨c, hc⟩ := hpq.1 (juxtapose φ η) (juxtapose φ' η) fun i => by
    have := h i
    rw [classShift_apply w φ (hq i), classShift_apply w φ (hp i), classShift_apply w φ' (hq i),
      classShift_apply w φ' (hp i)] at this
    rw [classMultiplicity_juxtapose φ η (hq i), classMultiplicity_juxtapose φ η (hp i),
      classMultiplicity_juxtapose φ' η (hq i), classMultiplicity_juxtapose φ' η (hp i)]
    linarith
  refine funext fun r => ?_
  by_cases hr : r ∈ offCurves (range ∘ α) (range ∘ β)
  · have h1 := hc r hr
    have h2 := hc w hw
    rw [classMultiplicity_juxtapose φ η hr, classMultiplicity_juxtapose φ' η hr] at h1
    rw [classMultiplicity_juxtapose φ η hw, classMultiplicity_juxtapose φ' η hw] at h2
    rw [classShift_apply w φ hr, classShift_apply w φ' hr]
    linarith
  · simp only [classShift, if_neg hr]

/-- A product of powers of the variables is a monomial. -/
theorem prod_laurentUnit_eq {b : ℕ} (n : Fin b → ℤ) :
    ((∏ j, laurentUnit j ^ n j : (Laurent b)ˣ) : Laurent b) = AddMonoidAlgebra.single n 1 := by
  let f : Multiplicative (Fin b → ℤ) →* (Laurent b)ˣ := (AddMonoidAlgebra.of ℤ _).toHomUnits
  have hf (j : Fin b) : laurentUnit j = f (.ofAdd (Pi.single j 1)) := Units.ext rfl
  simp only [hf, ← map_zpow, ← map_prod]
  refine congrArg (AddMonoidAlgebra.single · 1) ?_
  rw [toAdd_prod]
  simp only [toAdd_zpow, toAdd_ofAdd, ← Pi.single_smul, smul_eq_mul, mul_one]
  exact Finset.univ_sum_single n

include hα hβ hαβ hw hz in
/-- **The homology of the totally twisted complex `CF^∞`** is `ℤ[U, U⁻¹]`, each loop acting as the
power of `U` of half its index, when the signed matrix over the Laurent polynomials in coordinates
on the periodic domains has one line, on which the variables act trivially. -/
theorem hasLaurentHomology_of_hasOneLine
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (os : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {G : Set (Gen α β)}
    [Fintype G] (hG : ∀ x ∈ G, ∀ y, y ∈ G ↔ Nonempty (Cls α β x y))
    (hfin : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc α β J x y))
    (hJ : ∀ (x y : Gen α β) (τ : Disc α β J x y), ∀ r ∈ offCurves (range ∘ α) (range ∘ β),
      0 ≤ classMultiplicity τ.1.1 r) {x₀ : Gen α β} (hx₀ : x₀ ∈ G)
    (ht : ∀ (ψ : Cls α β x₀ x₀) (μ : ℤ), IsMaslovIndex (range ∘ α) (range ∘ β) ψ μ →
      μ = 2 * classMultiplicity ψ z)
    {b : ℕ} {p q : Fin b → S} (hp : ∀ i, p i ∈ offCurves (range ∘ α) (range ∘ β))
    (hq : ∀ i, q i ∈ offCurves (range ∘ α) (range ∘ β)) (hpq : AreCoordinatesAt p q x₀)
    {χ : Laurent b →+* ℤ} (hχ : ∀ i, χ (laurentUnit i : (Laurent b)ˣ) = 1)
    (h : HasOneLine χ (signedTwistedMatrix os J (Fin.append p q) (laurentTurns b) G)) :
    HasLaurentHomology
      (twistedDifferential α β w J (fun x y φ O => os.diskSign (x := x) (y := y) J φ O) G)
      (AnalyticDiagram.twistedBasis.model SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w G x₀)
      (AnalyticDiagram.IsUPowerShift.model SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w
        x₀) := by
  classical
  have : Finite (Gen α β) := (finite_generators hα hβ hαβ).to_subtype
  have := fun x y : G => hfin x.1 x.2 y.1 y.2
  have := fun x y : G => Fintype.ofFinite (Disc α β J x.1 y.1)
  choose m hm using fun y : G => exists_index_eq hα hβ hαβ hz ht ((hG x₀ hx₀ y.1).1 y.2)
  have hdisc (x y : G) (τ : Disc α β J x.1 y.1) :
      2 * classMultiplicity τ.1.1 z = m y - m x + 1 := by
    obtain ⟨φ⟩ := (hG x₀ hx₀ x.1).1 x.2
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ
    have h1 := hm x φ μ hμ
    have h2 := hm y (juxtapose φ τ.1.1) (μ + 1)
      ((isMaslovIndex_juxtapose hα hβ hαβ x₀.2 x.1.2 y.1.2 hμ τ.1.2 _).2 rfl)
    rw [classMultiplicity_juxtapose φ τ.1.1 hz] at h2
    linarith
  let κ (v : Gen α β × ℤ × (S → ℤ)) : ℤ × G × (Fin b → ℤ) :=
    if h : v.1 ∈ G then
      (2 * (v.2.1 - v.2.2 z) + m ⟨v.1, h⟩, ⟨v.1, h⟩, fun i => v.2.2 (q i) - v.2.2 (p i))
    else (0, ⟨x₀, hx₀⟩, 0)
  have hκ (y : G) (t : ℤ × (S → ℤ)) :
      κ (y.1, t) = (2 * (t.1 - t.2 z) + m y, y, fun i => t.2 (q i) - t.2 (p i)) := dif_pos y.2
  have hV {v : Gen α β × ℤ × (S → ℤ)} := mem_twistedBasis_iff hw (t := v) (G := G) (x₀ := x₀)
  refine h.hasLaurentHomology (κ := κ) (m := m) (fun g => ?_) (fun y x hyx => ?_) ?_ (fun u => ?_)
    (fun v hv => ?_) fun t k htk => ?_
  · have h1 : Units.map (χ : Laurent b →* ℤ) (∏ j, laurentUnit j ^ g j) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun j _ => by
        rw [map_zpow, show Units.map (χ : Laurent b →* ℤ) (laurentUnit j) = 1 from
          Units.ext (hχ j), one_zpow]
    rw [← prod_laurentUnit_eq]
    exact congrArg Units.val h1
  · obtain ⟨τ⟩ : Nonempty (Disc α β J x.1 y.1) := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      exact hyx (finsum_of_isEmpty _)
    have := hdisc x y τ
    rw [Int.odd_iff]
    omega
  · rintro ⟨y, i, P⟩ hv ⟨y', i', P'⟩ hv' he
    obtain ⟨hy, φ, hφ⟩ := hV.1 hv
    obtain ⟨hy', φ', hφ'⟩ := hV.1 hv'
    rw [hκ ⟨y, hy⟩, hκ ⟨y', hy'⟩, Prod.mk.injEq, Prod.mk.injEq, Subtype.mk.injEq] at he
    obtain ⟨h1, rfl, h3⟩ := he
    dsimp only at hφ hφ' h1 h3
    obtain rfl : P = P' := by
      rw [← hφ, ← hφ'] at h3 ⊢
      exact hpq.classShift_eq hα hβ hαβ hw hp hq (congrFun h3)
    rw [show i = i' by omega]
  · obtain ⟨n, y, g⟩ := u
    constructor
    · rintro ⟨⟨x, t⟩, hv, he⟩
      rw [hκ ⟨x, (hV.1 hv).1⟩, Prod.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      exact ⟨t.1 - t.2 z + m _, by ring⟩
    · rintro ⟨k, hk⟩
      dsimp only at hk
      obtain ⟨φ⟩ := (hG x₀ hx₀ y.1).1 y.2
      obtain ⟨ψ, hψ⟩ := hpq.2 fun i => g i - (classMultiplicity φ (q i) - classMultiplicity φ (p i))
      set P := (classShift w (juxtapose ψ φ : Cls α β x₀ y.1)).2 with hP
      refine ⟨(y.1, k - m y + P z, P), hV.2 ⟨y.2, juxtapose ψ φ, rfl⟩, (hκ y _).trans ?_⟩
      refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
      · dsimp only
        linarith
      · dsimp only
        rw [hP, classShift_apply w _ (hq i), classShift_apply w _ (hp i),
          classMultiplicity_juxtapose ψ φ (hq i), classMultiplicity_juxtapose ψ φ (hp i)]
        linarith [hψ i]
  · obtain ⟨x, t⟩ := v
    obtain ⟨hx, φ, hφ⟩ := hV.1 hv
    obtain ⟨x, rfl⟩ : ∃ x' : G, x'.1 = x := ⟨⟨x, hx⟩, rfl⟩
    rw [twistedDifferential_single hα hβ hαβ hw (fun x y τ => hJ x y τ w hw) _ (hfin x.1 x.2) t 1,
      finsum_eq_sum_of_fintype, map_sum]
    refine ⟨Submodule.sum_mem _ fun τ _ => Finsupp.single_mem_supported ℤ _ (hV.2 ⟨τ.1.2,
      juxtapose φ τ.2.1.1, (congrArg Prod.snd (classShift_juxtapose hw φ τ.2.1.1)).trans
        (congrArg (· + _) hφ)⟩), ?_⟩
    have hmove (y : G) (τ : Disc α β J x.1 y.1) : κ (y.1, t + classShift w τ.1.1) =
        ((κ (x.1, t)).1 - 1, y, (fun i => classMultiplicity τ.1.1 (q i) -
          classMultiplicity τ.1.1 (p i)) + (κ (x.1, t)).2.2) := by
      rw [hκ, hκ]
      refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
      · have h1 := hdisc x y τ
        have h2 := classShift_apply w τ.1.1 hz
        change 2 * (t.1 + -classMultiplicity τ.1.1 w - (t.2 z + (classShift w τ.1.1).2 z)) + m y =
          2 * (t.1 - t.2 z) + m x - 1
        linarith
      · have h1 := classShift_apply w τ.1.1 (hp i)
        have h2 := classShift_apply w τ.1.1 (hq i)
        change t.2 (q i) + (classShift w τ.1.1).2 (q i) -
          (t.2 (p i) + (classShift w τ.1.1).2 (p i)) =
            classMultiplicity τ.1.1 (q i) - classMultiplicity τ.1.1 (p i) + (t.2 (q i) - t.2 (p i))
        linarith
    have hentry (y : G) : signedTwistedMatrix os J (Fin.append p q) (laurentTurns b) G y x *
        AddMonoidAlgebra.single (κ (x.1, t)).2.2 1 = ∑ τ : Disc α β J x.1 y.1,
          AddMonoidAlgebra.single ((fun i => classMultiplicity τ.1.1 (q i) -
            classMultiplicity τ.1.1 (p i)) + (κ (x.1, t)).2.2)
              (os.diskSign (x := x.1) (y := y.1) J τ.1.1 τ.2.1 : ℤ) := by
      rw [laurentTurns, signedTwistedMatrix_append os (fun τ => isDomain_classMultiplicity τ.1.1)
        hp hq (fun τ i => hJ _ _ τ _ (hp i)) (fun τ i => hJ _ _ τ _ (hq i)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [prod_laurentUnit_eq, mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one,
        ← zsmul_eq_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hx' : (κ (x.1, t)).2.1 = x := by rw [hκ]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_)
      (map_sum (Finsupp.singleAddHom ((κ (x.1, t)).1 - 1)) (fun τ : Σ y : G, Disc α β J x.1 y.1 =>
        Pi.single τ.1 (AddMonoidAlgebra.single ((fun i => classMultiplicity τ.2.1.1 (q i) -
          classMultiplicity τ.2.1.1 (p i)) + (κ (x.1, t)).2.2)
            (os.diskSign (x := x.1) (y := τ.1.1) J τ.2.1.1 τ.2.2.1 : ℤ))) Finset.univ).symm |>.trans
      (congrArg (Finsupp.single _) (funext fun y => ?_))
    · rw [unroll, Finsupp.linearCombination_single, hmove, Finsupp.smul_single, ← Pi.single_smul,
        AddMonoidAlgebra.smul_single, smul_eq_mul, one_mul, mul_one]
      rfl
    · rw [hx', Matrix.mulVec_single]
      refine Eq.trans ?_ (hentry y).symm
      rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single y]
      · exact Finset.sum_congr rfl fun τ _ => Pi.single_eq_same _ _
      · exact fun y' _ h => Finset.sum_eq_zero fun τ _ => Pi.single_eq_of_ne h.symm _
      · exact fun h => absurd (Finset.mem_univ y) h
  · rcases htk with ⟨rfl, rfl⟩ | ⟨ψ, n, P, hP, hk, rfl⟩
    · refine ⟨0, fun ⟨x, t⟩ hv => ?_⟩
      rw [hκ ⟨x, (hV.1 hv).1⟩, hκ ⟨x, (hV.1 hv).1⟩ t, zero_add]
      exact Prod.ext (by dsimp only; ring) rfl
    · obtain ⟨rfl, rfl⟩ := (hasNormalizedDomain_iff hw ψ n P).1 hP
      have hk := ht ψ _ hk
      refine ⟨fun i => (classShift w ψ).2 (q i) - (classShift w ψ).2 (p i), fun ⟨x, t⟩ hv => ?_⟩
      rw [hκ ⟨x, (hV.1 hv).1⟩, hκ ⟨x, (hV.1 hv).1⟩ t]
      refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
      · simp only [Pi.add_apply, classShift_apply w ψ hz]
        linarith
      · simp only [Pi.add_apply]
        ring

end FloerTheory.TwistedInfinity

end
