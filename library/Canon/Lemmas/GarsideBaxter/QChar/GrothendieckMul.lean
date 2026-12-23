import Canon.GarsideBaxter.GrothendieckRing
import Canon.Lemmas.GarsideBaxter.Baxter.LCharacterRing
import Canon.Lemmas.GarsideBaxter.QChar.Multiplicity
import Canon.Lemmas.GarsideBaxter.QChar.TensorSpectrum

/-!
# The product of the Grothendieck ring on formal sums of simple classes

When tensor products of pairs of modules exist, `grothendieckMul` is the product for which
`expansion`, sending `∑ c_Ψ [L(Ψ)]` to `∑ c_Ψ χ_q(L(Ψ))`, is multiplicative.

## Main statements

* `GarsideBaxter.QChar.expansion_grothendieckMul`.
* `GarsideBaxter.QChar.grothendieckClass_tensorProduct`.
* `GarsideBaxter.QChar.grothendieckMul_mem_grothendieckGroup`.
-/

open PowerSeries (constantCoeff)
open QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight compositionMultiplicity)
open GarsideBaxter.Borel (Below grothendieckClass qCharacter lCharacterGroup lCharacterMul lClass
  grothendieckGroup grothendieckMul tensorMultiplicity)
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [DecidableEq I] in
/-- Above a weight is above all weights below it. -/
theorem AboveAt.trans {ω ν : I → ℂˣ} {X Ψ : I → PowerSeries ℂ} (h : AboveAt C q ω X)
    (hν : ∀ i, constantCoeff (X i) = (ν i : ℂ)) (h' : AboveAt C q ν Ψ) : AboveAt C q ω Ψ := by
  obtain ⟨ν', hω, hν'⟩ := h
  obtain rfl : ν' = ν := funext fun i => Units.ext ((hν' i).symm.trans (hν i))
  obtain ⟨μ, hμ, hΨ⟩ := h'
  exact ⟨μ, hω.trans hμ, hΨ⟩

omit [DecidableEq I] in
/-- Products are above products. -/
theorem AboveAt.mul {ω ν : I → ℂˣ} {Ψ Λ : I → PowerSeries ℂ} (h : AboveAt C q ω Ψ)
    (h' : AboveAt C q ν Λ) : AboveAt C q (ω * ν) (Ψ * Λ) := by
  obtain ⟨a, ha, hΨ⟩ := h
  obtain ⟨b, hb, hΛ⟩ := h'
  exact ⟨a * b, ha.mul hb, fun i => by simp [hΨ i, hΛ i]⟩

variable {c d : (I → PowerSeries ℂ) → ℤ}

/-- Two functions in `ℰ_ℓ` have finitely many pairs of ℓ-weights with product above a weight. -/
theorem finite_pairs_aboveAt (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q) (ω : I → ℂˣ) :
    {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) |
      c p.1 ≠ 0 ∧ d p.2 ≠ 0 ∧ AboveAt C q ω (p.1 * p.2)}.Finite := by
  obtain ⟨S, hS⟩ := Baxter.exists_weight_below hc
  obtain ⟨T, hT⟩ := Baxter.exists_weight_below hd
  refine ((S.finite_toSet.prod T.finite_toSet).biUnion fun st _ =>
    (GarsideBaxter.Borel.finite_setOf_between hC hq ω (st.1 * st.2)).biUnion fun ν _ =>
      (Baxter.finite_fst_of_weight hC hq hc hd ν).prod
        (Baxter.finite_fst_of_weight hC hq hd hc ν)).subset ?_
  rintro ⟨Ψ, Λ⟩ ⟨hΨ, hΛ, ν, hν, hprod⟩
  obtain ⟨s, hs, a, ha, hΨa⟩ := hS Ψ hΨ
  obtain ⟨t, ht, b, hb, hΛb⟩ := hT Λ hΛ
  have hab : ν = a * b := funext fun i => Units.ext (by
    rw [← hprod i, Pi.mul_apply, map_mul, hΨa, hΛb, Pi.mul_apply, Units.val_mul])
  refine Set.mem_biUnion (x := (s, t)) ⟨hs, ht⟩ (Set.mem_biUnion (x := ν)
    ⟨hν, hab ▸ ha.mul hb⟩ ⟨⟨hΨ, Λ, hΛ, hprod⟩, hΛ, Ψ, hΨ, fun i => ?_⟩)
  rw [mul_comm]
  exact hprod i

/-- Two functions in `ℰ_ℓ` have finitely many pairs of ℓ-weights with product above the weight of
a given family of series. -/
theorem finite_pairs_over (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hc : c ∈ lCharacterGroup C q) (hd : d ∈ lCharacterGroup C q) (Φ : I → PowerSeries ℂ) :
    {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) | c p.1 ≠ 0 ∧ d p.2 ≠ 0 ∧
      ∃ ω : I → ℂˣ, (∀ i, constantCoeff (Φ i) = (ω i : ℂ)) ∧
        AboveAt C q ω (p.1 * p.2)}.Finite := by
  by_cases h : ∃ ω : I → ℂˣ, ∀ i, constantCoeff (Φ i) = (ω i : ℂ)
  · obtain ⟨ω, hω⟩ := h
    refine (finite_pairs_aboveAt hC hq hc hd ω).subset ?_
    rintro p ⟨h1, h2, ν, hν, h3⟩
    obtain rfl : ν = ω := funext fun i => Units.ext ((hν i).symm.trans (hω i))
    exact ⟨h1, h2, h3⟩
  · exact Set.finite_empty.subset fun p ⟨_, _, ω, hω, _⟩ => h ⟨ω, hω⟩

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The q-character of an object of `O` is in `ℰ_ℓ`. -/
theorem qCharacter_mem {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V) :
    qCharacter C q V ∈ lCharacterGroup C q :=
  qCharacter_mem_lCharacterGroup (fun i m => Borel.phi_mem_borel hC hind hq i m) hV fun _ h =>
    isRationalLWeight_of_lWeightSpace_ne_bot hC hind hq hV h

/-- The classes of objects of `O` lie in `ℰ_ℓ` as functions on ℓ-weights. -/
theorem grothendieckGroup_le_lCharacterGroup : grothendieckGroup C q ≤ lCharacterGroup C q := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨hrat, ⟨S, hS⟩, hfin⟩ := qCharacter_mem hC hind hq hV
  have h := fun {Ψ} => qCharacter_ne_zero_of_grothendieckClass_ne_zero hC hind hq hV (Ψ := Ψ)
  exact ⟨fun Ψ hΨ => hrat Ψ (h hΨ), ⟨S, fun Ψ hΨ => hS Ψ (h hΨ)⟩,
    fun ω => (hfin ω).subset fun Ψ hΨ => ⟨h hΨ.1, hΨ.2⟩⟩

variable (hex : ∀ M N : ModuleCat.{0} (borel C q),
  ∃ T, QuantumAffine.Borel.IsTensorProduct C q ![M, N] T)

omit hC hind hq in
/-- A module isomorphic to an object of `O` is one. -/
theorem isCategoryO_of_equiv {V W : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (e : V ≃ₗ[borel C q] W) : IsCategoryO C q W :=
  isCategoryO_of_surjective hV (f := e.toLinearMap) e.surjective

/-- `tensorMultiplicity` is read on any tensor product of objects of `O` that are simple of the
given ℓ-weights. -/
theorem tensorMultiplicity_eq_grothendieckClass {M N T : ModuleCat.{0} (borel C q)}
    {Ψ Λ : I → PowerSeries ℂ} (hM : IsCategoryO C q M) (hMs : IsSimpleOfLWeight C q M Ψ)
    (hN : IsCategoryO C q N) (hNs : IsSimpleOfLWeight C q N Λ)
    (hT : QuantumAffine.Borel.IsTensorProduct C q ![M, N] T) :
    tensorMultiplicity C q Ψ Λ = grothendieckClass C q T := by
  funext X
  have hTO := isCategoryO_tensorProduct hC hq hM hN hT
  have key : ∀ M' N' T' : ModuleCat.{0} (borel C q), IsSimpleOfLWeight C q M' Ψ →
      IsSimpleOfLWeight C q N' Λ → QuantumAffine.Borel.IsTensorProduct C q ![M', N'] T' →
        compositionMultiplicity C q T' X = compositionMultiplicity C q T X := by
    intro M' N' T' hM' hN' hT'
    have hMO : IsCategoryO C q M' :=
      isCategoryO_of_equiv hM (Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq hMs hM').some
    have hNO : IsCategoryO C q N' :=
      isCategoryO_of_equiv hN (Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq hNs hN').some
    have hT'O := isCategoryO_tensorProduct hC hq hMO hNO hT'
    have heq : grothendieckClass C q T' = grothendieckClass C q T := by
      refine grothendieckClass_eq_of_qCharacter_eq hC hind hq hT'O hTO ?_
      rw [qCharacter_of_isTensorProduct hC hind hq hMO hNO hT',
        qCharacter_of_isTensorProduct hC hind hq hM hN hT,
        ← simpleCharacter_eq hC hind hq hMO hM' ⟨M, hM, hMs⟩,
        ← simpleCharacter_eq hC hind hq hNO hN' ⟨N, hN, hNs⟩,
        simpleCharacter_eq hC hind hq hM hMs ⟨M, hM, hMs⟩,
        simpleCharacter_eq hC hind hq hN hNs ⟨N, hN, hNs⟩]
    rw [← ENat.natCast_toNat (compositionMultiplicity_ne_top hC hind hq hT'O X),
      ← ENat.natCast_toNat (compositionMultiplicity_ne_top hC hind hq hTO X),
      Int.ofNat_inj.1 (congrFun heq X)]
  have hsup : (⨆ (M' : ModuleCat.{0} (borel C q)) (N' : ModuleCat.{0} (borel C q))
      (T' : ModuleCat.{0} (borel C q))
      (_ : IsSimpleOfLWeight C q M' Ψ ∧ IsSimpleOfLWeight C q N' Λ ∧
        QuantumAffine.Borel.IsTensorProduct C q ![M', N'] T'),
      compositionMultiplicity C q T' X) = compositionMultiplicity C q T X :=
    le_antisymm (iSup_le fun M' => iSup_le fun N' => iSup_le fun T' =>
        iSup_le fun h => (key M' N' T' h.1 h.2.1 h.2.2).le)
      (le_iSup_of_le M (le_iSup_of_le N (le_iSup_of_le T (le_iSup_of_le ⟨hMs, hNs, hT⟩ le_rfl))))
  simp only [Borel.tensorMultiplicity, Borel.grothendieckClass, hsup]

variable (hc : c ∈ admissible C q) (hcℰ : c ∈ lCharacterGroup C q)
  (hd : d ∈ admissible C q) (hdℰ : d ∈ lCharacterGroup C q)

include hex hc hd in
/-- The products of the classes of the simple modules that occur: their expansion, and the
weights at which they live. -/
theorem tensorMultiplicity_spec {Ψ Λ : I → PowerSeries ℂ} (hΨ : c Ψ ≠ 0) (hΛ : d Λ ≠ 0) :
    tensorMultiplicity C q Ψ Λ ∈ admissible C q ∧
      expansion C q (tensorMultiplicity C q Ψ Λ) =
        lCharacterMul (simpleCharacter C q Ψ) (simpleCharacter C q Λ) ∧
      ∀ X, tensorMultiplicity C q Ψ Λ X ≠ 0 →
        ∃ ω : I → ℂˣ, (∀ i, constantCoeff (X i) = (ω i : ℂ)) ∧ AboveAt C q ω (Ψ * Λ) := by
  obtain ⟨M, hM, hMs⟩ := hc.1 Ψ hΨ
  obtain ⟨N, hN, hNs⟩ := hd.1 Λ hΛ
  obtain ⟨T, hT⟩ := hex M N
  have hTO := isCategoryO_tensorProduct hC hq hM hN hT
  have hχ : qCharacter C q T = lCharacterMul (simpleCharacter C q Ψ) (simpleCharacter C q Λ) := by
    rw [qCharacter_of_isTensorProduct hC hind hq hM hN hT,
      simpleCharacter_eq hC hind hq hM hMs ⟨M, hM, hMs⟩,
      simpleCharacter_eq hC hind hq hN hNs ⟨N, hN, hNs⟩]
  rw [tensorMultiplicity_eq_grothendieckClass hC hind hq hM hMs hN hNs hT]
  refine ⟨grothendieckClass_mem_admissible hC hind hq hTO, (expansion_grothendieckClass hC hind hq
      hTO).trans hχ,
    fun X hX => ?_⟩
  have hX' := qCharacter_ne_zero_of_grothendieckClass_ne_zero hC hind hq hTO hX
  rw [hχ] at hX'
  obtain ⟨⟨Θ, Ξ⟩, hp⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hX')
  obtain ⟨he, hne⟩ : Θ * Ξ = X ∧
      simpleCharacter C q Ψ Θ * simpleCharacter C q Λ Ξ ≠ 0 := by
    split_ifs at hp with h
    · exact ⟨h, hp⟩
    · exact absurd rfl hp
  obtain ⟨a, ha, haΨ⟩ :=
    aboveAt_of_simpleCharacter_ne_zero hC hind hq (left_ne_zero_of_mul hne)
  obtain ⟨b, hb, hbΛ⟩ :=
    aboveAt_of_simpleCharacter_ne_zero hC hind hq (right_ne_zero_of_mul hne)
  exact ⟨a * b, fun i => by simp [← he, ha i, hb i], haΨ.mul hbΛ⟩

include hex hc hcℰ hd hdℰ in
/-- The product of two formal sums of classes is one. -/
theorem grothendieckMul_mem_admissible : grothendieckMul C q c d ∈ admissible C q := by
  refine ⟨fun X hX => ?_, fun ω => ?_⟩
  · obtain ⟨p, hp⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hX)
    exact (tensorMultiplicity_spec hC hind hq hex hc hd
      (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hp))).1.1 X (right_ne_zero_of_mul hp)
  · refine ((finite_pairs_aboveAt hC hq hcℰ hdℰ ω).biUnion fun p hp =>
      (tensorMultiplicity_spec hC hind hq hex hc hd hp.1 hp.2.1).1.2 ω).subset ?_
    rintro X ⟨hX, hωX⟩
    obtain ⟨p, hp⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hX)
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    obtain ⟨ν, hν, ha⟩ := (tensorMultiplicity_spec hC hind hq hex hc hd h1 h2).2.2 X
      (right_ne_zero_of_mul hp)
    exact Set.mem_biUnion (x := p) ⟨h1, h2, hωX.trans hν ha⟩ ⟨right_ne_zero_of_mul hp, hωX⟩

include hex hc hcℰ hd hdℰ in
/-- **`expansion` is multiplicative.** -/
theorem expansion_grothendieckMul :
    expansion C q (grothendieckMul C q c d) =
      lCharacterMul (expansion C q c) (expansion C q d) := by
  classical
  funext Φ
  set P := (finite_pairs_over hC hq hcℰ hdℰ Φ).toFinset with hP
  have hspec := fun {Ψ Λ} => tensorMultiplicity_spec hC hind hq hex hc hd (Ψ := Ψ) (Λ := Λ)
  have hmemP : ∀ {p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ)}, p ∈ P →
      c p.1 ≠ 0 ∧ d p.2 ≠ 0 := fun hp => by
    rw [hP, Set.Finite.mem_toFinset] at hp
    exact ⟨hp.1, hp.2.1⟩
  -- the left side, one simple module at a time
  have hleft : ∀ X, grothendieckMul C q c d X * simpleCharacter C q X Φ =
      ∑ p ∈ P, c p.1 * d p.2 * (tensorMultiplicity C q p.1 p.2 X *
        simpleCharacter C q X Φ) := fun X => by
    rw [Borel.grothendieckMul, finsum_mul]
    simp only [mul_assoc]
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    simp only [Function.mem_support, ← mul_assoc, mul_ne_zero_iff] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    obtain ⟨ν, hν, ha⟩ := (hspec h1 h2).2.2 X h3
    obtain ⟨ω, hω, hωX⟩ := aboveAt_of_simpleCharacter_ne_zero hC hind hq h4
    rw [Finset.mem_coe, hP, Set.Finite.mem_toFinset]
    exact ⟨h1, h2, ω, hω, hωX.trans hν ha⟩
  -- the supports on the right
  have hexp : ∀ {e : (I → PowerSeries ℂ) → ℤ}, e ∈ admissible C q → ∀ Θ, expansion C q e Θ ≠ 0 →
      ∀ i, constantCoeff (Θ i) ≠ 0 := fun he Θ hΘ i => by
    obtain ⟨Ψ, hΨ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hΘ)
    obtain ⟨ω, hω, -⟩ :=
      aboveAt_of_simpleCharacter_ne_zero hC hind hq (right_ne_zero_of_mul hΨ)
    rw [hω i]
    exact (ω i).ne_zero
  have hright : ∀ Θ, expansion C q c Θ * expansion C q d (Θ⁻¹ * Φ) =
      ∑ p ∈ P, c p.1 * d p.2 * (simpleCharacter C q p.1 Θ *
        simpleCharacter C q p.2 (Θ⁻¹ * Φ)) := fun Θ => by
    set A := (finite_support_expansion hC hind hq hc Θ).toFinset
    set B := (finite_support_expansion hC hind hq hd (Θ⁻¹ * Φ)).toFinset
    have hsupp : ∀ p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ),
        c p.1 * d p.2 * (simpleCharacter C q p.1 Θ * simpleCharacter C q p.2 (Θ⁻¹ * Φ)) ≠ 0 →
          p ∈ A ×ˢ B ∧ p ∈ P := fun p hp => by
      rw [mul_mul_mul_comm] at hp
      have h1 := left_ne_zero_of_mul hp
      have h2 := right_ne_zero_of_mul hp
      refine ⟨Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 h1,
        (Set.Finite.mem_toFinset _).2 h2⟩, ?_⟩
      obtain ⟨a, ha, haΨ⟩ :=
        aboveAt_of_simpleCharacter_ne_zero hC hind hq (right_ne_zero_of_mul h1)
      obtain ⟨b, hb, hbΛ⟩ :=
        aboveAt_of_simpleCharacter_ne_zero hC hind hq (right_ne_zero_of_mul h2)
      rw [hP, Set.Finite.mem_toFinset]
      refine ⟨left_ne_zero_of_mul h1, left_ne_zero_of_mul h2, a * b, fun i => ?_, haΨ.mul hbΛ⟩
      have hΘ : Θ * (Θ⁻¹ * Φ) = Φ := by
        rw [← mul_assoc, mul_comm Θ, Baxter.inv_mul_self_of_constantCoeff_ne_zero
          (fun j => by rw [ha j]; exact (a j).ne_zero), one_mul]
      conv_lhs => rw [← hΘ]
      rw [Pi.mul_apply, map_mul, ha, hb, Pi.mul_apply, Units.val_mul]
    rw [← finsum_eq_sum_of_support_subset _ fun p hp => (hsupp p hp).2,
      finsum_eq_sum_of_support_subset _ fun p hp => (hsupp p hp).1,
      expansion, expansion, finsum_eq_sum_of_support_subset _ (s := A) (fun x hx =>
        (Set.Finite.mem_toFinset _).2 hx), finsum_eq_sum_of_support_subset _ (s := B) (fun x hx =>
        (Set.Finite.mem_toFinset _).2 hx), Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ => mul_mul_mul_comm _ _ _ _
  have hfin : ∀ p ∈ P, (Function.support fun Θ =>
      c p.1 * d p.2 * (simpleCharacter C q p.1 Θ *
        simpleCharacter C q p.2 (Θ⁻¹ * Φ))).Finite := fun p hp => by
    obtain ⟨M, hM, hMs⟩ := hc.1 _ (hmemP hp).1
    obtain ⟨N, hN, hNs⟩ := hd.1 _ (hmemP hp).2
    rw [simpleCharacter_eq hC hind hq hM hMs ⟨M, hM, hMs⟩,
      simpleCharacter_eq hC hind hq hN hNs ⟨N, hN, hNs⟩]
    exact (Baxter.finite_pairs hC hq (qCharacter_mem hC hind hq hM)
      (qCharacter_mem hC hind hq hN) Φ).subset fun Θ hΘ =>
        mul_ne_zero_iff.1 (right_ne_zero_of_mul hΘ)
  rw [Baxter.lCharacterMul_eq_finsum (hexp hc), finsum_congr hright,
    finsum_sum_comm P _ hfin, expansion, finsum_congr hleft, finsum_sum_comm P _ fun p hp =>
      (finite_support_expansion hC hind hq (hspec (hmemP hp).1 (hmemP hp).2).1 Φ).subset
        fun X hX => right_ne_zero_of_mul hX]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mul_finsum, ← mul_finsum,
    show (∑ᶠ X, tensorMultiplicity C q p.1 p.2 X * simpleCharacter C q X Φ) =
      expansion C q (tensorMultiplicity C q p.1 p.2) Φ from rfl,
    (hspec (hmemP hp).1 (hmemP hp).2).2.1, Baxter.lCharacterMul_eq_finsum fun Θ hΘ i => ?_]
  obtain ⟨ω, hω, -⟩ := aboveAt_of_simpleCharacter_ne_zero hC hind hq hΘ
  rw [hω i]
  exact (ω i).ne_zero

omit hc hcℰ hd hdℰ

include hex in
/-- **The class of a tensor product is the product of the classes.** -/
theorem grothendieckClass_tensorProduct {M N T : ModuleCat.{0} (borel C q)} (hM : IsCategoryO C q M)
    (hN : IsCategoryO C q N) (hT : QuantumAffine.Borel.IsTensorProduct C q ![M, N] T) :
    grothendieckClass C q T = grothendieckMul C q (grothendieckClass C q M) (grothendieckClass C q
        N) := by
  have hTO := isCategoryO_tensorProduct hC hq hM hN hT
  have hmem := fun {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V) =>
    grothendieckGroup_le_lCharacterGroup hC hind hq (AddSubgroup.subset_closure
      (⟨V, hV, rfl⟩ : ∃ W : ModuleCat.{0} (borel C q),
        IsCategoryO C q W ∧ grothendieckClass C q V = grothendieckClass C q W))
  have hcM := grothendieckClass_mem_admissible hC hind hq hM
  have hcN := grothendieckClass_mem_admissible hC hind hq hN
  refine eq_of_expansion_eq hC hind hq (grothendieckClass_mem_admissible hC hind hq hTO)
    (grothendieckMul_mem_admissible hC hind hq hex hcM (hmem hM) hcN (hmem hN)) ?_
  rw [expansion_grothendieckClass hC hind hq hTO,
    expansion_grothendieckMul hC hind hq hex hcM (hmem hM) hcN (hmem hN),
    expansion_grothendieckClass hC hind hq hM, expansion_grothendieckClass hC hind hq hN,
    qCharacter_of_isTensorProduct hC hind hq hM hN hT]

include hex in
/-- Each coefficient of a product of classes has finitely many terms. -/
theorem finite_grothendieckMul_terms {x y : (I → PowerSeries ℂ) → ℤ}
    (hx : x ∈ grothendieckGroup C q) (hy : y ∈ grothendieckGroup C q) (X : I → PowerSeries ℂ) :
    (Function.support fun p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ) =>
      x p.1 * y p.2 * tensorMultiplicity C q p.1 p.2 X).Finite := by
  refine (finite_pairs_over hC hq (grothendieckGroup_le_lCharacterGroup hC hind hq hx)
    (grothendieckGroup_le_lCharacterGroup hC hind hq hy) X).subset fun p hp => ?_
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  exact ⟨h1, h2, (tensorMultiplicity_spec hC hind hq hex
    (grothendieckGroup_le_admissible hC hind hq hx)
    (grothendieckGroup_le_admissible hC hind hq hy) h1 h2).2.2 X (right_ne_zero_of_mul hp)⟩

include hex in
/-- **The Grothendieck ring is closed under its product.** -/
theorem grothendieckMul_mem_grothendieckGroup {x y : (I → PowerSeries ℂ) → ℤ}
    (hx : x ∈ grothendieckGroup C q) (hy : y ∈ grothendieckGroup C q) :
    grothendieckMul C q x y ∈ grothendieckGroup C q := by
  have hfin := fun {a b : (I → PowerSeries ℂ) → ℤ} (ha : a ∈ grothendieckGroup C q)
    (hb : b ∈ grothendieckGroup C q) X => finite_grothendieckMul_terms hC hind hq hex ha hb X
  induction hx, hy using AddSubgroup.closure_induction₂ with
  | mem a b ha hb =>
    obtain ⟨M, hM, rfl⟩ := ha
    obtain ⟨N, hN, rfl⟩ := hb
    obtain ⟨T, hT⟩ := hex M N
    rw [← grothendieckClass_tensorProduct hC hind hq hex hM hN hT]
    exact AddSubgroup.subset_closure ⟨T, isCategoryO_tensorProduct hC hq hM hN hT, rfl⟩
  | zero_left b hb =>
    rw [show grothendieckMul C q 0 b = 0 by ext X; simp [Borel.grothendieckMul]]
    exact zero_mem _
  | zero_right a ha =>
    rw [show grothendieckMul C q a 0 = 0 by ext X; simp [Borel.grothendieckMul]]
    exact zero_mem _
  | add_left a a' b ha ha' hb iha iha' =>
    convert add_mem iha iha' using 1
    ext X
    simp only [Borel.grothendieckMul, Pi.add_apply, add_mul]
    exact finsum_add_distrib (hfin ha hb X) (hfin ha' hb X)
  | add_right b b' a hb hb' ha ihb ihb' =>
    convert add_mem ihb ihb' using 1
    ext X
    simp only [Borel.grothendieckMul, Pi.add_apply, mul_add, add_mul]
    exact finsum_add_distrib (hfin ha hb X) (hfin ha hb' X)
  | neg_left a b ha hb iha =>
    convert neg_mem iha using 1
    ext X
    simp [Borel.grothendieckMul, finsum_neg_distrib]
  | neg_right a b ha hb ihb =>
    convert neg_mem ihb using 1
    ext X
    simp [Borel.grothendieckMul, finsum_neg_distrib]

end GarsideBaxter.QChar
