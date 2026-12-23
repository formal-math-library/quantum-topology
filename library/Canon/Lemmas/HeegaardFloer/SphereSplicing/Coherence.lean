/-
Orientations are kept by sums with spheres exactly if they are kept by splicings.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives
import Canon.Lemmas.HeegaardFloer.Orientation.LineSections
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Main

/-!
# Coherent orientations and splicings

Coherent orientations of the determinant lines satisfy `o(u ∗ S) = o(u)`: a disk `u` with a sphere
`S` spliced in has the orientation of `u`, followed by the complex orientation of `S`.  The library
asks this of sums with spheres instead.  Here the two rules are shown to be equivalent, for
orientations that are continuous and compatible with gluing.

Two such choices differ over each class by one sign.  Both rules carry this sign from the class of
`u` to that of `u ∗ S`, and a coherent choice exists; so it is enough to compare with that one.

## Main definitions

* `HeegaardFloer.LineSection.IsKeptBySplicing`: the rule `o(u ∗ S) = o(u)`.

## Main results

* `HeegaardFloer.LineSection.isCoherent_iff_isKeptBySplicing`: the two rules are equivalent.
* `HeegaardFloer.AnalyticDiagram.isCoherent_iff_isKeptBySplicing`: the same for a Heegaard diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open Supplements.DeterminantLine HeegaardFloer.SphereSplicing

noncomputable section

namespace HeegaardFloer

variable {d : ℕ}

/-! ### Evaluation where there is no pole -/

namespace SphereSplicing

/-- The linear forms that evaluate a section over the sphere at a point of the plane where `P` has
no pole. -/
def regularForms (d : ℕ) (P : ℂ → ℂ) : Set ((ℂ → Fin d → ℂ) → ℝ) :=
  {q | ∃ z, ContinuousAt P z ∧ ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)}

variable {n : ℕ}

/-- A polynomial has no pole. -/
theorem regularForms_prod (a : Fin n → ℂ) :
    regularForms d (fun z => ∏ k, (z - a k)) = sphereForms d := by
  have h : Continuous fun z => ∏ k, (z - a k) := by fun_prop
  exact Set.ext fun q => exists_congr fun z => and_iff_right h.continuousAt

/-- The inverse of a polynomial has its poles at the roots. -/
theorem regularForms_prod_inv (a : Fin n → ℂ) :
    regularForms d (fun z => (∏ k, (z - a k))⁻¹) =
      {q | ∃ z ∉ range a, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)} := by
  have hP : Continuous fun z => ∏ k, (z - a k) := by fun_prop
  refine Set.ext fun q => exists_congr fun z => and_congr_left fun _ => ⟨?_, fun hz => ?_⟩
  · rintro h ⟨k, rfl⟩
    have h1 := ((hP.tendsto (a k)).mul h.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {a k}ᶜ))
    have h2 : ∀ᶠ z in 𝓝[≠] a k, (∏ j, (z - a j)) * (∏ j, (z - a j))⁻¹ = 1 := by
      filter_upwards [nhdsWithin_le_nhds (((finite_range a).subset
        (sdiff_subset (t := {a k}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
        self_mem_nhdsWithin] with z hz hzk
      exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ h =>
        hz ⟨⟨j, (sub_eq_zero.1 h).symm⟩, hzk⟩)
    have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm)) h1
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (a k)), zero_mul] at h3
    exact one_ne_zero h3
  · exact hP.continuousAt.inv₀ (Finset.prod_ne_zero_iff.2 fun j _ h =>
      hz ⟨j, (sub_eq_zero.1 h).symm⟩)

end SphereSplicing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}

/-- The orientations `ν` are *kept by splicings*, `o(u ∗ S) = o(u)`.  Let a framing `b` of the
operator of `r` not see the disc about the node `c`, and let `e` be a complex framing of the
operator of a sphere, of first Chern number `s n`, with equations at points where the clutching
function has no pole.  Whenever the sphere is spliced in at a small scale, `b` and `e` together
induce the orientation of the spliced disk, if `b` induces that of `r`. -/
def LineSection.IsKeptBySplicing [NeZero d] (ν : LineSection 𝒥 Tα Tβ) : Prop :=
  ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ φ' : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (c : ℝ × ℝ) (ρ R : ℝ)
    (b : StripBorder d) (n : ℕ) (a : Fin n → ℂ) (s : ℤˣ)
    (e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)) (hJ : J ∈ 𝒥) (hr : r.IsOver φ) (σ : ℤˣ),
    IsNode J r c ρ →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) → IsOff b c ρ →
    Function.Injective a → (∀ k, ‖a k‖ < R) →
    e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => (∏ k, (z - a k)) ^ (s : ℤ)) (sphereTargets d)
      (regularForms d fun z => (∏ k, (z - a k)) ^ (s : ℤ)) →
    IsInducedBy b (σ • ν φ J r hJ hr) →
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ (r' : StripRep d X) (S : C(OnePoint ℂ, X))
        (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hr' : r'.IsOver φ'),
        IsSplice J r r' S (fun z => (∏ k, (z - a k)) ^ (s : ℤ)) c ρ R ε N →
          IsInducedBy (spliceBorder r r' c ρ ε N b e) (σ • ν φ' J r' hJ hr')

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The ratio of two orientations of a determinant line, read off at a framing. -/
theorem eq_smul_iff {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    {ν μ : Module.Ray ℝ (StripLine J r)} {σ τ : ℤˣ} (hν : IsInducedBy b (σ • ν))
    (hμ : IsInducedBy b (τ • μ)) (ε : ℤˣ) : ν = ε • μ ↔ ε = σ * τ := by
  have h1 : ν = (σ * τ) • μ := by
    rw [mul_smul, ← hν.unique hb hμ, smul_smul, Int.units_mul_self, one_smul]
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  rw [h, smul_smul, isInducedBy_smul_iff_eq hb hμ] at hν
  rw [← hν, ← mul_assoc, Int.units_mul_self, one_mul]

variable [NeZero d]

/-- A coherent system of orientations gives the disk with a sphere spliced in the orientation of the
disk, followed by the complex orientation of the sphere. -/
theorem exists_sign_spliceBorder_zpow {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {r : StripRep d X} {c : ℝ × ℝ} {ρ R : ℝ} {b : StripBorder d}
    {L : StripW d →L[ℝ] StripE d} {n : ℕ} {a : Fin n → ℂ} {s : ℤˣ}
    {e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)} (o : CoherentOrientation 𝒥 Tα Tβ) (hJ𝒥 : J ∈ 𝒥)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm) (hc : IsNode J r c ρ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hbc : IsOff b c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R)
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => (∏ k, (z - a k)) ^ (s : ℤ)) (sphereTargets d)
      (regularForms d fun z => (∏ k, (z - a k)) ^ (s : ℤ))) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {φ' : WhitneyClass Tα Tβ (x : X) y} {r' : StripRep d X}
      {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, r'.IsOver φ' →
      IsSplice J r r' S (fun z => (∏ k, (z - a k)) ^ (s : ℤ)) c ρ R ε N →
      (spliceBorder r r' c ρ ε N b e).IsFraming (r'.operator J) (stripSections d)
          (stripTargets d) (stripForms d) ∧
        o.sign φ' J r' (spliceBorder r r' c ρ ε N b e) = o.sign φ J r b := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, zpow_one, regularForms_prod] at he ⊢
    exact exists_sign_spliceBorder o hJ𝒥 hJ hr hL hL' hc hb hbc ha haR he
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, regularForms_prod_inv] at he ⊢
    exact exists_sign_spliceBorder_of_neg o hJ𝒥 hJ hr hL hL' hc hb hbc ha haR he

/-- The operator of every sphere has a complex framing. -/
theorem exists_isComplexFraming_zpow {n : ℕ} {a : Fin n → ℂ} (ha : Function.Injective a) (s : ℤˣ) :
    ∃ e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ),
      e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
        (sphereSections d fun z => (∏ k, (z - a k)) ^ (s : ℤ)) (sphereTargets d)
        (regularForms d fun z => (∏ k, (z - a k)) ^ (s : ℤ)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, zpow_one, regularForms_prod]
    exact ⟨_, isComplexFraming_valueBorder ha⟩
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, regularForms_prod_inv]
    exact exists_isComplexFraming_of_neg ha

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}
  {ν : LineSection 𝒥 Tα Tβ} (hF : F.ExtendsLocally) (hT : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J)
include hF hT

/-- **Coherent orientations are kept by splicings.** -/
theorem LineSection.IsCoherent.isKeptBySplicing (h : ν.IsCoherent) : ν.IsKeptBySplicing := by
  obtain ⟨o, ho⟩ := h.exists_isOf hF hT
  intro x y φ φ' J r c ρ R b n a s e hJ hr σ hc hb hbc ha haR he hσ
  obtain ⟨ε₀, hε₀, H⟩ := exists_sign_spliceBorder_zpow o hJ (hT J hJ).1 hr
    ((hT J hJ).realises two_lt_four four_ne_top hF hr)
    ((hT J hJ).isFredholm two_lt_four four_ne_top hF hr) hc hb hbc ha haR he
  refine ⟨ε₀, hε₀, fun ε hε r' S N hr' h => ?_⟩
  obtain ⟨h1, h2⟩ := H ε hε hr' h
  exact (ho φ' J r' _ hJ hr' h1 σ).1 (h2.trans ((ho φ J r b hJ hr hb σ).2 hσ))

omit [NeZero d] in
/-- **One ratio for a class.**  Two choices of orientations that are continuous and do not depend on
the frame differ over a class by one sign. -/
theorem LineSection.IsMultiplicative.eq_smul_of_isOver (hfl : HasFlatCharts (d := d) Tα Tβ)
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (hT' : ∀ J ∈ 𝒥', IsTamedPath Tα Tβ J)
    {μ : LineSection 𝒥' Tα Tβ} (hν : ν.IsMultiplicative) (hμ : μ.IsMultiplicative)
    {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : J ∈ 𝒥) (hJ' : J ∈ 𝒥') {r r' : StripRep d X} (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    {ε : ℤˣ} (h : ν φ J r hJ hr = ε • μ φ J r hJ' hr) :
    ν φ J r' hJ hr' = ε • μ φ J r' hJ' hr' := by
  refine isOver_induction (P := fun r => ∀ hr : r.IsOver φ, ν φ J r hJ hr = ε • μ φ J r hJ' hr) hfl
    (hT J hJ).1 (fun R hR hc => ?_) (fun r q hr hq ⟨hm, hop, hf⟩ h _ => ?_) hr hr' (fun _ => h) hr'
  · obtain ⟨f, g, ρ, hf, hg, hρ⟩ := FarFloer.Signs.hasTransports_of_tamed hF hT φ (fun _ => J) R
      (fun τ hτ => ⟨hJ, hR τ hτ⟩) continuousOn_const hc
    obtain ⟨ρ, rfl⟩ := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (fun τ _ => isLinearMap_operator (R τ) J) hρ hf hg
    have h0 := hR 0 (left_mem_Icc.2 zero_le_one)
    have h1 := hR 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨σ, hσ⟩ := exists_isInducedBy_smul hf (ν φ J (R 0) hJ h0)
    obtain ⟨τ, hτ⟩ := exists_isInducedBy_smul hf (μ φ J (R 0) hJ' h0)
    have hσ₁ : IsInducedBy g ((σ * ρ) • ν φ J (R 1) hJ h1) :=
      (forall_isContinuousAt_iff_transport hF hT (J := fun _ => J) (fun τ hτ => ⟨hJ, hR τ hτ⟩)
        continuousOn_const hc _).1 (hν.isContinuousAt φ (fun _ => J) R (fun τ hτ => ⟨hJ, hR τ hτ⟩)
          continuousOn_const hc) 1 f g σ ρ hf hg (by simpa only [Icc.coe_one, mul_one] using hρ) hσ
    have hτ₁ : IsInducedBy g ((τ * ρ) • μ φ J (R 1) hJ' h1) :=
      (forall_isContinuousAt_iff_transport hF hT' (J := fun _ => J) (fun τ hτ => ⟨hJ', hR τ hτ⟩)
        continuousOn_const hc _).1 (hμ.isContinuousAt φ (fun _ => J) R (fun τ hτ => ⟨hJ', hR τ hτ⟩)
          continuousOn_const hc) 1 f g τ ρ hf hg (by simpa only [Icc.coe_one, mul_one] using hρ) hτ
    have e0 := eq_smul_iff hf hσ hτ ε
    have e1 := eq_smul_iff hg hσ₁ hτ₁ ε
    rw [mul_mul_mul_comm, Int.units_mul_self, mul_one] at e1
    exact ⟨fun h _ => e1.2 (e0.1 (h h0)), fun h _ => e0.2 (e1.1 (h h1))⟩
  · obtain ⟨b, hb⟩ := (hT J hJ).exists_framing hF hr
    obtain ⟨σ, hσ⟩ := exists_isInducedBy_smul hb (ν φ J r hJ hr)
    obtain ⟨τ, hτ⟩ := exists_isInducedBy_smul hb (μ φ J r hJ' hr)
    have hm' : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - 0) := fun p hp => by simpa using hm p hp
    exact (eq_smul_iff (hf b hb) (hν.reframe φ J r q 0 b hJ hr hq σ hm' hop hb hσ)
      (hμ.reframe φ J r q 0 b hJ' hr hq τ hm' hop hb hτ) ε).2 ((eq_smul_iff hb hσ hτ ε).1 (h hr))

/-- **Orientations that are kept by splicings are kept by sums with spheres.** -/
theorem LineSection.IsMultiplicative.isCoherent (hfl : HasFlatCharts (d := d) Tα Tβ)
    (h : ν.IsMultiplicative) (hs : ν.IsKeptBySplicing) : ν.IsCoherent := by
  refine ⟨h, fun x y φ φ' J r r' b n M p v Q hJ hr hr' σ hS hQ hb hb' hσ => ?_⟩
  have hJ' := hT J hJ
  have hT' : ∀ K ∈ ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)), IsTamedPath Tα Tβ K := by
    rintro _ rfl
    exact hJ'
  obtain ⟨o⟩ := nonempty_coherentOrientation hF hT'
  obtain ⟨μ, ho, -⟩ := o.existsUnique_lineSection hF hT'
  have hμ := ho.isCoherent hF hT'
  -- a small splice of the two classes
  obtain ⟨S, c, ρ, hsp, -, -⟩ := hS.exists_sphere
  obtain ⟨r₁, ρ₁, T, m, s, hr₁, hc, -, H⟩ := exists_isSplice_of_isSpliced hJ'.1 hr hr' hsp
  have hL := hJ'.realises two_lt_four four_ne_top hF hr₁
  have hL' := hJ'.isFredholm two_lt_four four_ne_top hF hr₁
  obtain ⟨ρ₂, ⟨h0, hle⟩, b₁, hb₁, hbc⟩ := exists_isOff hL hL' c hc.pos
  obtain ⟨-, a, -, ha, haR, -⟩ := exists_simpleZeros m two_pos
  obtain ⟨ε₁, hε₁, H₁⟩ := H a haR
  obtain ⟨e, he⟩ := exists_isComplexFraming_zpow (d := d) ha s
  obtain ⟨α, hα⟩ := exists_isInducedBy_smul hb₁ (ν φ J r₁ hJ hr₁)
  obtain ⟨β, hβ⟩ := exists_isInducedBy_smul hb₁ (μ φ J r₁ rfl hr₁)
  obtain ⟨ε₂, hε₂, H₂⟩ := hs φ φ' J r₁ c ρ₂ 2 b₁ m a s e hJ hr₁ α (hc.mono h0 hle) hb₁ hbc ha haR he
    hα
  obtain ⟨ε₃, hε₃, H₃⟩ := exists_sign_spliceBorder_zpow o rfl hJ'.1 hr₁ hL hL' (hc.mono h0 hle) hb₁
    hbc ha haR he
  obtain ⟨ε, h3, hε⟩ : ∃ ε > 0, ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃ ∧ ε < ρ₂ / 2 := by
    obtain ⟨ε, h3, hε⟩ := exists_between (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (half_pos h0)))
    simp only [lt_min_iff] at hε
    exact ⟨ε, h3, hε.1.1, hε.1.2, hε.2.1, hε.2.2⟩
  obtain ⟨r₂, N, hr₂, hs₂⟩ := H₁ ε ⟨h3, hε.1⟩
  have hs₂ := hs₂.mono hc h3 (by linarith [hε.2.2.2]) hle
  obtain ⟨hf, hsgn⟩ := H₃ ε ⟨h3, hε.2.2.1⟩ hr₂ hs₂
  -- the ratio over both classes
  have e1 := (eq_smul_iff hb₁ hα hβ (α * β)).2 rfl
  have e2 := (eq_smul_iff hf (H₂ ε ⟨h3, hε.2.1⟩ r₂ T N hr₂ hs₂)
    ((ho φ' J r₂ _ rfl hr₂ hf β).1 (hsgn.trans ((ho φ J r₁ b₁ rfl hr₁ hb₁ β).2 hβ))) (α * β)).2 rfl
  rw [h.eq_smul_of_isOver hF hT hfl hT' hμ.toIsMultiplicative hJ rfl hr₁ hr e1, smul_smul] at hσ
  rw [h.eq_smul_of_isOver hF hT hfl hT' hμ.toIsMultiplicative hJ rfl hr₂ hr' e2, smul_smul]
  exact hμ.sphereSum φ φ' J r r' b n M p v Q rfl hr hr' _ hS hQ hb hb' hσ

/-- **The two rules for spheres are equivalent**: orientations of the determinant lines that are
continuous and compatible with gluing are kept by sums with spheres if and only if they are kept by
splicings. -/
theorem LineSection.isCoherent_iff_isKeptBySplicing (hfl : HasFlatCharts (d := d) Tα Tβ) :
    ν.IsCoherent ↔ ν.IsMultiplicative ∧ ν.IsKeptBySplicing :=
  ⟨fun h => ⟨h.toIsMultiplicative, h.isKeptBySplicing hF hT⟩, fun h => h.1.isCoherent hF hT hfl h.2⟩

end HeegaardFloer

/-- **Coherent orientations of a Heegaard diagram** are the choices of orientations of the
determinant lines that are continuous and compatible with gluing, and satisfy `o(u ∗ S) = o(u)` for
a sphere `S` spliced into a disk `u`. -/
theorem HeegaardFloer.AnalyticDiagram.isCoherent_iff_isKeptBySplicing {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
    [NeZero (D.genus + 1 - 1)]
    (ν : LineSection {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal
      D.metric J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    ν.IsCoherent ↔ ν.IsMultiplicative ∧ ν.IsKeptBySplicing := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  exact LineSection.isCoherent_iff_isKeptBySplicing hF (fun _ hJ => D.isTamedPath hJ)
    (hasFlatCharts_of_analyticDiagram D)
