/-
Splicing a sphere into a disk is a sphere sum, with the spliced orientation.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.HeegaardFloer.SphereSplicing.LowerOrientation
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Off
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SimpleZeros
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SpliceClass

/-!
# Splicings are sphere sums, with the spliced orientation

Let a disk `u ∗ T` be `u` with a sphere `T` spliced in, up to homotopy.  Its class contains `u` with
a small smooth sphere `S` spliced in.  A framing `b` of the operator of `u` and a complex framing
`e` of that of `S` together frame the operator of `u ∗ S`: this is the identification
`det(u) ∧ det(S) ≅ det(u ∗ S)`, where `det(S)` has the complex orientation.  One of `u` and `u ∗ S`
is a sphere sum of the other, and the orientation that the sphere sum carries over is that of this
identification.  Any other sphere sum between disks of the two classes carries over the same one.

## Main definitions

* `HeegaardFloer.SphereSplicing.AreSpheresApart`: one of two representatives is a sphere sum of the
  other, with the given orientations.

## Main results

* `HeegaardFloer.SphereSplicing.exists_areSpheresApart_of_isSpliced`: every splicing is, up to
  homotopy, a sphere sum with the spliced orientation.
* `HeegaardFloer.SphereSplicing.AreSpheresApart.transportSign_eq`: the orientation does not depend
  on the sphere sum.
* `HeegaardFloer.SphereSplicing.AreSpheresApart.sign_eq`: coherent orientations keep it.
-/

open scoped Manifold ContDiff
open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {c : ℝ × ℝ} {ρ ρ' : ℝ}

/-- A sphere can be attached in a smaller disc. -/
theorem IsNode.mono (h : IsNode J r c ρ) (h0 : 0 < ρ') (hρ : ρ' ≤ ρ) : IsNode J r c ρ' :=
  ⟨h0, fun _ hq => h.interior _ (hq.trans hρ), fun _ hq => h.map_eq _ (hq.trans hρ),
    fun _ hq => h.complexFrame _ (hq.trans hρ), fun _ hq => h.potential_eq _ (hq.trans hρ)⟩

/-- A small sphere is spliced in inside a smaller disc. -/
theorem IsSplice.mono [NeZero d] {S : C(OnePoint ℂ, X)} {P : ℂ → ℂ} {R ε : ℝ}
    {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsSplice J r r' S P c ρ R ε N)
    (hc : IsNode J r c ρ) (hε : 0 < ε) (hR : R * ε ≤ ρ') (hρ : ρ' ≤ ρ) :
    IsSplice J r r' S P c ρ' R ε N where
  sphere_eq := h.sphere_eq
  map_near q hq := h.map_near q (hq.trans_le hρ)
  map_far _ hqs hq := h.map_eq hc hε hqs (hR.trans hq)
  contDiffOn := h.contDiffOn.mono fun _ hq => lt_of_lt_of_le hq hρ
  bijective q hq := h.bijective q (hq.trans_le hρ)
  complexFrame q hq := h.complexFrame q (hq.trans_le hρ)
  clutching q hq hq' := h.clutching q hq (hq'.trans_le hρ)
  operator_near η hη q hq := h.operator_near η hη q (hq.trans_le hρ)
  operator_far := h.operator_far

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The representative `r'` is a sum of `r` with spheres, and the framing that this makes of the
framing `b` of the operator of `r` gives the same orientation as `b'`. -/
def IsOrientedSum (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X)
    (b b' : StripBorder d) : Prop :=
  b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
    ∃ (n : ℕ) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
      (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ),
      r.IsSphereSum J r' M p v ∧ (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ) ∧
        relSign (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) b'
          (StripRep.sphereSumBorder b M Q p v) = 1

/-- The representatives `r` and `r'` are spheres apart, of any Chern number: one of them is a sum of
the other, and this carries the orientations given by `b` and `b'` to each other. -/
def AreSpheresApart (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X)
    (b b' : StripBorder d) : Prop :=
  IsOrientedSum J r r' b b' ∨ IsOrientedSum J r' r b' b

variable {Tα Tβ : Set X} {b b' : StripBorder d}

/-- Both borders are framings. -/
theorem IsOrientedSum.isFraming (h : IsOrientedSum J r r' b b') :
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
      b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) :=
  let ⟨hb, _, _, _, _, _, _, _, h1⟩ := h
  ⟨hb, (isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)).1⟩

section

variable {x y : ↥(Tα ∩ Tβ)} {φ φ' : WhitneyClass Tα Tβ (x : X) y}

/-- A coherent system of orientations gives both framings the same sign. -/
theorem IsOrientedSum.sign_eq (h : IsOrientedSum J r r' b b')
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') : o.sign φ' J r' b' = o.sign φ J r b := by
  obtain ⟨hb, n, M, p, v, Q, hS, hQ, h1⟩ := h
  obtain ⟨hb', hF, -⟩ := isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)
  have h2 := o.sign_mul_relSign φ' J r' _ _ hJ hr' hb' hF
  rw [h1, mul_one] at h2
  exact h2.symm.trans (o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hS hQ hb hF)

/-- **Coherent orientations of disks that are spheres apart**: a coherent system of orientations
gives both framings the same sign. -/
theorem AreSpheresApart.sign_eq (h : AreSpheresApart J r r' b b')
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') : o.sign φ' J r' b' = o.sign φ J r b :=
  h.elim (fun h => h.sign_eq o hJ hr hr') fun h => (h.sign_eq o hJ hr' hr).symm

end

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}

/-- **The orientation does not depend on the sphere sum.**  Let `r` and `r'` be deformations over
`φ` and `φ'` that are spheres apart at both ends.  Then both carry the framings at the beginning to
those at the end with the same sign. -/
theorem AreSpheresApart.transportSign_eq (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J)
    {x y : ↥(Tα ∩ Tβ)} {φ φ' : WhitneyClass Tα Tβ (x : X) y} {r r' : ℝ → StripRep d X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hr' : ∀ τ ∈ Icc (0 : ℝ) 1, (r' τ).IsOver φ')
    (hc : StripRep.IsContinuousFamily r (x : X) y) (hc' : StripRep.IsContinuousFamily r' (x : X) y)
    {b₀ b₁ b₀' b₁' : StripBorder d} (h₀ : AreSpheresApart J (r 0) (r' 0) b₀ b₀')
    (h₁ : AreSpheresApart J (r 1) (r' 1) b₁ b₁') {σ σ' : ℤ}
    (hσ : TransportSign (fun τ => (r τ).operator J) (stripSections d) (stripTargets d)
      (stripForms d) b₀ b₁ σ)
    (hσ' : TransportSign (fun τ => (r' τ).operator J) (stripSections d) (stripTargets d)
      (stripForms d) b₀' b₁' σ') : σ' = σ := by
  have hf {r r' : StripRep d X} {b b' : StripBorder d} (h : AreSpheresApart J r r' b b') :
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
        b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) :=
    h.elim (fun h => h.isFraming) fun h => h.isFraming.symm
  obtain ⟨o⟩ := nonempty_coherentOrientation hF (P := {J}) (by rintro _ rfl; exact hJ)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e1 := o.sign_transport φ (fun _ => J) r _ _ σ (fun τ hτ => ⟨rfl, hr τ hτ⟩)
    continuousOn_const hc (hf h₀).1 (hf h₁).1 hσ
  have e2 := o.sign_transport φ' (fun _ => J) r' _ _ σ' (fun τ hτ => ⟨rfl, hr' τ hτ⟩)
    continuousOn_const hc' (hf h₀).2 (hf h₁).2 hσ'
  rw [h₀.sign_eq o rfl (hr 0 m0) (hr' 0 m0), h₁.sign_eq o rfl (hr 1 m1) (hr' 1 m1), e1] at e2
  rcases o.sign_eq_one_or φ J (r 0) b₀ rfl (hr 0 m0) (hf h₀).1 with h | h <;> rw [h] at e2 <;> omega

variable [NeZero d] {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}

/-- **Splicings are sphere sums, with the spliced orientation.**  Let the map of `r'`, over the
class `φ'`, be that of `r`, over `φ`, with a sphere `T` spliced in at `c`.  Then there are

* a representative `r₁` over `φ` to which spheres can be attached at `c`, with a framing `b` of its
  operator away from `c`,
* a smooth sphere `S`, homotopic to `T` and of first Chern number `s n`, with a complex framing `e`
  of its operator,

such that for all small scales `ε` the class `φ'` has a representative `r₂` that is `r₁` with `S`
spliced in, and `r₁` and `r₂` are a sphere sum apart, where the orientation given by `b` belongs to
the one given by `b` and `e` together. -/
theorem exists_areSpheresApart_of_isSpliced (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') {T : C(OnePoint ℂ, X)}
    (h : StripRep.IsSpliced r.map r'.map T c ρ) :
    ∃ (r₁ : StripRep d X) (ρ₁ : ℝ) (S : C(OnePoint ℂ, X)) (n : ℕ) (a : Fin n → ℂ) (s : ℤˣ)
      (b : StripBorder d) (e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)),
      r₁.IsOver φ ∧ IsNode J r₁ c ρ₁ ∧ S.Homotopic T ∧
      b.IsFraming (r₁.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
      IsOff b c ρ₁ ∧
      e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
        (sphereSections d fun z => (∏ k, (z - a k)) ^ (s : ℤ)) (sphereTargets d) (sphereForms d) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ r₂ N, r₂.IsOver φ' ∧
        IsSplice J r₁ r₂ S (fun z => (∏ k, (z - a k)) ^ (s : ℤ)) c ρ₁ 2 ε N ∧
        AreSpheresApart J r₁ r₂ b (spliceBorder r₁ r₂ c ρ₁ ε N b e) := by
  obtain ⟨r₁, ρ₁, S, n, s, hr₁, hc, hST, H⟩ := exists_isSplice_of_isSpliced hJ.1 hr hr' h
  have hL := hJ.realises two_lt_four four_ne_top hF hr₁
  have hL' := hJ.isFredholm two_lt_four four_ne_top hF hr₁
  obtain ⟨ρ₂, ⟨h0, hle⟩, b, hb, hbc⟩ := exists_isOff hL hL' c hc.pos
  obtain ⟨-, a, -, ha, haR, -⟩ := exists_simpleZeros n two_pos
  obtain ⟨ε₁, hε₁, H⟩ := H a haR
  have hc₂ := hc.mono h0 hle
  suffices ∃ e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ),
      e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
        (sphereSections d fun z => (∏ k, (z - a k)) ^ (s : ℤ)) (sphereTargets d) (sphereForms d) ∧
      ∃ ε₂ > 0, ∀ ε ∈ Ioo 0 ε₂, ∀ r₂ N, r₂.IsOver φ' →
        IsSplice J r₁ r₂ S (fun z => (∏ k, (z - a k)) ^ (s : ℤ)) c ρ₂ 2 ε N →
        AreSpheresApart J r₁ r₂ b (spliceBorder r₁ r₂ c ρ₂ ε N b e) by
    obtain ⟨e, he, ε₂, hε₂, H'⟩ := this
    refine ⟨r₁, ρ₂, S, n, a, s, b, e, hr₁, hc₂, hST, hb, hbc, he, min (min ε₁ ε₂) (ρ₂ / 2),
      lt_min (lt_min hε₁ hε₂) (half_pos h0), fun ε hε => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := (lt_min_iff.1 hε.2).imp_left lt_min_iff.1
    obtain ⟨r₂, N, hr₂, hs⟩ := H ε ⟨hε.1, h1⟩
    have hs' := hs.mono hc hε.1 (by linarith) hle
    exact ⟨r₂, N, hr₂, hs', H' ε ⟨hε.1, h2⟩ r₂ N hr₂ hs'⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, zpow_one]
    obtain ⟨ε₂, hε₂, H'⟩ := exists_isSphereSum_relSign_eq_one hJ.1 hr₁ hL hL' hc₂ hb hbc ha haR
      (isComplexFraming_valueBorder ha)
    exact ⟨valueBorder a, isComplexFraming_valueBorder ha, ε₂, hε₂, fun ε hε r₂ N hr₂ hs =>
      Or.inl ⟨hb, n, H' ε hε hr₂ hs⟩⟩
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    obtain ⟨e, he⟩ := exists_isComplexFraming_of_neg (d := d) ha
    obtain ⟨ε₂, hε₂, H'⟩ := exists_isSphereSum_relSign_eq_one_of_neg hJ.1 hr₁ hL hL' hc₂ hb hbc ha
      haR he
    refine ⟨e, ?_, ε₂, hε₂, fun ε hε r₂ N hr₂ hs => Or.inr ?_⟩
    · obtain ⟨k, l, ψ, Q, M, h1, h2, h3, h4, h5⟩ := he
      refine ⟨k, l, ψ, Q, M, h1, h2, h3, fun i => ?_, h5⟩
      obtain ⟨z, -, h⟩ := h4 i
      exact ⟨z, h⟩
    · obtain ⟨hb₂, M, p, v, Q, hS, hQ, h1⟩ := H' ε hε hr₂ hs
      exact ⟨hb₂, n, M, p, v, Q, hS, hQ, (relSign_comm (U0 := sectionSubmodule d)
        (T0 := targetSubmodule d) hL.isLinearMap).trans h1⟩

end HeegaardFloer.SphereSplicing
