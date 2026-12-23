/-
Framed Heegaard diagrams of all homotopy classes of framings.
-/
import Canon.Lemmas.Kuperberg.ObjectDiagramValue
import Canon.Lemmas.Kuperberg.ObjectFramedValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FullTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationRatio
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramedExistence
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramingDegree
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.PhaseClass
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.RotationLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Spirals

/-!
# Framed diagrams of all classes of framings

A Heegaard diagram which presents one framing presents framings of all homotopy classes, after
changes of its combing. Two framings differ by a rotation at every point. On each handlebody the
rotation is a full turn about the first vector across discs, times a map to the unit quaternions.
The diagram presents the framing with these full turns, and the map to the unit quaternions that is
left is homotopic to a number of spirals at a base point.

So every framing of a closed connected 3-manifold has a value of Kuperberg's invariant.

## Main results

* `FurtherProofs.KuperbergFramed.IsFramedIn.exists_framingHomotopic`: one diagram presents
  framings of all classes.
* `FurtherProofs.KuperbergFramed.exists_isFramedValue`: every framing has a value.
-/

open Set Filter Function Metric Manifold Manifold3 Manifold3.KKT Kuperberg BorderedFloer.Gluing
open CategoryTheory MonoidalCategory AdditionalLemmas.Hennings
open scoped Manifold ContDiff Topology Quaternion Real

universe v u

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Two lifts of a rotation to turns about the first axis and unit quaternions differ by a complex
number. -/
theorem exists_circle_of_rotor_eq {a₁ a₂ : ℝ} {q₁ q₂ : ℍ[ℝ]} (h₁ : Quaternion.normSq q₁ = 1)
    (h₂ : Quaternion.normSq q₂ = 1)
    (h : rotor (axisTurn (π * a₁) (EuclideanSpace.single 0 1) * q₁) =
      rotor (axisTurn (π * a₂) (EuclideanSpace.single 0 1) * q₂)) :
    ∃ b : Circle, q₂ = ((b : ℂ) : ℍ[ℝ]) * q₁ ∧
      Circle.exp (2 * π * a₁) = b ^ 2 * Circle.exp (2 * π * a₂) := by
  have e (a : ℝ) : Circle.exp (2 * π * a) = Circle.exp (π * a) ^ 2 := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hn (a : ℝ) (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1) :
      Quaternion.normSq (axisTurn (π * a) (EuclideanSpace.single 0 1) * q) = 1 := by
    rw [map_mul, normSq_axisTurn (by simp), hq, one_mul]
  have key (c : Circle) (hc : c ^ 2 = 1)
      (h : ((Circle.exp (π * a₁) : ℂ) : ℍ[ℝ]) * q₁ =
        ((c * Circle.exp (π * a₂) : Circle) : ℂ) * q₂) :
      ∃ b : Circle, q₂ = ((b : ℂ) : ℍ[ℝ]) * q₁ ∧
        Circle.exp (2 * π * a₁) = b ^ 2 * Circle.exp (2 * π * a₂) := by
    refine ⟨(c * Circle.exp (π * a₂))⁻¹ * Circle.exp (π * a₁), ?_, ?_⟩
    · rw [Circle.coe_mul, Quaternion.coeComplex_mul, mul_assoc, h, ← mul_assoc,
        ← Quaternion.coeComplex_mul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
        Quaternion.coeComplex_one, one_mul]
    · rw [e, e, mul_pow, inv_pow, mul_pow, hc, one_mul, mul_right_comm, inv_mul_cancel, one_mul]
  rcases eq_or_eq_neg_of_rotor_eq (hn _ _ h₁) (hn _ _ h₂) h with h3 | h3
  · exact key 1 (one_pow 2) (by rwa [one_mul, ← axisTurn_eq_coe, ← axisTurn_eq_coe])
  · exact key (-1) (by simp) (by rwa [neg_one_mul, Circle.coe_neg, ← axisTurn_eq_coe,
      show ((-(Circle.exp (π * a₂) : ℂ) : ℂ) : ℍ[ℝ]) = -((Circle.exp (π * a₂) : ℂ) : ℍ[ℝ]) from
        map_neg Quaternion.ofComplex _, ← axisTurn_eq_coe, neg_mul])

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M}

/-- **One diagram presents framings of all classes.** -/
theorem IsFramedIn.exists_framingHomotopic [ConnectedSpace M] (hF : IsFramedIn o F H₁ H₂ α β χ)
    (hg : 0 < g) (hF' : IsFraming o F') :
    ∃ G, FramingHomotopic o F' G ∧ IsFramedIn o G H₁ H₂ α β χ := by
  classical
  obtain ⟨hFr, hD⟩ : IsFraming o F ∧ IsHeegaardDiagram g H₁ H₂ α β := by
    obtain ⟨-, c, lower, upper, n, t, hc⟩ := hF
    exact ⟨hc.1, hc.2.1⟩
  obtain ⟨R, hR, hR1, hFR⟩ := exists_framingHomotopic_rotor hFr hF'
  -- the rotation on the two handlebodies
  obtain ⟨Φ₁, hΦ₁⟩ := hD.isHeegaardSplitting.exists_homeomorph_fst
  obtain ⟨Φ₂, hΦ₂⟩ := hD.isHeegaardSplitting.exists_homeomorph_snd
  obtain ⟨E₁, d₁, hcut₁⟩ := exists_isBallCut_of_bounds Φ₁ hΦ₁ hD.lower_disjoint hD.lower_bounds
    hD.lower_connected
  obtain ⟨E₂, d₂, hcut₂⟩ := exists_isBallCut_of_bounds Φ₂ hΦ₂ hD.upper_disjoint hD.upper_bounds
    (by rw [inter_comm]; exact hD.upper_connected)
  obtain ⟨r₁, q₁, hr₁, hq₁, h₁⟩ := exists_rotor_of_isBallCut hcut₁ hR.continuousOn fun p _ => hR1 p
  obtain ⟨r₂, q₂, hr₂, hq₂, h₂⟩ := exists_rotor_of_isBallCut hcut₂ hR.continuousOn fun p _ => hR1 p
  have hb (p : M) : ∃ b : Circle, p ∈ H₁ ∩ H₂ → q₂ p = ((b : ℂ) : ℍ[ℝ]) * q₁ p ∧
      Circle.exp (2 * π * r₁ p) = b ^ 2 * Circle.exp (2 * π * r₂ p) := by
    by_cases hp : p ∈ H₁ ∩ H₂
    · obtain ⟨b, hb⟩ := exists_circle_of_rotor_eq (h₁ p hp.1).1 (h₂ p hp.2).1
        ((h₁ p hp.1).2.symm.trans (h₂ p hp.2).2)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose b hb using hb
  have hbc : ContinuousOn b (H₁ ∩ H₂) := by
    have hi : Topology.IsInducing ((↑) : Circle → ℂ) := ⟨rfl⟩
    refine hi.continuousOn_iff.2 ((Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (f := fun p => ((q₂ p * star (q₁ p)).re, (q₂ p * star (q₁ p)).imI)) ?_).congr fun p hp => ?_)
    · have h3 : ContinuousOn (fun p => q₂ p * star (q₁ p)) (H₁ ∩ H₂) :=
        (hq₂.mono inter_subset_right).mul (hq₁.mono inter_subset_left).star
      exact (Quaternion.continuous_re.comp_continuousOn h3).prodMk
        (Quaternion.continuous_imI.comp_continuousOn h3)
    · simp only [comp_apply, (hb p hp).1, mul_assoc, Quaternion.self_mul_star, (h₁ p hp.1).1,
        Quaternion.coe_one, mul_one, Quaternion.re_coeComplex, Quaternion.imI_coeComplex]
      rfl
  obtain ⟨G, u₁, u₂, hG, hu₁, hu₂, hu, hG₁, hG₂, hu₁₂⟩ := hF.exists_turn hr₁ hr₂ hbc
    fun p hp => (hb p hp).2
  -- the rest is a map to the unit quaternions
  let q : M → ℍ[ℝ] := fun p => if p ∈ H₁ then star (u₁ p) * q₁ p else star (u₂ p) * q₂ p
  have hqH₁ {p} (hp : p ∈ H₁) : q p = star (u₁ p) * q₁ p := if_pos hp
  have hqH₂ {p} (hp : p ∈ H₂) : q p = star (u₂ p) * q₂ p := by
    by_cases hp₁ : p ∈ H₁
    · have h3 : star ((b p : ℂ) : ℍ[ℝ]) * ((b p : ℂ) : ℍ[ℝ]) = 1 := by
        have h4 := (Complex.normSq_apply (b p)).symm.trans (b p).normSq_coe
        rw [Quaternion.star_mul_self, Quaternion.normSq_def']
        simp [sq, h4]
      rw [hqH₁ hp₁, hu₁₂ p ⟨hp₁, hp⟩, (hb p ⟨hp₁, hp⟩).1, star_mul, mul_assoc, ← mul_assoc (star _)
        ((b p : ℂ) : ℍ[ℝ]), h3, one_mul]
    · exact if_neg hp₁
  have hcover : H₁ ∪ H₂ = univ := hD.isHeegaardSplitting.union_eq_univ
  have hq : Continuous q := by
    rw [← continuousOn_univ, ← hcover]
    exact ((hu₁.star.mul hq₁).congr fun p hp => hqH₁ hp).union_of_isClosed
      ((hu₂.star.mul hq₂).congr fun p hp => hqH₂ hp) hD.isHeegaardSplitting.isCompact_fst.isClosed
        hD.isHeegaardSplitting.isCompact_snd.isClosed
  have hq1 (p) : Quaternion.normSq (q p) = 1 := by
    rcases hcover.ge (mem_univ p) with h3 | h3
    · rw [hqH₁ h3, map_mul, Quaternion.normSq_star, (hu p).1, (h₁ p h3).1, one_mul]
    · rw [hqH₂ h3, map_mul, Quaternion.normSq_star, (hu p).2, (h₂ p h3).1, one_mul]
  have hGR : frameMul F R = frameMul G fun p => rotor (q p) := by
    funext p
    ext v
    have hbij {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) : Bijective (rotor q) :=
      bijective_of_det_pos (by rw [det_rotor, hq, one_pow]; exact one_pos)
    have key {a u q₀ : ℍ[ℝ]} (hu : Quaternion.normSq u = 1) (hR : R p = rotor (a * q₀))
        (hG : ∀ v, G p v = F p (rotor (a * u) v)) (hq : q p = star u * q₀) :
        frameMul F R p v = frameMul G (fun p => rotor (q p)) p v := by
      obtain ⟨q', hq', hq''⟩ := hR1 p
      rw [frameMul_apply F R (hq'' ▸ hbij hq'), frameMul_apply G _ (hbij (hq1 p)), hG, hR, hq]
      have h3 : a * q₀ = a * u * (star u * q₀) := by
        rw [mul_assoc, ← mul_assoc u, Quaternion.self_mul_star, hu, Quaternion.coe_one, one_mul]
      rw [h3, rotor_mul]
      rfl
    rcases hcover.ge (mem_univ p) with h3 | h3
    · exact key (hu p).1 (h₁ p h3).2 (hG₁ p h3) (hqH₁ h3)
    · exact key (hu p).2 (h₂ p h3).2 (hG₂ p h3) (hqH₂ h3)
  rw [hGR] at hFR
  have hGf : IsFraming o G := by
    obtain ⟨-, c, lower, upper, n, t, hc⟩ := hG
    exact hc.1
  obtain ⟨p, hp⟩ := exists_hasFramingNumber hGf
  obtain ⟨p', hp'⟩ := exists_hasFramingNumber (isFraming_frameMul hGf (g := fun x => rotor (q x))
    (continuous_rotor.comp hq) fun x => by rw [det_rotor, hq1, one_pow]; exact one_pos)
  obtain ⟨n, rfl, -⟩ := hp.exists_int hq hq1 hp'
  obtain ⟨q', hq', hq1', hG', hn⟩ := hG.exists_spiral hg hp n
  have hs1 (x) : Quaternion.normSq (star (q' x) * q x) = 1 := by
    rw [map_mul, Quaternion.normSq_star, hq1', hq1, one_mul]
  have hs : frameMul (frameMul G fun x => rotor (q' x)) (fun x => rotor (star (q' x) * q x)) =
      frameMul G fun x => rotor (q x) := by
    rw [frameMul_rotor_frameMul hq1' hs1]
    simp only [← mul_assoc, Quaternion.self_mul_star, hq1', Quaternion.coe_one, one_mul]
  rw [← hs] at hp' hFR
  obtain ⟨m, hm, hG''⟩ := hn.exists_int (hq'.star.mul hq) hs1 hp'
  exact ⟨_, hFR.trans (hG'' (by
    have : (m : ℝ) = 0 := by linarith
    exact_mod_cast this)).symm, hG'⟩

omit [CompactSpace M] in
/-- The total rotations of the circles of a framed diagram are half-integers. -/
theorem exists_int_of_isFramedHeegaardCode {c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ el mu : Fin g → ℤ, (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧
      ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1 := by
  obtain ⟨-, -, h, -, -, -, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, -⟩ := h
  choose a ha using fun i => (hl i).2.1
  choose b hb using fun j => (hu j).2.1
  refine ⟨fun i => a i + 1, fun j => -b j, fun i => ?_, fun j => ?_⟩
  · rw [ha]
    push_cast
    ring
  · rw [hb]
    push_cast
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {k : Type*} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

open scoped Classical in
/-- **The value of a framed diagram** which presents a framing, if the endomorphisms of the unit
object are multiples of the identity. -/
theorem isFramedValue_of_isFramedHeegaardCode (hk : Surjective fun a : k => a • 𝟙 (𝟙_ C))
    (hF : FramingHomotopic o F F') (hp : IsPresentedFraming.IsPresentedIn o F' H₁ H₂ α β χ) {c : ℕ}
    {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}
    (hc : IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t) {el mu : Fin g → ℤ}
    (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1)
    {z : k} (hz : z • (1 : End (𝟙_ C)) =
      signScalar L (if IsSignOrdered o H₁ H₂ α β then 1 else -1) *
        AdditionalLemmas.Hennings.contraction P (List.ofFn fun i => (el i, (lower i).2))
          (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t) :
    P.IsFramedValue k o F z := by
  obtain ⟨G, hG⟩ := isPresentedFraming_iff.2 ⟨⟨c, lower, upper, n, t, hc⟩, χ, hp⟩
  obtain ⟨σ, hσ⟩ := hk ((exchangeUnit L : (End (𝟙_ C))ˣ) : End (𝟙_ C))
  refine ⟨F', G, g, H₁, H₂, α, β, hF, hG, inferInstance, inferInstance, hc.1, c, lower, upper, n, t,
    σ, hc, braiding_eq_smul_id P hσ,
    (isCodeValue_iff_contraction P).2 ⟨hc.perm, el, mu, hel, hmu, ?_⟩⟩
  split_ifs with hs
  · rwa [if_pos hs, signScalar_one, one_mul] at hz
  · have h1 : signScalar L (-1) * signScalar L (-1) = 1 := by
      rw [← signScalar_mul P]
      exact signScalar_one
    rw [if_neg hs] at hz
    rw [← one_mul (1 : End (𝟙_ C)), ← smul_mul_smul_comm, hz, show σ • (1 : End (𝟙_ C)) = _ from hσ,
      ← signScalar_neg_one, ← mul_assoc, h1, one_mul]

/-- **Every framing has a value**, if the endomorphisms of the unit object are multiples of the
identity. -/
theorem exists_isFramedValue [ConnectedSpace M] (hk : Surjective fun a : k => a • 𝟙 (𝟙_ C))
    (hF : IsFraming o F) : ∃ z : k, P.IsFramedValue k o F z := by
  classical
  obtain ⟨F₀, g, H₁, H₂, α, β, χ, hg, h₀⟩ := exists_isFramedIn o
  obtain ⟨G, hG, hp, c, lower, upper, n, t, hc⟩ := h₀.exists_framingHomotopic hg hF
  obtain ⟨el, mu, hel, hmu⟩ := exists_int_of_isFramedHeegaardCode hc
  exact (hk _).imp fun z hz => isFramedValue_of_isFramedHeegaardCode hk hG hp hc hel hmu hz

end FurtherProofs.KuperbergFramed

end
