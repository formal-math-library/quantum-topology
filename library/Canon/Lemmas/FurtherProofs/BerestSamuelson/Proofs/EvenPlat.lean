/-
Plats of full twists.
-/
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.TwoBridgeNumber
import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Lemmas.Links2.Proofs.TwoBridge.FreeCircles
import Canon.Lemmas.Links3.Proofs.Braid.SlopeStabiliser

/-!
# Plats of full twists

A fraction whose terms are coprime and not both odd is, up to sign, a continued fraction with even
entries: divide with an even quotient and a remainder of least absolute value.  The plat of a
rational tangle depends only on the value of the tangle, and not on its integral part.  So a knot
drawn by the closure of a rational tangle whose value has an odd denominator lies on the plat of a
word of full twists.

## Main results

* `Canon.exists_even_continuedFractionPair`: the continued fraction.
* `Canon.exists_knot_image_plat_even`: **the plat of full twists**.
* `Knot.exists_diffeomorph_plat_even`: the same in the sphere.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Canon

open UnorientedVirtualTangleDiagram BraidGroup BridgePlat SlicedTangle

/-- A fraction whose terms are coprime and not both odd is, up to sign, a continued fraction with
even entries; their number is odd if the numerator is even. -/
theorem exists_even_continuedFractionPair {a b : ℤ} (h : IsCoprime a b) (he : Even a ↔ ¬Even b) :
    ∃ (l : List ℤ) (ε : ℤˣ), (∀ c ∈ l, Even c) ∧ (Odd l.length ↔ Even a) ∧
      continuedFractionPair l = (ε * a, ε * b) := by
  induction hb : b.natAbs using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  subst hb
  rcases eq_or_ne b 0 with rfl | hb0
  · obtain ⟨ε, rfl⟩ : IsUnit a := isCoprime_zero_right.1 h
    refine ⟨[], ε, by simp, by simp [he], ?_⟩
    simp [continuedFractionPair, ← Units.val_mul]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, |a - 2 * c * b| ≤ |b| := by
    have h1 := Int.emod_add_mul_ediv a (2 * b)
    have h2 := Int.emod_nonneg a (mul_ne_zero two_ne_zero hb0)
    have h3 := Int.emod_lt_abs a (mul_ne_zero two_ne_zero hb0)
    rw [abs_mul, abs_two] at h3
    rcases le_total (a % (2 * b)) |b| with h4 | h4
    · refine ⟨a / (2 * b), ?_⟩
      rw [show a - 2 * (a / (2 * b)) * b = a % (2 * b) by linear_combination -h1, abs_of_nonneg h2]
      exact h4
    · refine ⟨a / (2 * b) + b.sign, ?_⟩
      rw [show a - 2 * (a / (2 * b) + b.sign) * b = a % (2 * b) - 2 * |b| by
        linear_combination -h1 - 2 * Int.sign_mul_self_eq_abs b, abs_le]
      constructor <;> linarith
  have hr : Even (a - 2 * c * b) ↔ Even a := by simp [Int.even_sub, mul_assoc]
  have hlt : |a - 2 * c * b| < |b| := by
    refine hc.lt_of_ne fun e => ?_
    rw [← hr, ← even_abs, e, even_abs] at he
    exact iff_not_self he
  obtain ⟨l, ε, hl, hodd, hε⟩ := ih (a - 2 * c * b).natAbs (by zify; exact hlt) (a := b)
    (b := a - 2 * c * b) (by
      rw [show a - 2 * c * b = a + b * (-2 * c) by ring]; exact h.symm.add_mul_left_right _)
    (by rw [hr, he, not_not]) rfl
  refine ⟨2 * c :: l, ε, by simpa using hl, ?_, ?_⟩
  · rw [List.length_cons, Nat.odd_add_one, hodd, he]
  · rw [continuedFractionPair, hε]
    ext <;> ring

/-- The braid of a band. -/
theorem ofWord_reverse_bandLetters (h : Bool) (a : ℤ) :
    ofWord (bandLetters h a).reverse = if h then σ 1 ^ (-a) else σ 0 ^ a := by
  have key : ∀ (n : ℕ) (x : Fin (4 - 1) × Bool),
      ofWord (List.replicate n x : BraidWord 4) = cond x.2 (σ x.1) (σ x.1)⁻¹ ^ n := fun n x => by
    simp [ofWord]
  rw [bandLetters, List.reverse_replicate, key]
  rcases lt_or_ge 0 a with ha | ha
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
    rw [decide_eq_true ha]
    cases h <;> simp
  · rw [decide_eq_false ha.not_gt]
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat ha
    cases h <;> simp

/-- The slope of the plat of a rational tangle is the value of the tangle. -/
theorem platAction_rationalPlatWord : ∀ (h : Bool) (l : List ℤ),
    platAction (ofWord (rationalPlatWord h l).reverse) (platBase (rationalPlatBase h l)) =
      if h then (continuedFractionPair l).swap else continuedFractionPair l
  | true, [] => congrFun (congrArg DFunLike.coe (map_one platAction)) (0, 1)
  | false, [] => congrFun (congrArg DFunLike.coe (map_one platAction)) (1, 0)
  | h, a :: l => by
    rw [rationalPlatWord, rationalPlatBase, List.reverse_append, ofWord_append, map_mul,
      Equiv.Perm.mul_apply, platAction_rationalPlatWord (!h) l, ofWord_reverse_bandLetters]
    cases h
    · simp [continuedFractionPair, add_comm]
    · rw [if_pos rfl, map_zpow, platAction_σ]
      refine (middleShear_zpow_apply _ _).trans ?_
      simp [continuedFractionPair, add_comm]

/-- The plat of a rational tangle whose value is neither zero nor infinite has the code of the
denominator closure. -/
theorem isIso_linkDiagram_platWord {l : List ℤ} (h1 : (continuedFractionPair l).1 ≠ 0)
    (h2 : (continuedFractionPair l).2 ≠ 0) {a b a' b' : TangleEnd Unit}
    (hp : braidEnds (platEnds (rationalPlatBase true l) a b) (rationalPlatWord true l).reverse =
      platEnds true a' b') :
    (denominatorClosure (rationalTangle l)).IsIso (SlicedTangle.linkDiagram
      (⟨_, isPath_platWord hp⟩ : SlicedTangle Unit (NoCoupon Unit) [] [])).toUnorientedDiagram := by
  obtain ⟨⟨e, r, hedge⟩, hfree⟩ := exists_slotEquiv_platWord hp (l := l) (by simp) rfl
  refine ⟨((Published2.Links.TwoBridge.numFreeCircles_eq_zero_or h2).resolve_right
    fun h => h1 h.2).trans (hfree (fun h0 => ?_) ?_).symm, e, r, hedge⟩
  · have := platAction_rationalPlatWord true l
    rw [h0, show ofWord ([] : BraidWord 4) = 1 from rfl, map_one] at this
    cases h : rationalPlatBase true l <;> simp [h, platBase, Prod.ext_iff] at this <;> grind
  · by_contra hc
    simp only [not_or, Bool.not_eq_false, not_exists, not_and] at hc
    exact h2 (continuedFractionPair_eq_zero true l
      (fun x hx => hc.2 x (List.mem_reverse.2 hx)) hc.1)

/-- A knot drawn by the denominator closure of a rational tangle has, with one of its directions,
the plat of the tangle. -/
theorem exists_isPlatOf_of_represents {K : Knot} {l : List ℤ} (h1 : (continuedFractionPair l).1 ≠ 0)
    (h2 : (continuedFractionPair l).2 ≠ 0)
    (h : (denominatorClosure (rationalTangle l)).Represents K.1) :
    ∃ K' : Knot, K'.1.IsIsotopicUnoriented K.1 ∧
      IsPlatOf K' (ofWord (rationalPlatWord true l).reverse) (rationalPlatBase true l) := by
  obtain ⟨a, b, a', b', hp⟩ :=
    exists_braidEnds_platEnds (rationalPlatBase true l) (rationalPlatWord true l).reverse
  set d : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, isPath_platWord hp⟩
  obtain ⟨v, hv, hvd⟩ := d.exists_hasValue_linkDiagram
  have key : ∀ K' : Knot, d.linkDiagram.Represents K'.1 →
      IsPlatOf K' (ofWord (rationalPlatWord true l).reverse) (rationalPlatBase true l) :=
    fun K' hK' => ⟨_, a, b, a', b', rfl, hp, Knot.hasWord_of_hasValue hK' hv hvd⟩
  rcases h.represents_or_represents_reverse K.2 (isIso_linkDiagram_platWord h1 h2 hp).symm with
    hd | hd
  · exact ⟨K, (Link.isIsotopic_refl _).isIsotopicUnoriented, key K hd⟩
  · exact ⟨⟨K.1.reverse, K.2⟩, K.1.isIsotopicUnoriented_reverse.symm, key _ hd⟩

/-- A knot with the plat of a rational tangle is drawn by the denominator closure. -/
theorem represents_of_isPlatOf_rationalPlatWord {K : Knot} {l : List ℤ}
    (h1 : (continuedFractionPair l).1 ≠ 0) (h2 : (continuedFractionPair l).2 ≠ 0)
    (hK : IsPlatOf K (ofWord (rationalPlatWord true l).reverse) (rationalPlatBase true l)) :
    (denominatorClosure (rationalTangle l)).Represents K.1 := by
  obtain ⟨a, b, a', b', hp, D, v', hD, hv', hvw⟩ := hK.exists_word rfl
  set d : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, isPath_platWord hp⟩
  obtain ⟨L, hL⟩ := LinkDiagram.IsPlanar.exists_represents (isPlanar_linkDiagram d)
  obtain ⟨v, hv, hvd⟩ := d.exists_hasValue_linkDiagram
  exact (UnorientedDiagram.Represents.of_linkDiagram (hL.of_isIsotopic
    (hL.isIsotopic_of_plainIsotopic hD hv hv' (hvd.trans hvw.symm)))
      ⟨rfl, Equiv.refl _, fun _ => false, fun x => by simp⟩).of_isIso
        (isIso_linkDiagram_platWord h1 h2 hp).symm

/-- Crossings of the inner two of four strands below the nested maxima of a plat change nothing. -/
theorem isPlatOf_zpow_mul {K : Knot} {β : BraidGroup 4} {h : Bool} (hK : IsPlatOf K β h) (k : ℤ) :
    IsPlatOf K (σ 1 ^ k * β) h := by
  induction k with
  | zero => simpa using hK
  | succ k ih =>
    refine isPlatOf_top_kink false h ?_
    rwa [add_comm, zpow_one_add, cond_false, mul_assoc, inv_mul_cancel_left]
  | pred k ih =>
    refine isPlatOf_top_kink true h ?_
    rwa [sub_eq_neg_add, zpow_add, zpow_neg_one, cond_true, mul_assoc, mul_inv_cancel_left]

/-- **The plat of full twists**: a knot drawn by the denominator closure of a rational tangle, whose
value has an odd denominator, lies up to isotopy on the plat of a word of full twists. -/
theorem exists_knot_image_plat_even {K : Knot} {l₀ : List ℤ}
    (h : (denominatorClosure (rationalTangle l₀)).Represents K.1)
    (h1 : (continuedFractionPair l₀).1 ≠ 0) (hodd : Odd (continuedFractionPair l₀).2) :
    ∃ (l : List ℤ) (K' : Knot), (∀ a ∈ l, Even a) ∧ Odd l.length ∧ K.1.IsIsotopic K'.1 ∧
      K'.1.image = PlatModel.platSet (PlatModel.twistWord true l) := by
  have h2 : (continuedFractionPair l₀).2 ≠ 0 := fun h => by simp [h] at hodd
  obtain ⟨K₁, hiso, hK₁⟩ := exists_isPlatOf_of_represents h1 h2 h
  -- a fraction with an even numerator for the same knot
  obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ,
      Even ((continuedFractionPair l₀).1 + k * (continuedFractionPair l₀).2) ∧
        (continuedFractionPair l₀).1 + k * (continuedFractionPair l₀).2 ≠ 0 := by
    rcases Int.even_or_odd (continuedFractionPair l₀).1 with he | he
    · exact ⟨0, by simpa using he, by simpa using h1⟩
    · by_cases h0 : (continuedFractionPair l₀).1 + (continuedFractionPair l₀).2 = 0
      · exact ⟨-1, by rw [neg_one_mul, ← sub_eq_add_neg]; exact he.sub_odd hodd, by omega⟩
      · exact ⟨1, by simpa using he.add_odd hodd, by simpa using h0⟩
  obtain ⟨l, ε, hl, hlen, hε⟩ := exists_even_continuedFractionPair
    ((isCoprime_continuedFractionPair l₀).add_mul_right_left k) (by simpa [hk] using hodd)
  have h1' : (continuedFractionPair l).1 ≠ 0 := by simpa [hε] using hk0
  have h2' : (continuedFractionPair l).2 ≠ 0 := by simpa [hε] using h2
  have hrep := represents_of_isPlatOf_rationalPlatWord h1' h2'
    (Published3.Links.Hilden.isPlatOf_of_slope_eq (isPlatOf_zpow_mul hK₁ (-k)) (by
      rw [map_mul, Equiv.Perm.mul_apply, platAction_rationalPlatWord, platAction_rationalPlatWord,
        map_zpow, platAction_σ, if_pos rfl, if_pos rfl, hε,
        show (![sideShear, middleShear, sideShear] 1 ^ (-k)) (continuedFractionPair l₀).swap = _
          from middleShear_zpow_apply _ _]
      simp only [Prod.swap]
      ring))
  obtain ⟨K', hK', hi⟩ := PlatModel.exists_knot_image_platSet_twistWord hrep (by
    show 0 < (rationalTangleAux true l).numCrossings
    rw [numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    intro h0
    have h3 := (natAbs_continuedFractionPair_le_one l h0).1
    obtain ⟨c, hc⟩ := hk
    rw [hε, Int.natAbs_mul, Int.units_natAbs, one_mul] at h3
    omega)
  obtain ⟨s, hs⟩ := Link.IsIsotopicUnoriented.trans
    (Link.IsIsotopicUnoriented.symm (Link.IsIsotopic.isIsotopicUnoriented hK')) hiso
  exact ⟨l, ⟨K'.1.reverseComponents s, K'.2⟩, hl, hlen.2 hk, hs.symm,
    (Link.image_reverseComponents_eq s).trans hi⟩

end Canon

namespace Knot

open Canon (continuedFractionPair)
open Canon.UnorientedVirtualTangleDiagram (denominatorClosure rationalTangle)

/-- Isotopic knots of the sphere differ by an orientation preserving diffeomorphism. -/
theorem exists_preserves_image_carrier
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    ∃ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' K.carrier = K'.carrier := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  refine ⟨ψ 1, Skein.OtherBridge.preserves_sphereOrientation_of_family ψ hψ hψ0 1, ?_⟩
  rw [← Link.carrier_mapDiffeo, show K.mapDiffeo (ψ 1) = K' from Link.ext hψ1]

/-- A knot that an orientation preserving diffeomorphism of the sphere carries onto a knot of space
drawn by the closure of a rational tangle, of a value with odd denominator, is also carried onto the
plat of a word of full twists. -/
theorem exists_diffeomorph_plat_even {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {g₀ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (hK : g₀ '' K.carrier = K₀.toSphere.carrier) {l₀ : List ℤ}
    (h : (denominatorClosure (rationalTangle l₀)).Represents K₀.toPeriodOne)
    (h1 : (continuedFractionPair l₀).1 ≠ 0) (hodd : Odd (continuedFractionPair l₀).2) :
    ∃ (l : List ℤ) (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (K' : Canon.Knot),
      (∀ a ∈ l, Even a) ∧ Odd l.length ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' K.carrier = K'.1.sphereImage ∧
        K'.1.image = Canon.PlatModel.platSet (Canon.PlatModel.twistWord true l) := by
  obtain ⟨l, K', hl, hlen, hiso, hi⟩ :=
    Canon.exists_knot_image_plat_even (K := K₀.toPeriodOneKnot) h h1 hodd
  obtain ⟨e, he⟩ := Link.exists_isotopicB_ofPeriodOne hiso
  obtain ⟨g, hg, hgi⟩ := exists_preserves_image_carrier (Link.IsotopicB.toSphere he)
  refine ⟨l, g₀.trans g, K', hl, hlen, hg.comp hg₀ (g.contMDiff.mdifferentiable (by simp))
    (g₀.contMDiff.mdifferentiable (by simp)), ?_, hi⟩
  rw [Diffeomorph.coe_trans, Set.image_comp, hK, hgi]
  exact (Link.sphereImage_eq_carrier_toSphere K'.1 e).symm

end Knot
