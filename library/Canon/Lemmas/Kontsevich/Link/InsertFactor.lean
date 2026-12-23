/-
The factor of a birth for links: the Kontsevich integral of a link with a small zigzag inserted
in a straight piece of a component is the connected sum along that component of the series of
the zigzag and the integral of the link.
-/
import Canon.Lemmas.Kontsevich.Link.ZigzagFactor
import Canon.Lemmas.Kontsevich.Link.ZigzagPresents
import Canon.Lemmas.Kontsevich.Link.BridgeMorse
import Canon.Lemmas.Kontsevich.Link.Window
import Canon.Lemmas.Kontsevich.Invariance.InsertFactor

/-!
# The factor of an inserted zigzag, for links

Let the component `i` of a Morse link `L` be straight near a parameter `s₁`, and insert there a
zigzag of a fixed profile and of size `ε` (`Kontsevich.LinkInvariance.IsInsert`).  A link
picture of `L` with a zigzag of the same size on the edge through `s₁` presents the new link
(`LinkPicture.IsAssembly.presents_zigzag`), so the model factorisation
(`LinkPicture.IsMorseLike.term_zigzag_eq`) applies: if the Kontsevich integrals of the links
with a zigzag do not depend on the small size, they are the connected sum along the component
`i` of the series of the zigzag and the integral of `L`.

## Main statements

* `Kontsevich.LinkInvariance.integral_eq_connectedSum_series_of_isInsert`: the factor of an
  inserted zigzag.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter ChordDiagram

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- A link with a zigzag inserted at a parameter of a component is the link with the zigzag
inserted at the parameter moved by periods. -/
theorem IsInsert.add_int_mul_two_pi {p : ℝ → ℝ} {L L' : Link3 k} {i : Fin k} {s₁ ε : ℝ}
    (h : IsInsert p L i s₁ ε L') (n : ℤ) : IsInsert p L i (s₁ + n * (2 * Real.pi)) ε L' :=
  ⟨Invariance.IsInsert.add_int_mul_two_pi h.1 n, h.2⟩

/-- The factor of an inserted zigzag, for a parameter in the arc of an edge of a picture of the
link. -/
theorem LinkPicture.PresentsBy.integral_eq_connectedSum_series_of_isInsert {L : Link3 k}
    {M : LinkPicture k} {P : Fin k → Picture} {φ : (Σ i, Fin (P i).c) ≃ Fin M.c}
    {s : ∀ i, Fin ((P i).c + 1) → ℝ} (hs : M.PresentsBy L P φ s) (hM : M.IsMorseLike)
    (Z : ZigzagProfile) {i : Fin k} {a : Fin (P i).c} {s₁ ρ : ℝ}
    (he₀ : s₁ ∈ Ioo (s i a.castSucc) (s i a.succ)) {V : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < ρ)
    (hstr : ∀ x, |x - s₁| ≤ ρ → L i x = L i s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hpl : V 0 ≠ 0 ∨ V 1 ≠ 0)
    (hreg : ∀ j x, deriv (L.height j) x = 0 → L.height j x ≠ L.height i s₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (X : Completed ℂ k)
    (hX : ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L' : Link3 k, IsInsert Z.toFun L i s₁ ε L' ∧ L'.IsMorse ∧ integral L' = X) :
    X = Completed.connectedSum i (if 0 < V 2 then Z.series true else Z.series false)
      (integral L) := by
  have hV' : 0 < |V 2| := abs_pos.2 hV
  have hA := hs.assembly
  have hPL : M.Presents L := LinkPicture.presents_iff.2 ⟨P, φ, s, hs⟩
  have hPi : (P i).PresentsBy (L.component i) (s i) := hs.presents i
  have hstrK : ∀ x, |x - s₁| ≤ ρ →
      (L.component i) 0 x = (L.component i) 0 s₁ + (x - s₁) • V := hstr
  -- the straight piece lies in the arc of the edge
  have harc : ∀ x, |x - s₁| < ρ → x ∈ Ioo (s i a.castSucc) (s i a.succ) := by
    intro x hx
    rw [abs_lt] at hx
    have h1 := hPi.le_sub_of_straight hstrK hV he₀
    have h2 := hPi.add_le_of_straight hstrK hV he₀
    exact ⟨by linarith, by linarith⟩
  -- the direction of the edge
  have hup := hPi.up_iff_of_straight hstrK hρ he₀
  -- the critical levels are off the level of the parameter
  have hlevel : ∀ e : Fin M.c,
      0 < min |M.lo e - L.height i s₁| |M.hi e - L.height i s₁| := by
    intro e
    obtain ⟨x, rfl⟩ := φ.surjective e
    have hPx := hs.presents x.1
    have h1 : (L.component x.1).height 0 (s x.1 x.2.castSucc) ≠ L.height i s₁ :=
      hreg _ _ (hPx.deriv_height_castSucc x.2)
    have h2 : (L.component x.1).height 0 (s x.1 x.2.succ) ≠ L.height i s₁ :=
      hreg _ _ (hPx.deriv_height_succ x.2)
    rw [hA.lo x, hA.hi x, hPx.lo x.2, hPx.hi x.2]
    refine lt_min (abs_pos.2 (sub_ne_zero.2 ?_)) (abs_pos.2 (sub_ne_zero.2 ?_))
    · rcases min_choice ((L.component x.1).height 0 (s x.1 x.2.castSucc))
        ((L.component x.1).height 0 (s x.1 x.2.succ)) with h | h <;> rw [h] <;> assumption
    · rcases max_choice ((L.component x.1).height 0 (s x.1 x.2.castSucc))
        ((L.component x.1).height 0 (s x.1 x.2.succ)) with h | h <;> rw [h] <;> assumption
  obtain ⟨δ, hδ, hδle⟩ := Finite.exists_pos_forall_le hlevel
  -- the window of heights
  obtain ⟨d, hd, hdδ, hdρ, hdε⟩ : ∃ d : ℝ, 0 < d ∧ d < δ ∧ d < ρ * |V 2| ∧ d ≤ ε₀ * |V 2| :=
    ⟨min (δ / 2) (min (ρ * |V 2| / 2) (ε₀ * |V 2|)),
      lt_min (half_pos hδ) (lt_min (half_pos (mul_pos hρ hV')) (mul_pos hε₀ hV')),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self (mul_pos hρ hV')),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hwin : ∀ e, M.lo e ∉ Icc (L.height i s₁ - d) (L.height i s₁ + d) ∧
      M.hi e ∉ Icc (L.height i s₁ - d) (L.height i s₁ + d) := by
    intro e
    have h1 := le_min_iff.1 (hδle e)
    constructor
    · intro hmem
      have h2 : |M.lo e - L.height i s₁| ≤ d :=
        abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      linarith [h1.1]
    · intro hmem
      have h2 : |M.hi e - L.height i s₁| ≤ d :=
        abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      linarith [h1.2]
  have hwv : (⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ) ≠ 0 := by
    refine div_ne_zero (fun h => ?_) (Complex.ofReal_ne_zero.2 hV)
    have h0 : V 0 = 0 := congrArg Complex.re h
    have h1 : V 1 = 0 := congrArg Complex.im h
    rcases hpl with h' | h'
    · exact h' h0
    · exact h' h1
  -- the edge is straight in the window
  have hstrM : ∀ t ∈ Icc (L.height i s₁ - d) (L.height i s₁ + d),
      M.pos (φ ⟨i, a⟩) t = integral.planar (L.component i) 0 s₁ +
        (⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ) * ((t - L.height i s₁ : ℝ) : ℂ) := by
    intro t ht
    have hxs : |s₁ + (t - L.height i s₁) / V 2 - s₁| < ρ := by
      have h1 : s₁ + (t - L.height i s₁) / V 2 - s₁ = (t - L.height i s₁) / V 2 := by ring
      have h2 : |t - L.height i s₁| ≤ d := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h1, abs_div, div_lt_iff₀ hV']
      linarith
    have hxt : (L.component i).height 0 (s₁ + (t - L.height i s₁) / V 2) = t := by
      rw [height_of_straight hstrK hxs.le]
      show L.height i s₁ + _ = t
      field_simp
      ring
    have h3 := hPi.pos a _ (harc _ hxs)
    rw [hxt, planar_of_straight hstrK hxs.le] at h3
    rw [hA.pos ⟨i, a⟩, h3]
    congr 1
    have h4 : s₁ + (t - L.height i s₁) / V 2 - s₁ = (t - L.height i s₁) / V 2 := by ring
    rw [h4, Complex.ofReal_div]
    ring
  -- the pictures with a zigzag present the links with a zigzag
  have hzig : ∀ ε' ∈ Ioo 0 d, ∃ L' : Link3 k,
      (M.zigzag Z (φ ⟨i, a⟩) (L.height i s₁) (integral.planar (L.component i) 0 s₁)
        ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) ε').Presents L' ∧ L'.IsMorse ∧ integral L' = X := by
    intro ε' hε'
    have h1 : 0 < ε' / |V 2| := div_pos hε'.1 hV'
    have h2 : ε' / |V 2| ≤ ε₀ := by
      rw [div_le_iff₀ hV']
      linarith [hε'.2]
    have h3 : ε' / |V 2| < ρ := by
      rw [div_lt_iff₀ hV']
      linarith [hε'.2]
    obtain ⟨L', hins, hL'M, hL'X⟩ := hX _ h1 h2
    have h4 := hPi.presents_zigzag Z hstrK hV h1 h3 he₀ hins.1
    rw [div_mul_cancel₀ _ hV'.ne'] at h4
    have hne : ∀ j, j ≠ i → (P j).Presents (L'.component j) := by
      intro j hj
      have hc : L'.component j = L.component j := Knot.Link.ext fun _ t => hins.2 j hj t
      rw [hc]
      exact Picture.presents_iff.2 ⟨s j, hs.presents j⟩
    exact ⟨L', hA.presents_zigzag Z i a _ _ _ _ h4 hne, hL'M, hL'X⟩
  -- the terms
  refine funext fun m => Subtype.ext ?_
  have hN : ∀ ε' ∈ Ioo 0 d, (M.zigzag Z (φ ⟨i, a⟩) (L.height i s₁)
      (integral.planar (L.component i) 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) ε').IsMorseLike := fun ε' hε' => by
    obtain ⟨L', h1, h2, -⟩ := hzig ε' hε'
    exact h1.isMorseLike h2
  have hT : ∀ ε' ∈ Ioo 0 d, (M.zigzag Z (φ ⟨i, a⟩) (L.height i s₁)
      (integral.planar (L.component i) 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) ε').term m = (X m : ReducedSpace ℂ k) :=
    fun ε' hε' => by
      obtain ⟨L', h1, h2, h3⟩ := hzig ε' hε'
      rw [← h1.integral_term_eq (h1.isMorseLike h2) m, ← h3]
      rfl
  have halive : M.Alive (φ ⟨i, a⟩) (L.height i s₁) :=
    (hA.alive_iff ⟨i, a⟩ _).2 (hPi.alive_height he₀)
  have hfac := hM.term_zigzag_eq Z (φ ⟨i, a⟩) (integral.planar (L.component i) 0 s₁) hwv hd hwin
    halive hstrM hN m (X m) hT
  rw [hfac, Completed.connectedSum_apply, hA.comp ⟨i, a⟩, hA.up ⟨i, a⟩]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hPL.integral_term_eq hM p.2]
  by_cases hpos : 0 < V 2
  · rw [if_pos hpos, hup.2 hpos]
    rfl
  · rw [if_neg hpos, Bool.eq_false_iff.2 fun h => hpos (hup.1 h)]
    rfl

/-- **The factor of an inserted zigzag.**  Let the component `i` of the Morse link `L` be the
straight line `x ↦ L i s₁ + (x - s₁) V` at the parameters within `ρ` of `s₁`, with `V` neither
horizontal nor vertical, and let the height of `s₁` be no critical value of `L`.  If for every
small size `ε` some Morse link that is `L` with a zigzag of the profile `Z` and the size `ε`
inserted at `s₁` has the Kontsevich integral `X`, then `X` is the connected sum along the
component `i` of the series of the zigzag, ascending if `L` ascends at `s₁` and descending
otherwise, and the integral of `L`. -/
theorem integral_eq_connectedSum_series_of_isInsert (Z : ZigzagProfile) {L : Link3 k}
    (hL : L.IsMorse) {i : Fin k} {s₁ ρ : ℝ} {V : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < ρ)
    (hstr : ∀ x, |x - s₁| ≤ ρ → L i x = L i s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hpl : V 0 ≠ 0 ∨ V 1 ≠ 0)
    (hreg : ∀ j x, deriv (L.height j) x = 0 → L.height j x ≠ L.height i s₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (X : Completed ℂ k)
    (hX : ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ L' : Link3 k, IsInsert Z.toFun L i s₁ ε L' ∧ L'.IsMorse ∧ integral L' = X) :
    X = Completed.connectedSum i (if 0 < V 2 then Z.series true else Z.series false)
      (integral L) := by
  obtain ⟨M, hPL⟩ := exists_linkPicture_presents hL
  have hM := hPL.isMorseLike hL
  obtain ⟨P, φ, s, hs⟩ := LinkPicture.presents_iff.1 hPL
  have hstrK : ∀ x, |x - s₁| ≤ ρ →
      (L.component i) 0 x = (L.component i) 0 s₁ + (x - s₁) • V := hstr
  have hds : deriv ((L.component i).height 0) s₁ ≠ 0 := by
    rw [deriv_height_of_straight hstrK (by simpa using hρ)]
    exact hV
  obtain ⟨a, n, hn⟩ := (hs.presents i).exists_mem_Ioo_of_deriv_ne_zero hds
  have hs₁ : L i (s₁ + n * (2 * Real.pi)) = L i s₁ := (L.periodic i).int_mul n s₁
  refine hs.integral_eq_connectedSum_series_of_isInsert hM Z hn hρ (fun x hx => ?_) hV hpl
    (fun j x hx => ?_) hε₀ X fun ε hε hε' => ?_
  · have hsub : x - n * (2 * Real.pi) - s₁ = x - (s₁ + n * (2 * Real.pi)) := by ring
    have h1 := hstr (x - n * (2 * Real.pi)) (by rwa [hsub])
    rw [(L.periodic i).sub_int_mul_eq n, hsub] at h1
    rw [h1, hs₁]
  · have h1 : L.height i (s₁ + n * (2 * Real.pi)) = L.height i s₁ := by
      show L i (s₁ + n * (2 * Real.pi)) 2 = L i s₁ 2
      rw [hs₁]
    rw [h1]
    exact hreg j x hx
  · obtain ⟨L', hins, hL'M, hL'X⟩ := hX ε hε hε'
    exact ⟨L', hins.add_int_mul_two_pi n, hL'M, hL'X⟩

end LinkInvariance

end Kontsevich

end
