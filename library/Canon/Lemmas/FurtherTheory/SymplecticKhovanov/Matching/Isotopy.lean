import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.VanishingCycle
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Family
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Extension
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Loci

/-!
# Isotopies of the Lagrangians of matchings

The Lagrangian of a crossingless matching is made by induction with rescaled transports.  With naive
transport in their place it is unique, and it moves smoothly with the arcs.  All Lagrangians of the
matching are isotopic to this one, through exact Lagrangians.

## Main definitions and results

* `FurtherTheory.SymplecticKhovanov.matchingCycle`
* `FurtherTheory.SymplecticKhovanov.IsMatchingFamily.exists_isExactPath`
* `FurtherTheory.SymplecticKhovanov.areExactIsotopic_of_isMatching`
-/

open Set Function EmbeddedKahler SymplecticKhovanov SeidelSmith SeidelSmith.Transport
  FurtherProofs.SeidelSmith
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The Lagrangian of the matching of the arcs `δ` made with naive transport. -/
def matchingCycle : (n : ℕ) → (Fin n → ℝ → ℂ) → Set (Slice n)
  | 0, _ => univ
  | n + 1, δ => vanishingSet (fun s => fibre (n + 1) (collision δ s))
      (carried (lociPath δ) (extendByZero n '' matchingCycle n fun k => δ k.succ)) 0

/-- The collision begins at the endpoints. -/
theorem collision_zero (δ : Fin (n + 1) → ℝ → ℂ) : collision δ 0 = endpoints δ := by
  rw [collision_eq, endpoints_succ, zero_div, sub_zero]

/-- The first locus is that of the matrices with a kernel of dimension two. -/
theorem lociPath_zero (δ : Fin (n + 1) → ℝ → ℂ) :
    lociPath δ 0 = extendByZero n '' fibre n (endpoints fun k => δ k.succ) := by
  set μ := endpoints fun k => δ k.succ
  have h1 : fibre n (centred μ) = fibre n μ ∧ ∑ k, centred μ k = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨congrArg _ (funext fun k => k.elim0), rfl⟩
    · exact ⟨fibre_centred hn μ, sum_centred hn μ⟩
  have h2 : (n + 1 : ℂ) ≠ 0 := n.cast_add_one_ne_zero
  have h3 : ∀ c : ℂ, (c + n * c) / (n + 1) = c := fun c => by
    field_simp
    ring
  rw [← h1.1, image_extendByZero_fibre h1.2, lociPath]
  simp only [Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero, h3, sub_self]
  rfl

/-- Without arcs the Lagrangian is the point. -/
theorem isExactPath_univ (F : ℝ → Set (Slice 0)) (hF : ∀ r, F r = univ) :
    IsExactPath (2 * 0) F univ fun _ => id where
  isCompact := (finite_univ (α := Slice 0)).isCompact
  isSubmanifold y _ := ⟨0, fun _ => 0, Module.finrank_zero_of_subsingleton.symm, contDiff_const,
    fun w => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, trivial, by simp⟩
  contDiff := contDiff_snd
  zero _ _ := rfl
  mapsTo r _ y _ := hF r ▸ trivial
  injOn _ _ := injOn_id _
  injective_fderiv _ _ _ _ _ _ _ := Subsingleton.elim _ _
  exact := ⟨fun _ _ => 0, contDiff_const, fun r _ y _ v _ => by
    rw [Subsingleton.elim v 0, map_zero, map_zero, liouvilleForm, symplecticForm]
    simp⟩

/-- The fibre without eigenvalues is the point. -/
theorem fibre_zero (μ : Fin (2 * 0) → ℂ) : fibre 0 μ = univ :=
  eq_univ_of_forall fun y => by simp [fibre, Matrix.charpoly]

/-- Naive transport along the loci carries paths of exact Lagrangians to such. -/
theorem IsMatchingFamily.exists_isExactPath_carried {ε : ℝ} {δ : ℝ → Fin (n + 1) → ℝ → ℂ}
    (h : IsMatchingFamily ε δ) {A : Set (Slice (n + 1))} {f : ℝ → Slice (n + 1) → Slice (n + 1)}
    (hf : IsExactPath (2 * n) (fun r => lociPath (δ r) 0) A f) :
    ∃ g, IsExactPath (2 * n) (fun r => lociPath (δ r) 1) (carried (lociPath (δ 0)) A) g ∧
      ∀ r ∈ Icc (0 : ℝ) 1, g r '' carried (lociPath (δ 0)) A =
        carried (lociPath (δ r)) (f r '' A) := by
  obtain ⟨W, _, _, _, G, hG, hlev⟩ := exists_isTameFamily_doubleLocus n
  have h1 : ∀ r s, level G (lociParameter (δ r) s) = lociPath (δ r) s := fun r s =>
    hlev _ (sum_lociParameter _ _)
  obtain ⟨g, hg, hg'⟩ := FurtherTheory.SymplecticKhovanov.exists_isExactPath_carried hG
    h.contDiff_lociParameter
    (fun r hr s _ => injective_lociParameter (h.isCrossinglessMatching r hr) s)
    (hf.congr fun r _ => (h1 r 0).symm)
  simp only [h1] at hg hg'
  exact ⟨g, hg, hg'⟩

/-- **The Lagrangians of matchings made with naive transport form smooth families.** -/
theorem IsMatchingFamily.exists_isExactPath {n : ℕ} {ε : ℝ} {δ : ℝ → Fin n → ℝ → ℂ}
    (h : IsMatchingFamily ε δ) :
    ∃ f, IsExactPath (2 * n) (fun r => fibre n (endpoints (δ r))) (matchingCycle n (δ 0)) f ∧
      ∀ r ∈ Icc (0 : ℝ) 1, f r '' matchingCycle n (δ 0) = matchingCycle n (δ r) := by
  induction n with
  | zero => exact ⟨_, isExactPath_univ _ fun r => fibre_zero _, fun _ _ => image_id _⟩
  | succ n ih =>
    obtain ⟨f, hf, hf'⟩ := ih h.succ
    obtain ⟨g, hg, hg'⟩ := exists_isExactPath_extendByZero hf
    obtain ⟨g', hg1, hg2⟩ := h.exists_isExactPath_carried
      (hg.congr fun r _ => (lociPath_zero (δ r)).symm)
    obtain ⟨p, hp, hp'⟩ := h.isCollisionFamily.exists_isExactPath hg1
    refine ⟨p, hp.congr fun r _ => congrArg _ (collision_zero (δ r)), fun r hr => ?_⟩
    refine (hp' r hr).trans ?_
    rw [hg2 r hr, hg' r, hf' r hr]
    rfl

/-- Isotopic Lagrangians of the smaller slice are isotopic in the first locus. -/
theorem areExactIsotopic_extendByZero (δ : Fin (n + 1) → ℝ → ℂ) {L L' : Set (Slice n)}
    (h : AreExactIsotopic (2 * n) (fibre n (endpoints fun k => δ k.succ)) L L') :
    AreExactIsotopic (2 * n) (lociPath δ 0) (extendByZero n '' L) (extendByZero n '' L') := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, hg'⟩ := exists_isExactPath_extendByZero hf
  exact ⟨g, hg.congr fun _ _ => (lociPath_zero δ).symm, hg' 1⟩

section Step

variable {δ : Fin (n + 1) → ℝ → ℂ} (h : IsCrossinglessMatching δ)
include h

/-- The loci through which the smaller Lagrangian is carried. -/
theorem exists_isTameFamily_lociPath :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℂ W) (_ : FiniteDimensional ℂ W)
      (G : (ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) → W) (O : Set (ℂ × (Fin (2 * n) → ℂ))),
      IsTameFamily G O ∧ ContDiff ℝ ∞ (lociParameter δ) ∧ (∀ s, lociParameter δ s ∈ O) ∧
        (fun s => level G (lociParameter δ s)) = lociPath δ := by
  obtain ⟨W, i₁, i₂, i₃, G, hG, hlev⟩ := exists_isTameFamily_doubleLocus n
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  exact ⟨W, i₁, i₂, i₃, G, _, hG, hε.contDiff_lociParameter.comp (contDiff_prodMk_right 0),
    injective_lociParameter h, funext fun s => hlev _ (sum_lociParameter δ s)⟩

/-- **The smaller Lagrangian is unique up to isotopy** in the locus of the collision. -/
theorem areExactIsotopic_carried {A A' : Set (Slice (n + 1))}
    (hA : AreExactIsotopic (2 * n) (lociPath δ 0) A A') {c σ : ℝ}
    {U : Slice (n + 1) → ℝ → Slice (n + 1)} (hU : IsRescaledTransport (lociPath δ) c σ U)
    (hc : ∀ y ∈ A', ‖y‖ ^ 2 / 4 ≤ c) :
    AreExactIsotopic (2 * n) (lociPath δ 1) (carried (lociPath δ) A)
      ((fun y => U y (1 + σ)) '' A') := by
  obtain ⟨g, hg, rfl⟩ := id hA
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  obtain ⟨p, hp, hp'⟩ := hε.exists_isExactPath_carried hg
  obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hlev⟩ := exists_isTameFamily_lociPath h
  have hY := hG.isRegularFibre (hO 1)
  rw [congrFun hlev 1] at hY
  obtain ⟨q, hq, hq'⟩ := exists_isExactPath_rescaled hG hβ (fun s _ => hO s) (hlev ▸ hU) hc
    (hA.right.congr fun _ _ => (congrFun hlev 0).symm)
  rw [hlev] at hq hq'
  exact AreExactIsotopic.trans hY ⟨p, hp, hp' 1 (right_mem_Icc.2 zero_le_one)⟩
    ⟨q, hq.congr fun _ _ => congrFun hlev 1, hq'⟩

/-- **The vanishing cycles of isotopic Lagrangians are isotopic.** -/
theorem areExactIsotopic_vanishingSet_collision {K K' : Set (Slice (n + 1))}
    (hK : AreExactIsotopic (2 * n) (lociPath δ 1) K K') :
    AreExactIsotopic (2 * (n + 1)) (fibre (n + 1) (endpoints δ))
      (vanishingSet (fun s => fibre (n + 1) (collision δ s)) K 0)
      (vanishingSet (fun s => fibre (n + 1) (collision δ s)) K' 0) := by
  obtain ⟨k, hk, rfl⟩ := hK
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  obtain ⟨r, hr, hr'⟩ := hε.isCollisionFamily.exists_isExactPath hk
  exact ⟨r, hr.congr fun _ _ => congrArg _ (collision_zero δ),
    hr' 1 (right_mem_Icc.2 zero_le_one)⟩

/-- **A vanishing cycle of the collision, carried back, is unique up to isotopy.** -/
theorem areExactIsotopic_back {K : Set (Slice (n + 1))} (hK : IsExactPath (2 * (n + 1))
      (fun _ => fibre (n + 1) (endpoints δ))
      (vanishingSet (fun s => fibre (n + 1) (collision δ s)) K 0) fun _ => id)
    {e : ℝ} (he : 0 ≤ e) (he' : e < 1) {c σ : ℝ} {U : Slice (n + 1) → ℝ → Slice (n + 1)}
    (hU : IsRescaledTransport (fun r => fibre (n + 1) (collision δ (e * (1 - r)))) c σ U)
    (hc : ∀ y ∈ vanishingSet (fun s => fibre (n + 1) (collision δ s)) K e, ‖y‖ ^ 2 / 4 ≤ c) :
    AreExactIsotopic (2 * (n + 1)) (fibre (n + 1) (endpoints δ))
      (vanishingSet (fun s => fibre (n + 1) (collision δ s)) K 0)
      ((fun y => U y (1 + σ)) ''
        vanishingSet (fun s => fibre (n + 1) (collision δ s)) K e) := by
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  have h1 := areExactIsotopic_vanishingSet (isTameFamily_fibreEquation (Nat.le_add_left 1 n))
    (d := 2 * (n + 1)) (hε.contDiff_collision.comp (contDiff_prodMk_right 0))
    (fun s hs => injective_collision h hs) (K := K) (c := c) (σ := σ) (U := U) (e := e)
  simp only [comp_apply, level_fibreEquation (Nat.le_add_left 1 n), collision_zero] at h1
  exact h1 hK he he' hU hc

end Step

/-- **All Lagrangians of a matching are isotopic** to the one made with naive transport. -/
theorem areExactIsotopic_of_isMatching {δ : Fin n → ℝ → ℂ} {L : Set (Slice n)}
    (hL : IsMatchingLagrangian n δ L) :
    AreExactIsotopic (2 * n) (fibre n (endpoints δ)) (matchingCycle n δ) L := by
  induction n with
  | zero =>
    obtain rfl : L = univ := hL
    exact ⟨_, isExactPath_univ _ fun r => fibre_zero _, image_id _⟩
  | succ n ih =>
    obtain ⟨h, L', c, σ, U, e, V, c', σ', U', hL', hU, hc, he, hR, hU', hc', rfl⟩ := hL
    have hC := areExactIsotopic_carried h (areExactIsotopic_extendByZero δ (ih hL')) hU (by
      rintro _ ⟨y, hy, rfl⟩
      exact norm_extendByZero y ▸ hc y hy)
    rw [image_image] at hC
    replace hC := areExactIsotopic_vanishingSet_collision h hC
    have hY := (isTameFamily_fibreEquation (Nat.le_add_left 1 n)).isRegularFibre
      (injective_endpoints h)
    rw [level_fibreEquation (Nat.le_add_left 1 n)] at hY
    obtain rfl := hR.eq_vanishingSet
    exact hC.trans hY (areExactIsotopic_back h hC.right he hR.lt_one hU' hc')

end FurtherTheory.SymplecticKhovanov
