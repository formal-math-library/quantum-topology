/-
The even step: a surgery of the cutting sphere away from the knot keeps the two types.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.SumPrinciple.Crossing
import Canon.Lemmas.Knot.SumPrinciple.CrossesAtLocal
import Canon.Lemmas.Knot.SumPrinciple.EvenSurgery
import Canon.Lemmas.Knot.SumPrinciple.SmoothSphereSum
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlongExists

/-!
# The even step

Let a smooth sphere `S` cut a knot `k` at the parameters `a` and `b` into the types `X` and `Y`
(`Knot.SplitsAlong`), and let `S₁`, `S₂` be the two spheres of a surgery of `S` that takes place
in a closed set `N` off the knot.  Then the knot crosses `S₁ ∪ S₂` exactly where it crossed `S`,
both crossings lie on the same sphere `S₁` or `S₂`, because a closed curve cannot cross a sphere
exactly once, and this sphere cuts `k` at `a` and `b` into the same types: a framed chart of the
new sphere inside the open set `(N ∪ S₂)ᶜ`, in which the new sphere is the old one and is
connected, is a framed chart of `S` too, and the two types do not depend on the framed chart.

For a knot in sum position and a curve of the cut of `S` by the plane `x = 0` with a free side
that holds no point, or both points, of the knot on the plane, the surgery of
`Knot.IsSmoothSphere.exists_surgery_of_isSumPosition` is of this kind; the new sphere has fewer
curves in its cut by the plane.  This is the even step of the induction on the number of these
curves.

## Main statements

* `Knot.IsFramedChart.of_forall_mem_iff`: a framed chart of a set is a framed chart of every set
  that agrees with it on an open set containing the image of the chart.
* `Knot.SplitsAlong.crossesAt`: the two cutting parameters of a cut are transverse crossings.
* `Knot.SplitsAlong.mem_of_surgery`: both crossings lie on the same new sphere.
* `Knot.SplitsAlong.of_surgery`: one of the two new spheres cuts the knot into the same types.
* `Knot.exists_fewer_of_free`: the even step.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- A framed chart of a curve at a set `S'` is a framed chart at every set `S` that agrees with
`S'` on a set containing the image of the chart, provided the curve meets `S` only where it
meets `S'`. -/
theorem IsFramedChart.of_forall_mem_iff {S S' V : Set (EuclideanSpace ℝ (Fin 3))}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsFramedChart S' j τ)
    (hV : range τ ⊆ V) (hS : ∀ p ∈ V, (p ∈ S ↔ p ∈ S')) (hj : ∀ t, j t ∈ S → j t ∈ S') :
    IsFramedChart S j τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, fun x => (hS _ (hV (mem_range_self x))).trans (h4 x), h5,
    fun t ht => h6 t (hj t ht)⟩

variable {S S₁ S₂ N : Set (EuclideanSpace ℝ (Fin 3))}
  {k X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}

/-- A knot crosses a set that cuts it at the two cutting parameters. -/
theorem SplitsAlong.crossesAt (h : SplitsAlong S k a b X Y) :
    CrossesAt S (k 0) a ∧ CrossesAt S (k 0) b := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, -⟩ := h
  have h := hτ.crossesAt_of_comp hj' hφ.contDiff hφ.deriv_pos
  rwa [hφ.apply_left, hφ.apply_right] at h

/-- **Both crossings lie on the same new sphere.**  Let a set `S` cut the knot `k` at the
parameters `a` and `b`, and let `S₁`, `S₂` be disjoint sets, the first a presented sphere and the
second closed, whose union is `S` off a closed set `N` that misses the knot.  If the crossing
point `k a` lies on `S₁`, so does `k b`: otherwise the knot would cross the sphere `S₁` exactly
once. -/
theorem SplitsAlong.mem_of_surgery (hsplit : SplitsAlong S k a b X Y)
    (hP₁ : IsPresentedSphere S₁) (hS₂ : IsClosed S₂) (hdisj : Disjoint S₁ S₂) (hN : IsClosed N)
    (hNk : Disjoint N (range (k 0))) (hiff : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S))
    (ha : k 0 a ∈ S₁) : k 0 b ∈ S₁ := by
  have hkN : ∀ t, k 0 t ∉ N := fun t h => Set.disjoint_left.1 hNk h (mem_range_self t)
  have hbS : k 0 b ∈ S₁ ∪ S₂ := (hiff _ (hkN b)).2 hsplit.mem_right
  rcases hbS with hb | hb
  · exact hb
  exfalso
  -- the knot meets `S₁` only at the parameters congruent to `a`
  have hS₁iff : ∀ t, k 0 t ∈ S₁ → ∃ n : ℤ, t = a + n * (2 * Real.pi) := by
    intro t ht
    obtain ⟨n, hn | hn⟩ := hsplit.exists_eq_of_mem ((hiff _ (hkN t)).1 (Or.inl ht))
    · exact ⟨n, hn⟩
    · rw [hn, (k.periodic 0).int_mul n b] at ht
      exact absurd hb (Set.disjoint_left.1 hdisj ht)
  have hU : IsOpen (Nᶜ ∩ S₂ᶜ) := hN.isOpen_compl.inter hS₂.isOpen_compl
  have hSU : S₁ ∩ (Nᶜ ∩ S₂ᶜ) = S ∩ (Nᶜ ∩ S₂ᶜ) := by
    ext p
    constructor
    · rintro ⟨hp, hpU⟩
      exact ⟨(hiff p hpU.1).1 (Or.inl hp), hpU⟩
    · rintro ⟨hp, hpU⟩
      exact ⟨((hiff p hpU.1).2 hp).resolve_right hpU.2, hpU⟩
  have hcross : CrossesAt S₁ (k 0) a :=
    hsplit.crossesAt.1.of_inter_eq hU ⟨hkN a, fun h => Set.disjoint_left.1 hdisj ha h⟩ hSU
  have hper : k 0 (a + Real.pi) = k 0 (a - Real.pi) := by
    have := k.periodic 0 (a - Real.pi)
    rw [← this]
    congr 1
    ring
  refine hP₁.false_of_crossesAt hcross (u := a - Real.pi) (w := a + Real.pi)
    (Z := {k 0 (a - Real.pi)}) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (k.contMDiff 0).continuous.continuousOn (fun t ht hts => ?_) isPreconnected_singleton ?_ rfl
    hper
  · obtain ⟨m, rfl⟩ := hS₁iff t hts
    have h1 : (-1 : ℝ) < m := by
      have := ht.1
      nlinarith [Real.pi_pos]
    have h2 : (m : ℝ) < 1 := by
      have := ht.2
      nlinarith [Real.pi_pos]
    have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
    have h4 : m < (1 : ℤ) := by exact_mod_cast h2
    have h5 : m = 0 := by omega
    rw [h5]
    simp
  · rw [Set.disjoint_singleton_left]
    intro h
    obtain ⟨m, hm⟩ := hS₁iff _ h
    have h1 : (2 * (m : ℝ) + 1) * Real.pi = 0 := by linarith
    have h2 : 2 * (m : ℝ) + 1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega

/-- **The new sphere through the first crossing cuts the knot into the same types.**  Let a set
`S` with the sum principle cut the knot `k` at `a` and `b` into the types `X` and `Y`, and let
`S₁`, `S₂` be disjoint sets, the first a smooth sphere and the second closed, whose union is `S`
off a closed set `N` that misses the knot, with `S₁ \ N` connected.  If `k a` lies on `S₁`, then
`S₁` cuts `k` at `a` and `b` into `X` and `Y`. -/
theorem SplitsAlong.of_surgery_of_mem (hsp : HasFramedSumPrinciple S)
    (hsplit : SplitsAlong S k a b X Y) (hS₁ : IsSmoothSphere S₁) (hS₂ : IsClosed S₂)
    (hdisj : Disjoint S₁ S₂) (hN : IsClosed N) (hNk : Disjoint N (range (k 0)))
    (hiff : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) (hconn : IsConnected (S₁ \ N))
    (ha : k 0 a ∈ S₁) : SplitsAlong S₁ k a b X Y := by
  have hkN : ∀ t, k 0 t ∉ N := fun t h => Set.disjoint_left.1 hNk h (mem_range_self t)
  have hb : k 0 b ∈ S₁ :=
    hsplit.mem_of_surgery hS₁.isPresentedSphere hS₂ hdisj hN hNk hiff ha
  have hS₁of : ∀ t, k 0 t ∈ S → k 0 t ∈ S₁ := by
    intro t ht
    obtain ⟨n, hn | hn⟩ := hsplit.exists_eq_of_mem ht
    · rw [hn, (k.periodic 0).int_mul n a]
      exact ha
    · rw [hn, (k.periodic 0).int_mul n b]
      exact hb
  -- the open set in which the new sphere is the old one
  set V : Set (EuclideanSpace ℝ (Fin 3)) := Nᶜ ∩ S₂ᶜ with hV
  have hVo : IsOpen V := hN.isOpen_compl.inter hS₂.isOpen_compl
  have hVS : ∀ p ∈ V, (p ∈ S ↔ p ∈ S₁) := by
    intro p hp
    rw [← hiff p hp.1]
    exact ⟨fun h => h.resolve_right hp.2, fun h => Or.inl h⟩
  have hSV : S₁ ∩ V = S₁ \ N := by
    ext p
    constructor
    · rintro ⟨hp, hpV⟩
      exact ⟨hp, hpV.1⟩
    · rintro ⟨hp, hpN⟩
      exact ⟨hp, hpN, fun h => Set.disjoint_left.1 hdisj hp h⟩
  have hSU : S₁ ∩ V = S ∩ V := by
    ext p
    constructor
    · rintro ⟨hp, hpV⟩
      exact ⟨(hVS p hpV).2 hp, hpV⟩
    · rintro ⟨hp, hpV⟩
      exact ⟨(hVS p hpV).1 hp, hpV⟩
  have haV : k 0 a ∈ V := ⟨hkN a, fun h => Set.disjoint_left.1 hdisj ha h⟩
  have hbV : k 0 b ∈ V := ⟨hkN b, fun h => Set.disjoint_left.1 hdisj hb h⟩
  obtain ⟨hca, hcb⟩ := hsplit.crossesAt
  -- a framed chart of the new sphere inside `V`, which is a framed chart of the old one
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, hτV, h₁, h₂⟩ :=
    exists_witness_of_crossesAt hS₁ hVo (hSV ▸ hconn.isPreconnected) hsplit.lt hsplit.lt_add
      (fun t ht => hsplit.exists_eq_of_mem ((hiff _ (hkN t)).1 (Or.inl ht))) haV hbV
      (hca.of_inter_eq hVo haV hSU) (hcb.of_inter_eq hVo hbV hSU)
  have h₁' : SplitsAlong S₁ k a b κ₁ κ₂ :=
    ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, .refl _, .refl _⟩
  have hτ' : IsFramedChart S (j' 0) τ := hτ.of_forall_mem_iff hτV hVS fun t ht => by
    rw [hj'] at ht ⊢
    exact hS₁of _ ht
  have h₂' : SplitsAlong S k a b κ₁ κ₂ :=
    ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ', h₁, h₂, .refl _, .refl _⟩
  obtain ⟨hX, hY⟩ := SplitsAlong.unique hsp h₂' hsplit
  exact h₁'.congr hX hY

/-- **A surgery off the knot keeps the two types.**  Let a set `S` with the sum principle cut
the knot `k` at the parameters `a` and `b` into the types `X` and `Y`, and let `S₁`, `S₂` be
disjoint smooth spheres whose union is `S` off a closed set `N` that misses the knot, with
`S₁ \ N` and `S₂ \ N` connected.  Then one of the two spheres cuts `k` at `a` and `b` into the
same types `X` and `Y`. -/
theorem SplitsAlong.of_surgery (hsp : HasFramedSumPrinciple S) (hsplit : SplitsAlong S k a b X Y)
    (hS₁ : IsSmoothSphere S₁) (hS₂ : IsSmoothSphere S₂) (hdisj : Disjoint S₁ S₂)
    (hN : IsClosed N) (hNk : Disjoint N (range (k 0)))
    (hiff : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) (hc₁ : IsConnected (S₁ \ N))
    (hc₂ : IsConnected (S₂ \ N)) : SplitsAlong S₁ k a b X Y ∨ SplitsAlong S₂ k a b X Y := by
  have hkN : k 0 a ∉ N := fun h => Set.disjoint_left.1 hNk h (mem_range_self a)
  rcases (hiff _ hkN).2 hsplit.mem_left with ha | ha
  · exact Or.inl (hsplit.of_surgery_of_mem hsp hS₁ hS₂.isClosed hdisj hN hNk hiff hc₁ ha)
  · exact Or.inr (hsplit.of_surgery_of_mem hsp hS₂ hS₁.isClosed hdisj.symm hN hNk
      (fun p hp => by rw [union_comm]; exact hiff p hp) hc₂ ha)

/-- **The even step.**  Let `k` be a knot in sum position, and let a smooth sphere `S`,
transverse to the plane `x = 0` and off the two points of `k` on the plane, cut `k` at the
parameters `a` and `b` into the types `X` and `Y`.  Let a curve `γ` of the cut of `S` by the
plane have an inside that contains no point of `S` and neither of the two points of the knot, or
an outside that contains no point of `S` while both points are inside `γ`.  Then some smooth
sphere `S'` with the same properties and fewer curves in its cut by the plane cuts `k` at `a` and
`b` into the same types `X` and `Y`. -/
theorem exists_fewer_of_free {k₁ k₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk : IsSumPosition k₁ k₂ (k 0))
    (hS : IsSmoothSphere S) (hreg : IsRegularLevel ∅ S 0) (h₁ : levelPoint 0 1 ∉ S)
    (h₂ : levelPoint 0 (-1) ∉ S) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hγS : ∀ z ∈ range γ, levelPoint 0 z ∈ S)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hcl : IsClosed (levelPoint 0 ⁻¹' S \ range γ))
    (hfree : ((∀ z ∈ Jordan.inside (range γ), levelPoint 0 z ∉ S) ∧
        (1 : ℂ) ∉ Jordan.inside (range γ) ∧ (-1 : ℂ) ∉ Jordan.inside (range γ)) ∨
      ((∀ z ∈ Jordan.outside (range γ), levelPoint 0 z ∉ S) ∧
        (1 : ℂ) ∈ Jordan.inside (range γ) ∧ (-1 : ℂ) ∈ Jordan.inside (range γ)))
    (h : SplitsAlong S k a b X Y) :
    ∃ S' : Set (EuclideanSpace ℝ (Fin 3)), IsSmoothSphere S' ∧ IsRegularLevel ∅ S' 0 ∧
      levelPoint 0 1 ∉ S' ∧ levelPoint 0 (-1) ∉ S' ∧
      Nat.card (ConnectedComponents ↥(S' ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      SplitsAlong S' k a b X Y := by
  obtain ⟨S₁, S₂, N, hS₁, hS₂, hd, hr₁, hr₂, hN, hNk, hiff, hc₁, hc₂, hn₁, hn₂⟩ :=
    hS.exists_surgery_of_isSumPosition hreg hγ hinj hsm hγS hcl hk (k.isCompact_range 0) h₁ h₂
      hfree
  -- the two points of the knot on the plane lie off the new spheres
  have hp₁ : levelPoint 0 1 ∈ range (k 0) := by
    refine ⟨Real.pi / 2, ?_⟩
    rw [hk.eq_circle Real.cos_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp [levelPoint]
  have hp₂ : levelPoint 0 (-1) ∈ range (k 0) := by
    refine ⟨-(Real.pi / 2), ?_⟩
    have hc : Real.cos (-(Real.pi / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
    rw [hk.eq_circle hc, hc, Real.sin_neg, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp [levelPoint]
  have hoff : ∀ p ∈ range (k 0), p ∉ S → p ∉ S₁ ∪ S₂ := fun p hp hpS h =>
    hpS ((hiff p fun hpN => Set.disjoint_left.1 hNk hpN hp).1 h)
  rcases h.of_surgery hS.hasFramedSumPrinciple hS₁ hS₂ hd hN hNk hiff hc₁ hc₂ with h' | h'
  · exact ⟨S₁, hS₁, hr₁, fun hmem => hoff _ hp₁ h₁ (Or.inl hmem),
      fun hmem => hoff _ hp₂ h₂ (Or.inl hmem), hn₁, h'⟩
  · exact ⟨S₂, hS₂, hr₂, fun hmem => hoff _ hp₁ h₁ (Or.inr hmem),
      fun hmem => hoff _ hp₂ h₂ (Or.inr hmem), hn₂, h'⟩

end Knot
