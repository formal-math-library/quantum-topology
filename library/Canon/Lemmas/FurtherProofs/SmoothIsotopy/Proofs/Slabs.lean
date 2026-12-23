/-
Isotopies of space are made of diffeomorphisms supported in thin slabs.
-/
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.Cut
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.ThickUniqueness

/-!
# Thin slabs

Cut along finitely many parallel planes a small diffeomorphism becomes a composite of
diffeomorphisms supported between neighbouring planes.  So a diffeomorphism that is isotopic to the
identity through homeomorphisms with support in a compact part of an open set is a composite of
diffeomorphisms supported in thin slabs of that set.  Each of these is in turn isotopic to the
identity through homeomorphisms with support in a somewhat thicker slab.

## Main results

* `FurtherProofs.SmoothIsotopy.induction_slabs`;
* `FurtherProofs.SmoothIsotopy.exists_isIsotopicToIdRel_slab`.
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace FurtherProofs.SmoothIsotopy

open Canon (IsIsotopicToIdRel)

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {e : E3} {π : E3 →L[ℝ] ℝ}

/-- **Slabs.** A property of diffeomorphisms of space that passes to composites and holds for those
supported in thin slabs of an open set holds for the end of an isotopy of the identity through
homeomorphisms supported in a compact part of the set. -/
theorem induction_slabs (he : π e = 1) {C V : Set E3} (hC : IsCompact C) (hV : IsOpen V)
    (hCV : C ⊆ V) {ε : ℝ} (hε : 0 < ε) {P : (E3 → E3) → Prop}
    (hcomp : ∀ g h : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, P g → P h → P (g ∘ h))
    (hslab : ∀ (c : ℝ) (D : Set E3), IsCompact D → D ⊆ V → (∀ p ∈ D, |π p - c| ≤ ε) →
      ∀ g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, (∀ x ∉ D, g x = x) → P g)
    (f : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) (hf : IsIsotopicToIdRel Cᶜ f.toHomeomorph) : P f := by
  obtain ⟨L, hL, hCL, hLV⟩ := exists_compact_between hC hV hCV
  obtain ⟨R, hR⟩ := (hL.image π.continuous).isBounded.exists_norm_le
  replace hR : ∀ p ∈ L, |π p| ≤ R := fun p hp => hR _ (mem_image_of_mem π hp)
  -- the planes
  let c : ℕ → ℝ := fun j => -R - ε + j * (ε / 2)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, R + ε ≤ c n := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((2 * R + 2 * ε) / (ε / 2))
    rw [div_le_iff₀ (half_pos hε)] at hn
    exact ⟨n, by simp only [c]; linarith⟩
  choose η hη D hDV hD hcut using fun j =>
    exists_cut he hL hV hLV (c j) (show 0 < ε / 4 by positivity)
  obtain ⟨η₀, hη₀, hmin⟩ : ∃ η₀ > 0, ∀ j ≤ n, η₀ ≤ η j := by
    refine ⟨(Finset.range (n + 1)).inf' ⟨0, by simp⟩ η, (Finset.lt_inf'_iff _).2 fun j _ => hη j,
      fun j hj => Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  refine induction_of_isIsotopicToIdRel hC hL hCL hη₀ hcomp (fun d hdL hd => ?_) f hf
  have : Nonempty (E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) := ⟨Diffeomorph.refl (𝓡 3) E3 ∞⟩
  choose! θ hθD hθd hθ using fun j (hj : j ≤ n) => hcut j d hdL fun x => (hd x).trans (hmin j hj)
  -- between two neighbouring planes
  have hstep : ∀ g g' : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, P g → P (g'.trans g.symm) → P g' :=
    fun g g' hg hg' => by
      have := hcomp _ _ hg hg'
      rwa [show ⇑g ∘ ⇑(g'.trans g.symm) = g' from funext fun x => by
        change g (g.symm (g' x)) = g' x
        rw [g.apply_symm_apply]] at this
  have hmem : ∀ x, R < |π x| → d x = x := fun x hx => hdL x fun h => (hR x h).not_gt hx
  have hall : ∀ i ≤ n, P (θ (n - i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine hslab (c n) (D n ∩ {p | |π p - c n| ≤ ε / 4})
        ((hD n).inter_right (isClosed_le (by fun_prop) continuous_const))
        (inter_subset_left.trans (hDV n)) (fun p hp => hp.2.trans (by linarith)) _ fun x hx => ?_
      rw [Nat.sub_zero]
      by_cases hxD : x ∈ D n
      · have hx' : ε / 4 < |π x - c n| := not_le.1 fun h => hx ⟨hxD, h⟩
        rcases lt_abs.1 hx' with h | h
        · rw [hθd n le_rfl x (by linarith), hmem x (lt_abs.2 (.inl (by linarith)))]
        · exact hθ n le_rfl x (by linarith)
      · exact hθD n le_rfl x hxD
    | succ i ih =>
      intro hi
      set j := n - (i + 1)
      have hj : n - i = j + 1 := by omega
      have hjn : j + 1 ≤ n := by omega
      have hc : c (j + 1) = c j + ε / 2 := by
        simp only [c, Nat.cast_add, Nat.cast_one]
        ring
      refine hstep _ _ (hj ▸ ih (by omega)) (hslab (c j) ((D j ∪ D (j + 1)) ∩ {p | |π p - c j| ≤ ε})
        (((hD j).union (hD (j + 1))).inter_right (isClosed_le (by fun_prop) continuous_const))
        (inter_subset_left.trans (union_subset (hDV j) (hDV (j + 1)))) (fun p hp => hp.2) _
        fun x hx => ?_)
      refine (θ (j + 1)).symm_apply_eq.2 (show θ j x = θ (j + 1) x from ?_)
      by_cases hxD : x ∈ D j ∪ D (j + 1)
      · have hx' : ε < |π x - c j| := not_le.1 fun h => hx ⟨hxD, h⟩
        rcases lt_abs.1 hx' with h | h
        · rw [hθd j (by omega) x (by linarith), hθd (j + 1) hjn x (by linarith)]
        · rw [hθ j (by omega) x (by linarith), hθ (j + 1) hjn x (by linarith)]
      · rw [mem_union, not_or] at hxD
        rw [hθD j (by omega) x hxD.1, hθD (j + 1) hjn x hxD.2]
  -- below the first plane nothing moves
  refine hstep (θ 0) d (by simpa using hall n le_rfl) (hslab (c 0)
    ((L ∪ D 0) ∩ {p | |π p - c 0| ≤ ε})
    ((hL.union (hD 0)).inter_right (isClosed_le (by fun_prop) continuous_const))
    (inter_subset_left.trans (union_subset hLV (hDV 0))) (fun p hp => hp.2) _ fun x hx => ?_)
  refine (θ 0).symm_apply_eq.2 (show d x = θ 0 x from ?_)
  by_cases hxD : x ∈ L ∪ D 0
  · have hx' : ε < |π x - c 0| := not_le.1 fun h => hx ⟨hxD, h⟩
    have hc0 : c 0 = -R - ε := by simp [c]
    rcases lt_abs.1 hx' with h | h
    · rw [hθd 0 (Nat.zero_le n) x (by linarith)]
    · rw [hθ 0 (Nat.zero_le n) x (by linarith), hmem x (lt_abs.2 (.inr (by linarith)))]
  · rw [mem_union, not_or] at hxD
    rw [hdL x hxD.1, hθD 0 (Nat.zero_le n) x hxD.2]

/-- A homeomorphism of space supported in a compact part of a slab of width `r` on each side of a
plane is isotopic to the identity inside every open set that contains the slab of twice the width
over that part. -/
theorem exists_isIsotopicToIdRel_slab (he : π e = 1) {w : E3} (hw : π w = 0) (hw0 : w ≠ 0)
    {D W : Set E3} (hD : IsCompact D) (hW : IsOpen W) {c r : ℝ} (hr : 0 < r)
    (hDr : ∀ p ∈ D, |π p - c| ≤ r)
    (hDW : ∀ p ∈ D, ∀ t : ℝ, |π p + t - c| ≤ 2 * r → p + t • e ∈ W) (g : E3 ≃ₜ E3)
    (hg : ∀ x ∉ D, g x = x) : ∃ C ⊆ W, IsCompact C ∧ IsIsotopicToIdRel Cᶜ g := by
  have hK : IsCompact ((fun p => p + (c - π p) • e) '' D) := hD.image (by fun_prop)
  obtain ⟨V, T, hV, -, hKV, hT, hVT⟩ := generalized_tube_lemma hK
    (isCompact_Icc (a := -(2 * r)) (b := 2 * r)) (n := {q : E3 × ℝ | q.1 + q.2 • e ∈ W})
    (hW.preimage (by fun_prop)) (by
      rintro ⟨_, t⟩ ⟨⟨p, hp, rfl⟩, ht⟩
      show p + (c - π p) • e + t • e ∈ W
      rw [add_assoc, ← add_smul]
      refine hDW p hp _ ?_
      rw [show π p + (c - π p + t) - c = t by ring]
      exact abs_le.2 ht)
  obtain ⟨κ, hκ, u, hu, hK0, hsub⟩ := exists_isPlanarDomain (c := c) he hK (by
    rintro _ ⟨p, -, rfl⟩
    simp [he]) hV hKV
  have hfix : ∀ p, thick π c (2 * r) u p ≤ 0 → g p = p := fun p hp => hg p fun hpD => by
    have h1 := hK0 _ (mem_image_of_mem _ hpD)
    rw [hu.apply_add_smul] at h1
    have h2 : ((π p - c) / (2 * r)) ^ 2 ≤ (1 / 2) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · rw [le_div_iff₀ (by positivity)]
        linarith [(abs_le.1 (hDr p hpD)).1]
      · rw [div_le_iff₀ (by positivity)]
        linarith [(abs_le.1 (hDr p hpD)).2]
    have h3 : u p - ((π p - c) / (2 * r)) ^ 2 ≤ 0 := hp
    norm_num at h2
    linarith
  have h2r : 0 < 2 * r := by positivity
  refine ⟨{p | 0 ≤ thick π c (2 * r) u p}, fun p hp => ?_,
    (hu.isCompactSide_thick he hκ.le h2r).isCompact,
    IsIsotopicToIdRel.mono (fun p (hp : ¬ 0 ≤ thick π c (2 * r) u p) =>
      show thick π c (2 * r) u p ≤ 0 from (not_le.1 hp).le)
      (hu.isIsotopicToIdRel he hκ h2r hw hw0 g hfix)⟩
  have hp' : -κ ≤ thick π c (2 * r) u p := (neg_nonpos.2 hκ.le).trans hp
  have h1 := hVT (a := (p + (c - π p) • e, π p - c))
    ⟨hsub (hu.proj_mem he hp'), hT (abs_le.1 (hu.abs_sub_le h2r hp'))⟩
  have h2 : p + (c - π p) • e + (π p - c) • e ∈ W := h1
  rw [add_assoc, ← add_smul] at h2
  simpa using h2

end FurtherProofs.SmoothIsotopy

end
