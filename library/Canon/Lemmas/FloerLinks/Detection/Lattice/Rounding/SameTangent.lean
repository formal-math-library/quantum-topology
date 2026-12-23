/-
Lemmas only: bounded tangents to a new rounding that raise the old indicator.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Flux
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SplitProduct

/-!
# Bounded tangents between old and added faces

Let a new sector be the old one times a weight of the free coordinates, with the old faces on a
set of axes on which no sheet is added.  Where the new sector has lost and the old one is not
full, a vector in the overlap keeps the new indicator and raises the old one, so that every
functional that each axis moves by at most a multiple of the old indicator is moved along it by at
most that multiple; and where the old indicator is between a half and `31 / 32` its size times
the loss is bounded by the gain of the old indicator.

## Main results

* `FloerLinks.Lattice.sectorFun_mul_one_sub_le`: the flux of the old faces.
* `FloerLinks.Lattice.exists_bounded_tangent_raising_old`: the tangent.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets sheets' : Set Square} {v : Vertex} {o : Octant} {p : ℝ × ℝ × ℝ}

/-- Without sheets every octant is in the sector. -/
theorem sameSector_empty (a : Octant) : SameSector (∅ : Set Square) v o a :=
  sameSector_of_agree_reached (a := o) .refl fun _ ⟨_, _, h⟩ => (Set.notMem_empty _ h).elim

/-- **The flux of a sector** bounds its indicator times the rest. -/
theorem sectorFun_mul_one_sub_le :
    sectorFun sheets v o p * (1 - sectorFun sheets v o p) ≤
      16 * ∑ r ∈ planes,
        deriv step (pointCoord r p - normalCoord r v) * exposedWeight sheets v o r p := by
  have h1 : sectorFun (∅ : Set Square) v o p = 1 := by
    rw [← sum_octantWeight v p, sectorFun]
    exact sum_congr (Finset.ext fun a => iff_of_true (mem_sector.2 (sameSector_empty a))
      (mem_univ a)) fun _ _ => rfl
  have h := sectorFun_mul_sub_le (o := o) (p := p)
    (isAcuteAt_of_forall_not fun a r => Set.notMem_empty _ : IsAcuteAt (∅ : Set Square) v)
    (Set.empty_subset sheets)
  rw [h1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left addedWeight_le_exposedWeight monotone_step.deriv_nonneg)
      (by norm_num))

/-- **A bounded tangent to the new rounding that raises the old indicator.** -/
theorem exists_bounded_tangent_raising_old (hac : IsAcuteAt sheets v)
    (hac' : IsAcuteAt sheets' v) (hsub : sheets ⊆ sheets')
    (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
      (∀ r, ¬IsReached sheets v o r → b.side r = a.side r) → SameSector sheets' v o b)
    {C : Plane → Prop} (hold : ∀ r, IsReached sheets v o r → C r)
    (hadd : ∀ a r, SameSector sheets' v o a → IsExposed sheets' v a r →
      ¬IsExposed sheets v a r → ¬C r)
    (h₀ : 0 < sectorFun sheets v o p) (h₁ : sectorFun sheets v o p < 1)
    (hlt : sectorFun sheets' v o p < sectorFun sheets v o p) :
    ∃ e : ℝ × ℝ × ℝ,
      (∀ r, ¬|pointCoord r p - normalCoord r v| < 1 / 4 → pointCoord r e = 0) ∧
      fderiv ℝ (sectorFun sheets' v o) p e = 0 ∧ 0 < fderiv ℝ (sectorFun sheets v o) p e ∧
      (∀ (D : ℝ × ℝ × ℝ →L[ℝ] ℝ) (c : ℝ),
        (∀ r, IsReached sheets v o r ∨ ¬C r → ∀ e', (∀ s, s ≠ r → pointCoord s e' = 0) →
          |D e'| ≤ c * |fderiv ℝ (sectorFun sheets v o) p e'|) →
        |D e| ≤ c * fderiv ℝ (sectorFun sheets v o) p e) ∧
      (1 / 2 ≤ sectorFun sheets v o p → sectorFun sheets v o p ≤ 31 / 32 → ∀ r,
        (sectorFun sheets v o p - sectorFun sheets' v o p) * |pointCoord r e| ≤
          1056 * fderiv ℝ (sectorFun sheets v o) p e) := by
  classical
  obtain ⟨d, hd⟩ := hac.exists_direction o
  obtain ⟨d', hd'⟩ := hac'.exists_direction o
  set U := sectorFun sheets v o p with hU
  set V := freeWeight sheets sheets' v o p
  set S := fun r => deriv step (pointCoord r p - normalCoord r v) * exposedWeight sheets v o r p
  set S' := fun r => deriv step (pointCoord r p - normalCoord r v) * exposedWeight sheets' v o r p
  let near : Plane → Prop := fun r => |pointCoord r p - normalCoord r v| < 1 / 4
  let f : Plane → ℝ := fun r => if near r then -(d r : ℝ) else 0
  let g : Plane → ℝ := fun r => if ¬C r ∧ near r then -(d' r : ℝ) else 0
  let vec : (Plane → ℝ) → ℝ × ℝ × ℝ := fun h => (h .yz, h .xz, h .xy)
  have hvec : ∀ h r, pointCoord r (vec h) = h r := fun h r => by cases r <;> rfl
  have hderiv : ∀ r, ¬near r → deriv step (pointCoord r p - normalCoord r v) = 0 := by
    intro r hr
    rcases le_abs.1 (not_lt.1 hr) with h | h
    · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => by
        rw [step_of_ge h]; exact step_le_one s)
    · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => by
        rw [step_of_le (t := pointCoord r p - normalCoord r v) (by linarith)]; exact step_nonneg s)
  have hdir : ∀ {sh : Set Square} {d : Plane → ℤ}, IsDirection sh v o d → ∀ r,
      |(d r : ℝ)| ≤ 1 ∧ (deriv step (pointCoord r p - normalCoord r v) *
        exposedWeight sh v o r p ≠ 0 → (d r : ℝ) * d r = 1) := fun {sh d} hd r => by
    by_cases h : ∃ a, SameSector sh v o a ∧ IsExposed sh v a r
    · obtain ⟨a, ha, he⟩ := h
      rw [hd.2 a r ha he]
      cases a.side r <;> simp
    · push Not at h
      have hd0 : d r = 0 := (hd.1 r).2 h
      refine ⟨by simp [hd0], fun hS => absurd ?_ hS⟩
      simp only [exposedWeight]
      rw [sum_eq_zero fun a ha => ?_, mul_zero]
      simp only [mem_filter, mem_sector] at ha
      exact absurd ha.2 (h a ha.1)
  have hd1 := hdir hd
  have hd1' := hdir hd'
  -- the part along the old directions
  have hfS : ∀ r, -(f r * d r) * S r = S r := fun r => by
    by_cases hn : near r
    · by_cases hS : S r = 0
      · simp [hS]
      · simp only [f, if_pos hn, neg_mul, neg_neg, (hd1 r).2 hS, one_mul]
    · simp [S, hderiv r hn]
  have hf : fderiv ℝ (sectorFun sheets v o) p (vec f) = ∑ r ∈ planes, S r := by
    rw [fderiv_sectorFun_apply hd]
    exact sum_congr rfl fun r _ => by rw [hvec]; exact hfS r
  set H := ∑ r ∈ planes, S r
  have hS0 : ∀ r, 0 ≤ S r := fun r =>
    mul_nonneg monotone_step.deriv_nonneg (exposedWeight_nonneg _ _)
  have hflux : U * (1 - U) ≤ 16 * H := sectorFun_mul_one_sub_le
  have hH : 0 < H := by nlinarith [mul_pos h₀ (sub_pos.2 h₁)]
  have hffree : ∀ r, ¬IsReached sheets v o r → pointCoord r (vec f) = 0 := fun r hr => by
    rw [hvec]
    simp [f, (hd.1 r).2 fun a ha he => hr ⟨a, ha, he⟩]
  have hf' : fderiv ℝ (sectorFun sheets' v o) p (vec f) = V * H := by
    rw [fderiv_sectorFun_eq_freeWeight_mul hsub hkey hffree, hf]
  -- the part across the added faces
  set A := fderiv ℝ (sectorFun sheets' v o) p (vec g) with hAdef
  have hg : fderiv ℝ (sectorFun sheets v o) p (vec g) = 0 :=
    fderiv_sectorFun_eq_zero_of_free hac fun r hr => by
      rw [hvec]
      exact if_neg fun h => h.1 (hold r hr)
  have hA : sectorFun sheets' v o p * (U - sectorFun sheets' v o p) ≤ 16 * A := by
    refine (sectorFun_mul_sub_le hac hsub).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [hAdef, fderiv_sectorFun_apply hd']
    refine sum_le_sum fun r _ => ?_
    rw [hvec]
    by_cases hn : near r
    swap
    · simp [hderiv r hn]
    by_cases hC : C r
    · rw [show addedWeight sheets sheets' v o r p = 0 from sum_eq_zero fun a ha => by
        simp only [mem_filter, mem_sector] at ha
        exact absurd hC (hadd a r ha.1 ha.2.1 ha.2.2), mul_zero]
      simp [g, hC]
    · simp only [g, if_pos (And.intro hC hn), neg_mul, neg_neg]
      by_cases hS : S' r = 0
      · rw [show deriv step (pointCoord r p - normalCoord r v) *
          exposedWeight sheets' v o r p = 0 from hS, mul_zero]
        exact (mul_le_mul_of_nonneg_left addedWeight_le_exposedWeight
          monotone_step.deriv_nonneg).trans hS.le
      · rw [(hd1' r).2 hS, one_mul]
        exact mul_le_mul_of_nonneg_left addedWeight_le_exposedWeight monotone_step.deriv_nonneg
  have hV : sectorFun sheets' v o p = U * V := sectorFun_eq_mul_freeWeight hsub hkey
  have hV0 : 0 ≤ V := freeWeight_nonneg
  have hA0 : 0 ≤ A := by
    nlinarith [sectorFun_nonneg (sheets := sheets') (v := v) (o := o) p, hlt]
  set c := V * H / A with hc
  have hcA : V * H = c * A := by
    rcases eq_or_ne A 0 with h | h
    · have : sectorFun sheets' v o p = 0 := by
        nlinarith [sectorFun_nonneg (sheets := sheets') (v := v) (o := o) p, sub_pos.2 hlt]
      have : V = 0 := by
        rw [hV] at this
        exact (mul_eq_zero.1 this).resolve_left h₀.ne'
      simp [hc, h, this]
    · rw [hc, div_mul_cancel₀ _ h]
  have hold' : fderiv ℝ (sectorFun sheets v o) p (vec f - c • vec g) = H := by
    rw [map_sub, map_smul, hf, hg, smul_zero, sub_zero]
  refine ⟨vec f - c • vec g, fun r hr => ?_, ?_, hold' ▸ hH, fun D k hD => ?_,
    fun hU₀ hU₁ r => ?_⟩
  · have h₁ : f r = 0 := if_neg hr
    have h₂ : g r = 0 := if_neg fun h => hr h.2
    cases r <;> simp [pointCoord, vec, h₁, h₂]
  · rw [map_sub, map_smul, hf', smul_eq_mul, ← hAdef, hcA, sub_self]
  · let part : (Plane → ℝ) → Plane → ℝ × ℝ × ℝ := fun h r =>
      vec fun s => if s = r then h s else 0
    have hsplit : ∀ h, vec h = part h .xy + part h .xz + part h .yz := fun h => by
      simp [part, vec]
    have hpart : ∀ h r s, pointCoord s (part h r) = if s = r then h s else 0 := fun h r s =>
      hvec (fun s => if s = r then h s else 0) s
    have hone : ∀ h r, (h r ≠ 0 → IsReached sheets v o r ∨ ¬C r) →
        |D (part h r)| ≤ k * |fderiv ℝ (sectorFun sheets v o) p (part h r)| := fun h r hr => by
      rcases eq_or_ne (h r) 0 with h0 | h0
      · rw [show part h r = 0 from by
          cases r <;> simp [part, vec, h0]]
        simp
      · exact hD r (hr h0) _ fun s hs => (hpart h r s).trans (if_neg hs)
    have hpf : ∀ r, fderiv ℝ (sectorFun sheets v o) p (part f r) = S r := fun r => by
      rw [fderiv_sectorFun_apply hd, sum_eq_single r (fun s _ hs => ?_)
        (fun h => absurd (mem_planes r) h)]
      · rw [hpart, if_pos rfl]; exact hfS r
      · rw [hpart, if_neg hs]; simp
    have hDg : D (vec g) = 0 := by
      have h0 : ∀ r, D (part g r) = 0 := fun r =>
        abs_nonpos_iff.1 <| (hone g r fun h =>
          .inr fun hC => h (if_neg fun h' => h'.1 hC)).trans <| le_of_eq <| by
        rw [fderiv_sectorFun_eq_zero_of_free hac fun s hs => ?_, abs_zero, mul_zero]
        rw [hpart]
        split_ifs
        · exact if_neg fun h => h.1 (hold s hs)
        · rfl
      rw [hsplit g, map_add, map_add, h0, h0, h0, add_zero, add_zero]
    rw [hold', map_sub, map_smul, hDg, smul_zero, sub_zero, hsplit f, map_add, map_add]
    have hsum : H = S .xy + S .xz + S .yz := by
      simp [H, planes]; ring
    have e : ∀ r, |D (part f r)| ≤ k * S r := fun r => by
      refine (hone f r fun h => .inl ?_).trans_eq ?_
      · by_contra hr
        exact h (by simpa [hvec] using hffree r hr)
      rw [hpf, abs_of_nonneg (hS0 r)]
    rw [hsum, mul_add, mul_add]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (e _) (e _)) (e _))
  · rw [hold']
    have hfr : |f r| ≤ 1 := by
      simp only [f]; split_ifs
      · rw [abs_neg]; exact (hd1 r).1
      · simp
    have hgr : |g r| ≤ 1 := by
      simp only [g]; split_ifs
      · rw [abs_neg]; exact (hd1' r).1
      · simp
    have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hV0 hH.le) hA0
    have hbig : 1 ≤ 1024 * H := by nlinarith
    have hcloss : c * (U - sectorFun sheets' v o p) ≤ 32 * H := by
      rcases eq_or_ne A 0 with h | h
      · rw [hc, h, div_zero, zero_mul]; positivity
      · rw [hc, div_mul_eq_mul_div, div_le_iff₀ (hA0.lt_of_ne' h)]
        have hVA : V * (U - sectorFun sheets' v o p) ≤ 32 * A := by
          nlinarith [mul_le_mul_of_nonneg_left hU₀ (mul_nonneg hV0 (sub_pos.2 hlt).le)]
        nlinarith [mul_le_mul_of_nonneg_left hVA hH.le]
    have hle1 : U - sectorFun sheets' v o p ≤ 1 := by
      linarith [sectorFun_nonneg (sheets := sheets') (v := v) (o := o) p]
    have hcoord : |pointCoord r (vec f - c • vec g)| ≤ 1 + c := by
      rw [show pointCoord r (vec f - c • vec g) = f r - c * g r by
        cases r <;> simp [pointCoord, vec]]
      calc |f r - c * g r| ≤ |f r| + |c * g r| := abs_sub _ _
        _ ≤ 1 + c := by
            rw [abs_mul, abs_of_nonneg hc0]
            nlinarith
    calc (U - sectorFun sheets' v o p) * |pointCoord r (vec f - c • vec g)|
        ≤ (U - sectorFun sheets' v o p) * (1 + c) :=
          mul_le_mul_of_nonneg_left hcoord (sub_pos.2 hlt).le
      _ ≤ 1056 * H := by nlinarith

end FloerLinks.Lattice
