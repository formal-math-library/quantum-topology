/-
Discs near a row of discs as linear problems that are chained.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedRow

/-!
# Linear problems near a row

The linear problem of a disc near a row of discs is near those of the discs of the row.  Its
unknowns are motions of the domain, cut off about the punctures of the discs of the row.

## Main result

* `KnotContact.IsNearRow.exists_isChained`

Role: lemma.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {m K : ℕ} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν}
  {N : Phase → Phase} {W : Fin (m + 1) → RowDisc ν} {r : Fin (m + 1) → Vec}
  {r' : ∀ i, Fin (W i).arity → Vec} {C₀ : Fin (m + 1) → EndOperator}
  {C : ∀ i, Fin (W i).arity → EndOperator} {σ : Fin (m + 1) → ℤˣ}
  {T : Target} {s : Fin K → Σ i, Fin (W i).arity} {F : FramedTarget} {x : ℕ → Fin K → ℝ}
  {u : ℕ → ℂ → Phase} {μ y t : ℕ → Fin (m + 1) → ℝ} {w : ℕ → Fin m → ℝ}
  {b : ℕ → ∀ i, Fin (W i).arity → ℝ} {α : ν → ℝ} {ρ : ℝ}

namespace IsNearRow

variable (hu : IsNearRow T L R V W s F x u μ y t w b)

include hu

/-- The places of the punctures tend to the punctures of the discs. -/
theorem tendsto_point (i) (a) :
    Tendsto (fun n => (b n i a - y n i) / t n i) atTop (𝓝 ((W i).disc.point a)) := by
  obtain ⟨_, h1, _⟩ := (hu.level i).exists_tendstoDisc
  exact h1.tendsto_point a

theorem scale_pos (n i) : 0 < t n i := ((hu.level i).pos n).1

/-- Bounded sets away from the last puncture are in the region of the level. -/
theorem eventually_mem_region (hpos : ∀ i : Fin m, 0 < (W i.castSucc).arity) (hρ : 0 < ρ) (M : ℝ)
    (i : Fin (m + 1)) : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ M → (∀ a, ρ ≤ ‖z - (W i).disc.point a‖) →
      (∀ j, Fin.succ j = i → t n i * ‖z‖ ≤ w n j) ∧
        ∀ j, Fin.castSucc j = i → w n j ≤ ‖y n i + t n i * z - y n j.succ‖ := by
  have h1 : ∀ᶠ n in atTop, ∀ j, Fin.succ j = i → t n i * |M| ≤ w n j := by
    refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
    subst hj
    have h2 := (hu.tendsto_radius j).1.mul_const |M|
    rw [zero_mul] at h2
    filter_upwards [h2.eventually_le_const one_pos] with n hn
    rwa [div_mul_eq_mul_div, div_le_one (hu.radius_pos n j)] at hn
  have h2 : ∀ᶠ n in atTop, ∀ j, Fin.castSucc j = i → ∀ z : ℂ,
      (∀ a, ρ ≤ ‖z - (W i).disc.point a‖) → w n j ≤ ‖y n i + t n i * z - y n j.succ‖ := by
    refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
    subst hj
    obtain ⟨a, ha⟩ : ∃ a : Fin (W j.castSucc).arity, (a : ℕ) + 1 = (W j.castSucc).arity :=
      ⟨⟨_, Nat.sub_one_lt (hpos j).ne'⟩, Nat.sub_add_cancel (hpos j)⟩
    have h3 := ((hu.tendsto_point j.castSucc a).sub_const ((W j.castSucc).disc.point a)).abs
    rw [sub_self, abs_zero] at h3
    filter_upwards [h3.eventually_le_const (half_pos hρ),
      (hu.tendsto_radius j).2.eventually_le_const (half_pos hρ)] with n h3 h4 z hz
    have ht := hu.scale_pos n j.castSucc
    rw [hu.eq_centre n j a ha] at h3
    have h5 : (y n j.castSucc + t n j.castSucc * z - y n j.succ : ℂ) =
        t n j.castSucc * (z - ((y n j.succ - y n j.castSucc) / t n j.castSucc : ℝ)) := by
      have := Complex.ofReal_ne_zero.2 ht.ne'
      push_cast
      field_simp
      ring
    rw [h5, norm_mul, Complex.norm_of_nonneg ht.le]
    have h6 := norm_sub_le_norm_sub_add_norm_sub z
      ((y n j.succ - y n j.castSucc) / t n j.castSucc : ℝ) ((W j.castSucc).disc.point a)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h6
    rw [div_le_iff₀ ht] at h4
    have h7 := hz a
    nlinarith
  filter_upwards [h1, h2] with n h1 h2 z hz hz'
  exact ⟨fun j hj => (mul_le_mul_of_nonneg_left (hz.trans (le_abs_self M))
    (hu.scale_pos n i).le).trans (h1 j hj), fun j hj => h2 j hj z hz'⟩

/-- **Discs near a row are chained** from its discs, with motions of the domain as unknowns. -/
theorem exists_isChained (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ) (hF : F.IsComplex)
    (hα : ∀ i, α i ≠ 0)
    (hw : ∀ i, (W i).target.translationField (W i).disc.point (W i).disc.map ≠ 0) (hρ : 0 < ρ)
    (hρW : ∀ i a a', a ≠ a' → 4 * ρ < |(W i).disc.point a - (W i).disc.point a'|)
    (hs : ∀ l l', l < l' → (s l).1 < (s l').1 ∨ (s l).1 = (s l').1 ∧ ((s l).2 : ℕ) < (s l').2)
    (hs' : range s = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < (W x.1).arity}) :
    ∃ t₀ > 0, ∀ t₁ ∈ Ioo 0 t₀, ∀ η > 0, ∀ᶠ n in atTop,
      (rowChain hs hs' α ρ r).IsChained (fun i => (W i).disc.marks) t₁ η (y n) (t n) (w n) (b n)
        (x n) (F.boundaryFrame (u n)) (F.potential (u n))
        fun i a => dbarOperator (x n) (F.potential (u n))
          (F.rowMotion W α ρ (y n) (t n) (b n) (x n) (u n) ⟨i, a.divNat⟩ a.modNat) := by
  have hmarks (i) : ((W i).target.problem (W i).disc.point (W i).disc.map (r i)).IsMarkedBy
      (W i).disc.marks := ⟨(W i).disc.isMarking, fun a => (W i).disc.ofReal_mem_marks.trans
        (exists_congr fun i => eq_comm)⟩
  choose M hM using fun i => (h.isEndDisc i).2.exists_isBoundedMap h.isSetting (h.isEndDisc i).1
  have hbounded (n) := (hu.isEndDisc n).isBoundedCurve
  have hdisc (n) := (hu.isEndDisc n).isDisc_self (hu.strictMono n) hu.acs_eq
  choose t' ht' hnear using fun i => (hu.level i).eventually_isNearOn hF (h.isTame i).1
    h.isSetting.isFamily h.isSetting.isLagrangianCone hu.acs_eq hbounded (h.isEndDisc i).1
    (h.isSigned i).2.acs_eq (h.isSpread i).2.injective (h.isEndDisc i).2.isBoundedCurve (hmarks i)
    (hM i)
  obtain ⟨R', hR'⟩ := Finite.exists_le fun z : Σ i, Fin (W i).arity => |(W z.1).disc.point z.2|
  have himage (i a ε) {η : ℝ} (hη : 0 < η) := (hu.level i).eventually_isNearImage_cutMotion hF
    (h.isTame i).1 h.isSetting.isFamily h.isSetting.isLagrangianCone hu.acs_eq hbounded
    (h.isEndDisc i).1 (h.isSigned i).2.acs_eq (h.isSpread i).2.injective
    (h.isEndDisc i).2.isBoundedCurve (hmarks i) (hM i) hdisc
    ((h.isEndDisc i).2.isDisc_self (h.isSpread i).2 (h.isSigned i).2.acs_eq) (hw i) (i := a) hρ
    (fun a' ha' => by linarith [hρW i a' a ha']) (by
      filter_upwards [hu.eventually_mem_region h.pos hρ (R' + 2 * ρ) i] with n hn z hz
      refine hn z ?_ fun a' => ?_
      · have h1 := norm_le_norm_sub_add z ((W i).disc.point a : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        linarith [hz.2, hR' ⟨i, a⟩]
      · by_cases ha : a' = a
        · exact ha ▸ hz.1
        · have h1 := norm_sub_le_norm_sub_add_norm_sub ((W i).disc.point a : ℂ) z
            ((W i).disc.point a')
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev _ z] at h1
          linarith [hρW i a a' (Ne.symm ha), hz.2])
    (y := fun n => b n i a) (hu.tendsto_point i a)
    (κ := fun o => α (o.elim (W i).top (W i).ends)) (hα _) ε hη
  obtain ⟨t₀, ht₀', ht₀⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsGT (ht' i)).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨t₀, ht₀, fun τ hτ η hη => ?_⟩
  filter_upwards [eventually_all.2 fun i => hnear i τ ⟨hτ.1, hτ.2.trans (ht₀' i).2⟩ η hη,
    eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 fun ε => himage i a ε hη,
    eventually_all.2 fun j => (hu.tendsto_radius j).1.eventually_le_const hη,
    eventually_all.2 fun j => (hu.tendsto_radius j).2.eventually_le_const hη] with n h1 h2 h3 h4
  exact
    { strictMono := hu.strictMono n
      pos := hu.scale_pos n
      zero := hu.zero n
      lam_le := fun j => (div_le_iff₀ (hu.radius_pos n j)).1 (h3 j)
      radius_le := fun j => (div_le_iff₀ (hu.scale_pos n _)).1 (h4 j)
      eq_puncture := hu.eq_puncture n
      eq_centre := hu.eq_centre n
      isNearOn := fun i => ⟨(h1 i).1.abs_sub_le, (h1 i).1.away, (h1 i).1.near⟩
      image := fun i a => by
        have h5 := h2 i a.divNat a.modNat
        rwa [show finProdFinEquiv (a.divNat, a.modNat) = a from finProdFinEquiv.apply_symm_apply a]
          at h5 }

end IsNearRow

end KnotContact

end
