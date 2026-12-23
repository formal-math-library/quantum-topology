/-
Turning a cobordism slab by slab.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.LevelLink
import Canon.Lemmas.Lasagna.GlTwo.Natural.Slab

/-!
# A cobordism in tilted position and a rotation

A cobordism all whose slices are thin and whose irregular levels are few is cut into slabs, each
with a path from the point carried to the pole that misses it.  So the rotation commutes with the
map of the cobordism.

## Main results

* `Lasagna.GlTwo.SphereTheory.act_turn`: the rotation commutes with a tilted cobordism.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

open LevelFamily

variable {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2} {a : S3}

/-- The image of a level link is a level link of the turned family. -/
theorem isLevelLink_turnedFamily (hmiss : ∀ p ∈ S.carrier, Knot.stereoInv p.1 ≠ a) {c : ℝ}
    {K K₁ : SpaceLink} (hK : (ofCobordism S).IsLevelLink c K)
    (hK₁ : RoundLink.IsImage (Pole.sphereTurn a) K.round K₁.round) :
    (turnedFamily S a hmiss).IsLevelLink (1, c) K₁ := by
  have hs : ∀ y ∈ K.2.carrier, ((1 : ℝ), y) ∈ (turnMotion a).source := fun y hy =>
    mem_source_turnMotion.2 (hmiss (y, c) ((Set.ext_iff.1 hK.1 y).1 hy))
  exact isLevelLink_moved_of_isImage (mem_univ _) (mem_univ _) hK
    (fun y hy => Motion.stereoInv_ofDiffeos (hs y hy)) hK₁
    fun y hy => Motion.spaceDet_ofDiffeos_pos (Pole.preserves_sphereTurn a) (hs y hy)

/-- A link of a level that misses `a` has an image in space under the rotation. -/
theorem exists_turned_image (hmiss : ∀ p ∈ S.carrier, Knot.stereoInv p.1 ≠ a) {c : ℝ}
    {K : SpaceLink} (hK : (ofCobordism S).IsLevelLink c K) :
    ∃ K₁ : SpaceLink, RoundLink.IsImage (Pole.sphereTurn a) K.round K₁.round := by
  obtain ⟨K₁, hK₁, -⟩ := exists_image (Pole.sphereTurn a) K fun i t => by
    rw [spherePole_eq_pole, ne_eq, Pole.sphereTurn_eq_pole_iff]
    exact hmiss (K.2 i t, c) ((Set.ext_iff.1 hK.1 _).1 (mem_iUnion.2 ⟨i, t, rfl⟩))
  exact ⟨K₁, hK₁⟩

/-- The derivative of a concatenation in its two halves. -/
theorem deriv_pathJoin {W : LevelFamily ℝ} {γ γ' : ℝ → ℝ} (hγ : W.IsTransversal γ)
    (hγ' : W.IsTransversal γ') (h : γ 1 = γ' 0) (t : ℝ) :
    (t ≤ 1 / 2 → deriv (pathJoin γ γ') t = 2 * deriv γ (2 * t - 0)) ∧
      (1 / 2 ≤ t → deriv (pathJoin γ γ') t = 2 * deriv γ' (2 * t - 1)) := by
  have key : ∀ {δ : ℝ → ℝ} {c : ℝ}, W.IsTransversal δ →
      (∀ᶠ s in 𝓝 t, pathJoin γ γ' s = δ (2 * s - c)) →
        deriv (pathJoin γ γ') t = 2 * deriv δ (2 * t - c) := fun {δ c} hδ he => by
    rw [EventuallyEq.deriv_eq he]
    refine (((hδ.1.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id' t).const_mul 2).sub_const c)).deriv).trans ?_
    ring
  exact ⟨fun ht => key hγ ((eventually_pathJoin hγ hγ' h t).1 ht),
    fun ht => key hγ' ((eventually_pathJoin hγ hγ' h t).2 ht)⟩

theorem eq_of_deriv_segmentProfile_eq_zero {c d t : ℝ} (hcd : c < d)
    (h : deriv (segmentProfile c d) t = 0) :
    (t ≤ 1 / 8 ∧ segmentProfile c d t = c) ∨ (7 / 8 ≤ t ∧ segmentProfile c d t = d) := by
  rw [deriv_segmentProfile, mul_eq_zero, or_iff_left (sub_ne_zero.2 hcd.ne')] at h
  rcases le_or_gt t (1 / 8) with h1 | h1
  · exact Or.inl ⟨h1, by simp [segmentProfile, restProfile_of_le h1]⟩
  rcases le_or_gt (7 / 8) t with h2 | h2
  · exact Or.inr ⟨h2, by simp [segmentProfile, restProfile_of_ge h2]⟩
  exact absurd h (deriv_restProfile_pos h1 h2).ne'

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)

/-- **A rotation commutes with a cobordism in tilted position.** -/
theorem SphereTheory.act_turn (hmiss : ∀ p ∈ S.carrier, Knot.stereoInv p.1 ≠ a) {n : ℕ}
    {c : ℕ → ℝ} (hn : 0 < n) (hc0 : c 0 = 0) (hcn : c n = 1) (hmono : ∀ j < n, c j < c (j + 1))
    (hreg : ∀ j, 0 < j → j < n → Pole.IsRegularLevel S (c j))
    (hpath : ∀ j < n, ∃ γ : ℝ → S3, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ (∀ s ≤ 0, γ s = a) ∧
      (∀ s, 1 ≤ s → γ s = Pole.pole) ∧
      ∀ s x t, (x, t) ∈ S.carrier → t ∈ Icc (c j) (c (j + 1)) → γ s ≠ Knot.stereoInv x)
    {τ : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ1 : τ 1 = 1) (hτd : ∀ t, 0 ≤ deriv τ t)
    (hτs : ∀ t, deriv τ t ≠ 0 ∨ (t < 1 / 2 ∧ τ t = 0) ∨ (1 / 2 < t ∧ τ t = 1))
    (hτ : (ofCobordism S).IsTransversal τ) (hS : (ofCobordism S).IsPathCobordism τ S)
    {L₁ M₁ : SpaceLink} (hL : RoundLink.IsImage (Pole.sphereTurn a) L.round L₁.round)
    (hM : RoundLink.IsImage (Pole.sphereTurn a) M.round M₁.round)
    {S₁ : Knot.LinkCobordism L₁.2 M₁.2}
    (hS₁ : (turnedFamily S a hmiss).IsPathCobordism (fun t => (1, τ t)) S₁)
    (h : ℤ) (x : A.space L h) :
    A.map S₁ h (B.act _ (Pole.preserves_sphereTurn a) L L₁ hL h x) =
      B.act _ (Pole.preserves_sphereTurn a) M M₁ hM h (A.map S h x) := by
  set W := ofCobordism S
  set T := turnedFamily S a hmiss
  have hR : ∀ j ≤ n, W.IsRegular (c j) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [hc0, ← hτ0]; exact hτ.isRegular_ends.1
    rcases hj.eq_or_lt with rfl | hlt
    · rw [hcn, ← hτ1]; exact hτ.isRegular_ends.2
    · exact isRegular_ofCobordism S (hreg j h0 hlt)
  have hlt0 : ∀ j, 0 < j → j ≤ n → c 0 < c j := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact hmono 0 (by omega)
      · exact (ih h0 (by omega)).trans (hmono j (by omega))
  have hT : ∀ ρ : ℝ → ℝ, W.IsTransversal ρ → T.IsTransversal fun t => ((1 : ℝ), ρ t) :=
    fun ρ hρ => isTransversal_moved_const hρ (mem_univ _)
  have hL0 : W.IsLevelLink (c 0) L := by rw [hc0, ← hτ0]; exact hS.isLevelLink_zero hτ
  have hM1 : W.IsLevelLink (c n) M := by rw [hcn, ← hτ1]; exact hS.isLevelLink_one hτ
  suffices key : ∀ j, 0 < j → j ≤ n → ∀ (K K₁ : SpaceLink), W.IsLevelLink (c j) K →
      ∀ (hK₁ : RoundLink.IsImage (Pole.sphereTurn a) K.round K₁.round)
        (P : Knot.LinkCobordism L.2 K.2) (P₁ : Knot.LinkCobordism L₁.2 K₁.2),
        W.IsPathCobordism (segmentProfile (c 0) (c j)) P →
        T.IsPathCobordism (fun t => (1, segmentProfile (c 0) (c j) t)) P₁ →
        ∀ y, A.map P₁ h (B.act _ (Pole.preserves_sphereTurn a) L L₁ hL h y) =
          B.act _ (Pole.preserves_sphereTurn a) K K₁ hK₁ h (A.map P h y) by
    have hσ := isTransversal_segmentProfile (hlt0 n hn le_rfl) (hR 0 n.zero_le) (hR n le_rfl)
    obtain ⟨P, hP⟩ := exists_pathCobordism hσ (L := L) (M := M) (by simpa using hL0)
      (by simpa using hM1)
    obtain ⟨P₁, hP₁⟩ := exists_pathCobordism (hT _ hσ) (L := L₁) (M := M₁)
      (by rw [segmentProfile_zero]; exact isLevelLink_turnedFamily hmiss hL0 hL)
      (by rw [segmentProfile_one]; exact isLevelLink_turnedFamily hmiss hM1 hM)
    have hz : ∀ t, deriv τ t = 0 → deriv (segmentProfile (c 0) (c n)) t = 0 →
        τ t = segmentProfile (c 0) (c n) t := by
      intro t h1 h2
      rcases eq_of_deriv_segmentProfile_eq_zero (hlt0 n hn le_rfl) h2 with ⟨ht, e⟩ | ⟨ht, e⟩ <;>
        rcases (hτs t).resolve_left (not_not.2 h1) with ⟨ht', e'⟩ | ⟨ht', e'⟩
      · rw [e, e', hc0]
      · linarith
      · linarith
      · rw [e, e', hcn]
    have e0 : segmentProfile (c 0) (c n) 0 = τ 0 := by rw [segmentProfile_zero, hc0, hτ0]
    have e1 : segmentProfile (c 0) (c n) 1 = τ 1 := by rw [segmentProfile_one, hcn, hτ1]
    have hd' := deriv_segmentProfile_nonneg (hlt0 n hn le_rfl).le
    rw [congrFun (A.map_eq_of_profiles (W' := W) (f := id) contDiff_id (fun _ hρ => hρ) hτ hσ
      convex_univ e0 e1 hτd hd' hz hS hP) h,
      congrFun (A.map_eq_of_profiles (W' := T) (f := fun t => ((1 : ℝ), t))
      (contDiff_const.prodMk contDiff_id) hT hτ hσ convex_univ e0 e1 hτd hd' hz hS₁ hP₁) h]
    exact key n hn le_rfl M M₁ hM1 hM P P₁ hP hP₁ x
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj K K₁ hK hK₁ P P₁ hP hP₁ y
    have hj' : j < n := by omega
    obtain ⟨γ, hγ, hγ0, hγ1, hav⟩ := hpath j hj'
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact B.act_slab hmiss (hmono 0 hj') (hR 0 n.zero_le) (hR 1 hj) hγ hγ0 hγ1 hav hL0 hK hL hK₁
        hP hP₁ h y
    obtain ⟨J, hJ⟩ := exists_isLevelLink (hR j hj'.le)
    obtain ⟨J₁, hJ₁⟩ := exists_turned_image hmiss hJ
    have hσ₁ := isTransversal_segmentProfile (hlt0 j h0 hj'.le) (hR 0 n.zero_le) (hR j hj'.le)
    have hσ₂ := isTransversal_segmentProfile (hmono j hj') (hR j hj'.le) (hR (j + 1) hj)
    have hσ := isTransversal_segmentProfile (hlt0 (j + 1) j.succ_pos hj) (hR 0 n.zero_le)
      (hR (j + 1) hj)
    obtain ⟨P', hP'⟩ := exists_pathCobordism hσ₁ (L := L) (M := J) (by simpa using hL0)
      (by simpa using hJ)
    obtain ⟨Q, hQ⟩ := exists_pathCobordism hσ₂ (L := J) (M := K) (by simpa using hJ)
      (by simpa using hK)
    obtain ⟨P₁', hP₁'⟩ := exists_pathCobordism (hT _ hσ₁) (L := L₁) (M := J₁)
      (by rw [segmentProfile_zero]; exact isLevelLink_turnedFamily hmiss hL0 hL)
      (by rw [segmentProfile_one]; exact isLevelLink_turnedFamily hmiss hJ hJ₁)
    obtain ⟨Q₁, hQ₁⟩ := exists_pathCobordism (hT _ hσ₂) (L := J₁) (M := K₁)
      (by rw [segmentProfile_zero]; exact isLevelLink_turnedFamily hmiss hJ hJ₁)
      (by rw [segmentProfile_one]; exact isLevelLink_turnedFamily hmiss hK hK₁)
    set σ₁ := segmentProfile (c 0) (c j) with hσ₁e
    set σ₂ := segmentProfile (c j) (c (j + 1)) with hσ₂e
    set σ := segmentProfile (c 0) (c (j + 1)) with hσe
    have he : σ₁ 1 = σ₂ 0 := by simp [σ₁, σ₂]
    have hjoin := hσ₁.join hσ₂ he
    have hd : ∀ t, 0 ≤ deriv (pathJoin σ₁ σ₂) t := fun t => by
      rcases le_total t (1 / 2) with ht | ht
      · rw [(deriv_pathJoin hσ₁ hσ₂ he t).1 ht]
        exact mul_nonneg two_pos.le (deriv_segmentProfile_nonneg (hlt0 j h0 hj'.le).le _)
      · rw [(deriv_pathJoin hσ₁ hσ₂ he t).2 ht]
        exact mul_nonneg two_pos.le (deriv_segmentProfile_nonneg (hmono j hj').le _)
    have hz : ∀ t, deriv (pathJoin σ₁ σ₂) t = 0 → deriv σ t = 0 → pathJoin σ₁ σ₂ t = σ t := by
      intro t h1 h2
      rcases eq_of_deriv_segmentProfile_eq_zero (hlt0 (j + 1) j.succ_pos hj) h2 with
        ⟨ht, e⟩ | ⟨ht, e⟩
      · rw [(deriv_pathJoin hσ₁ hσ₂ he t).1 (by linarith), mul_eq_zero, or_iff_right two_ne_zero]
          at h1
        rcases eq_of_deriv_segmentProfile_eq_zero (hlt0 j h0 hj'.le) h1 with ⟨-, e'⟩ | ⟨h8, -⟩
        · simp only [pathJoin, if_pos (show t ≤ 1 / 2 by linarith)]
          exact e'.trans e.symm
        · linarith
      · rw [(deriv_pathJoin hσ₁ hσ₂ he t).2 (by linarith), mul_eq_zero, or_iff_right two_ne_zero]
          at h1
        rcases eq_of_deriv_segmentProfile_eq_zero (hmono j hj') h1 with ⟨h8, -⟩ | ⟨-, e'⟩
        · linarith
        · simp only [pathJoin, if_neg (show ¬ t ≤ 1 / 2 by linarith)]
          exact e'.trans e.symm
    have e0 : σ 0 = pathJoin σ₁ σ₂ 0 := by simp [σ, σ₁, pathJoin_zero]
    have e1 : σ 1 = pathJoin σ₁ σ₂ 1 := by simp [σ, σ₂, pathJoin_one]
    have hd' := deriv_segmentProfile_nonneg (hlt0 (j + 1) j.succ_pos hj).le
    have hfun : (fun t => ((1 : ℝ), pathJoin σ₁ σ₂ t)) =
        pathJoin (fun t => ((1 : ℝ), σ₁ t)) fun t => ((1 : ℝ), σ₂ t) := funext fun t => by
      unfold pathJoin
      split_ifs <;> rfl
    have hst₁ : T.IsPathCobordism (fun t => ((1 : ℝ), pathJoin σ₁ σ₂ t)) (P₁'.stack Q₁) := by
      rw [hfun]
      exact hP₁'.stack hQ₁ (hT _ hσ₁) (hT _ hσ₂) (by simp [he])
    rw [← congrFun (A.map_eq_of_profiles (W' := W) (f := id) contDiff_id (fun _ hρ => hρ) hjoin hσ
      convex_univ e0 e1 hd hd' hz (hP'.stack hQ hσ₁ hσ₂ he) hP) h,
      ← congrFun (A.map_eq_of_profiles (W' := T) (f := fun t => ((1 : ℝ), t))
      (contDiff_const.prodMk contDiff_id) hT hjoin hσ convex_univ e0 e1 hd hd' hz hst₁ hP₁) h,
      A.map_stack', A.map_stack', LinearMap.comp_apply, LinearMap.comp_apply,
      ih h0 hj'.le J J₁ hJ hJ₁ P' P₁' hP' hP₁' y,
      B.act_slab hmiss (hmono j hj') (hR j hj'.le) (hR (j + 1) hj) hγ hγ0 hγ1 hav hJ hK hJ₁ hK₁
        hQ hQ₁ h]

end Lasagna.GlTwo

end
