import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.PuncturedSphere
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting

/-!
# Discs with holes and punctured spheres

`Canon.discWithHoles g`, from which the standard handlebody of genus `g` is made, and
`ModularFunctor.puncturedSphere (g + 1)`, the standard sphere with `g + 1` punctures, are both a
closed disc of the plane without `g` open discs. Their radii and centres differ, so they are not
equal as sets; a homeomorphism of the plane carries the one onto the other.

## Main results

* `exists_homeomorph_image_puncturedSphere`: the homeomorphism of the plane.
* `nonempty_puncturedSphere_homeomorph_discWithHoles`: the two surfaces are homeomorphic.
* `conj_mem_puncturedSphere_iff`: the standard punctured sphere is symmetric in the real axis, so
  the homeomorphism of the plane can be chosen to preserve or to reverse the orientation.
-/

open Metric Set Bridge.HolesHomeomorph
open scoped ComplexConjugate

namespace Published3.Links.PuncturedSphere

/-- A homeomorphism of the plane which is the identity on the disc of radius `r` about `c` and
carries every disc of large radius about `c` to the disc of the same radius about the origin. -/
private theorem exists_slide (c : ℂ) (r : ℝ) {W : ℝ} (hW : ‖c‖ < W) :
    ∃ S : ℂ ≃ₜ ℂ, (∀ z, ‖z - c‖ ≤ r → S z = z) ∧
      ∀ z R, r + W ≤ R → (‖S z‖ ≤ R ↔ ‖z - c‖ ≤ R) := by
  have hW0 : 0 < W := (norm_nonneg c).trans_lt hW
  let τ : ℂ → ℝ := fun z => max 0 (min 1 ((‖z - c‖ - r) / W))
  have hτ : ∀ z w, |τ z - τ w| ≤ ‖z - w‖ / W := fun z w => by
    have h1 : ∀ x y : ℝ, |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := fun x y => by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
    refine (h1 _ _).trans ?_
    rw [div_sub_div_same, sub_sub_sub_cancel_right, abs_div, abs_of_pos hW0]
    gcongr
    have h2 := abs_norm_sub_norm_le (z - c) (w - c)
    rwa [sub_sub_sub_cancel_right] at h2
  have hc (z w : ℂ) : ‖((τ z : ℂ) - τ w) * c‖ ≤ ‖c‖ / W * ‖z - w‖ := by
    rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |τ z - τ w| * ‖c‖ ≤ ‖z - w‖ / W * ‖c‖ := by gcongr; exact hτ z w
      _ = ‖c‖ / W * ‖z - w‖ := by ring
  have hK : ‖c‖ / W < 1 := (div_lt_one hW0).2 hW
  have happ : ApproximatesLinearOn (fun z => z - τ z * c)
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ ⟨‖c‖ / W, by positivity⟩ := by
    intro z _ w _
    refine le_trans (le_of_eq ?_) (hc z w)
    rw [← norm_neg]
    congr 1
    simp
    ring
  refine ⟨happ.toHomeomorph _ (Or.inr ?_), fun z hz => ?_, fun z R hR => ?_⟩
  · have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
      ContinuousLinearMap.nnnorm_id
    rw [h1, inv_one]
    exact hK
  · have h0 : τ z = 0 := max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hW0.le))
    change z - τ z * c = z
    rw [h0, Complex.ofReal_zero, zero_mul, sub_zero]
  · change ‖z - τ z * c‖ ≤ R ↔ _
    have ht1 : τ z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rcases ht1.eq_or_lt with h1 | h1
    · rw [h1, Complex.ofReal_one, one_mul]
    have hlt : (‖z - c‖ - r) / W < 1 :=
      (min_lt_iff.1 ((le_max_right _ _).trans_lt h1)).resolve_left (lt_irrefl _)
    have hle : (‖z - c‖ - r) / W ≤ τ z := (min_eq_right hlt.le).ge.trans (le_max_right _ _)
    rw [div_lt_one hW0] at hlt
    rw [div_le_iff₀ hW0] at hle
    refine iff_of_true ?_ (by linarith)
    calc ‖z - τ z * c‖ = ‖(z - c) + ((1 - τ z : ℝ) : ℂ) * c‖ := by push_cast; ring_nf
      _ ≤ ‖z - c‖ + (1 - τ z) * ‖c‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht1)]
      _ ≤ ‖z - c‖ + (1 - τ z) * W := by gcongr
      _ ≤ R := by linarith

/-- A radial map that keeps its first corner fixes the disc within this corner. -/
private theorem radial_eq_self_of_le {a b b' : ℝ} (ha : 0 < a) (hab : a < b) (hab' : a < b')
    {c z : ℂ} (h : ‖z - c‖ ≤ a) : radial a a b b' c z = z := by
  rw [radial, (factor_mul_cases ha hab hab').2 h, div_self ha.ne', Complex.ofReal_one, one_mul,
    add_sub_cancel]

/-- A homeomorphism of the plane that carries the disc of radius `ρ` about `c` onto the disc of
radius `R` about the origin and fixes the points which lie well inside both discs. -/
private theorem exists_outer (c : ℂ) {r r₀ ρ R : ℝ} (hr : 0 < r) (hρ : r < ρ) (hr₀ : 0 < r₀)
    (hR : r₀ < R) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, ‖z - c‖ ≤ r → ‖z‖ ≤ r₀ → T z = z) ∧
      ∀ z, ‖T z‖ ≤ R ↔ ‖z - c‖ ≤ ρ := by
  obtain ⟨S, hS, hS'⟩ := exists_slide c r (lt_add_one ‖c‖)
  obtain ⟨M, hM⟩ : ∃ M, M = max (r + (‖c‖ + 1)) (r₀ + 1) := ⟨_, rfl⟩
  have hM1 : r + (‖c‖ + 1) ≤ M := hM ▸ le_max_left _ _
  have hM2 : r₀ + 1 ≤ M := hM ▸ le_max_right _ _
  have hrM : r < M := by linarith [norm_nonneg c]
  have hr₀M : r₀ < M := by linarith
  refine ⟨((radialHomeomorph hr hr hρ hrM c).trans S).trans
    (radialHomeomorph hr₀ hr₀ hr₀M hR 0), fun z h h₀ => ?_, fun z => ?_⟩
  · change radial r₀ r₀ M R 0 (S (radial r r ρ M c z)) = z
    rw [radial_eq_self_of_le hr hρ hrM h, hS z h,
      radial_eq_self_of_le hr₀ hr₀M hR (by rwa [sub_zero])]
  · change ‖radial r₀ r₀ M R 0 (S (radial r r ρ M c z))‖ ≤ R ↔ _
    rw [← norm_radial_le_iff hr hr hρ hrM c z, ← hS' _ _ hM1]
    simpa using norm_radial_le_iff hr₀ hr₀ hr₀M hR 0 (S (radial r r ρ M c z))

/-- The inflation of the holes respects them. -/
private theorem one_le_norm_inflate_iff {g : ℕ} (z : ℂ) (i : Fin g) :
    1 ≤ ‖inflate g (3 / 4) 1 z - centre i‖ ↔ 3 / 4 ≤ ‖z - centre i‖ := by
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  by_cases h : ∃ j : Fin g, ‖z - centre j‖ < 5 / 4
  · obtain ⟨j, hj⟩ := h
    rw [inflate_eq_radial h34 (by norm_num) (by norm_num) j hj.le]
    rcases eq_or_ne j i with rfl | hne
    · exact le_norm_radial_iff h34 one_pos (by norm_num) (by norm_num) _ _
    · have h1 := three_le_norm_centre_sub (fun e => hne (Fin.ext e))
      have h2 := (norm_radial_le_iff h34 one_pos (by norm_num : (3 / 4 : ℝ) < 5 / 4)
        (by norm_num : (1 : ℝ) < 5 / 4) (centre j) z).2 hj.le
      have h3 := norm_sub_le_norm_sub_add_norm_sub (centre j)
        (radial (3 / 4) 1 (5 / 4) (5 / 4) (centre j) z) (centre i)
      have h4 := norm_sub_le_norm_sub_add_norm_sub (centre j) z (centre i)
      rw [norm_sub_rev (centre j) (radial _ _ _ _ _ _)] at h3
      rw [norm_sub_rev (centre j) z] at h4
      exact iff_of_true (by linarith) (by linarith)
  · push Not at h
    rw [inflate_eq_self h34 (by norm_num) (by norm_num) h]
    exact iff_of_true (by linarith [h i]) (by linarith [h i])

/-- A homeomorphism of the plane that carries the disc of radius `(3 g + 3) / 2` about
`(3 g + 3) / 2` without `g` open discs of radius `3 / 4` about `3, 6, …, 3 g` onto
`Canon.discWithHoles g`. -/
private theorem exists_middle {g : ℕ} (hg : 1 ≤ g) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ z, G z ∈ Canon.discWithHoles g ↔
      ‖z - ((3 * g + 3) / 2 : ℝ)‖ ≤ (3 * g + 3) / 2 ∧ ∀ i : Fin g, 3 / 4 ≤ ‖z - centre i‖ := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨T, hT, hT'⟩ := exists_outer (((3 * g + 3) / 2 : ℝ) : ℂ) (r := 3 * g / 2 - 1 / 4)
    (r₀ := 3 * g + 3 / 2) (ρ := (3 * g + 3) / 2) (R := 3 * g + 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  -- the neighbourhoods of the holes lie well inside both discs
  have hin {x : ℂ} (i : Fin g) (hx : ‖x - centre i‖ ≤ 5 / 4) :
      ‖x - (((3 * g + 3) / 2 : ℝ) : ℂ)‖ ≤ 3 * g / 2 - 1 / 4 ∧ ‖x‖ ≤ 3 * g + 3 / 2 := by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h1 := norm_sub_le_norm_sub_add_norm_sub x (centre i) (((3 * g + 3) / 2 : ℝ) : ℂ)
    have h2 := norm_le_norm_add_norm_sub' x (centre i)
    rw [centre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [centre, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    have h3 : |3 * ((i : ℕ) + 1 : ℝ) - (3 * g + 3) / 2| ≤ 3 * g / 2 - 3 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [centre] at hx
    exact ⟨by linarith, by linarith⟩
  have hfix {x : ℂ} (i : Fin g) (hx : ‖x - centre i‖ ≤ 5 / 4) : T x = x :=
    hT x (hin i hx).1 (hin i hx).2
  have hhole (x : ℂ) (i : Fin g) : 1 ≤ ‖T x - centre i‖ ↔ 1 ≤ ‖x - centre i‖ := by
    rcases le_or_gt ‖x - centre i‖ (5 / 4) with h | h
    · rw [hfix i h]
    · refine iff_of_true (le_of_not_gt fun hlt => ?_) (by linarith)
      rw [T.injective (hfix i (hlt.le.trans (by norm_num)))] at hlt
      linarith
  refine ⟨(inflateHomeomorph g).trans T, fun z => ?_⟩
  have hmem (x : ℂ) : x ∈ Canon.discWithHoles g ↔
      ‖x‖ ≤ 3 * g + 2 ∧ ∀ i : Fin g, 1 ≤ ‖x - centre i‖ := by
    simp [Canon.discWithHoles, dist_eq_norm, centre]
  change T (inflate g (3 / 4) 1 z) ∈ _ ↔ _
  rw [hmem, hT']
  refine and_congr ?_ (forall_congr' fun i => (hhole _ i).trans (one_le_norm_inflate_iff z i))
  by_cases h : ∃ i : Fin g, ‖z - centre i‖ < 5 / 4
  · obtain ⟨i, hi⟩ := h
    have hu : ‖inflate g (3 / 4) 1 z - centre i‖ ≤ 5 / 4 := by
      rw [inflate_eq_radial (by norm_num) (by norm_num) (by norm_num) i hi.le]
      exact (norm_radial_le_iff (by norm_num) one_pos (by norm_num) (by norm_num) _ _).2 hi.le
    exact iff_of_true (by linarith [(hin i hu).1]) (by linarith [(hin i hi.le).1])
  · push Not at h
    rw [inflate_eq_self (by norm_num) (by norm_num) (by norm_num) h]

/-- Membership in the disc with `g` holes, for a homeomorphism of the plane from the standard sphere
with `g + 1` punctures. -/
private theorem exists_mem_iff (g : ℕ) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z,
      F z ∈ Canon.discWithHoles g ↔ z ∈ ModularFunctor.puncturedSphere (g + 1) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨Homeomorph.mulLeft₀ 2 two_ne_zero, fun z => ?_⟩
    simp [Canon.discWithHoles, ModularFunctor.puncturedSphere]
  obtain ⟨G, hG⟩ := exists_middle hg
  rcases eq_or_ne g 1 with rfl | h1
  · refine ⟨((Homeomorph.addRight (3 : ℂ)).trans
      (radialHomeomorph (a := 1) (a' := 3 / 4) (b := 2) (b' := 3) one_pos (by norm_num)
        (by norm_num) (by norm_num) 3)).trans G, fun z => ?_⟩
    change G (radial 1 (3 / 4) 2 3 3 (z + 3)) ∈ _ ↔ _
    have hp : (((3 * (1 : ℕ) + 3) / 2 : ℝ) : ℂ) = 3 := by norm_num
    have hc : centre 0 = 3 := by norm_num [centre]
    have h1 := norm_radial_le_iff (a := 1) (a' := 3 / 4) (b := 2) (b' := 3) one_pos (by norm_num)
      (by norm_num) (by norm_num) 3 (z + 3)
    have h2 := le_norm_radial_iff (a := 1) (a' := 3 / 4) (b := 2) (b' := 3) one_pos (by norm_num)
      (by norm_num) (by norm_num) 3 (z + 3)
    rw [add_sub_cancel_right] at h1 h2
    rw [hG, hp, Fin.forall_fin_one, Fin.val_zero, hc, h2,
      show (3 * ((1 : ℕ) : ℝ) + 3) / 2 = 3 by norm_num, h1, and_comm]
    simp [ModularFunctor.puncturedSphere]
  · have hg0 : (0 : ℝ) < (3 * g + 3) / 2 := by positivity
    refine ⟨((Homeomorph.addRight (1 : ℂ)).trans (Homeomorph.mulLeft₀ (((3 * g + 3) / 2 : ℝ) : ℂ)
      (by exact_mod_cast hg0.ne'))).trans G, fun z => ?_⟩
    change G ((((3 * g + 3) / 2 : ℝ) : ℂ) * (z + 1)) ∈ _ ↔ _
    have hn : g + 1 ≠ 2 := fun h => h1 (by omega)
    rw [hG, ModularFunctor.puncturedSphere, if_neg hn, mem_ofPred_eq]
    have hgc : (g : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero g
    have hnorm (w : ℂ) : ‖(((3 * g + 3) / 2 : ℝ) : ℂ) * w‖ = (3 * g + 3) / 2 * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg0.le]
    refine and_congr ?_ ?_
    · rw [show (((3 * g + 3) / 2 : ℝ) : ℂ) * (z + 1) - ((3 * g + 3) / 2 : ℝ) =
        (((3 * g + 3) / 2 : ℝ) : ℂ) * z by ring, hnorm, mul_le_iff_le_one_right hg0]
    · have h0 : (((0 : Fin (g + 1)) : ℕ) ≠ 0 → 1 / (2 * ((g + 1 : ℕ) : ℝ)) ≤
          ‖z - ((2 * ((0 : Fin (g + 1)) : ℕ) - (g + 1 : ℕ)) / (g + 1 : ℕ) : ℝ)‖) :=
        fun h => absurd rfl h
      rw [Fin.forall_fin_succ, and_iff_right h0]
      refine forall_congr' fun i => ?_
      rw [Fin.val_succ, imp_iff_right (Nat.succ_ne_zero _),
        show (((3 * g + 3) / 2 : ℝ) : ℂ) * (z + 1) - centre i = (((3 * g + 3) / 2 : ℝ) : ℂ) *
          (z - ((2 * ((i : ℕ) + 1 : ℕ) - (g + 1 : ℕ)) / (g + 1 : ℕ) : ℝ)) by
            rw [centre]
            push_cast
            field_simp
            ring, hnorm, ← div_le_iff₀' hg0]
      have : (3 / 4 : ℝ) / ((3 * g + 3) / 2) = 1 / (2 * (g + 1 : ℕ)) := by
        push_cast
        field_simp
        norm_num
      rw [this]

/-- A homeomorphism of the plane carries the standard sphere with `g + 1` punctures onto the disc
with `g` holes. -/
theorem exists_homeomorph_image_puncturedSphere (g : ℕ) :
    ∃ F : ℂ ≃ₜ ℂ, F '' ModularFunctor.puncturedSphere (g + 1) = Canon.discWithHoles g := by
  obtain ⟨F, hF⟩ := exists_mem_iff g
  refine ⟨F, ?_⟩
  rw [← F.preimage_symm]
  ext z
  rw [mem_preimage, ← hF, F.apply_symm_apply]

/-- The standard sphere with `g + 1` punctures is homeomorphic to the disc with `g` holes. -/
theorem nonempty_puncturedSphere_homeomorph_discWithHoles (g : ℕ) :
    Nonempty (ModularFunctor.puncturedSphere (g + 1) ≃ₜ Canon.discWithHoles g) := by
  obtain ⟨F, hF⟩ := exists_mem_iff g
  exact ⟨F.subtype fun z => (hF z).symm⟩

/-- The standard punctured spheres are symmetric in the real axis. -/
theorem conj_mem_puncturedSphere_iff (n : ℕ) (z : ℂ) :
    conj z ∈ ModularFunctor.puncturedSphere n ↔ z ∈ ModularFunctor.puncturedSphere n := by
  have h (x : ℝ) : ‖conj z - x‖ = ‖z - x‖ := by
    rw [← Complex.norm_conj (z - x), map_sub, Complex.conj_ofReal]
  simp only [ModularFunctor.puncturedSphere]
  split_ifs <;> simp only [mem_ofPred_eq, Complex.norm_conj, h]

end Published3.Links.PuncturedSphere
