/-
Lemmas only: an extended sheet after the motion through the collar, near the sutures.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.BandEnds
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SlabEnds

/-!
# Pushed sutures

A point near a suture is shrunk and pushed down along the field.  Below the level of invariance the
extended map does not change on the way; above it the way is short.  Either way the end of the line
from a point of the way with the same value is next to a point of bounded balance, so where the
pushed value is one the coordinate along a middle slab is kept all the way and the pushed map turns
at a steady rate along it and is constant across it.

## Main results

* `FloerLinks.Lattice.exists_eventually_eq_pushed`
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex}

/-- In a middle slab the coordinate is three eighths from every plane. -/
theorem le_abs_sub_of_mem_middleSlab {y : Space} {q : Plane} (hy : y ∈ middleSlab N q) (m : ℤ) :
    (3 : ℝ) / 8 ≤ |y (axisIndex q) * N - m| := by
  obtain ⟨n, -, hn⟩ := hy
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hn
  rcases le_or_gt m n with h | h
  · have : (m : ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- Along a curve against the field the smoothed indicator does not rise. -/
theorem antitoneOn_spaceValue (hac : ∀ u, IsAcuteAt L.sheets u) (hN : 0 < N) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {η : ℝ → Space} {s : ℝ}
    (hη : ∀ t ∈ Icc (0 : ℝ) s, η t ∈ openRegion N L.sheets c₀ ∧ ∃ k : ℝ, 0 ≤ k ∧
      HasDerivAt η (-(k • collarSpaceField N L.sheets (η t))) t) :
    AntitoneOn (fun t => spaceValue N κ L.sheets (η t)) (Icc 0 s) := by
  set U := openRegion N L.sheets c₀
  have hU : IsOpen U := isOpen_openRegion hac
  obtain ⟨-, hpos⟩ := contDiffOn_collarSpaceField (L := L) (c₀ := c₀) hN hac
  have hd : ∀ t ∈ Icc (0 : ℝ) s, ∃ d, d ≤ 0 ∧
      HasDerivAt (fun u => spaceValue N κ L.sheets (η u)) d t := fun t ht => by
    obtain ⟨hU', k, hk, hd⟩ := hη t ht
    refine ⟨_, ?_, (((contDiffOn_spaceValue hac hκ hκ₁).contDiffAt
      (hU.mem_nhds hU')).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd⟩
    rw [map_neg, map_smul, smul_eq_mul, neg_nonpos]
    refine mul_nonneg hk ?_
    rcases (show spaceValue N κ L.sheets (η t) ≤ 1 from sectorFun_le_one _).lt_or_eq with h | h
    · exact (hpos κ hκ hκ₁ _ hU' h).le
    · rw [IsLocalMax.fderiv_eq_zero (f := spaceValue N κ L.sheets)
        (Eventually.of_forall fun z => h.symm ▸ sectorFun_le_one _), zero_apply]
  choose! d hd₀ hd using hd
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    fun t ht => hd₀ t (interior_subset ht)

/-- A curve against the field keeps the coordinate of a middle slab that it meets. -/
theorem eq_coord_of_middleSlab (hN : 0 < N) (hL : L.HasThirdPlanes) {η : ℝ → Space} {s : ℝ}
    (hη : ∀ t ∈ Icc (0 : ℝ) s, ∃ k : ℝ,
      HasDerivAt η (-(k • collarSpaceField N L.sheets (η t))) t)
    {q : Plane} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) s) (hm : η t₀ ∈ middleSlab N q) :
    ∀ t ∈ Icc (0 : ℝ) s, η t (axisIndex q) = η t₀ (axisIndex q) := by
  obtain ⟨T, hT, hTs⟩ := exists_latticeEquiv hN
  obtain ⟨n, hn, hlt⟩ := hm
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hlt
  intro t ht
  have hcurve : ∀ u ∈ Icc (0 : ℝ) s, ∃ k : ℝ,
      HasDerivAt (fun r => T (η r)) (k • collarField L.sheets (T (η u))) u := fun u hu => by
    obtain ⟨k, hk⟩ := hη u hu
    refine ⟨-k, (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hk).congr_deriv ?_⟩
    show T (-(k • collarSpaceField N L.sheets (η u))) = _
    have : collarSpaceField N L.sheets (η u) = T.symm (collarField L.sheets (T (η u))) := by
      rw [hTs, hT]; rfl
    rw [this, map_neg, map_smul, T.apply_symm_apply, neg_smul]
  have e := pointCoord_eq_of_middle_curve (q := q) hL hcurve hn ht₀ (by
    rw [hT, pointCoord_latticeCoords]; exact ⟨by linarith, by linarith⟩) t ht
  rw [hT, pointCoord_latticeCoords, pointCoord_latticeCoords] at e
  exact mul_right_cancel₀ (Nat.cast_ne_zero.2 hN.ne') e

/-- **Near a suture the pushed extended map turns at a steady rate along a middle slab.** -/
theorem exists_eventually_eq_pushed (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hL : L.HasThirdPlanes) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {c b₁ b ℓ δ : ℝ} {K : Set Space}
    (hb : b₁ < b)
    (hlen : ∀ (γ : ℝ → Space) (τ : ℝ), 0 ≤ τ →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openRegion N L.sheets c₀ ∧
        spaceValue N κ L.sheets (γ t) ∈ Icc b₁ (15 / 16) ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarSpaceField N L.sheets (γ t)) t) →
      dist (γ 0) (γ τ) ≤ ℓ * (15 / 16 - b₁))
    (hK : ∀ x ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets x ∈ Icc b₁ (15 / 16) →
      IsBalancedWithin N κ L c x → ∀ p ∈ openRegion N L.sheets c₀,
        spaceValue N κ L.sheets p ∈ Icc b₁ (15 / 16) → dist p x ≤ 2 * (ℓ * (15 / 16 - b₁)) → p ∈ K)
    {g₂ : Space → ℂ} {r : Space → ℝ × ℝ × ℝ}
    (hg₂ : ContDiffOn ℝ ∞ g₂ (openRegion N L.sheets c₀))
    (hinv : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ b →
      fderiv ℝ g₂ y (collarSpaceField N L.sheets y) = 0)
    (hend : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ 15 / 16 →
        ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
          (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {a | SameRegion L.sheets c₀ a} ∧
            ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
          b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16)
    (hδ : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ 15 / 16 →
      (∃ p ∈ K, latticeCoords N p = r y) → ‖g₂ y - 1‖ < δ →
        ∃ q, y ∈ middleSlab N q ∧ ∃ a t : ℝ, a ≠ 0 ∧
          ∀ᶠ z in 𝓝 y, spaceValue N κ L.sheets z ≤ 15 / 16 →
            g₂ z = Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I))
    (hδ0 : 0 < δ) {G : Space → Space} (hGc : Continuous G)
    (hGcoord : ∀ (x : Space) (q : Plane), (∀ n : ℤ, (3 : ℝ) / 8 ≤ |x (axisIndex q) * N - n|) ∨
      (∀ n : ℤ, (3 : ℝ) / 8 ≤ |G x (axisIndex q) * N - n|) →
        G x (axisIndex q) = x (axisIndex q))
    {D : ℝ → Space → Space} (hD : ContDiff ℝ ∞ fun p : ℝ × Space => D p.1 p.2)
    (hD0 : ∀ x, D 0 x = x)
    (hmove : ∀ x ∈ openRegion N L.sheets c₀, ∀ t, D t x ∈ openRegion N L.sheets c₀ ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt (fun u => D u x) (-(k • collarSpaceField N L.sheets (D t x))) t)
    {s : ℝ} (hs : 0 ≤ s) {E : Set Space} {y : Space} (hy : y ∈ E)
    (hE : ∀ᶠ x in 𝓝 y, x ∈ E → G x ∈ openRegion N L.sheets c₀ ∧
      spaceValue N κ L.sheets (G x) ≤ 15 / 16 ∧
      ∀ (γ : ℝ → ℝ × ℝ × ℝ) (τ : ℝ), 0 ≤ τ → γ 0 = latticeCoords N (G x) →
        (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells L.sheets {a | SameRegion L.sheets c₀ a} ∧
          ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) →
        cellValue L.sheets κ (γ τ) ≤ 15 / 16 →
        ∀ z, latticeCoords N z = γ τ → IsBalancedWithin N κ L c z)
    (h1 : g₂ (D s (G y)) = 1) :
    ∃ q, y ∈ middleSlab N q ∧ ∃ a t : ℝ, a ≠ 0 ∧
      ∀ᶠ x in 𝓝 y, x ∈ E →
        g₂ (D s (G x)) = Complex.exp ((a * (x (axisIndex q) - t) : ℝ) * Complex.I) := by
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets with hF
  have hU : IsOpen U := isOpen_openRegion hac
  obtain ⟨T, hT, hTs⟩ := exists_latticeEquiv hN
  obtain ⟨hyU, hyv, hbal⟩ := hE.self_of_nhds hy
  have hway : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) s, D t x ∈ U ∧ ∃ k : ℝ, 0 ≤ k ∧
      HasDerivAt (fun u => D u x) (-(k • collarSpaceField N L.sheets (D t x))) t :=
    fun x hx t _ => hmove x hx t
  have hanti : ∀ x ∈ U, AntitoneOn (fun t => F (D t x)) (Icc 0 s) := fun x hx =>
    antitoneOn_spaceValue hac hN hκ hκ₁ (hway x hx)
  -- below the level of invariance the value does not change on the way
  have hconst : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) s, F (D t x) ≤ b → g₂ (D s x) = g₂ (D t x) := by
    intro x hx t ht hle
    have hd : ∀ u ∈ Icc t s, HasDerivAt (fun v => g₂ (D v x)) 0 u := fun u hu => by
      obtain ⟨hU', k, -, hk⟩ := hway x hx u ⟨ht.1.trans hu.1, hu.2⟩
      refine (((hg₂.contDiffAt (hU.mem_nhds hU')).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt u hk).congr_deriv ?_
      rw [map_neg, map_smul, hinv _ hU'
        ((hanti x hx ht ⟨ht.1.trans hu.1, hu.2⟩ hu.1).trans hle), smul_zero, neg_zero]
    exact constant_of_has_deriv_right_zero
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) s (right_mem_Icc.2 ht.2)
  set m := (b₁ + b) / 2 with hm
  have hcont : ContinuousOn (fun t => F (D t (G y))) (Icc 0 s) :=
    (contDiffOn_spaceValue hac hκ hκ₁).continuousOn.comp
      (hD.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun t ht => (hway _ hyU t ht).1
  -- a point of the way with the same value near every pushed point
  obtain ⟨t₂, ht₂, hsame, hrK⟩ : ∃ t₂ ∈ Icc (0 : ℝ) s,
      (∀ᶠ x in 𝓝 y, x ∈ E → g₂ (D s (G x)) = g₂ (D t₂ (G x))) ∧
      ∃ p ∈ K, latticeCoords N p = r (D t₂ (G y)) := by
    have hnear : ∀ t₂ ∈ Icc (0 : ℝ) s, F (D t₂ (G y)) < b →
        ∀ᶠ x in 𝓝 y, x ∈ E → g₂ (D s (G x)) = g₂ (D t₂ (G x)) := fun t₂ ht₂ hlt => by
      have hc : ContinuousAt (fun x => F (D t₂ (G x))) y :=
        ((contDiffOn_spaceValue hac hκ hκ₁).continuousOn.continuousAt
          (hU.mem_nhds (hway _ hyU t₂ ht₂).1)).comp (f := fun x => D t₂ (G x))
          (hD.continuous.comp (continuous_const.prodMk hGc)).continuousAt
      filter_upwards [hc.eventually (gt_mem_nhds hlt), hE] with x hx hxE hmem
      exact hconst _ (hxE hmem).1 t₂ ht₂ hx.le
    by_cases hlow : F (G y) < m
    · refine ⟨0, left_mem_Icc.2 hs, hnear 0 (left_mem_Icc.2 hs) (by rw [hD0]; linarith), ?_⟩
      rw [hD0]
      obtain ⟨τ, γ, hτ, hγ0, hγe, hγ, hlo, hhi⟩ := hend _ hyU hyv
      have hp : latticeCoords N (T.symm (r (G y))) = γ τ := by
        rw [← hT, T.apply_symm_apply, hγe]
      have hpU : T.symm (r (G y)) ∈ U := by
        simp only [U, openRegion_eq hac, mem_preimage, hp]
        exact (hγ τ (right_mem_Icc.2 hτ)).1
      have hpv : F (T.symm (r (G y))) ∈ Icc b₁ (15 / 16) := by
        simp only [hF, spaceValue, hp]
        exact ⟨hb.le.trans hlo, hhi⟩
      refine ⟨_, hK _ hpU hpv (hbal γ τ hτ hγ0 hγ hhi _ hp) _ hpU hpv ?_, hp.trans hγe⟩
      have := hlen (fun _ => T.symm (r (G y))) 0 le_rfl fun t _ =>
        ⟨hpU, hpv, 0, le_rfl, by simpa using hasDerivAt_const t (T.symm (r (G y)))⟩
      rw [dist_self] at this ⊢
      linarith
    -- the way is in the band
    obtain ⟨t₂, ht₂, hge, hsame⟩ : ∃ t₂ ∈ Icc (0 : ℝ) s, m ≤ F (D t₂ (G y)) ∧
        ∀ᶠ x in 𝓝 y, x ∈ E → g₂ (D s (G x)) = g₂ (D t₂ (G x)) := by
      by_cases hq : m ≤ F (D s (G y))
      · exact ⟨s, right_mem_Icc.2 hs, hq, Eventually.of_forall fun x _ => rfl⟩
      obtain ⟨t₂, ht₂, e⟩ := intermediate_value_Icc' hs hcont
        (show m ∈ Icc (F (D s (G y))) (F (D 0 (G y))) from
          ⟨(not_le.1 hq).le, by rw [hD0]; exact not_lt.1 hlow⟩)
      simp only at e
      exact ⟨t₂, ht₂, e.ge, hnear t₂ ht₂ (by rw [e]; linarith)⟩
    refine ⟨t₂, ht₂, hsame, ?_⟩
    obtain ⟨hzU, -⟩ := hway _ hyU t₂ ht₂
    have hz15 : F (D t₂ (G y)) ≤ 15 / 16 := by
      have := hanti _ hyU (left_mem_Icc.2 hs) ht₂ ht₂.1
      simp only [hD0] at this
      exact this.trans hyv
    obtain ⟨τ, γ, hτ, hγ0, hγe, hγ, hlo, hhi⟩ := hend _ hzU hz15
    have hcurve : ∀ t ∈ Icc (0 : ℝ) τ, T.symm (γ t) ∈ U ∧ F (T.symm (γ t)) ∈ Icc b₁ (15 / 16) ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt (fun u => T.symm (γ u))
          (k • collarSpaceField N L.sheets (T.symm (γ t))) t := fun t ht => by
      obtain ⟨hU', k, hk, hd⟩ := hγ t ht
      have hco : latticeCoords N (T.symm (γ t)) = γ t := by rw [← hT, T.apply_symm_apply]
      refine ⟨by simp only [U, openRegion_eq hac, mem_preimage, hco]; exact hU', ?_,
        k, hk, hasDerivAt_spaceCurve hT hTs hd⟩
      simp only [hF, spaceValue, hco]
      have hmono := monotoneOn_cellValue_curve hac hκ hκ₁ hγ
      refine ⟨le_trans ?_ (hmono (left_mem_Icc.2 hτ) ht ht.1),
        (hmono ht (right_mem_Icc.2 hτ) ht.2).trans hhi⟩
      show b₁ ≤ cellValue L.sheets κ (γ 0)
      rw [hγ0]
      exact le_trans (by linarith) hge
    have hseg : dist (D t₂ (G y)) (G y) ≤ ℓ * (15 / 16 - b₁) := by
      have h := hlen (fun t => D (t₂ - t) (G y)) t₂ ht₂.1 fun t ht => by
        have hm' : t₂ - t ∈ Icc (0 : ℝ) s := ⟨by linarith [ht.2], by linarith [ht.1, ht₂.2]⟩
        obtain ⟨hU', k, hk, hd⟩ := hway _ hyU _ hm'
        refine ⟨hU', ⟨le_trans (by linarith) (hge.trans (hanti _ hyU hm' ht₂ (by linarith [ht.1]))),
          ?_⟩, k, hk, ?_⟩
        · have := hanti _ hyU (left_mem_Icc.2 hs) hm' hm'.1
          simp only [hD0] at this
          exact this.trans hyv
        · refine (hd.scomp t ((hasDerivAt_id' t).const_sub t₂)).congr_deriv ?_
          simp
      simpa [hD0] using h
    have hend' := hlen (fun u => T.symm (γ u)) τ hτ hcurve
    have hstart : T.symm (γ 0) = D t₂ (G y) := by rw [hγ0, ← hT, T.symm_apply_apply]
    simp only [hstart] at hend'
    refine ⟨T.symm (γ τ), ?_, by rw [← hT, T.apply_symm_apply, hγe]⟩
    obtain ⟨hpU, hpv, -⟩ := hcurve τ (right_mem_Icc.2 hτ)
    refine hK (G y) hyU ⟨le_trans (by linarith) (not_lt.1 hlow), hyv⟩ ?_ _ hpU hpv ?_
    · refine hbal (fun _ => latticeCoords N (G y)) 0 le_rfl rfl (fun t _ => ⟨?_, 0, le_rfl, ?_⟩)
        hyv _ rfl
      · simp only [U, openRegion_eq hac] at hyU
        exact hyU
      · simpa using hasDerivAt_const t (latticeCoords N (G y))
    · have := dist_triangle (T.symm (γ τ)) (D t₂ (G y)) (G y)
      rw [dist_comm (T.symm (γ τ)) (D t₂ (G y))] at this
      linarith
  obtain ⟨hzU, -⟩ := hway _ hyU t₂ ht₂
  have hz15 : ∀ x ∈ U, F x ≤ 15 / 16 → F (D t₂ x) ≤ 15 / 16 := fun x hx hle => by
    have := hanti x hx (left_mem_Icc.2 hs) ht₂ ht₂.1
    simp only [hD0] at this
    exact this.trans hle
  obtain ⟨q, hzs, a, t, ha, hev⟩ := hδ _ hzU (hz15 _ hyU hyv) hrK
    (by rw [← hsame.self_of_nhds hy, h1, sub_self, norm_zero]; exact hδ0)
  -- the coordinate of the slab is kept all the way
  have hGy : G y (axisIndex q) = D t₂ (G y) (axisIndex q) := by
    have := eq_coord_of_middleSlab hN hL
      (fun u hu => (hway _ hyU u hu).2.imp fun k hk => hk.2) ht₂ hzs 0 (left_mem_Icc.2 hs)
    simp only [hD0] at this
    exact this
  have hGys : G y ∈ middleSlab N q := by
    obtain ⟨n, hn, hlt⟩ := hzs
    exact ⟨n, hn, by rwa [hGy]⟩
  have hyq := hGcoord y q (.inr (le_abs_sub_of_mem_middleSlab hGys))
  have hys : y ∈ middleSlab N q := by
    obtain ⟨n, hn, hlt⟩ := hGys
    exact ⟨n, hn, by rwa [hyq] at hlt⟩
  refine ⟨q, hys, a, t, ha, ?_⟩
  have hc : ContinuousAt (fun x => D t₂ (G x)) y :=
    (hD.continuous.comp (continuous_const.prodMk hGc)).continuousAt
  filter_upwards [hsame, hE, (isOpen_middleSlab N q).mem_nhds hys, hc.eventually hev]
    with x hxs hxE hxm hxev hmem
  obtain ⟨hxU, hxv, -⟩ := hxE hmem
  rw [hxs hmem, hxev (hz15 _ hxU hxv)]
  have hxq := hGcoord x q (.inl (le_abs_sub_of_mem_middleSlab hxm))
  have hGxs : G x ∈ middleSlab N q := by
    obtain ⟨n, hn, hlt⟩ := hxm
    exact ⟨n, hn, by rwa [hxq]⟩
  have hkeep := eq_coord_of_middleSlab hN hL
    (fun u hu => (hway _ hxU u hu).2.imp fun k hk => hk.2) (left_mem_Icc.2 hs)
    (by rwa [hD0]) t₂ ht₂
  rw [hD0] at hkeep
  rw [hkeep, hxq]

end FloerLinks.Lattice

end
