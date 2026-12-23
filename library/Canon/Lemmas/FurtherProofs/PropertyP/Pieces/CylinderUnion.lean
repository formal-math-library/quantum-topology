/-
Cylinders put together from overlapping cylinders.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap

/-!
# Unions of cylinders

Two cylinders over the same three-manifold which overlap are one cylinder, and so are cylinders over
the parts of a three-manifold.  The time of a cylinder may be changed.

## Main results

* `FurtherProofs.PropertyP.IsCylinderMap.exists_append`: overlapping cylinders.
* `FurtherProofs.PropertyP.IsCylinderMap.comp_slices`: other times and other slices.
* `FurtherProofs.PropertyP.IsCylinderMap.exists_join`: two cylinders joined by a third one.
* `FurtherProofs.PropertyP.IsCylinderMap.exists_sigma`: cylinders over parts of the slices.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {Φ Φ' Ψ : ℝ × N → M}

/-- **Two cylinders which overlap** are one. -/
theorem IsCylinderMap.exists_append {a a' b b' : ℝ} (h : IsCylinderMap I J G (Ioo a b) Φ)
    (h' : IsCylinderMap I J G (Ioo a' b') Ψ) (hab : a' < b)
    (heq : ∀ t y, a' < t → t < b → Φ (t, y) = Ψ (t, y))
    (hd : ∀ t y t' y', a < t → t ≤ a' → b ≤ t' → t' < b' → Φ (t, y) ≠ Ψ (t', y')) :
    ∃ Θ : ℝ × N → M, IsCylinderMap I J G (Ioo a b') Θ ∧ (∀ t y, t < b → Θ (t, y) = Φ (t, y)) ∧
      ∀ t y, a' < t → Θ (t, y) = Ψ (t, y) := by
  classical
  let Θ (p : ℝ × N) : M := if p.1 < b then Φ p else Ψ p
  have h1 (p : ℝ × N) (hp : p.1 < b) : Θ p = Φ p := if_pos hp
  have h2 (p : ℝ × N) (hp : a' < p.1) : Θ p = Ψ p := by
    by_cases hpb : p.1 < b
    · exact (h1 p hpb).trans (heq p.1 p.2 hp hpb)
    · exact if_neg hpb
  have h3 (p : ℝ × N) (hp : p.1 < b) : Θ =ᶠ[𝓝 p] Φ := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
    exact h1 q hq
  have h4 (p : ℝ × N) (hp : a' < p.1) : Θ =ᶠ[𝓝 p] Ψ := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    exact h2 q hq
  have h5 (p : ℝ × N) : p.1 < b ∨ a' < p.1 := (lt_or_ge p.1 b).imp_right fun h => hab.trans_le h
  refine ⟨Θ, ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_, fun g t y ht => ?_⟩,
    fun t y => h1 (t, y), fun t y => h2 (t, y)⟩
  · rcases h5 p with h6 | h6
    · exact ((h.contMDiffAt isOpen_Ioo ⟨hp.1, h6⟩).congr_of_eventuallyEq
        (h3 p h6)).contMDiffWithinAt
    · exact ((h'.contMDiffAt isOpen_Ioo ⟨h6, hp.2⟩).congr_of_eventuallyEq
        (h4 p h6)).contMDiffWithinAt
  · rcases h5 p with h6 | h6
    · rw [(h3 p h6).mfderiv_eq]
      exact h.bijective_mfderiv p ⟨hp.1, h6⟩
    · rw [(h4 p h6).mfderiv_eq]
      exact h'.bijective_mfderiv p ⟨h6, hp.2⟩
  · have key (p q : ℝ × N) (hp : p.1 ∈ Ioo a b') (hq : q.1 ∈ Ioo a b') (hpb : p.1 < b)
        (hpq : Θ p = Θ q) : p = q := by
      rcases h5 q with h6 | h6
      · exact h.injOn ⟨hp.1, hpb⟩ ⟨hq.1, h6⟩ ((h1 p hpb).symm.trans (hpq.trans (h1 q h6)))
      · by_cases hpa : a' < p.1
        · exact h'.injOn ⟨hpa, hp.2⟩ ⟨h6, hq.2⟩ ((h2 p hpa).symm.trans (hpq.trans (h2 q h6)))
        · by_cases hqb : q.1 < b
          · exact h.injOn ⟨hp.1, hpb⟩ ⟨hq.1, hqb⟩ ((h1 p hpb).symm.trans (hpq.trans (h1 q hqb)))
          · exact absurd ((h1 p hpb).symm.trans (hpq.trans (h2 q h6)))
              (hd p.1 p.2 q.1 q.2 hp.1 (not_lt.1 hpa) (not_lt.1 hqb) hq.2)
    by_cases hpb : p.1 < b
    · exact key p q hp hq hpb hpq
    · by_cases hqb : q.1 < b
      · exact (key q p hq hp hqb hpq.symm).symm
      · have hpa := hab.trans_le (not_lt.1 hpb)
        have hqa := hab.trans_le (not_lt.1 hqb)
        exact h'.injOn ⟨hpa, hp.2⟩ ⟨hqa, hq.2⟩ ((h2 p hpa).symm.trans (hpq.trans (h2 q hqa)))
  · rcases h5 (t, y) with h6 | h6
    · rw [h1 (t, g • y) h6, h1 (t, y) h6]
      exact h.smul g t y ⟨ht.1, h6⟩
    · rw [h2 (t, g • y) h6, h2 (t, y) h6]
      exact h'.smul g t y ⟨h6, ht.2⟩

/-- The coordinates of a cylinder with another time and other slices. -/
theorem IsCylinderMap.comp_slices {S S' : Set ℝ} (h : IsCylinderMap I J G S Φ) (hS : IsOpen S)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t ∈ S', deriv g t ≠ 0) (hgi : InjOn g S')
    (hgS : MapsTo g S' S) {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [MulAction G N']
    {δ : N' → N} (hδ : ContMDiff J J ∞ δ) (hδ' : ∀ y, Bijective (mfderiv J J δ y))
    (hδi : Injective δ) (hδG : ∀ (k : G) y, δ (k • y) = k • δ y) :
    IsCylinderMap I J G S' fun p : ℝ × N' => Φ (g p.1, δ p.2) := by
  have h1 (p : ℝ × N') (hp : p.1 ∈ S') : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) I
      (fun p : ℝ × N' => Φ (g p.1, δ p.2)) p ((mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (g p.1, δ p.2)).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g p.1)).prodMap (mfderiv J J δ p.2))) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g p.1 _ :=
      (hg.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have h3 := h2.prodMap ((hδ p.2).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
    rw [h2.mfderiv] at h3
    exact (((h.contMDiffAt hS (p := (g p.1, δ p.2)) (hgS hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p (f := Prod.map g δ) h3)
  refine ⟨h.contMDiffOn.comp ((hg.comp_contMDiff contMDiff_fst).prodMk
    (hδ.comp contMDiff_snd)).contMDiffOn fun p hp => hgS hp, fun p hp => ?_,
      fun p hp q hq hpq => ?_, fun k t y ht => ?_⟩
  · rw [(h1 p hp).mfderiv]
    have h2 := hg' _ hp
    have h3 : Bijective (ContinuousLinearMap.toSpanSingleton ℝ (deriv g p.1)) :=
      ⟨fun v w hvw => mul_right_cancel₀ h2 (by simpa using hvw), fun v =>
        ⟨v / deriv g p.1, by simp [h2]⟩⟩
    exact (h.bijective_mfderiv (g p.1, δ p.2) (hgS hp)).comp (show Bijective (Prod.map
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv g p.1)) (mfderiv J J δ p.2)) from
        h3.prodMap (hδ' p.2))
  · have h2 := Prod.ext_iff.1 (h.injOn (x₁ := (g p.1, δ p.2)) (hgS hp)
      (show (g q.1, δ q.2) ∈ {p | p.1 ∈ S} from hgS hq) hpq)
    exact Prod.ext (hgi hp hq h2.1) (hδi h2.2)
  · show Φ (g t, δ (k • y)) = k • Φ (g t, δ y)
    rw [hδG]
    exact h.smul k _ _ (hgS ht)

/-- The coordinates of a cylinder with a shifted or reversed time. -/
private theorem IsCylinderMap.comp_affine {S S' : Set ℝ} (h : IsCylinderMap I J G S Φ)
    (hS : IsOpen S) (ε : ℤˣ) (a : ℝ) (hSS' : ∀ t ∈ S', ((ε : ℤ) : ℝ) * t + a ∈ S) :
    IsCylinderMap I J G S' fun p => Φ (((ε : ℤ) : ℝ) * p.1 + a, p.2) := by
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  refine h.comp_slices hS (g := fun t => ((ε : ℤ) : ℝ) * t + a) (by fun_prop) (fun t _ => ?_)
    (fun t _ t' _ htt' => mul_left_cancel₀ hε (add_right_cancel htt')) hSS' (δ := id) contMDiff_id
    (fun y => ?_) injective_id fun _ _ => rfl
  · have h1 : HasDerivAt (fun t : ℝ => ((ε : ℤ) : ℝ) * t + a) (((ε : ℤ) : ℝ) * 1) t :=
      ((hasDerivAt_id t).const_mul _).add_const a
    rwa [h1.deriv, mul_one]
  · rw [mfderiv_id]
    exact bijective_id

/-- **Two cylinders joined by a third one.**  The cylinder `Ψ` overlaps with the ends of both
cylinders `Φ` and `Φ'`. -/
theorem IsCylinderMap.exists_join {b d r : ℝ} (h : IsCylinderMap I J G (Ioo 0 d) Φ)
    (h' : IsCylinderMap I J G (Ioo 0 d) Φ') (hΨ : IsCylinderMap I J G (Ioo (-b) b) Ψ) (hr : 0 < r)
    (hrb : r ≤ b) (hΦ : ∀ t y, d - r < t → t < d → Φ (t, y) = Ψ (t - (d - r + b), y))
    (hΦ' : ∀ t y, d - r < t → t < d → Φ' (t, y) = Ψ (d - r + b - t, y))
    (hd : ∀ t y t' y', 0 < t → t ≤ d - r → |t'| < b → Φ (t, y) ≠ Ψ (t', y'))
    (hd' : ∀ t y t' y', 0 < t → t ≤ d - r → |t'| < b → Φ' (t, y) ≠ Ψ (t', y'))
    (hdd : ∀ t y t' y', t ∈ Ioo 0 d → t' ∈ Ioo 0 d → Φ (t, y) ≠ Φ' (t', y')) :
    ∃ Θ : ℝ × N → M, IsCylinderMap I J G (Ioo 0 (2 * (d - r + b))) Θ ∧
      (∀ t y, t < d → Θ (t, y) = Φ (t, y)) ∧
      (∀ t y, t < d → Θ (2 * (d - r + b) - t, y) = Φ' (t, y)) ∧
      ∀ t y, |t - (d - r + b)| < b → Θ (t, y) = Ψ (t - (d - r + b), y) := by
  set c := d - r + b with hc
  have h1 : IsCylinderMap I J G (Ioo (c - b) (c + b)) fun p => Ψ (p.1 - c, p.2) := by
    have h2 := hΨ.comp_affine isOpen_Ioo 1 (-c) (S' := Ioo (c - b) (c + b)) fun t ht => by
      push_cast
      constructor <;> linarith [ht.1, ht.2]
    simpa [sub_eq_add_neg] using h2
  have h2 : IsCylinderMap I J G (Ioo (2 * c - d) (2 * c)) fun p => Φ' (2 * c - p.1, p.2) := by
    have h2 := h'.comp_affine isOpen_Ioo (-1) (2 * c) (S' := Ioo (2 * c - d) (2 * c)) fun t ht => by
      push_cast
      constructor <;> linarith [ht.1, ht.2]
    simpa [sub_eq_add_neg, add_comm] using h2
  obtain ⟨Θ₁, h3, h4, h5⟩ := h.exists_append h1 (by linarith) (fun t y ht ht' =>
    hΦ t y (by linarith) ht') fun t y t' y' ht ht' htb htb' =>
      hd t y _ y' ht (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨Θ, h6, h7, h8⟩ := h3.exists_append h2 (by linarith) (fun t y ht ht' => by
    rw [h5 t y (by linarith), hΦ' _ y (by linarith) (by linarith)]
    congr 2
    ring) fun t y t' y' ht ht' htb htb' => by
      rcases lt_or_ge t d with h6 | h6
      · rw [h4 t y h6]
        exact hdd t y _ y' ⟨ht, h6⟩ ⟨by linarith, by linarith⟩
      · rw [h5 t y (by linarith)]
        exact (hd' _ y' _ y (by linarith) (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)).symm
  refine ⟨Θ, h6, fun t y ht => ?_, fun t y ht => ?_, fun t y ht => ?_⟩
  · rw [h7 t y (by linarith), h4 t y ht]
  · rw [h8 _ y (by linarith), sub_sub_cancel]
  · obtain ⟨h9, h10⟩ := abs_lt.1 ht
    rw [h7 t y (by linarith), h5 t y (by linarith)]

end Cylinder

section Sigma

variable {E H M E' H' N G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [Group G] [MulAction G N] [MulAction G M]
  {K : ι → Type} [∀ l, TopologicalSpace (K l)] [∀ l, ChartedSpace H' (K l)]
  [∀ l, MulAction G (K l)] {φ : ∀ l, K l → N}

/-- **Cylinders over parts of the slices** are one cylinder. -/
theorem IsCylinderMap.exists_sigma (hφ : ∀ l, IsLocalDiffeomorph J J ∞ (φ l))
    (hφG : ∀ l (k : G) y, φ l (k • y) = k • φ l y)
    (hb : Bijective fun p : Σ l, K l => φ p.1 p.2) {S : Set ℝ} (hS : IsOpen S)
    {Φ : ∀ l, ℝ × K l → M} (h : ∀ l, IsCylinderMap I J G S (Φ l))
    (hd : ∀ l l' p p', p.1 ∈ S → p'.1 ∈ S → Φ l p = Φ l' p' → l = l') :
    ∃ Ψ : ℝ × N → M, IsCylinderMap I J G S Ψ ∧ ∀ l t y, Ψ (t, φ l y) = Φ l (t, y) := by
  let E := Equiv.ofBijective _ hb
  let Ψ (p : ℝ × N) : M := Φ (E.symm p.2).1 (p.1, (E.symm p.2).2)
  have h1 (l t y) : Ψ (t, φ l y) = Φ l (t, y) :=
    congrArg (fun p : Σ l, K l => Φ p.1 (t, p.2)) (E.symm_apply_apply ⟨l, y⟩)
  have h2 (y : N) : ∃ l z, φ l z = y := by
    obtain ⟨⟨l, z⟩, hz⟩ := hb.2 y
    exact ⟨l, z, hz⟩
  have h3 (l : ι) (p : ℝ × K l) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ (Prod.map id (φ l)) p :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap (hφ l p.2)
  have h4 (l : ι) : Ψ ∘ Prod.map id (φ l) = Φ l := funext fun p => h1 l p.1 p.2
  have h5 (l : ι) (p : ℝ × K l) (hp : p.1 ∈ S) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ Ψ (Prod.map id (φ l) p) :=
    (h3 l p).contMDiffAt_comp_iff.1 (h4 l ▸ (h l).contMDiffAt hS hp)
  refine ⟨Ψ, ⟨?_, ?_, ?_, ?_⟩, h1⟩
  · rintro ⟨t, y⟩ ht
    obtain ⟨l, y, rfl⟩ := h2 y
    exact (h5 l (t, y) ht).contMDiffWithinAt
  · rintro ⟨t, y⟩ ht
    obtain ⟨l, y, rfl⟩ := h2 y
    have h6 := (h l).bijective_mfderiv (t, y) ht
    rw [← h4, mfderiv_comp (t, y) ((h5 l (t, y) ht).mdifferentiableAt (by simp))
      ((h3 l (t, y)).contMDiffAt.mdifferentiableAt (by simp))] at h6
    exact (Bijective.of_comp_iff _
      ((h3 l (t, y)).mfderivToContinuousLinearEquiv (by simp)).bijective).1 h6
  · rintro ⟨t, y⟩ ht ⟨t', y'⟩ ht' hpq
    obtain ⟨l, y, rfl⟩ := h2 y
    obtain ⟨l', y', rfl⟩ := h2 y'
    rw [h1, h1] at hpq
    obtain rfl := hd l l' (t, y) (t', y') ht ht' hpq
    have h6 := Prod.ext_iff.1 ((h l).injOn (x₁ := (t, y)) (x₂ := (t', y')) ht ht' hpq)
    exact Prod.ext h6.1 (congrArg (φ l) h6.2)
  · intro k t y ht
    obtain ⟨l, y, rfl⟩ := h2 y
    rw [← hφG, h1, h1]
    exact (h l).smul k t y ht

end Sigma

end FurtherProofs.PropertyP
