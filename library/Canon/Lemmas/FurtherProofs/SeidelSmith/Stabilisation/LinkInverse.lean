import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Flattening
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Transported

/-!
# Links can be reversed

A link joins graded submanifolds of two fibres through submanifolds that are exact for potentials.
It can be reversed, and between submanifolds that are exact for the flat potential it is an exact
motion.

## Main results

* `SeidelSmith.LinkedAlong.symm`, `SeidelSmith.LinkedAlong.joinedAlong`
* `SeidelSmith.LinkedAlong.exists_isExactPath`: links to flat exact submanifolds.
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith.Transport
open scoped ContDiff unitInterval

namespace SeidelSmith

section Path

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {F : ℝ → Set E} {Φ : ℝ → E → ℝ} {K : Set E} {f : ℝ → E → E}

/-- A path of submanifolds may be run backwards. -/
theorem IsPotentialPath.exists_reverse (hf : IsPotentialPath d F Φ K f) :
    ∃ f' : ℝ → E → E, IsPotentialPath d (fun r => F (1 - r)) (fun r => Φ (1 - r)) (f 1 '' K) f' ∧
      ∀ r, ∀ x ∈ K, f' r (f 1 x) = f (1 - r) x := by
  obtain ⟨k, hk, he⟩ := hf.exact
  have hr : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → 1 - r ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨sub_nonneg.2 h.2, sub_le_self 1 h.1⟩
  have hs : ContDiff ℝ ∞ fun q : ℝ × E => (1 - q.1, q.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have h := exists_isPotentialPath (F := fun r => F (1 - r)) (Φ := fun r => Φ (1 - r))
    (Ξ := fun r => f (1 - r)) (k := fun r => k (1 - r)) hf.isCompact hf.isSubmanifold
    (hf.contDiff.comp hs) (fun r h => hf.mapsTo _ (hr h)) (fun r h => hf.injOn _ (hr h))
    (fun r h => hf.injective_fderiv _ (hr h)) (hk.comp hs) fun r h => he _ (hr h)
  simpa only [sub_zero] using h

end Path

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {p : Path x y}
  {K K' : Set (Slice m)} {a a' : Slice m → ℝ}

/-- **Links can be reversed.** -/
theorem LinkedAlong.symm (h : LinkedAlong p K a K' a') : LinkedAlong p.symm K' a' K a := by
  obtain ⟨c, q, Φ, f, θ, hc, hq, H, hΦ, hf, h0, rfl, h1⟩ := h
  obtain ⟨f', hf', hff⟩ := hf.exists_reverse
  have hr : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → 1 - r ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨sub_nonneg.2 h.2, sub_le_self 1 h.1⟩
  have hf1 : ∀ x ∈ K, f' 1 (f 1 x) = x := fun x hx => by
    rw [hff 1 x hx, sub_self, hf.zero x hx]
  have himg : ∀ r, f' r '' (f 1 '' K) = f (1 - r) '' K := fun r => by
    rw [image_image]
    exact image_congr (hff r)
  refine ⟨fun r => c (1 - r), q.symm, fun r => Φ (1 - r), f', fun z r => θ (f' 1 z) (1 - r),
    hc.comp (by fun_prop), fun r => hq (unitInterval.symm r), H.symm₂,
    hΦ.comp (ι := fun r : ℝ => 1 - r) (by fun_prop) fun r h => hr h, { hf' with
      continuousOn := ?_
      hasSquaredPhase := ?_ }, ?_, ?_, ?_⟩
  · have h2 : Continuous (f' 1) := (hf'.contDiff.comp (contDiff_prodMk_right 1)).continuous
    refine hf.continuousOn.comp (f := fun q : Slice m × ℝ => (f' 1 q.1, 1 - q.2)) (by fun_prop) ?_
    rintro ⟨_, r⟩ ⟨⟨x, hx, rfl⟩, hr'⟩
    exact ⟨show f' 1 (f 1 x) ∈ K from (hf1 x hx).symm ▸ hx, hr hr'⟩
  · rintro _ ⟨x, hx, rfl⟩ r hr'
    rw [himg, hff r x hx, hf1 x hx]
    exact hf.hasSquaredPhase x hx _ (hr hr')
  · rintro _ ⟨x, hx, rfl⟩
    simp only [hf1 x hx, sub_zero, h1 x hx]
  · rw [himg, sub_self, image_congr hf.zero, image_id']
  · rintro _ ⟨x, hx, rfl⟩
    simp only [hf1 x hx, sub_self, h0 x hx]

/-- Exact motions are links. -/
theorem JoinedAlong.linkedAlong (h : JoinedAlong p K a K' a') : LinkedAlong p K a K' a' := by
  obtain ⟨c, q, hc, hq, H, f, θ, hf, h0, hL, h1⟩ := h
  obtain ⟨k, hk, he⟩ := hf.exact
  exact ⟨c, q, fun _ y => 1 * ‖y‖ ^ 2 / 4, f, θ, hc, hq, H, isPotentialFamily_flat one_pos,
    { hf with
      exact := ⟨k, hk, fun r hr y hy v hv => (potentialForm_flat 1 _ _).trans
        ((one_mul _).trans (he r hr y hy v hv))⟩ }, h0, hL, h1⟩

/-- **A link between submanifolds that are exact for the flat potential is an exact motion.** -/
theorem LinkedAlong.joinedAlong (hm : 1 ≤ m) (h : LinkedAlong p K a K' a')
    (hK : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ K, ∀ v ∈ tangent K y,
      liouvilleForm y v = fderiv ℝ k y v)
    (hK' : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ K', ∀ v ∈ tangent K' y,
      liouvilleForm y v = fderiv ℝ k y v) : JoinedAlong p K a K' a' := by
  have ha' := h.isGrading
  obtain ⟨ν, hν⟩ : ∃ ν, IsConfigurationOf ν y := by
    obtain ⟨c, q, -, -, -, -, hq, -⟩ := h
    exact ⟨c 1, by simpa using hq 1⟩
  let Ψ : Slice m → ℝ := fun y => 1 * ‖y‖ ^ 2 / 4
  have hΨ : potentialSegment 1 Ψ = fun _ => Ψ := by
    funext r y
    simp only [potentialSegment, Ψ]
    ring
  have hg : IsMoserFamily (fibreEquation m) (fun _ => ν) (Icc 0 1) 1 (potentialSegment 1 Ψ)
      (fun _ => id) fun _ => id :=
    ⟨contDiff_snd, contDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => id, fun _ _ _ => id,
      fun _ _ => 0, contDiff_const, fun r _ y _ v _ => by
        rw [hΨ, fderiv_id, fderiv_const_apply]
        exact (potentialForm_flat 1 y v).trans (add_zero _).symm⟩
  obtain ⟨k, hk, he⟩ := hK'
  obtain ⟨θ, hθ, hθ0, c, q, hc, hq, H, f, θ', hf, h0, hL, h1⟩ := h.exists_joinedAlong hm hK hν
    (Ψ := Ψ) ⟨k, hk, fun y hy v hv => (potentialForm_flat 1 y v).trans
      ((one_mul _).trans (he y hy v hv))⟩ (hΨ ▸ isPotentialFamily_flat one_pos) hg fun _ _ => rfl
  rw [image_id] at hL
  refine ⟨c, q, hc, hq, H, f, θ', hf, h0, hL, fun z hz => ?_⟩
  have h2 : IsGradingAlong (fibreVolume m) K' (fun _ => id) fun z _ => a' z :=
    ⟨ha'.1.comp continuousOn_fst fun q hq => hq.1, fun z hz _ _ => by
      rw [image_id]
      exact ha'.2 z hz⟩
  exact (h2.eq ⟨hθ.continuousOn, hθ.hasSquaredPhase⟩ (fun z hz => (hθ0 z hz).symm)
    (hL ▸ mem_image_of_mem _ hz) (right_mem_Icc.2 zero_le_one)).trans (h1 z hz)

/-- Submanifolds exact for some potential are linked to flat exact ones in the same fibre. -/
theorem exists_linkedAlong_refl (hm : 1 ≤ m) {ν : Fin (2 * m) → ℂ} (hν : IsConfigurationOf ν x)
    {Ψ : Slice m → ℝ}
    (hΨ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) (Icc 0 1) 1 fun _ => Ψ)
    (hK : IsPotentialPath (2 * m) (fun _ => fibre m ν) (fun _ => Ψ) K fun _ => id)
    (ha : IsGrading (fibreVolume m) K a) : ∃ L b, LinkedAlong (Path.refl x) K a L b ∧
      IsExactPath (2 * m) (fun _ => fibre m ν) L fun _ => id := by
  have hG := isTameFamily_fibreEquation hm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [← level_fibreEquation hm] at hK ⊢
  have hS : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) (Icc 0 1) 1
      (potentialSegment 1 Ψ) :=
    (isPotentialFamily_flat one_pos).convex hΨ contDiff_id fun _ h => h
  obtain ⟨g, g', hg, -⟩ := hS.exists_isMoserFamily hG contDiff_const isCompact_Icc fun _ _ => hν.1
  have hΨ' : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) (Icc 0 1) 1
      fun r => potentialSegment 1 Ψ (1 - r) :=
    hS.comp (ι := fun r : ℝ => 1 - r) (by fun_prop) fun r hr =>
      ⟨sub_nonneg.2 hr.2, sub_le_self 1 hr.1⟩
  obtain ⟨θ, hθ, hθ0⟩ := (hg.isPotentialPath hG hν.1 hK).exists_isGradedPotentialPath hG
    (isVolumeFamily_fibreEquation hm) (c := fun _ => ν) (fun _ _ => hν.1) hΨ' ha
  have hf := hθ.member h1
  obtain ⟨k, hk, he⟩ := hf.exact
  refine ⟨_, fun z => θ (g 1 (g' (1 - 1) z)) 1, ⟨fun _ => ν, Path.refl x, _, _, θ, contDiff_const,
    fun _ => hν, .refl _, hΨ', by simpa only [level_fibreEquation hm] using hθ, hθ0, rfl,
    fun z _ => by simp only [hg.left_inverse, hg.right_inverse]⟩, { hf with
      exact := ⟨k, hk, fun r hr z hz v hv => ?_⟩ }⟩
  have h2 : potentialSegment 1 Ψ (1 - 1) = fun z => 1 * ‖z‖ ^ 2 / 4 := funext fun z => by
    simp [potentialSegment]
  rw [← he r hr z hz v hv, h2]
  exact ((potentialForm_flat 1 _ _).trans (one_mul _)).symm

/-- Only the class of the path matters. -/
theorem LinkedAlong.of_homotopic {q : Path x y} (h : LinkedAlong p K a K' a')
    (H : p.Homotopic q) : LinkedAlong q K a K' a' := by
  obtain ⟨c, p', Φ, f, θ, hc, hp', H', h⟩ := h
  exact ⟨c, p', Φ, f, θ, hc, hp', H'.trans H, h⟩

/-- **Links to flat exact submanifolds**: from the end of a link there are such links over every
motion. -/
theorem LinkedAlong.exists_isExactPath (hm : 1 ≤ m)
    {x₀ : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {q : Path x₀ x} {K₀ : Set (Slice m)}
    {a₀ : Slice m → ℝ} (h : LinkedAlong q K₀ a₀ K a) {c : ℝ → Fin (2 * m) → ℂ}
    (hc : ContDiff ℝ ∞ c) (hp : HasTrace c p) : ∃ L b, LinkedAlong p K a L b ∧
      IsExactPath (2 * m) (fun _ => fibre m (c 1)) L fun _ => id := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ha := h.isGrading
  obtain ⟨c₀, q₀, Φ, f, θ, -, hq₀, -, hΦ, hf, -, rfl, -⟩ := h
  have hν := hq₀ 1
  rw [q₀.target, Icc.coe_one] at hν
  have hc0 := hp 0
  rw [p.source, Icc.coe_zero] at hc0
  obtain ⟨L, b, hL, hL'⟩ := exists_linkedAlong_refl hm hν
    (hΦ.comp (ι := fun _ : ℝ => 1) contDiff_const fun _ _ => h1) (hf.member h1) ha
  obtain ⟨e, he⟩ := exists_perm_of_isConfigurationOf hν hc0
  rw [he, fibre_comp_perm] at hL'
  obtain ⟨L', b', h'⟩ := exists_areJoined hm hc (fun r hr => (hp ⟨r, hr⟩).1) hL' hL.isGrading
  exact ⟨L', b', (hL.trans (JoinedAlong.linkedAlong ⟨c, p, hc, hp, .refl _, h'⟩)).of_homotopic
    (.refl_trans p), (areJoined_right h').1⟩

/-- A submanifold to which a product of spheres is linked is such a product. -/
theorem LinkedAlong.isSpherePower {k : ℕ} (h : LinkedAlong p K a K' a') (hK : IsSpherePower k K) :
    IsSpherePower k K' := by
  obtain ⟨c, q, Φ, f, θ, -, -, -, -, hf, -, rfl, -⟩ := h
  obtain ⟨f', hf', hff⟩ := hf.exists_reverse
  exact isSpherePower_image hK (hf.contDiff.comp (contDiff_prodMk_right 1))
    (hf'.contDiff.comp (contDiff_prodMk_right 1)) fun y hy =>
      (hff 1 y hy).trans (by rw [sub_self, hf.zero y hy])

end SeidelSmith
