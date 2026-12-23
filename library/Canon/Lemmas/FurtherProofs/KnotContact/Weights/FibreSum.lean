/-
The third classes of a disc from any frames over it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibreAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.HalfPlaneTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Unique

/-!
# The third classes of a disc

The third class of a boundary arc counts fibre spheres.  Over a disc with pure chords at its
punctures, the sum of these classes can be read from any continuous frames over the half plane that
are nowhere opposite to the covectors, if their third coordinate along the boundary is known.

## Main results

* `KnotContact.LinkCoordinates.IsFramedDisc.exists_turn`: the angle between two frames over a disc.
* `KnotContact.LinkCoordinates.HasClasses.sum_eq`: the sum of the third classes.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact.LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- Near an exact framed chord the covectors have nearly the direction of its frame. -/
theorem FramedChord.IsExact.tendsto_direction {e : S.FramedChord} (he : e.IsExact) {u : ℂ → Phase}
    {m : ℝ} {l : Filter ℂ} (hl : ∀ᶠ z in l, z ∈ upperHalf)
    (h : Tendsto (fun z : ℂ => dist (unitCovector (u z)) (e.curve (z - m).arg)) l (𝓝 0)) :
    Tendsto (fun z => imQuat (direction (u z))) l (𝓝 (adPair e.frame).1) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h)
  filter_upwards [hl] with z hz
  have h1 : (z - m).arg ∈ Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 (by
    simpa [upperHalf] using hz), Complex.arg_le_pi _⟩
  rw [he _ h1, isometry_imQuat.dist_eq]
  exact le_max_right _ _

/-- **The angle between two frames over a disc.**  The frames over the covectors of a disc that are
nearest to two given frames differ by a continuous angle along the boundary, which has the same
limit at both ends. -/
theorem IsFramedDisc.exists_turn {ι : Type*} [Finite ι] {u : ℂ → Phase} {x : ι → ℝ}
    {e : ι → S.FramedChord} {c : S.FramedChord} (hu : S.IsFramedDisc u x e c)
    (he : ∀ i, (e i).IsExact) (hc : c.IsExact) {G : Fin 2 → ℂ → sphere (0 : ℍ[ℝ]) 1}
    {g : Fin 2 → sphere (0 : ℍ[ℝ]) 1} (hG : ∀ j, ContinuousOn (G j) upperHalf)
    (hg : ∀ j, Tendsto (G j) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (g j)))
    (hGu : ∀ j, ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → (adPair (G j z)).1 ≠ -imQuat (direction (u z)))
    (hgc : ∀ j, (adPair (g j)).1 ≠ -(adPair c.frame).1)
    (hGe : ∀ j i, (adPair (G j (x i))).1 ≠ -(adPair (e i).frame).1) :
    ∃ B : ℝ → ℝ, Continuous B ∧ (∃ b, Tendsto B atBot (𝓝 b) ∧ Tendsto B atTop (𝓝 b)) ∧
      ∀ t : ℝ, (∀ i, t ≠ x i) → nearestFrame (imQuat (direction (u t))) (G 1 t) =
        nearestFrame (imQuat (direction (u t))) (G 0 t) * halfTurn (2 * B t) := by
  let A : Set ℂ := {z | z ∈ upperHalf ∧ ∀ i, z ≠ x i}
  let P (z : ℂ) : ℍ[ℝ] := imQuat (direction (u z))
  let W (z : ℂ) : ℂ := frameTurn (nearestFrame (P z) (G 0 z)) (nearestFrame (P z) (G 1 z))
  -- limits
  have hlim {l : Filter ℂ} {T : ℍ[ℝ]} {h : Fin 2 → sphere (0 : ℍ[ℝ]) 1} (hT : T * T = -1)
      (hP : Tendsto P l (𝓝 T)) (hl : ∀ j, Tendsto (G j) l (𝓝 (h j)))
      (hne : ∀ j, (adPair (h j)).1 ≠ -T) :
      ‖frameTurn (nearestFrame T (h 0)) (nearestFrame T (h 1))‖ = 1 ∧
        Tendsto W l (𝓝 (frameTurn (nearestFrame T (h 0)) (nearestFrame T (h 1)))) :=
    ⟨norm_frameTurn ((adPair_nearestFrame hT (hne 1)).trans (adPair_nearestFrame hT (hne 0)).symm),
      tendsto_frameTurn (tendsto_nearestFrame hP (hl 0) (hne 0))
        (tendsto_nearestFrame hP (hl 1) (hne 1))⟩
  have hA : upperHalf ⊆ closure A := (Complex.closure_setOfPred_lt_im 0).symm.subset.trans
    (closure_mono fun z (hz : 0 < z.im) => ⟨hz.le, fun i hi => by simp [hi] at hz⟩)
  have hPA : ContinuousOn P A := isometry_imQuat.continuous.comp_continuousOn
    ((hu.continuousOn.snd.norm.inv₀ fun z hz => norm_ne_zero_iff.2
      (hu.fibre_ne_zero z hz.1 hz.2)).smul hu.continuousOn.snd)
  have hnear {z : ℂ} (hz : z ∈ A) := hlim
    (mul_self_imQuat_direction (hu.fibre_ne_zero z hz.1 hz.2)) (hPA z hz)
    (fun j => (hG j z hz.1).mono_left (nhdsWithin_mono _ fun _ h => h.1))
    fun j => hGu j z hz.1 hz.2
  have hWA : ContinuousOn W A := fun z hz => (hnear hz).2
  have hW (z) (hz : z ∈ upperHalf) : ∃ w, ‖w‖ = 1 ∧ Tendsto W (𝓝[A] z) (𝓝 w) := by
    by_cases hzA : ∀ i, z ≠ x i
    · exact ⟨_, hnear ⟨hz, hzA⟩⟩
    · push Not at hzA
      obtain ⟨i, rfl⟩ := hzA
      refine ⟨_, hlim (adPair_mem (e i).frame).1 ?_ (fun j => (hG j _ hz).mono_left
        (nhdsWithin_mono _ fun _ h => h.1)) fun j => hGe j i⟩
      exact ((he i).tendsto_direction (eventually_nhdsWithin_of_forall fun z hz => hz.1)
        (hu.tendsto i)).mono_left (nhdsWithin_mono _ fun z hz => ⟨hz.1, hz.2 i⟩)
  have hWc := continuousOn_extendFrom hA fun z hz => (hW z hz).imp fun _ h => h.2
  have hWn (z) (hz : z ∈ upperHalf) : ‖extendFrom A W z‖ = 1 := by
    obtain ⟨w, hw, h⟩ := hW z hz
    rwa [extendFrom_eq (hA hz) h]
  have hup : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf :=
    mem_inf_of_right (mem_principal_self _)
  have hfar : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 upperHalf, z ∈ A := hup.and <| eventually_all.2 fun i =>
    mem_inf_of_left (isCompact_singleton (x := (x i : ℂ))).compl_mem_cocompact
  obtain ⟨hl0, hl⟩ := hlim (adPair_mem c.frame).1 (hc.tendsto_direction (m := 0) hup
    (by simpa using hu.tendsto_top)) hg hgc
  obtain ⟨B, hB, hBW, b, hb, hb'⟩ := hasTurn_zero_of_forall_ne_zero hWc
    (fun z hz => norm_ne_zero_iff.1 (by rw [hWn z hz]; exact one_ne_zero))
    (hl.congr' (hfar.mono fun z hz => (extendFrom_extends hWA z hz).symm))
    (norm_ne_zero_iff.1 (by rw [hl0]; exact one_ne_zero))
  refine ⟨B, hB, ⟨b, hb, by simpa using hb'⟩, fun t ht => ?_⟩
  have ht' : (t : ℂ) ∈ A := ⟨by simp [upperHalf], fun i hi => ht i (Complex.ofReal_injective hi)⟩
  have h1 := mul_self_imQuat_direction (hu.fibre_ne_zero t ht'.1 ht'.2)
  refine eq_mul_halfTurn ((adPair_nearestFrame h1 (hGu 1 t ht'.1 ht'.2)).trans
    (adPair_nearestFrame h1 (hGu 0 t ht'.1 ht'.2)).symm) ?_
  have h2 := (hBW t).norm_eq
  rw [hWn t ht'.1, Complex.ofReal_one, one_mul] at h2
  exact (extendFrom_extends hWA t ht').symm.trans h2

/-- Functions of the first two coordinates that grow by whole turns along the knot. -/
theorem add_turns_of_periodic {γ : ℝ × ℝ → ℝ} {κ : ℤ}
    (h₀ : ∀ a, γ (a.1 + 2 * Real.pi, a.2) = γ a + 2 * Real.pi * κ)
    (h₁ : ∀ a, γ (a.1, a.2 + 2 * Real.pi) = γ a) (v : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    γ ((v + turns n) 0, (v + turns n) 1) = γ (v 0, v 1) + 2 * Real.pi * κ * n 0 := by
  have h2 : Function.Periodic (fun b => γ ((v + turns n) 0, b)) (2 * Real.pi) := fun b => h₁ (_, b)
  have h3 : Function.Periodic (fun a => γ (a, v 1) - κ * a) (2 * Real.pi) := fun a => by
    simp only [h₀ (a, v 1)]
    ring
  have h4 := h2.int_mul (n 1) (v 1)
  have h5 := h3.int_mul (n 0) (v 0)
  rw [mul_comm] at h4 h5
  refine h4.trans ?_
  simp only [Pi.add_apply, turns] at h5 ⊢
  linarith

/-- **The third classes of a disc, from any frames over it.**  If the boundary has the third
coordinate `γ + ν` for continuous frames `Q`, then the third classes are given by the first ones, by
the change of `ν` and by numbers of the chords. -/
theorem HasClasses.sum_eq {u : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x)
    {e : Fin k → S.FramedChord} {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ}
    (hu : S.IsFramedDisc u x e c) (hA : S.HasClasses u x e c A)
    (hp : ∀ t : ℝ, (∀ i, t ≠ x i) → (u t).1 ≠ p) (he : ∀ i, (e i).IsExact) (hc : c.IsExact)
    {Q : ℂ → sphere (0 : ℍ[ℝ]) 1} (hQ : ContinuousOn Q upperHalf) {q : sphere (0 : ℍ[ℝ]) 1}
    (hq : Tendsto Q (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 q))
    (hQu : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → (adPair (Q z)).1 ≠ -imQuat (direction (u z)))
    (hqc : (adPair q).1 ≠ -(adPair c.frame).1)
    (hQe : ∀ i, (adPair (Q (x i))).1 ≠ -(adPair (e i).frame).1)
    {γ : ℝ × ℝ → ℝ} (hγ : Continuous γ) {κ : ℤ}
    (hγ₀ : ∀ a, γ (a.1 + 2 * Real.pi, a.2) = γ a + 2 * Real.pi * κ)
    (hγ₁ : ∀ a, γ (a.1, a.2 + 2 * Real.pi) = γ a)
    {ν : ℝ → ℝ} (hν : Continuous ν) {ν₀ ν₁ : ℝ} (hν₀ : Tendsto ν atBot (𝓝 ν₀))
    (hν₁ : Tendsto ν atTop (𝓝 ν₁))
    (hQγ : ∀ t : ℝ, (∀ i, t ≠ x i) → ∀ a : ℝ × ℝ,
      torusPoint K S.normal a.1 a.2 = unitCovector (u t) →
        S.HasCoordinates (u t) (Q t) ![a.1, a.2, γ a + ν t]) :
    2 * Real.pi * ∑ j, (A j 2 : ℝ) = 2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (ν₁ - ν₀) + c.turn γ -
      ∑ i, (e i).turn γ := by
  obtain ⟨G, lift, hG, hGu, hGtop, hGx, hlift, hbot, htop, hsides⟩ := hA
  have hne {e : S.FramedChord} (he : e.IsExact) : (adPair e.frame).1 ≠ -(adPair e.frame).1 :=
    fun h => e.ne 0 ⟨le_rfl, Real.pi_pos.le⟩ (h.trans (by rw [he 0 ⟨le_rfl, Real.pi_pos.le⟩]))
  obtain ⟨B, hB, ⟨b, hb, hb'⟩, hBG⟩ := hu.exists_turn he hc (G := ![G, Q]) (g := ![c.frame, q])
    (Fin.forall_fin_two.2 ⟨hG.continuousOn, hQ⟩)
    (Fin.forall_fin_two.2 ⟨tendsto_const_nhds.congr' (EventuallyEq.symm
      (hGtop.filter_mono inf_le_left)), hq⟩)
    (Fin.forall_fin_two.2 ⟨hGu, hQu⟩) (Fin.forall_fin_two.2 ⟨hne hc, hqc⟩)
    (Fin.forall_fin_two.2 ⟨fun i =>
      (congrArg (fun g => (adPair g).1) (hGx i).self_of_nhds).trans_ne (hne (he i)), hQe⟩)
  let f (v : Fin 3 → ℝ) : ℝ := v 2 - γ (v 0, v 1)
  have hf : Continuous f := by fun_prop
  have hint (t : ℝ) (ht : ∀ i, t ≠ x i) :
      ∃ n : ℤ, (B t + f (lift t) - ν t) / (2 * Real.pi) = n := by
    have ht' : ∀ i, (t : ℂ) ≠ x i := fun i h => ht i (Complex.ofReal_injective h)
    have htu : (t : ℂ) ∈ upperHalf := by simp [upperHalf]
    obtain ⟨h1, h2⟩ := (hasCoordinates_iff (hp t ht) (hGu t htu ht')).1 (hlift t ht).2
    have h3 := ((hasCoordinates_iff (hp t ht) (hQu t htu ht')).1
      (hQγ t ht (lift t 0, lift t 1) h1)).2
    have h4 := h3.trans (hBG t ht)
    change _ = nearestFrame (imQuat (direction (u t))) (G t) * _ at h4
    rw [← h2, frameAt, frameAt, mul_assoc, ← halfTurn_add] at h4
    obtain ⟨n, hn⟩ := halfTurn_eq_iff.1 (mul_left_cancel h4)
    refine ⟨n, (div_eq_iff (by positivity)).2 ?_⟩
    simp at hn
    simp only [f]
    linarith
  have key := total_eq_jumps hx (G := fun t => (B t + f (lift t) - ν t) / (2 * Real.pi))
    (fun t ht => ⟨((hB.continuousAt.add (hf.continuousAt.comp (hlift t ht).1)).sub
      hν.continuousAt).div_const _, hint t ht⟩)
    (((hb'.add ((hf.tendsto _).comp htop)).sub hν₁).div_const _)
    (((hb.add ((hf.tendsto _).comp hbot)).sub hν₀).div_const _) fun i =>
      ⟨((((hB.tendsto _).mono_left nhdsWithin_le_nhds).add ((hf.tendsto _).comp (hsides i).1)).sub
        ((hν.tendsto _).mono_left nhdsWithin_le_nhds)).div_const _,
      ((((hB.tendsto _).mono_left nhdsWithin_le_nhds).add ((hf.tendsto _).comp (hsides i).2)).sub
        ((hν.tendsto _).mono_left nhdsWithin_le_nhds)).div_const _⟩
  have hfn (v : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
      f (v + turns n) = f v + 2 * Real.pi * n 2 - 2 * Real.pi * κ * n 0 := by
    simp only [f, add_turns_of_periodic hγ₀ hγ₁]
    simp [turns]
    ring
  have hsum (i : Fin k) : (B (x i) + f (e i).right - ν (x i)) / (2 * Real.pi) -
      (B (x i) + f ((e i).left + turns (A i.castSucc)) - ν (x i)) / (2 * Real.pi) =
      (κ * A i.castSucc 0 - A i.castSucc 2) - (e i).turn γ / (2 * Real.pi) := by
    rw [hfn]
    simp only [FramedChord.turn, f]
    field_simp
    ring
  simp only [Finset.sum_congr rfl fun i _ => hsum i] at key
  rw [hfn, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div] at key
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [FramedChord.turn, f] at key ⊢
  field_simp at key
  linarith

end KnotContact.LinkCoordinates

end
