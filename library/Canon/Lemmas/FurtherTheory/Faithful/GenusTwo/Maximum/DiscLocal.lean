/-
Discs around a reducible class from an estimate near it.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Cone
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalRatio
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Disc
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Separation

/-!
# Discs around a reducible class from an estimate near it

Whether there are discs around a class in the homogeneous coordinates of the moduli space of genus
two depends only on the classes near it, since the points of a small disc are near its centre.

## Main results

* `FurtherTheory.Faithful.hasDisc_of_eventually`: the discs exist if there is a local estimate.
-/

open FlatConnection QuantumRep.SUn Filter Set Topology
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- **The discs exist if the classes near the given one satisfy an estimate** on one slice. -/
theorem hasDisc_of_eventually {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}
    (hx : Szego.IsTriple (markingHom h) x m)
    {β : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) → ℂ}
    {f : Q.Total → Fin 4 → ℂ}
    (hf : ∀ y, IsSolutionAt Q 0 (spinorLocus h) (szegoCoordinates h x) β f y) {p₀ : Q.Total}
    (hD : Q.proj p₀ ∉ spinorLocus h)
    (H : ∀ ζ : ℝ, 0 < ζ → ∃ v : Fin 4 → ℂ, v 0 = 0 ∧ ∀ᶠ y in 𝓝 (Q.proj p₀), ∀ s : ℂ, s ≠ 0 →
      szegoCoordinates h x y = szegoCoordinates h x (Q.proj p₀) + s • v → ∀ p, Q.proj p = y →
        Real.log ‖f p₀ 0‖ - Real.log ‖f p 0‖ < ζ * (Tip.kink y - Tip.kink (Q.proj p₀))) :
    HasDisc Q f p₀ := by
  intro ζ hζ
  obtain ⟨v, hv0, hv⟩ := H ζ hζ
  obtain ⟨N, hN, hNo, hN₀⟩ := eventually_nhds_iff.1 hv
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p => (hf _).continuousAt p rfl
  have h0 : f p₀ 0 ≠ 0 := (hf _).base_ne_zero rfl hD
  -- the coordinates of a point on the slice
  have key : ∀ (s a : ℂ) p, f p₀ + s • v = a • f p → Q.proj p ∉ spinorLocus h ∧
      a * f p 0 = f p₀ 0 ∧ szegoCoordinates h x (Q.proj p) =
        szegoCoordinates h x (Q.proj p₀) + (s / f p₀ 0) • v := fun s a p hp => by
    have h1 : a * f p 0 = f p₀ 0 := by simpa [hv0] using (congrFun hp 0).symm
    have h2 : Q.proj p ∉ spinorLocus h := fun h2 =>
      h0 (by rw [← h1, (hf _).base_eq_zero p rfl h2, mul_zero])
    refine ⟨h2, h1, smul_right_injective _ h0 ?_⟩
    show f p₀ 0 • szegoCoordinates h x (Q.proj p) = f p₀ 0 • (_ + _)
    rw [smul_add, ← (hf _).eq_smul p₀ rfl hD, smul_smul, mul_div_cancel₀ _ h0, hp]
    conv_rhs => rw [(hf _).eq_smul p rfl h2]
    rw [smul_smul, h1]
  -- the points far from the given one are not on small slices
  set S : Set (Fin 4 → ℂ) := (fun q : ℂ × Q.Total => q.1 • f q.2) '' (univ ×ˢ (Q.proj ⁻¹' N)ᶜ)
  have hS : IsClosed S := isClosedMap_smul hcont (fun p => (hf _).ne_zero p rfl) _
    (isClosed_univ.prod (hNo.preimage (isOpenQuotientMap_proj Q).continuous).isClosed_compl)
  have hpS : f p₀ ∉ S := by
    rintro ⟨⟨a, p⟩, ⟨-, hp⟩, he⟩
    obtain ⟨h1, -, h2⟩ := key 0 a p (by simpa using he.symm)
    rw [zero_div, zero_smul, add_zero] at h2
    exact hp (by rwa [mem_preimage, injOn_szegoCoordinates hh hx h1 hD h2])
  have hs : Tendsto (fun s : ℂ => f p₀ + s • v) (𝓝 0) (𝓝 (f p₀)) := by
    have h1 : Continuous fun s : ℂ => f p₀ + s • v := by fun_prop
    simpa using h1.tendsto 0
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff_ball.1
    (hs.eventually (hS.isOpen_compl.mem_nhds hpS))
  refine ⟨v, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr s hsr a p hp
  obtain ⟨-, h1, h2⟩ := key s a p hp
  have hpN : Q.proj p ∈ N := by
    by_contra hpN
    exact hδS s (by rw [mem_ball_zero_iff, hsr]; exact hr.2) ⟨(a, p), ⟨mem_univ _, hpN⟩, hp.symm⟩
  have hs0 : s ≠ 0 := norm_pos_iff.1 (hsr ▸ hr.1)
  have h3 := hN _ hpN _ (div_ne_zero hs0 h0) h2 p rfl
  have ha : a ≠ 0 := fun ha => h0 (by rw [← h1, ha, zero_mul])
  have hp0 : f p 0 ≠ 0 := fun h => h0 (by rw [← h1, h, mul_zero])
  rwa [← Real.log_lt_iff_lt_exp (norm_pos_iff.2 ha), ← add_sub_cancel_right (Real.log ‖a‖)
    (Real.log ‖f p 0‖), ← Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hp0),
    ← norm_mul, h1]

end FurtherTheory.Faithful
