/-
The canonical gauge of a twisted connection with small curvature on a torus end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndDescend
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusGauge

/-!
# The canonical gauge on a torus end

On a torus end a connection with small curvature is small in a gauge which is twisted up to signs.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.IsSignedGauge`: gauges twisted up to signs.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.exists_isSignedGauge`: the canonical gauge.
* `FurtherProofs.PropertyP.TorusEnd.IsSignedGauge.isTwistedOn`: comparison of gauges.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Gauge.CurvatureEstimates Gauge.RadialGauge

noncomputable section

namespace FurtherProofs.PropertyP.TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} (Φ : TorusEnd e G) {J : Set ℝ} {σ : Fin 3 ⊕ G → ℤˣ} {u v : Space 4 → ℍ[ℝ]}

/-- A smooth function of the coordinates of the end with values in the unit quaternions which is
periodic and twisted up to the signs `σ`. -/
structure IsSignedGauge (q : G → ℍ[ℝ]) (σ : Fin 3 ⊕ G → ℤˣ) (J : Set ℝ) (u : Space 4 → ℍ[ℝ]) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ u (slab J)
  norm_eq_one : ∀ y ∈ slab J, ‖u y‖ = 1
  add_single (i : Fin 3) : ∀ y ∈ slab J,
    u (y + torusPoint Φ.length (0, Pi.single i 1)) = σ (.inl i) • u y
  add_step (g : G) : ∀ y ∈ slab J, u (y + Φ.step g) = σ (.inr g) • (q g * u y * (q g)⁻¹)

/-- Functions are periodic if they do not change under the generators of the lattice. -/
theorem isSlicePeriodic_of_single {W : Type*} {ℓ : Fin 3 → ℝ} {f : Space 4 → W}
    (h : ∀ i, ∀ y ∈ slab J, f (y + torusPoint ℓ (0, Pi.single i 1)) = f y) :
    IsSlicePeriodic ℓ J f := by
  have hmem : ∀ {s : Space 4}, s 0 = 0 → ∀ {y : Space 4}, y ∈ slab J → y + s ∈ slab J :=
    fun hs y hy => by simpa using add_smul_mem_slab hs hy 1
  let S : AddSubgroup (Space 4) :=
    { carrier := {s | s 0 = 0 ∧ ∀ y ∈ slab J, f (y + s) = f y}
      zero_mem' := ⟨rfl, fun y _ => by rw [add_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun y hy => by
        rw [← add_assoc, hb.2 _ (hmem ha.1 hy), ha.2 y hy]⟩
      neg_mem' := fun {a} ha => ⟨by simp [ha.1], fun y hy => by
        have h1 : (-a) 0 = 0 := by simp [ha.1]
        have h2 := ha.2 _ (hmem h1 hy)
        rwa [neg_add_cancel_right, eq_comm] at h2⟩ }
  refine fun y hy n => (show _ ∈ S from ?_).2 y hy
  have h1 : ((0, fun i => (n i : ℝ)) : ℝ × (Fin 3 → ℝ)) = ∑ i, n i • (0, Pi.single i 1) := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Pi.single_apply]
  rw [h1, map_sum]
  exact S.sum_mem fun i _ => by
    rw [map_zsmul]
    exact S.zsmul_mem ⟨torusPoint_apply_zero _, h i⟩ (n i)

variable {Φ}

/-- Restriction to fewer times. -/
theorem IsSignedGauge.mono (h : Φ.IsSignedGauge q σ J u) {J' : Set ℝ} (hJ : J' ⊆ J) :
    Φ.IsSignedGauge q σ J' u where
  contDiffOn := h.contDiffOn.mono fun _ hy => hJ hy
  norm_eq_one y hy := h.norm_eq_one y (hJ hy)
  add_single i y hy := h.add_single i y (hJ hy)
  add_step g y hy := h.add_step g y (hJ hy)

/-- **Two gauges with the same signs** differ by a periodic twisted function. -/
theorem IsSignedGauge.isTwistedOn (hu : Φ.IsSignedGauge q σ J u) (hv : Φ.IsSignedGauge q σ J v)
    (hq : ∀ g, q g ≠ 0) : Φ.IsTwistedOn q J fun y => u y * (v y)⁻¹ where
  isSlicePeriodic := isSlicePeriodic_of_single fun i y hy => by
    rw [hu.add_single i y hy, hv.add_single i y hy]
    rcases Int.units_eq_one_or (σ (.inl i)) with h | h <;> simp [h]
  add_step g y hy := by
    rw [hu.add_step g y hy, hv.add_step g y hy]
    rcases Int.units_eq_one_or (σ (.inr g)) with h | h <;> simp [h, hq g, mul_assoc]

variable (Φ) [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **The canonical gauge on a torus end.**  In it a connection is bounded by its curvature on the
slices. -/
theorem exists_isSignedGauge (ht : IsTwist e q) (hq : HasNoInvariants q)
    (he : IsLocalFrameOn I E ∞ e univ) : ∃ m > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (J : Set ℝ),
      IsConnection I q A → IsOpen J → J.OrdConnected → J ⊆ Ioi 0 →
      (∀ y ∈ slab J, √(energyDensity he A (Φ.coord y)) ≤ m) →
      ∃ σ u, Φ.IsSignedGauge q σ J u ∧ ∀ y ∈ slab J, ∀ ρ,
        (∀ z : Space 4, z 0 = y 0 → √(energyDensity he A (Φ.coord z)) ≤ ρ) →
        ∀ i, ‖transformed u (Φ.form he A i) (basisVec i) y‖ ≤ C * ρ := by
  obtain ⟨g, g', hg⟩ := Φ.exists_anticommute ht hq
  set s : Fin 2 → Space 4 := ![Φ.step g, Φ.step g'] with hs
  have hs0 : ∀ j, s j ≠ 0 := fun j => by
    fin_cases j
    · exact Φ.step_ne_zero ht hg
    · exact Φ.step_ne_zero (h := g) ht (by rw [hg, neg_neg])
  set L : ℝ := 1 + ∑ k, ∑ j, |s k j|
  have hL0 : 0 < L := by positivity
  have hL : ∀ k, ∑ j, |s k j| ≤ L := fun k => by
    have := Finset.single_le_sum (f := fun k => ∑ j, |s k j|) (fun k _ => by positivity)
      (Finset.mem_univ k)
    linarith
  refine ⟨(6 * (L * L))⁻¹, by positivity, 16 * L, fun A J hA hJ hJc hJ0 hm => ?_⟩
  have hF := fun (y : Space 4) (hy : 0 < y 0) ρ => Φ.norm_curv_form_le (he := he) hA hy (ρ := ρ)
  have hp := Φ.isTwistedPair_form (he := he) ht hA hJ0 hg
  have hLm : L * (L * (2 * (6 * (L * L))⁻¹)) ≤ 1 / 3 := by
    refine le_of_eq ?_
    field_simp
    norm_num
  obtain ⟨u, hu, hu1, hus, hub⟩ := hp.exists_gauge hJ hJc
    (fun i => (Φ.contDiffOn_form (fun i => (hA i).1) i).mono fun y hy => hJ0 hy)
    (fun i y _ => Φ.re_form (fun i => (hA i).2.1) i y) hs0 hL (by positivity) hLm
    fun y hy => hF y (hJ0 hy) _ (hm y hy)
  have hsign : ∀ s' q', IsTwistedTranslation J (Φ.form he A) s' q' →
      (∀ k, q' * (![q g, q g'] : Fin 2 → ℍ[ℝ]) k = (![q g, q g'] : Fin 2 → ℍ[ℝ]) k * q' ∨
        q' * (![q g, q g'] : Fin 2 → ℍ[ℝ]) k = -((![q g, q g'] : Fin 2 → ℍ[ℝ]) k * q')) →
      ∃ ε : ℤˣ, ∀ y ∈ slab J, u (y + s') = ε • (q' * u y * q'⁻¹) := fun s' q' h1 h2 => by
    rcases hus s' q' h1 h2 with h3 | h3
    · exact ⟨1, fun y hy => by rw [h3 y hy, one_smul]⟩
    · exact ⟨-1, fun y hy => by rw [h3 y hy]; simp⟩
  choose σ₁ h1 using fun i : Fin 3 => hsign (torusPoint Φ.length (0, Pi.single i 1)) 1
    ⟨torusPoint_apply_zero _, norm_one, fun j y hy => by
      have h3 := Φ.isSlicePeriodic_form (he := he) (A := A) hJ0 j y hy (Pi.single i 1)
      have h4 : (fun l => ((Pi.single i 1 : Fin 3 → ℤ) l : ℝ)) = Pi.single i 1 := by
        ext l
        simp [Pi.single_apply]
      rw [h4] at h3
      simpa using h3⟩ fun k => Or.inl (by simp)
  choose σ₂ h2 using fun g₁ : G => hsign (Φ.step g₁) (q g₁)
    (Φ.isTwistedTranslation_form ht hA hJ0 g₁) fun k => by
      fin_cases k
      · exact Φ.commute_or_anticommute ht g₁ g
      · exact Φ.commute_or_anticommute ht g₁ g'
  refine ⟨Sum.elim σ₁ σ₂, u, ⟨hu, hu1, fun i y hy => ?_, h2⟩, fun y hy ρ hρ i => ?_⟩
  · simpa using h1 i y hy
  · refine (hub y hy i (2 * ρ) fun z hz => hF z ?_ ρ (hρ z hz)).trans_eq (by ring)
    rw [hz]
    exact hJ0 hy

end FurtherProofs.PropertyP.TorusEnd
