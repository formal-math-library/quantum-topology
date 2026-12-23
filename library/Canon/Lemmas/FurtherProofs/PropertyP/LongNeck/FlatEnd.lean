/-
The slices of flat connections on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CarriedFrames
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlowNeckEnds

/-!
# Flat connections on a product end

The slices of a flat connection on a product end are gauge equivalent to each other, and so they are
gauge equivalent to the limit of the connection.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.exists_carriesFrames_of_isAsymptotic`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {A : Fin 4 → M → ℍ[ℝ]} {X : Fin 3 → N → ℍ[ℝ]}

/-- **The slices of a flat connection** on a product end are gauge equivalent to its limit. -/
theorem IsProductEnd.exists_carriesFrames_of_isAsymptotic (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hA : IsConnection I q A)
    (hflat : ∀ x, 0 < τ x → ∀ i k, curvature he A i k x = 0) (hX : IsConnection J q X)
    (hAX : IsAsymptotic q hf R j A X) {t : ℝ} (h0 : 0 < t) :
    ∃ u, CarriesFrames q (IsFlatFrameAt I e A fun y => j (t, y)) (IsFlatFrameAt J f X id)
      univ u := by
  have : LocallyPathConnectedSpace H' := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H' N
  have : ContinuousConstSMul G N := ⟨fun g => (ht'.contMDiff_smul g).continuous⟩
  let β (s : ℝ) (i : Fin 3) (y : N) : ℍ[ℝ] := productForm R j A i.succ (s, y)
  have hβ {s : ℝ} (hs : 0 < s) : IsConnection J q (β s) :=
    (h.isConnectionPath he ht ht' hA (φ := fun _ => s) contDiff_const fun _ => hs).isConnection 0
  have hre : ∀ i x, (A i x).re = 0 := fun i => (hA i).2.1
  have hjc {s : ℝ} (hs : 0 < s) (y : N) : ContMDiffAt J I ∞ (fun y => j (s, y)) y :=
    (h.contMDiffAt (p := (s, y)) hs).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hτ {s : ℝ} (hs : 0 < s) (y : N) : ∀ᶠ x in 𝓝 (j (s, y)), ∀ i k, curvature he A i k x = 0 := by
    filter_upwards [j.open_target.mem_nhds (j.map_source (h.mem_source (p := (s, y)) hs))] with x hx
    exact hflat x (h.target_eq.subset hx)
  -- the slices
  have h1 {s : ℝ} (hs : 0 < s) : CarriesFrames q (IsFlatFrameAt I e A fun y => j (s, y))
      (IsFlatFrameAt J f (β s) id) univ 1 :=
    carriesFrames_one_of_pullback (φ := fun y => j (s, y)) isOpen_univ
      (contMDiffOn_univ.2 (hjc hs)) (mapsTo_univ _ _) fun y _ i => ⟨R y i.succ, by
        refine Eq.trans ?_ (h.mfderiv_eq (s, y) i.succ hs)
        have h2 : mfderiv J (𝓘(ℝ, ℝ).prod J) (fun y : N => (s, y)) y (f i y) =
            InstantonFloer.cylinderFrame f i.succ (s, y) :=
          DFunLike.congr_fun mfderiv_prod_right (f i y)
        rw [← h2]
        exact mfderiv_comp_apply y ((h.contMDiffAt (p := (s, y)) hs).mdifferentiableAt (by simp))
          ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)) (f i y), rfl⟩
  have hfr {s : ℝ} (hs : 0 < s) (y : N) : ∃ v, IsFlatFrameAt I e A (fun y => j (s, y)) y v :=
    IsFlatFrameAt.exists_of_flat hA (hτ hs y)
  have h2 {s : ℝ} (hs : 0 < s) : IsGaugeEquivalent f q (β s) (β t) := by
    have hst : ∀ r ∈ Icc (0 : ℝ) 1, 0 < t + r * (s - t) := fun r hr => by
      nlinarith [hr.1, hr.2, mul_nonneg hr.1 hs.le, mul_nonneg (sub_nonneg.2 hr.2) h0.le]
    obtain ⟨c, h2⟩ := exists_carriesFrames_of_homotopy (he := he)
      (F := fun p : ℝ × N => j (t + p.1 * (s - t), p.2)) ht hA isOpen_univ (fun _ _ _ => trivial)
      (fun p hp => ((h.contMDiffAt (p := (t + p.1 * (s - t), p.2)) (hst p.1 hp.1)).continuousAt.comp
        (f := fun p : ℝ × N => (t + p.1 * (s - t), p.2)) (by fun_prop)).continuousWithinAt)
      (fun r hr g y _ => h.smul g _ y (hst r hr)) fun r hr y _ => hτ (hst r hr) y
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at h2
    refine (((h1 hs).symm hf (fun i => (hβ hs i).2.1) (fun y _ => continuousAt_id) fun y _ =>
      hfr hs y).trans (h2.trans (h1 h0))).isGaugeEquivalent fun y => ?_
    obtain ⟨v, hv⟩ := hfr hs y
    exact ⟨_, (h1 hs).frame_mul y trivial v hv⟩
  -- the limit
  have h3 := eventually_isGaugeEquivalent_of_near hf ht' (hβ h0) hX
  obtain ⟨ε, h3, hε⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨a, ha, hA'⟩ := hAX ε hε
  obtain ⟨w, hw, hwX⟩ := (hA' a le_rfl).exists_gauge
  obtain ⟨v, hv, hva⟩ := h2 ha
  obtain ⟨u, hu⟩ := exists_carriesFrames_of_isGaugeEquivalent (h3 (β a) (β a) v w (hβ ha)
    (hβ ha) hv hw (fun i y => by rw [hva, sub_self, norm_zero]; exact (le_of_lt hε)) hwX
      (by simpa using le_of_lt hε))
  exact ⟨_, (h1 h0).trans hu⟩

end FurtherProofs.PropertyP
