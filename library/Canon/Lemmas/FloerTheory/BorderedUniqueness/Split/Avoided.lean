/-
Points near which the structures are standard and the multiplicities vanish are avoided.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.DivisorIsolated

/-!
# Avoided points

Let a holomorphic disc be given and let `p` be no point of its end, such that at the tuples with a
point near `p` the structures are the complex structure and at the points near `p` off the curves
the multiplicity of the class is zero.  The points near `p` off the curves are avoided by
positivity.  So `p` is avoided: inside, a point that stays would be a point of the end and any
other meets nearby points off the curves, and a point met on the boundary is near points met
inside.

## Main results

* `FloerTheory.BorderedUniqueness.notMem_points_of_standard`: the point is avoided.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- In the open disc a point off the curves with multiplicity zero, near which the structures are
standard, is avoided. -/
theorem notMem_points_of_multiplicity_zero
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) {V : Set S} (hV : IsOpen V)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : SymmetricProductSpace S d, (∃ r ∈ points t, r ∈ V) →
      ∀ w : Fin d → ℂ, J s t w = Complex.I • w)
    {q : S} (hqV : q ∈ V) (hqa : ∀ k, q ∉ a k) (hqb : ∀ k, q ∉ b k)
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk a b q φ 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : q ∉ points (diskExtension u z) := fun hqz => by
  obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le (Bubble.isOpen_setOf_exists_mem hV)
    hqa hqb (fun t ⟨j, hj⟩ => ⟨q, SymmetricProductSpace.mem_points_mk.2 ⟨j, hj⟩, hqV⟩) h0
    hu.2.choose hu.2.choose_spec.1
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (V := {t : SymmetricProductSpace S d | ∃ r ∈ points t, r ∈ V}) hJ hu)
  have hempty := (ncard_eq_zero hfin).1 (by omega)
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  refine (eq_empty_iff_forall_notMem.1 hempty) ((stripInv z).re, (stripInv z).im)
    ⟨⟨⟨re_stripInv_pos hz', re_stripInv_lt_one hz'⟩, mem_univ _⟩, ?_⟩
  show q ∈ points (diskExtension u (stripMap (_ + _ * Complex.I)))
  rwa [Complex.re_add_im, HeegaardFloer.stripMap_stripInv hz']

/-- **Avoided points.**  A point near which the structures are standard and the multiplicities
off the curves vanish is a point of the disc nowhere, unless it is one of the end. -/
theorem notMem_points_of_standard
    (hdense : Dense (⋃ k, a k ∪ b k)ᶜ)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ)
    {V : Set S} (hV : IsOpen V)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : SymmetricProductSpace S d, (∃ r ∈ points t, r ∈ V) →
      ∀ w : Fin d → ℂ, J s t w = Complex.I • w)
    (h0 : ∀ q ∈ V, (∀ k, q ∉ a k) → (∀ k, q ∉ b k) →
      HasClassMultiplicity SymmetricProductSpace.mk a b q φ 0)
    {p : S} (hpV : p ∈ V) (hpy : p ∉ points y) (z : closedBall (0 : ℂ) 1) :
    p ∉ points (u z) := by
  classical
  set f := diskExtension u with hf
  set A : Set S := (⋃ k, a k ∪ b k)ᶜ with hA
  have hfc : ContinuousOn f (closedBall (0 : ℂ) 1) := StripDisc.continuousOn_diskExtension
  have hclosed : ∀ q : S, IsClosed {t : SymmetricProductSpace S d | q ∈ points t} := fun q => by
    rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage]
    have : SymmetricProductSpace.mk ⁻¹' {t : SymmetricProductSpace S d | q ∈ points t} =
        ⋃ i, {P : Fin d → S | P i = q} := by
      ext P
      simp [SymmetricProductSpace.mem_points_mk]
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  set V' : Set S := V \ {q | q ∈ points y}
  have hV' : IsOpen V' := hV.sdiff
    ((points y).toFinset.finite_toSet.subset fun q hq => Multiset.mem_toFinset.2 hq).isClosed
  -- no interior parameter meets a point near `p` which is none of the end
  have key : ∀ w ∈ ball (0 : ℂ) 1, ∀ q ∈ points (f w), q ∉ V' := by
    intro w hw q hqw hqV
    have hin := Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (V := {t : SymmetricProductSpace S d | ∃ r ∈ points t, r ∈ V}) hJ hu
    have hhol : ∀ v ∈ ball (0 : ℂ) 1, q ∈ points (f v) → ∀ᶠ η in 𝓝 v,
        MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f η ∧
          planeDeriv f η Complex.I = Complex.I • planeDeriv f η 1 := fun v hv hqv => by
      filter_upwards [isOpen_ball.mem_nhds hv,
        (hfc.continuousAt (closedBall_mem_nhds_of_mem hv)).preimage_mem_nhds
          ((Bubble.isOpen_setOf_exists_mem hV).mem_nhds ⟨q, hqv, hqV.1⟩)] with η hη hηV
      exact ⟨((hin.contMDiffOn η hη).contMDiffAt (isOpen_ball.mem_nhds hη)).mdifferentiableAt
        (by simp), hin.equation η hη hηV⟩
    have hwc : ContinuousAt f w := hfc.continuousAt (closedBall_mem_nhds_of_mem hw)
    rcases Bubble.eventually_mem_points_or_notMem hwc (hhol w hw hqw) hqw with hall | hiso
    · -- a point that stays is a point of the end
      set Z := {v : ℂ | q ∈ points (f v)}
      have hcl : ∀ v ∈ closedBall (0 : ℂ) 1, v ∈ closure (interior Z ∩ ball 0 1) → v ∈ Z :=
        fun v hv hvc => (hclosed q).closure_subset
          (((hfc v hv).mono fun c hc => ball_subset_closedBall hc.2).mem_closure hvc
            fun c hc => interior_subset (s := Z) hc.1)
      have hsub : ball (0 : ℂ) 1 ⊆ interior Z := by
        refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
          isOpen_interior ⟨w, hw, mem_interior_iff_mem_nhds.2 hall⟩ fun v ⟨hv, hvb⟩ => ?_
        have hvZ : v ∈ Z := hcl v (ball_subset_closedBall hvb)
          (mem_closure_iff_nhds.2 fun t ht => by
            obtain ⟨c, hct, hc⟩ := mem_closure_iff_nhds.1 hv _
              (inter_mem ht (isOpen_ball.mem_nhds hvb))
            exact ⟨c, hct.1, hc, hct.2⟩)
        rcases Bubble.eventually_mem_points_or_notMem (hfc.continuousAt
          (closedBall_mem_nhds_of_mem hvb)) (hhol v hvb hvZ) hvZ with h | h
        · exact mem_interior_iff_mem_nhds.2 h
        obtain ⟨c, hc, hcZ⟩ := mem_closure_iff_nhds.1 hv _ (eventually_nhdsWithin_iff.1 h)
        rcases eq_or_ne c v with rfl | hne
        · exact hcZ
        · exact absurd (interior_subset hcZ) (hc hne)
      have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
      have hqI := hcl Complex.I hI (closure_mono (subset_inter hsub subset_rfl)
        (by rw [closure_ball _ one_ne_zero]; exact hI))
      have htop : f Complex.I = y := by
        rw [hf, StripDisc.diskExtension_apply hI]
        exact hu.2.choose.2.1 _ rfl
      exact hqV.2 (htop ▸ hqI)
    · -- otherwise a nearby point off the curves is met
      obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (inter_mem (isOpen_ball.mem_nhds hw) (inter_mem (eventually_nhdsWithin_iff.1 hiso)
          (hwc.preimage_mem_nhds
            ((Bubble.isOpen_setOf_exists_mem hV').mem_nhds ⟨q, hqw, hqV⟩))))
      have : (𝓝[A] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense q)
      obtain ⟨q', ⟨v, hv, hvq⟩, hq'V, hq'A⟩ := ((Bubble.eventually_exists_mem_points
        (l := 𝓝[A] q) (f := fun _ => f) (g := f) (q := id)
        (O := {t : SymmetricProductSpace S d | ∃ c ∈ points t, c ∈ V})
        (Bubble.isOpen_setOf_exists_mem hV) hr ⟨q, hqw, hqV.1⟩ hqw
        (fun v hv hvq => by_contra fun hne => (hrs hv).2.1 hne hvq)
        (hfc.mono fun v hv => ball_subset_closedBall (hrs hv).1)
        (fun v hv => ((hfc v (ball_subset_closedBall (hrs hv).1)).mono fun c hc =>
          ball_subset_closedBall (hrs hc).1).tendsto.comp tendsto_snd)
        (tendsto_id.mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun _ v hv =>
          ⟨((hin.contMDiffOn v (hrs (ball_subset_closedBall hv)).1).contMDiffAt
            (isOpen_ball.mem_nhds (hrs (ball_subset_closedBall hv)).1)).mdifferentiableAt
              (by simp),
          hin.equation v (hrs (ball_subset_closedBall hv)).1⟩)).and
        ((eventually_nhdsWithin_of_eventually_nhds (hV.eventually_mem hqV.1)).and
          eventually_mem_nhdsWithin)).exists
      rw [hA, mem_compl_iff, mem_iUnion, not_exists] at hq'A
      exact notMem_points_of_multiplicity_zero hu hV hJ hq'V (fun k h => hq'A k (Or.inl h))
        (fun k h => hq'A k (Or.inr h)) (h0 q' hq'V (fun k h => hq'A k (Or.inl h))
          fun k h => hq'A k (Or.inr h)) (hrs (ball_subset_closedBall hv)).1 hvq
  intro hp
  have hmem : f (z : ℂ) ∈ closure (f '' ball (0 : ℂ) 1) := by
    refine ContinuousOn.image_closure (by rwa [closure_ball (0 : ℂ) one_ne_zero]) ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_image_of_mem f z.2
  obtain ⟨-, ⟨q, hq, hqV⟩, ⟨w, hw, rfl⟩⟩ :=
    mem_closure_iff.1 hmem _ (Bubble.isOpen_setOf_exists_mem hV')
      ⟨p, by rwa [hf, StripDisc.diskExtension_apply z.2], hpV, hpy⟩
  exact key w hw q hq hqV

end FloerTheory.BorderedUniqueness

end
