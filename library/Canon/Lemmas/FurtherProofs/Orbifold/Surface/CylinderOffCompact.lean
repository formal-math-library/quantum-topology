/-
Parts of four-orbifolds which are cylinders off a compact set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.BetweenFixed
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TimeMap

/-!
# Cylinders off a compact set

A four-orbifold may contain the cylinder over a closed three-orbifold off a compact set.  A part of
it between two graphs is then the same part of the whole cylinder, if the rest lies between them.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsPart.exists_isPart_between`: parts of the cylinder.
* `FurtherProofs.Orbifold.Bordism.IsPart.exists_isIsomorphism_of_cylinder`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : 𝒮}
  {ι κ : Type} {K : ι → 𝒮} {K' : κ → 𝒮}
  {X Y : Bordism (Sum.elim (fun _ : Unit => N) K) (Sum.elim (fun _ : Unit => N) K')}

namespace Bordism.IsPart

variable {V : Set (ℝ × (datum N).Slice)}
  {e : ∀ i, ℝ × (datum (Sum.elim (fun _ : Unit => N) K i)).Slice → ℝ × (datum N).Slice}
  {e' : ∀ k, ℝ × (datum (Sum.elim (fun _ : Unit => N) K' k)).Slice → ℝ × (datum N).Slice}
  {m : ∀ i, ℝ × (datum (Sum.elim (fun _ : Unit => N) K i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : ∀ k, ℝ × (datum (Sum.elim (fun _ : Unit => N) K' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {a : OpenPartialHomeomorph X.Space (ℝ × (datum N).Slice)} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {φ : OpenPartialHomeomorph (ℝ × (datum N).Slice) M} {h h' : C((datum N).Slice, ℝ)}

/-- **Cylinders off a compact set.**  The bordism `X` is the part `V` of the cylinder over `N`.  If
its other ends and the complement of `V` lie between the graphs of `h` and `h'`, then it is also
what lies of `V` between the graphs, in another four-orbifold.  From some time on the first ends are
halves of necks along the graphs. -/
theorem exists_isPart_between (hX : X.IsPart (datum N).bundle.cylinder V e e' m m' a R)
    (hφ : (datum N).bundle.cylinder.AgreesAlong F.toMetricBundle φ)
    (hs : V ∩ {p | h p.2 < p.1 ∧ p.1 < h' p.2} ⊆ φ.source) (hh : IsSmoothFunction (𝓡 3) h)
    (hh' : IsSmoothFunction (𝓡 3) h') {δ ε ε' β β' : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε' : 0 < ε')
    (hlt : ∀ y, h y + 2 * δ ≤ h' y) (hV : ∀ p ∉ V, p.1 ∈ Icc (h p.2 + δ) (h' p.2 - δ))
    (he : ∀ p : ℝ × (datum N).Slice, p.1 < -1 → e (.inl ()) p = (p.1 - β, p.2))
    (he' : ∀ p : ℝ × (datum N).Slice, 1 < p.1 → e' (.inl ()) p = (p.1 + β', p.2))
    (hK : ∀ i p, p.1 < -1 →
      (e (.inr i) p).1 ∈ Icc (h (e (.inr i) p).2 + δ) (h' (e (.inr i) p).2 - δ))
    (hK' : ∀ k p, 1 < p.1 →
      (e' (.inr k) p).1 ∈ Icc (h (e' (.inr k) p).2 + δ) (h' (e' (.inr k) p).2 - δ)) :
    ∃ f f' b S, X.IsPart F (φ '' (V ∩ {p | h p.2 < p.1 ∧ p.1 < h' p.2})) f f' m m' b S ∧
      (∃ r, (∀ p : ℝ × (datum N).Slice, p.1 < -r →
        f (.inl ()) p = φ (h p.2 + ε * (1 - p.1)⁻¹, p.2)) ∧
        ∀ p : ℝ × (datum N).Slice, r < p.1 →
          f' (.inl ()) p = φ (h' p.2 - ε' * (1 + p.1)⁻¹, p.2)) ∧
      (∀ i p, p.1 < -1 → f (.inr i) p = φ (e (.inr i) p)) ∧
      ∀ k p, 1 < p.1 → f' (.inr k) p = φ (e' (.inr k) p) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y, -C ≤ h y ∧ h' y ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range h.continuous).bddBelow
    obtain ⟨C', hC'⟩ := (isCompact_range h'.continuous).bddAbove
    exact ⟨max (-C) C', fun y => ⟨neg_le.1 ((neg_le_neg (hC ⟨y, rfl⟩)).trans (le_max_left _ _)),
      (hC' ⟨y, rfl⟩).trans (le_max_right _ _)⟩⟩
  obtain ⟨u, r, hu, -, H⟩ := exists_time_fixed hδ hε hε' β β' C
  have H (y) := H (h y) (h' y) (hC y).1 (hC y).2 (hlt y)
  have hu' : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3))
      fun p : ℝ × (datum N).Slice => u (p.1, h p.2, h' p.2) := by
    have h1 (f : C((datum N).Slice, ℝ)) (hf : IsSmoothFunction (𝓡 3) f) :
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × Cover (𝓡 3) (datum N).Slice => f (proj q.2) :=
      ContMDiff.comp (g := f ∘ proj) hf contMDiff_snd
    exact hu.contMDiff.comp (contMDiff_fst.prodMk_space ((h1 h hh).prodMk_space (h1 h' hh')))
  obtain ⟨J, hJs, hJ, hJF⟩ := (datum N).bundle.toMetricBundle.exists_agreesAlong_time hu'
    fun p => (H p.2).1 p.1
  have hJ' {p : ℝ × (datum N).Slice} (hp : p.1 ∈ Icc (h p.2 + δ) (h' p.2 - δ)) : J p = p :=
    (hJ p).trans (Prod.ext ((H p.2).2.2.1 _ hp) rfl)
  have hJV : J '' V = V ∩ {p | h p.2 < p.1 ∧ p.1 < h' p.2} := by
    have h1 (p) : J p ∈ {p | h p.2 < p.1 ∧ p.1 < h' p.2} := by
      rw [hJ]
      exact (H p.2).2.1.le ⟨p.1, rfl⟩
    refine subset_antisymm (image_subset_iff.2 fun p hp => ⟨?_, h1 p⟩) fun p hp => ?_
    · by_contra h2
      have h3 : J p = p := J.injOn (hJs.ge trivial) (hJs.ge trivial) (hJ' (hV _ h2))
      exact h2 ((congrArg (· ∈ V) h3).mpr hp)
    · obtain ⟨t, ht⟩ := (H p.2).2.1.ge hp.2
      have h2 : J (t, p.2) = p := (hJ _).trans (Prod.ext ht rfl)
      refine ⟨_, ?_, h2⟩
      by_contra h3
      exact h3 ((congrArg (· ∈ V) ((hJ' (hV _ h3)).symm.trans h2)).mpr hp.1)
  have h1 := (hX.trans (F' := (datum N).bundle.cylinder) (S := fun _ => .refl ℝ ℍ[ℝ]) hJF.isPositive
    (fun _ _ _ => rfl) hJF.isCovered fun p _ => hJs.ge trivial).trans (F' := F)
      (S := fun _ => .refl ℝ ℍ[ℝ]) hφ.isPositive (fun _ _ _ => rfl) hφ.isCovered (hJV.le.trans hs)
  rw [hJV] at h1
  refine ⟨_, _, _, _, h1, ⟨max 1 r, fun p hp => ?_, fun p hp => ?_⟩,
    fun i p hp => congrArg φ (hJ' (hK i p hp)), fun k p hp => congrArg φ (hJ' (hK' k p hp))⟩
  · show φ (J (e (.inl ()) p)) = _
    rw [he p (hp.trans_le (neg_le_neg (le_max_left _ _))), hJ]
    exact congrArg (fun t => φ (t, p.2)) ((H p.2).2.2.2.1 p.1
      (hp.le.trans (neg_le_neg (le_max_right _ _))))
  · show φ (J (e' (.inl ()) p)) = _
    rw [he' p ((le_max_left _ _).trans_lt hp), hJ]
    exact congrArg (fun t => φ (t, p.2)) ((H p.2).2.2.2.2 p.1 ((le_max_right _ _).trans hp.le))

/-- **Cylinders off a compact set.**  The bordism `X` is the part `V` of the cylinder over `N`, and
`Y` is what lies of it between the graphs of `h` and `h'`, in another four-orbifold.  The first ends
are those of the cylinder, and halves of necks along the graphs.  If the other ends and the
complement of `V` lie between the graphs, then the bordisms are isomorphic. -/
theorem exists_isIsomorphism_of_cylinder
    (hX : X.IsPart (datum N).bundle.cylinder V e e' m m' a R)
    {g : ∀ i, ℝ × (datum (Sum.elim (fun _ : Unit => N) K i)).Slice → M}
    {g' : ∀ k, ℝ × (datum (Sum.elim (fun _ : Unit => N) K' k)).Slice → M}
    {b : OpenPartialHomeomorph Y.Space M} {S : Y.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hY : Y.IsPart F (φ '' (V ∩ {p | h p.2 < p.1 ∧ p.1 < h' p.2})) g g' m m' b S)
    (hφ : (datum N).bundle.cylinder.AgreesAlong F.toMetricBundle φ)
    (hs : V ∩ {p | h p.2 < p.1 ∧ p.1 < h' p.2} ⊆ φ.source) (hh : IsSmoothFunction (𝓡 3) h)
    (hh' : IsSmoothFunction (𝓡 3) h') {δ ε ε' β β' : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε' : 0 < ε')
    (hlt : ∀ y, h y + 2 * δ ≤ h' y) (hV : ∀ p ∉ V, p.1 ∈ Icc (h p.2 + δ) (h' p.2 - δ))
    (he : ∀ p : ℝ × (datum N).Slice, p.1 < -1 →
      e (.inl ()) p = (p.1 - β, p.2) ∧ g (.inl ()) p = φ (h p.2 + ε * (1 - p.1)⁻¹, p.2))
    (he' : ∀ p : ℝ × (datum N).Slice, 1 < p.1 →
      e' (.inl ()) p = (p.1 + β', p.2) ∧ g' (.inl ()) p = φ (h' p.2 - ε' * (1 + p.1)⁻¹, p.2))
    (hg : ∀ i p, p.1 < -1 → g (.inr i) p = φ (e (.inr i) p) ∧
      (e (.inr i) p).1 ∈ Icc (h (e (.inr i) p).2 + δ) (h' (e (.inr i) p).2 - δ))
    (hg' : ∀ k p, 1 < p.1 → g' (.inr k) p = φ (e' (.inr k) p) ∧
      (e' (.inr k) p).1 ∈ Icc (h (e' (.inr k) p).2 + δ) (h' (e' (.inr k) p).2 - δ)) :
    ∃ j S, X.IsIsomorphism Y j S := by
  obtain ⟨f, f', c, V, hc, ⟨r, h1, h1'⟩, h2, h2'⟩ := hX.exists_isPart_between hφ hs hh hh' hδ hε hε'
    hlt hV (fun p hp => (he p hp).1) (fun p hp => (he' p hp).1) (fun i p hp => (hg i p hp).2)
    fun k p hp => (hg' k p hp).2
  have h3 {t : ℝ} (ht : t < -max 1 r) : t < -1 ∧ t < -r :=
    ⟨ht.trans_le (neg_le_neg (le_max_left _ _)), ht.trans_le (neg_le_neg (le_max_right _ _))⟩
  exact ⟨_, hc.isIsomorphism_of_eqOn hY (le_max_left 1 r)
    (Sum.rec (fun _ p hp => (h1 p (h3 hp).2).trans (he p (h3 hp).1).2.symm)
      fun i p hp => (h2 i p (h3 hp).1).trans (hg i p (h3 hp).1).1.symm)
    (Sum.rec (fun _ p hp => (h1' p ((le_max_right _ _).trans_lt hp)).trans
        (he' p ((le_max_left _ _).trans_lt hp)).2.symm)
      fun k p hp => (h2' k p ((le_max_left _ _).trans_lt hp)).trans
        (hg' k p ((le_max_left _ _).trans_lt hp)).1.symm)
    (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl⟩

end Bordism.IsPart

end FurtherProofs.Orbifold
