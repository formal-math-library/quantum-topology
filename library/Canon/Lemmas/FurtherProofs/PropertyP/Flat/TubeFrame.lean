/-
Frames of flat connections on pieces which consist of a part and tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.DoubleFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TubeCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusCover

/-!
# Frames on pieces which consist of a part and tubes

Let a piece consist of a part and of tubes around tori, as it is the case if the piece arises by
cuts along slits.  Flat connections have frames on the tubes, and these agree with a frame on the
part up to signs.  So a frame on the part extends to the piece as a frame with two values.

## Main results

* `FurtherProofs.PropertyP.IsDoubleFrame.exists_iUnion`: gluing of frames with two values.
* `FurtherProofs.PropertyP.IsTubeCover.exists_isDoubleFrame`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}

section Glue

variable {G : Type*} [Group G] {q : G → ℍ[ℝ]} {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  {f : Y → M} {S : Set Y} {u : Y → unitary ℍ[ℝ]}

theorem IsTwistedFrame.isDoubleFrame (hu : IsTwistedFrame I e q A f S u) :
    IsDoubleFrame I e q A f S u where
  exists_isPureGauge y hy := by
    obtain ⟨V, h, hV, hyV, hh, hu⟩ := hu.exists_isPureGauge y hy
    exact ⟨V, h, hV, hyV, hh, (hu.filter_mono inf_le_left).mono fun z hz => .inl hz⟩
  smul_eq g y hy := .inl (hu.smul_eq g y hy)

/-- **Frames on the sets of an open cover** are glued, if they agree up to sign. -/
theorem IsDoubleFrame.exists_iUnion {κ : Type*} {S : κ → Set Y} {w : κ → Y → unitary ℍ[ℝ]}
    (hS : ∀ k, IsOpen (S k)) (hSG : ∀ k (g : G), ∀ y ∈ S k, g • y ∈ S k) (hSu : ⋃ k, S k = univ)
    (hw : ∀ k, IsDoubleFrame I e q A f (S k) (w k))
    (h : ∀ j k, ∀ y ∈ S j ∩ S k, w j y = w k y ∨ w j y = -w k y) :
    ∃ v, IsDoubleFrame I e q A f univ v ∧ ∀ k, ∀ y ∈ S k, v y = w k y ∨ v y = -w k y := by
  choose k hk using fun y => mem_iUnion.1 (hSu.symm ▸ mem_univ y : y ∈ ⋃ k, S k)
  have h1 : ∀ j, ∀ y ∈ S j, w (k y) y = w j y ∨ w (k y) y = -w j y := fun j y hy =>
    h _ _ y ⟨hk y, hy⟩
  refine ⟨fun y => w (k y) y, ⟨fun y _ => ?_, fun g y _ => ?_⟩, h1⟩
  · obtain ⟨V, u, hV, hyV, hu, h2⟩ := (hw (k y)).exists_isPureGauge y (hk y)
    refine ⟨V, u, hV, hyV, hu, ?_⟩
    rw [(hS _).nhdsWithin_eq (hk y)] at h2
    rw [nhdsWithin_univ]
    filter_upwards [h2, (hS _).mem_nhds (hk y)] with z hz hzS
    rcases h1 _ z hzS with h3 | h3 <;> rcases hz with hz | hz <;> simp [h3, hz]
  · have h2 := (hw (k y)).smul_eq g y (hk y)
    rcases h1 (k y) (g • y) (hSG _ g y (hk y)) with h3 | h3
    · rwa [h3]
    · rw [h3]
      push_cast
      rw [neg_mul, neg_eq_iff_eq_neg, neg_inj]
      exact h2.symm

/-- Sets with torus covers are invariant. -/
theorem HasTorusCover.smul_mem_iff (h : HasTorusCover q S) (g : G) (y : Y) : g • y ∈ S ↔ y ∈ S := by
  obtain ⟨X, _, _, F, T, k, h, hk, -⟩ := h
  have h1 : g ∈ Subgroup.closure (range k) := hk ▸ Subgroup.mem_top g
  induction h1 using Subgroup.closure_induction generalizing y with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    rw [← h.range_eq]
    refine ⟨fun ⟨x, hx⟩ => ⟨(T i).symm x, ?_⟩, fun ⟨x, hx⟩ => ⟨T i x, by rw [h.map_apply, hx]⟩⟩
    rw [← smul_left_cancel_iff (k i), ← h.map_apply, Homeomorph.apply_symm_apply, hx]
  | one => rw [one_smul]
  | mul a b _ _ ha hb => exact mul_smul a b y ▸ (ha _).trans (hb y)
  | inv a _ ha => exact (ha _).symm.trans (by rw [smul_inv_smul])

end Glue

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]
  [MulAction (Fin 2 → ℤˣ) M] {he : IsLocalFrameOn I E ∞ e univ}
  {P W : Piece (Fin 2 → ℤˣ) pairTwist} {l : P → W} {L O : Bool → Set W}

/-- **Frames on a piece which consists of a part and tubes**: a frame of a flat connection along a
map of the piece, given on the part, extends to the piece up to sign. -/
theorem IsTubeCover.exists_isDoubleFrame (h : IsTubeCover l L O) (hl : Piece.IsPart l) {Ψ : W → M}
    (hΨ : Continuous Ψ) (hΨG : ∀ (g : Fin 2 → ℤˣ) x, Ψ (g • x) = g • Ψ x) (ht : IsTwist e pairTwist)
    (hA : IsConnection I pairTwist A)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (Ψ x), ∀ i j, curvature he A i j y = 0) {u : P → unitary ℍ[ℝ]}
    (hu : IsTwistedFrame I e pairTwist A (Ψ ∘ l) univ u) :
    ∃ w, IsDoubleFrame I e pairTwist A Ψ univ w ∧ ∀ x, w (l x) = u x ∨ w (l x) = -u x := by
  have hlc := hl.isOpenEmbedding.continuous
  have hLG (b) := (h.hasTorusCover_left b).smul_mem_iff
  have hOG (b) := (h.hasTorusCover_right b).smul_mem_iff
  obtain ⟨v, hv, hvu⟩ := hu.exists_image isOpen_univ (fun _ _ _ => trivial) hl.injective.injOn
    (fun y _ => hl.isOpenEmbedding.isOpenMap.nhds_le y) fun g y _ => hl.map_smul g y
  rw [image_univ] at hv
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) W
  have hT {S : Set W} (hS : HasTorusCover pairTwist S) := hS.exists_isTwistedFrame hΨ.continuousOn
    (fun g y _ => hΨG g y) ht hA fun y _ => hflat y
  choose a ha using fun b => hT (h.hasTorusCover_left b)
  choose c hc using fun b => hT (h.hasTorusCover_right b)
  have hA0 := fun i => (hA i).2.1
  obtain ⟨g, hg⟩ : ∃ g : Fin 2 → Fin 2 → ℤˣ, IsUnitPair fun k => pairTwist (g k) := by
    obtain ⟨_, _, _, _, _, g, _, _, hg⟩ := h.hasTorusCover_left true
    exact ⟨g, isUnitPair_of_anticommute (fun k => ht.norm_eq_one _) hg⟩
  -- the frames agree up to sign
  have hsymm {p q : unitary ℍ[ℝ]} (h : p = q ∨ p = -q) : q = p ∨ q = -p :=
    h.imp Eq.symm fun h => by rw [h, neg_neg]
  have hav (b x) (hx : l x ∈ L b) : a b (l x) = v (l x) ∨ a b (l x) = -v (l x) := by
    rw [hvu x trivial]
    exact ((hu.mono (subset_univ _)).eq_or_eq_neg he hA0 hg ((ha b).comp (R := l ⁻¹' L b)
      (fun _ _ => hlc.continuousAt) (fun _ hz => hz) fun g z _ => hl.map_smul g z)
      (hΨ.comp hlc).continuousOn (h.isPreconnected_preimage b) fun g y hy => by
        show l (g • y) ∈ L b
        rw [hl.map_smul]
        exact (hLG b g _).2 hy).imp (fun h => h hx) fun h => h hx
  have hca (b b' z) (hz : z ∈ L b) (hz' : z ∈ O b') : c b' z = a b z ∨ c b' z = -a b z :=
    (((ha b).mono inter_subset_left).eq_or_eq_neg he hA0 hg ((hc b').mono inter_subset_right)
      hΨ.continuousOn (h.isPreconnected_inter b b') fun g y hy =>
        ⟨(hLG b g y).2 hy.1, (hOG b' g y).2 hy.2⟩).imp (fun h => h ⟨hz, hz'⟩) fun h => h ⟨hz, hz'⟩
  have hcv (b x) (hx : l x ∈ O b) : c b (l x) = v (l x) ∨ c b (l x) = -v (l x) := by
    obtain ⟨b', hb'⟩ := h.exists_mem_left hx
    rcases hca b' b _ hb' hx with h1 | h1 <;> rcases hav b' x hb' with h2 | h2 <;> simp [h1, h2]
  have hL {b b' z} (hz : z ∈ L b) (hz' : z ∈ L b') : b = b' := by
    rcases b <;> rcases b' <;> first
      | rfl | exact (Set.disjoint_left.1 h.disjoint_left ‹_› ‹_›).elim
  have hO {b b' z} (hz : z ∈ O b) (hz' : z ∈ O b') : b = b' := by
    rcases b <;> rcases b' <;> first
      | rfl | exact (Set.disjoint_left.1 h.disjoint_right ‹_› ‹_›).elim
  let S (k : Option (Bool × Bool)) : Set W := k.elim (range l) fun b => cond b.2 (L b.1) (O b.1)
  let w (k : Option (Bool × Bool)) : W → unitary ℍ[ℝ] := k.elim v fun b => cond b.2 (a b.1) (c b.1)
  refine (IsDoubleFrame.exists_iUnion (S := S) (w := w) ?_ ?_ ?_ ?_ ?_).imp fun w' h1 =>
    ⟨h1.1, fun x => hvu x trivial ▸ h1.2 none _ ⟨x, rfl⟩⟩
  · rintro (_ | ⟨b, _ | _⟩)
    exacts [hl.isOpenEmbedding.isOpen_range, (h.hasTorusCover_right b).isOpen,
      (h.hasTorusCover_left b).isOpen]
  · rintro (_ | ⟨b, _ | _⟩) g z hz
    · obtain ⟨x, rfl⟩ := hz
      exact ⟨g • x, hl.map_smul g x⟩
    exacts [(hOG b g z).2 hz, (hLG b g z).2 hz]
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    rcases h.exists_mem z with h1 | ⟨b, h1 | h1⟩
    exacts [⟨none, h1⟩, ⟨some (b, true), h1⟩, ⟨some (b, false), h1⟩]
  · rintro (_ | ⟨b, _ | _⟩)
    exacts [hv.isDoubleFrame, (hc b).isDoubleFrame, (ha b).isDoubleFrame]
  · rintro (_ | ⟨b, _ | _⟩) (_ | ⟨b', _ | _⟩) z ⟨hz, hz'⟩
    · exact .inl rfl
    · obtain ⟨x, rfl⟩ := hz
      exact hsymm (hcv b' x hz')
    · obtain ⟨x, rfl⟩ := hz
      exact hsymm (hav b' x hz')
    · obtain ⟨x, rfl⟩ := hz'
      exact hcv b x hz
    · obtain rfl : b = b' := hO hz hz'
      exact .inl rfl
    · exact hca b' b z hz' hz
    · obtain ⟨x, rfl⟩ := hz'
      exact hav b x hz
    · exact hsymm (hca b b' z hz hz')
    · obtain rfl : b = b' := hL hz hz'
      exact .inl rfl

end FurtherProofs.PropertyP
