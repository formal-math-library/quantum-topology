/-
Local equations of the facets of a foam near a seam.
-/
import Canon.Lemmas.Manifold.EquationSystem.Extend
import Canon.Lemmas.Manifold.EquationSystem.Parts
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FrameChange
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamCover
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation

/-!
# Local equations near a seam

Radial data along a seam determine quotients of the normal spaces by even sign changes.  So they
also determine local equations of the half-planes up to factors and conjugation: those which have
smooth roots on the quotients.  On a compact part of the seams they form one system, which may be
prescribed near a closed set.

## Main definition

* `FoamBifolds.HasEquationsAt`: systems of such equations at a point of the seam.

## Main results

* `FoamBifolds.HasEquationsAt.eventually_isConformalAt`: two systems agree.
* `FoamBifolds.exists_isEquationSystem_seam`: existence.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb Manifold FurtherProofs.Orbifold

noncomputable section

namespace FoamBifolds

variable {S Z C K : Set SpaceTime} {E : SpaceTime → SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ ψ' : SpaceTime → SpaceTime}
  {m m' : ℝ → Fin 3 → Space} {ι κ : Type} {U : ι → Set SpaceTime} {f : ι → SpaceTime → ℂ}
  {V : κ → Set SpaceTime} {g : κ → SpaceTime → ℂ} {z : SpaceTime}

/-- Points near the seam lie under points near zero. -/
theorem IsSeamFrame.eventually_exists (h : IsSeamFrame S Z ψ m) {P : SpaceTime → Prop}
    (hP : ∀ᶠ q in 𝓝 0, P q) : ∀ᶠ p in 𝓝 (ψ 0), ∃ q, seamChart ψ m q = p ∧ P q := by
  obtain ⟨k, hψ, hk⟩ := exists_inverse_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt
  have h1 := hψ.self_of_nhds
  have hkt : Tendsto k (𝓝 (ψ 0)) (𝓝 0) := by
    simpa only [ContinuousAt, h1.2.2.1] using h1.2.1.continuousAt
  obtain ⟨r, hr, hr'⟩ := exists_tendsto_seamChart_eq h.directions
  filter_upwards [hk, hkt.eventually hr', hkt.eventually (hr.eventually hP)] with p h2 h3 h4
  exact ⟨r (k p), (congrArg ψ h3).trans h2, h4⟩

/-- Double covers are carried along local diffeomorphisms. -/
theorem IsCoverAt.comp {N N' : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup N'] [NormedSpace ℝ N'] {c : N → SpaceTime} {c' : N' → SpaceTime}
    {φ : N' → N} {x : N'} (h : IsCoverAt S U f c (φ x))
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, N') 𝓘(ℝ, N) ∞ φ x) (he : ∀ᶠ y in 𝓝 x, c (φ y) = c' y) :
    IsCoverAt S U f c' x := by
  intro hS i hi
  rw [← he.self_of_nhds] at hS hi
  obtain ⟨w, hw⟩ := h hS i hi
  exact ⟨w ∘ φ, (hw.comp hφ).congr (he.mono fun y hy => hy.symm)⟩

/-- The quotients of two frames at one point have the same roots. -/
theorem IsNormalFrame.eventually_isCoverAt (h : IsNormalFrame S Z E G ψ m)
    (h' : IsNormalFrame S Z E G ψ' m') (h0 : ψ 0 = ψ' 0)
    (hc : ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → IsCoverAt S U f (seamChart ψ m) q) :
    ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → IsCoverAt S U f (seamChart ψ' m') q := by
  obtain ⟨g, hg0, hg, he⟩ := h'.isFoldMap_id h h0.symm
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hg0] using hg.contMDiffAt.continuousAt
  obtain ⟨Φ, h0Φ, hΦ⟩ := hg
  filter_upwards [Φ.open_source.mem_nhds h0Φ, he.eventually_nhds, hgt.eventually hc,
    hgt.eventually h.eventually_seamChart_mem_iff, h'.eventually_seamChart_mem_iff]
    with q h1 h2 h3 h4 h5 hq
  refine (h3 fun h6 => hq (h5.2.1 ?_)).comp ⟨Φ, h1, hΦ⟩ h2
  rw [← id_eq (seamChart ψ' m' q), ← h2.self_of_nhds]
  exact h4.2.2 h6

/-- Near the point `z` of the seam the functions `f` are equations of the half-planes, and they have
roots on the quotients which are given by the radial data. -/
def HasEquationsAt (S Z : Set SpaceTime) (E : SpaceTime → SpaceTime)
    (G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (U : ι → Set SpaceTime)
    (f : ι → SpaceTime → ℂ) (z : SpaceTime) : Prop :=
  (∀ᶠ p in 𝓝 z, p ∈ S → p ∉ Z → ∃ i, p ∈ U i) ∧ ∀ ψ m, ψ 0 = z → IsNormalFrame S Z E G ψ m →
    ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → IsCoverAt S U f (seamChart ψ m) q

/-- One frame is enough, also for the points of the seam near by. -/
theorem IsNormalFrame.eventually_hasEquationsAt (h : IsNormalFrame S Z E G ψ m)
    (hU : ∀ᶠ p in 𝓝 (ψ 0), p ∈ S → p ∉ Z → ∃ i, p ∈ U i)
    (hc : ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → IsCoverAt S U f (seamChart ψ m) q) :
    ∀ᶠ z in 𝓝 (ψ 0), z ∈ Z → HasEquationsAt S Z E G U f z := by
  filter_upwards [hU.eventually_nhds, h.eventually_exists (h.eventually_seamChart_mem_iff.and
    (hc.eventually_nhds.and ((continuous_fst.tendsto' (0 : SpaceTime) 0 rfl).eventually
      h.translate)))] with z h1 ⟨⟨s, v⟩, hz, h2, h3, h4⟩ hzZ
  obtain rfl : v = 0 := h2.2.1 (hz ▸ hzZ)
  refine ⟨h1, fun ψ' m' h0 h' => h4.eventually_isCoverAt h' ?_ ?_⟩
  · rw [h0, ← hz, seamChart, fold_zero, zero_add]
  · let τ : SpaceTime ≃ₘ^∞⟮𝓘(ℝ, SpaceTime), 𝓘(ℝ, SpaceTime)⟯ SpaceTime :=
      ⟨Equiv.addRight ((s, 0) : SpaceTime), (contDiff_id.add contDiff_const).contMDiff,
        (contDiff_id.add contDiff_const).contMDiff⟩
    have hτ (y : SpaceTime) : τ y = (y.1 + s, y.2) := Prod.ext rfl (add_zero _)
    filter_upwards [(τ.continuous.tendsto' 0 (s, 0) (zero_add _)).eventually h3] with q h5 hq
    refine (h5 (by rwa [hτ])).comp (τ.isLocalDiffeomorph q) (.of_forall fun y => ?_)
    simp [hτ, seamChart]

/-- **Two systems of equations agree near the seam**, up to factors and conjugation. -/
theorem HasEquationsAt.eventually_isConformalAt (hf : HasEquationsAt S Z E G U f z)
    (hg : HasEquationsAt S Z E G V g z) (hz : IsSeamAt S Z z) (hE : IsRadialData S Z E G z)
    (hU : IsEquationSystem 𝓘(ℝ, SpaceTime) S U f) (hUZ : ∀ i, Disjoint (U i) Z)
    (hV : IsEquationSystem 𝓘(ℝ, SpaceTime) S V g) :
    ∀ᶠ p in 𝓝 z, ∀ i k, p ∈ U i → p ∈ V k → IsConformalAt 𝓘(ℝ, SpaceTime) (g k) (f i) p := by
  obtain ⟨ψ, m, rfl, h⟩ := hE.exists_isNormalFrame hz
  filter_upwards [h.eventually_exists (h.eventually_seamChart_mem_iff.and
    ((hf.2 ψ m rfl h).and (hg.2 ψ m rfl h)))] with p ⟨q, hq, h1, h2, h3⟩ i k hi hk
  subst hq
  have hfp := eventually_of_mem ((hU.isOpen i).mem_nhds hi) fun x hx =>
    (hU.contMDiffOn i).contMDiffAt ((hU.isOpen i).mem_nhds hx)
  have hgp := eventually_of_mem ((hV.isOpen k).mem_nhds hk) fun x hx =>
    (hV.contMDiffOn k).contMDiffAt ((hV.isOpen k).mem_nhds hx)
  by_cases hS : seamChart ψ m q ∈ S
  · have h4 : q.2 ≠ 0 := fun h5 => disjoint_left.1 (hUZ i) hi (h1.2.2 h5)
    obtain ⟨w, hw⟩ := h2 h4 hS i hi
    obtain ⟨v, hv⟩ := h3 h4 hS k hk
    exact hw.isConformalAt hv rfl hfp (fun _ => hU.surjective hi hS) hgp
      fun _ => hV.surjective hk hS
  · exact .of_ne_zero hgp hfp (mt (hV.eq_zero_iff hk).1 hS) (mt (hU.eq_zero_iff hi).1 hS)

/-- Equations on smaller neighbourhoods are enough. -/
theorem HasEquationsAt.mono (hf : HasEquationsAt S Z E G U f z)
    (hV : IsEquationSystem 𝓘(ℝ, SpaceTime) S V g) {P : Set SpaceTime} (hP : P ∈ 𝓝 z)
    (h : ∀ i, ∃ k, g k = f i ∧ U i ∩ P ⊆ V k) : HasEquationsAt S Z E G V g z := by
  refine ⟨?_, fun ψ m h0 hψ => ?_⟩
  · filter_upwards [hf.1, hP] with p h1 h2 hS hZ
    obtain ⟨i, hi⟩ := h1 hS hZ
    obtain ⟨k, -, hk⟩ := h i
    exact ⟨k, hk ⟨hi, h2⟩⟩
  · filter_upwards [hf.2 ψ m h0 hψ, hψ.eventually_seamChart_mem_iff,
      hψ.tendsto_seamChart.eventually (h0 ▸ hf.1.and hP)] with q h1 h2 h3 hq hS
    obtain ⟨i, hi⟩ := h3.1 hS (mt h2.2.1 hq)
    obtain ⟨k, hk, hik⟩ := h i
    obtain ⟨w, hw⟩ := h1 hq hS i hi
    exact isCoverAt_of_isRootAt hV (hik ⟨hi, h3.2⟩) (hk ▸ hw) hS

/-- Equations which agree near the common points of two closed sets are one system near both. -/
theorem exists_isEquationSystem_union {A B : Set SpaceTime} (hA : IsClosed A) (hB : IsClosed B)
    (hU : IsEquationSystem 𝓘(ℝ, SpaceTime) S U f) (hV : IsEquationSystem 𝓘(ℝ, SpaceTime) S V g)
    (h : ∀ x ∈ A ∩ B, ∀ᶠ p in 𝓝 x, ∀ i k, p ∈ U i → p ∈ V k →
      IsConformalAt 𝓘(ℝ, SpaceTime) (g k) (f i) p) :
    ∃ P Q : Set SpaceTime, IsOpen P ∧ IsOpen Q ∧ A ⊆ P ∧ B ⊆ Q ∧
      IsEquationSystem 𝓘(ℝ, SpaceTime) S (Sum.elim (fun i => U i ∩ P) fun k => V k ∩ Q)
        (Sum.elim f g) := by
  let W := interior {p | ∀ i k, p ∈ U i → p ∈ V k → IsConformalAt 𝓘(ℝ, SpaceTime) (g k) (f i) p}
  have hW : A ∩ B ⊆ W := fun x hx => mem_interior_iff_mem_nhds.2 (h x hx)
  obtain ⟨P, Q, hP, hQ, hAP, hBQ, hd⟩ := normal_separation (hA.sdiff isOpen_interior)
    (hB.sdiff isOpen_interior) (disjoint_left.2 fun x hx hx' => hx.2 (hW ⟨hx.1, hx'.1⟩))
  have hP' : IsOpen (P ∪ W) := hP.union isOpen_interior
  have hQ' : IsOpen (Q ∪ W) := hQ.union isOpen_interior
  refine ⟨P ∪ W, Q ∪ W, hP', hQ', sdiff_subset_iff.1 hAP |>.trans (union_comm _ _).subset,
    sdiff_subset_iff.1 hBQ |>.trans (union_comm _ _).subset,
    (hU.mono (fun i => (hU.isOpen i).inter hP') fun i => inter_subset_left).sumElim
      (hV.mono (fun k => (hV.isOpen k).inter hQ') fun k => inter_subset_left) fun i k p hi hk => ?_⟩
  have hp : p ∈ W := hi.2.elim (fun h1 => hk.2.resolve_left (disjoint_left.1 hd h1)) id
  exact interior_subset hp i k hi.1 hk.1

/-- **Equations of the half-planes exist near a compact part of the seams.** -/
theorem exists_hasEquationsAt (hZ : IsClosed Z) (hK : IsCompact K)
    (h : ∀ z ∈ Z ∩ K, IsSeamAt S Z z ∧ IsRadialData S Z E G z) :
    ∃ (ι : Type) (U : ι → Set SpaceTime) (f : ι → SpaceTime → ℂ),
      IsEquationSystem 𝓘(ℝ, SpaceTime) S U f ∧ (∀ i, Disjoint (U i) Z) ∧
        ∀ z ∈ Z ∩ K, HasEquationsAt S Z E G U f z := by
  have hZK := hK.inter_left hZ
  suffices h1 : ∃ (ι : Type) (U : ι → Set SpaceTime) (f : ι → SpaceTime → ℂ),
      IsEquationSystem 𝓘(ℝ, SpaceTime) S U f ∧ (∀ i, Disjoint (U i) Z) ∧
        ∀ z ∈ closure (Z ∩ K) ∩ (Z ∩ K), HasEquationsAt S Z E G U f z by
    simpa only [hZK.isClosed.closure_eq, inter_self] using h1
  refine hZK.induction_on (p := fun A => ∃ (ι : Type) (U : ι → Set SpaceTime)
    (f : ι → SpaceTime → ℂ), IsEquationSystem 𝓘(ℝ, SpaceTime) S U f ∧ (∀ i, Disjoint (U i) Z) ∧
      ∀ z ∈ closure A ∩ (Z ∩ K), HasEquationsAt S Z E G U f z) ?_ ?_ ?_ ?_
  · exact ⟨Empty, nofun, nofun, ⟨nofun, nofun, fun {i} => i.elim, fun {i} => i.elim,
      fun {i} => i.elim⟩, nofun, by simp⟩
  · rintro A B hAB ⟨ι, U, f, h1, h2, h3⟩
    exact ⟨ι, U, f, h1, h2, fun z hz => h3 z ⟨closure_mono hAB hz.1, hz.2⟩⟩
  · rintro A B ⟨ι, U, f, h1, h2, h3⟩ ⟨κ, V, g, h4, h5, h6⟩
    obtain ⟨P, Q, hP, hQ, hAP, hBQ, h7⟩ := exists_isEquationSystem_union
      (isClosed_closure.inter hZK.isClosed) (isClosed_closure.inter hZK.isClosed) h1 h4
      fun x hx => (h3 x hx.1).eventually_isConformalAt (h6 x hx.2) (h x hx.1.2).1 (h x hx.1.2).2
        h1 h2 h4
    refine ⟨_, _, _, h7, ?_, fun z hz => ?_⟩
    · rintro (i | k)
      · exact (h2 i).mono_left inter_subset_left
      · exact (h5 k).mono_left inter_subset_left
    · rw [closure_union, union_inter_distrib_right] at hz
      obtain hz | hz := hz
      · exact (h3 z hz).mono h7 (hP.mem_nhds (hAP hz)) fun i => ⟨.inl i, rfl, subset_rfl⟩
      · exact (h6 z hz).mono h7 (hQ.mem_nhds (hBQ hz)) fun k => ⟨.inr k, rfl, subset_rfl⟩
  · intro z hz
    obtain ⟨ψ, m, rfl, hψ⟩ := (h z hz).2.exists_isNormalFrame (h z hz).1
    obtain ⟨U, f, h1, h2, h3, h4⟩ := hψ.exists_isEquationSystem hZ
    obtain ⟨t, ⟨ht, htc⟩, h5⟩ := (closed_nhds_basis (ψ 0)).mem_iff.1
      (hψ.eventually_hasEquationsAt (U := fun _ : Unit => U) (h3.mono fun p hp hS hZ =>
        ⟨(), hp hS hZ⟩) h4)
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, Unit, _, _, h1, fun _ => h2, fun z hz =>
      h5 (htc.closure_eq ▸ hz.1) hz.2.1⟩

/-- **Radial data along a seam give local equations** of the facets near it, which extend given
ones. -/
theorem exists_isEquationSystem_seam (hZ : IsClosed Z) (hK : IsCompact K) (hC : IsClosed C)
    (h : ∀ z ∈ Z ∩ K, IsSeamAt S Z z ∧ IsRadialData S Z E G z)
    (hg : IsEquationSystem 𝓘(ℝ, SpaceTime) S V g) (hV : ∀ k, Disjoint (V k) Z)
    (hCV : ∃ O, IsOpen O ∧ C ⊆ O ∧ (S ∩ O) \ Z ⊆ ⋃ k, V k)
    (hr : ∀ ψ m, ψ 0 ∈ Z ∩ K ∩ C → IsNormalFrame S Z E G ψ m →
      ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → IsCoverAt S V g (seamChart ψ m) q) :
    ∃ (O : Set SpaceTime) (ι : Type) (U : ι → Set SpaceTime) (f : ι → SpaceTime → ℂ), IsOpen O ∧
      C ∪ Z ∩ K ⊆ O ∧ IsEquationSystem 𝓘(ℝ, SpaceTime) S U f ∧ (∀ i, Disjoint (U i) Z) ∧
        (S ∩ O) \ Z ⊆ ⋃ i, U i ∧
          (∀ ψ m, ψ 0 ∈ Z ∩ K → IsNormalFrame S Z E G ψ m →
            ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → IsCoverAt S U f (seamChart ψ m) q) ∧
              ∀ (c : Coord 4 → SpaceTime) (x : Coord 4), c x ∈ C → IsCoverAt S V g c x →
                IsCoverAt S U f c x := by
  obtain ⟨O, hO, hCO, hOV⟩ := hCV
  obtain ⟨ι, U, f, hf, hU, hUf⟩ := exists_hasEquationsAt hZ hK h
  have hVg (z : SpaceTime) (hz : z ∈ Z ∩ K ∩ C) : HasEquationsAt S Z E G V g z := by
    refine ⟨?_, fun ψ m h0 hψ => hr ψ m (h0 ▸ hz) hψ⟩
    filter_upwards [hO.mem_nhds (hCO hz.2)] with p hp hS hpZ
    exact mem_iUnion.1 (hOV ⟨⟨hS, hp⟩, hpZ⟩)
  obtain ⟨P, Q, hP, hQ, hKP, hCQ, he⟩ := exists_isEquationSystem_union (hK.inter_left hZ).isClosed
    hC hf hg fun z hz => (hUf z hz.1).eventually_isConformalAt (hVg z hz) (h z hz.1).1 (h z hz.1).2
      hf hU hg
  have hUe (z : SpaceTime) (hz : z ∈ Z ∩ K) := (hUf z hz).mono he (hP.mem_nhds (hKP hz)) fun i =>
    ⟨.inl i, rfl, subset_rfl⟩
  have hCe {p : SpaceTime} (hp : p ∈ O ∩ Q) (hS : p ∈ S) (hpZ : p ∉ Z) :
      ∃ k, p ∈ V k ∩ Q := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hOV ⟨⟨hS, hp.1⟩, hpZ⟩)
    exact ⟨k, hk, hp.2⟩
  have hd : ∀ i, Disjoint (Sum.elim (fun i => U i ∩ P) (fun k => V k ∩ Q) i) Z := by
    rintro (i | k)
    · exact (hU i).mono_left inter_subset_left
    · exact (hV k).mono_left inter_subset_left
  refine ⟨interior {p | p ∈ S → p ∉ Z → ∃ i, p ∈ Sum.elim (fun i => U i ∩ P) (fun k => V k ∩ Q) i},
    _, _, _, isOpen_interior, ?_, he, hd, fun p hp => ?_, fun ψ m h0 hψ => (hUe _ h0).2 ψ m rfl hψ,
    fun c x hx hc hS => ?_⟩
  · refine union_subset (fun z hz => mem_interior_iff_mem_nhds.2 ?_) fun z hz =>
      mem_interior_iff_mem_nhds.2 (hUe z hz).1
    filter_upwards [(hO.inter hQ).mem_nhds ⟨hCO hz, hCQ hz⟩] with p hp hS hpZ
    obtain ⟨k, hk⟩ := hCe hp hS hpZ
    exact ⟨.inr k, hk⟩
  · exact mem_iUnion.2 (interior_subset hp.1.2 hp.1.1 hp.2)
  · intro i hi
    obtain ⟨k, hk⟩ := hCe ⟨hCO hx, hCQ hx⟩ hS (disjoint_left.1 (hd i) hi)
    obtain ⟨w, hw⟩ := hc hS k hk.1
    exact isCoverAt_of_isRootAt he (i := .inr k) hk hw hS i hi

end FoamBifolds
