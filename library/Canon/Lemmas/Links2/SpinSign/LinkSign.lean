/-
The sign of a framed link in a spin 3-manifold.
-/
import Canon.Lemmas.Links2.SpinSign.BandNeighbourhood
import Canon.Lemmas.Links2.SpinSign.Restriction
import Canon.Lemmas.Skein.FrameSign.Flip
import Canon.Lemmas.Skein.FrameSign.IsotopyInvariance
import Canon.Lemmas.Skein.FrameSign.TrivialUnion
import Canon.Lemmas.Skein.FramedLinkOpens

/-!
# The sign of a framed link in a spin 3-manifold

The sign of a framed link for a spin structure is defined through bands that sweep out the link
(`Manifold.RigidSpinStructure.IsLinkSign`).  Here it is shown that every framed link has exactly one
sign, whatever the bands.  The manifold need not be connected.

## Main results

* `Manifold.RigidSpinStructure.isLinkSign_iff_eq_sign`: a framed link has exactly one sign.
* `Manifold.RigidSpinStructure.sign_union`: the sign is multiplicative for disjoint unions.
* `Manifold.RigidSpinStructure.exists_sign_opens`: in a parallelizable open subset the sign does not
  change along isotopies, nor when a trivial framed knot is added, and it changes when a crossing is
  smoothed.
-/

open Module Set TopologicalSpace Manifold FundamentalGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.RigidSpinStructure

open Skein.FrameSign Published2.Links.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {σ : RigidSpinStructure o}

/-- The sign of a framed link depends only on the bands between the edges. -/
theorem isLinkSign_congr {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b)
    (hb' : Skein.IsBandFamily I b') (h : ∀ i s t, |t| ≤ 1 → b i (s, t) = b' i (s, t)) (ε : ℤˣ) :
    σ.IsLinkSign b ε ↔ σ.IsLinkSign b' ε := by
  have key : ∀ i (t : ℝ) (w : ℝ × ℝ),
      (⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) w⟩ : TangentBundle I M) =
        ⟨b' i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (t, 0) w⟩ := fun i t w => by
    have he : b i =ᶠ[𝓝 (t, 0)] b' i := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show |((t, 0) : ℝ × ℝ).2| < 1 by simp)] with q hq
      exact h i q.1 q.2 (le_of_lt hq)
    exact Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq (DFunLike.congr_fun he.mfderiv_eq w))
  unfold IsLinkSign
  simp only [hb, hb', key]

/-- The sign of a framed link is the product of the signs of its components. -/
theorem isLinkSign_iff_exists_prod (h : 3 = finrank ℝ E) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : Skein.IsBandFamily I b) (ε : ℤˣ) : σ.IsLinkSign b ε ↔
      ∃ e : Fin n → ℤˣ, (∀ i, σ.IsLinkSign (fun _ : Fin 1 => b i) (e i)) ∧ ε = ∏ i, e i := by
  constructor
  · rintro ⟨-, h, φ, hφ, rfl⟩
    exact ⟨_, fun i => ⟨hb.reindex (Function.injective_of_subsingleton fun _ => i), h, fun _ => φ i,
      fun _ => hφ i, (Fin.prod_univ_one _).symm⟩, rfl⟩
  · rintro ⟨e, he, rfl⟩
    choose _ _ φ hφ he using he
    exact ⟨hb, h, fun i => φ i 0, fun i => hφ i 0,
      Finset.prod_congr rfl fun i _ => (he i).trans (Fin.prod_univ_one _)⟩

variable [T2Space M]

variable (σ) in
/-- **The signs of the framed links in a parallelizable open subset** do not change along isotopies
and when a trivial framed knot is added, and change when a crossing is smoothed. -/
theorem exists_sign_opens {V : Opens M} [ConnectedSpace V] {τ : TangentBundle I V → Fin 3 → ℝ}
    (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) :
    ∃ s : Skein.FramedLink I V → ℤˣ,
      (∀ (L : Skein.FramedLink I V) {n : ℕ} {b : Fin n → ℝ × ℝ → M}, Skein.IsBandFamily I b →
        Subtype.val '' (L : Set V) = Skein.bandSet b → ∀ ε, σ.IsLinkSign b ε ↔ ε = s L) ∧
      (∀ L L' : Skein.FramedLink I V, L.IsotopicB L' → s L = s L') ∧
      (∀ (oV : Manifold.Orientation I V) (Lp L0 Li : Skein.FramedLink I V),
        Skein.IsSkeinTriple oV Lp L0 Li → s L0 = -s Lp ∧ s Li = -s Lp) ∧
      ∀ (oV : Manifold.Orientation I V) (L L' : Skein.FramedLink I V),
        Skein.IsTrivialUnion oV L L' → s L' = s L := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  obtain ⟨x, α, hα⟩ := exists_isLinkSign_opens_iff σ hτ h
  refine ⟨fun L => L.frameSign I τ * L.characterValue x α, fun L n b hb hL ε => ?_,
    fun L L' hL => ?_, fun oV Lp L0 Li ht => ?_, fun oV L L' ht => ?_⟩
  · obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := V) fun i s t ht => by
      have h1 : b i (s, t) ∈ Subtype.val '' (L : Set V) := hL ▸ ⟨i, s, t, ht, rfl⟩
      obtain ⟨y, -, hy⟩ := h1
      exact hy ▸ y.2
    have hL' : (L : Set V) = Skein.bandSet b' := Subtype.val_injective.image_injective
      (hL.trans (Skein.image_val_bandSet hbb').symm)
    rw [← hα L hb' hL' ε]
    exact isLinkSign_congr hb hb'.subtype_val (fun i s t ht => (hbb' i s t ht).symm) ε
  · exact congrArg₂ _ (hL.frameSign_eq hτ) (Skein.FramedLink.characterValue_eq_of_isotopic hL x α)
  · obtain ⟨h0, h1⟩ := ht.frameSign_eq hτ
    obtain ⟨h2, h3⟩ := Skein.FramedLink.characterValue_skeinTriple ht x α
    beta_reduce
    rw [h0, h1, h2, h3, neg_mul]
    exact ⟨rfl, rfl⟩
  · exact congrArg₂ _ (ht.frameSign_eq hτ) (Skein.FramedLink.characterValue_trivialUnion ht x α)

variable (σ) in
/-- A framed knot in a spin 3-manifold has exactly one sign, which depends only on the band as a
set. -/
theorem exists_isLinkSign_knot_iff (h : 3 = finrank ℝ E) {β : ℝ × ℝ → M}
    (hβ : Skein.IsBandFamily I fun _ : Fin 1 => β) :
    ∃ ε₀, ∀ β' : ℝ × ℝ → M, Skein.IsBandFamily I (fun _ : Fin 1 => β') →
      Skein.bandSet (fun _ : Fin 1 => β') = Skein.bandSet (fun _ : Fin 1 => β) → ∀ ε,
        σ.IsLinkSign (fun _ : Fin 1 => β') ε ↔ ε = ε₀ := by
  obtain ⟨V, τ, hV, _, hτ⟩ := exists_opens_band o h hβ
  obtain ⟨s, hs, -⟩ := exists_sign_opens σ hτ h
  obtain ⟨L, hL⟩ := Skein.FramedLink.exists_opens
    (⟨Skein.bandSet fun _ : Fin 1 => β, 1, _, hβ, rfl⟩ : Skein.FramedLink I M) (U := V) (by
      rintro _ ⟨-, s, t, ht, rfl⟩
      exact hV s t ht)
  exact ⟨s L, fun β' hβ' hset => hs L hβ' (hL.trans hset.symm)⟩

variable (σ) in
/-- **A framed link in a spin 3-manifold has exactly one sign**, whatever bands sweep it out. -/
theorem exists_isLinkSign_iff (h : 3 = finrank ℝ E) (L : Skein.FramedLink I M) :
    ∃ ε₀, ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M}, Skein.IsBandFamily I b →
      (L : Set M) = Skein.bandSet b → ∀ ε, σ.IsLinkSign b ε ↔ ε = ε₀ := by
  obtain ⟨m, a, ha, hLa⟩ := L.exists_bands
  have hLa : (L : Set M) = Skein.bandSet a := hLa
  have hone : ∀ {k : ℕ} (c : Fin k → ℝ × ℝ → M) (i : Fin k),
      Skein.bandSet (fun _ : Fin 1 => c i) = Skein.band c i := fun c i =>
    (Skein.bandSet_eq_iUnion _).trans (iUnion_const _)
  have hsub : ∀ {k : ℕ} {c : Fin k → ℝ × ℝ → M}, Skein.IsBandFamily I c → ∀ i : Fin k,
      Skein.IsBandFamily I fun _ : Fin 1 => c i := fun hc i =>
    hc.reindex (Function.injective_of_subsingleton fun _ => i)
  choose e he using fun i => exists_isLinkSign_knot_iff σ h (hsub ha i)
  refine ⟨∏ i, e i, fun {n b} hb hLb ε => ?_⟩
  have hset : ⋃ i, Skein.band b i = ⋃ i, Skein.band a i := by
    rw [← Skein.bandSet_eq_iUnion, ← Skein.bandSet_eq_iUnion, ← hLa, hLb]
  obtain ⟨f, hf⟩ := FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band ha.isConnected_band
    (fun i => (ha.isCompact_band i).isClosed) ha.pairwise_disjoint_band hset
  have key : ∀ i ε, σ.IsLinkSign (fun _ : Fin 1 => b i) ε ↔ ε = e (f i) := fun i =>
    he (f i) (b i) (hsub hb i) (by rw [hone, hone, hf])
  rw [isLinkSign_iff_exists_prod h hb, ← Equiv.prod_comp f]
  simp only [key, ← funext_iff, exists_eq_left]

/-- The sign of a framed link for a spin structure is the only one, whatever bands sweep out the
link. -/
theorem isLinkSign_iff_eq_sign (h : 3 = finrank ℝ E) {L : Skein.FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) (hL : (L : Set M) = Skein.bandSet b)
    (ε : ℤˣ) : σ.IsLinkSign b ε ↔ ε = σ.sign L := by
  obtain ⟨ε₀, hε₀⟩ := exists_isLinkSign_iff σ h L
  rw [hε₀ hb hL, sign]
  rcases Int.units_eq_one_or ε₀ with rfl | rfl
  · rw [if_pos ⟨n, b, hL, (hε₀ hb hL 1).2 rfl⟩]
  · rw [if_neg]
    rintro ⟨m, c, hc, h1⟩
    exact absurd ((hε₀ h1.1 hc 1).1 h1) (by decide)

/-- The sign of a family of bands is that of the link which it sweeps out. -/
theorem isLinkSign_sign (h : 3 = finrank ℝ E) {L : Skein.FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) (hL : (L : Set M) = Skein.bandSet b) :
    σ.IsLinkSign b (σ.sign L) :=
  (isLinkSign_iff_eq_sign h hb hL _).2 rfl

/-- A sign of the framed links in an open subset that is right for all bands is the sign. -/
theorem sign_eq_of_forall (h : 3 = finrank ℝ E) {V : Opens M} {s : Skein.FramedLink I V → ℤˣ}
    (hs : ∀ (L : Skein.FramedLink I V) {n : ℕ} {b : Fin n → ℝ × ℝ → M}, Skein.IsBandFamily I b →
      Subtype.val '' (L : Set V) = Skein.bandSet b → ∀ ε, σ.IsLinkSign b ε ↔ ε = s L)
    {K : Skein.FramedLink I M} {L : Skein.FramedLink I V}
    (hL : Subtype.val '' (L : Set V) = (K : Set M)) : σ.sign K = s L := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  exact (hs L hb (hL.trans hK) _).1 (isLinkSign_sign h hb hK)

/-- The empty link has sign `1`. -/
theorem sign_empty (h : 3 = finrank ℝ E) : σ.sign (∅ : Skein.FramedLink I M) = 1 := by
  obtain ⟨n, b, hb, hL⟩ := (∅ : Skein.FramedLink I M).exists_bands
  have : IsEmpty (Fin n) := ⟨fun i =>
    (hL.symm.subset ⟨i, 0, 0, by simp, rfl⟩ : b i (0, 0) ∈ (∅ : Set M))⟩
  obtain ⟨-, -, φ, -, h1⟩ := isLinkSign_sign (σ := σ) h hb hL
  rw [h1, Fintype.prod_empty]

/-- **The sign is multiplicative** for disjoint unions. -/
theorem sign_union (h : 3 = finrank ℝ E) {L L' L'' : Skein.FramedLink I M}
    (hd : Disjoint (L : Set M) (L' : Set M)) (hL : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) :
    σ.sign L'' = σ.sign L * σ.sign L' := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  obtain ⟨n', b', hb', hLb'⟩ := L'.exists_bands
  have hLb : (L : Set M) = Skein.bandSet b := hLb
  have hLb' : (L' : Set M) = Skein.bandSet b' := hLb'
  have hc := hb.append hb' (hLb ▸ hLb' ▸ hd)
  have hset : (L'' : Set M) = Skein.bandSet (Fin.append b b') := by
    rw [Skein.bandSet_append, ← hLb, ← hLb', hL]
  obtain ⟨e, he, h1⟩ := (isLinkSign_iff_exists_prod h hb _).1
    (isLinkSign_sign (σ := σ) h hb hLb)
  obtain ⟨e', he', h1'⟩ := (isLinkSign_iff_exists_prod h hb' _).1
    (isLinkSign_sign (σ := σ) h hb' hLb')
  refine ((isLinkSign_iff_eq_sign h hc hset _).1 ((isLinkSign_iff_exists_prod h hc _).2
    ⟨Fin.append e e', fun i => ?_, ?_⟩)).symm
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using he i
    · simpa only [Fin.append_right] using he' i
  · rw [h1, h1', Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

end Manifold.RigidSpinStructure
