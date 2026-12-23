/-
Links in thickened surfaces of which two components lie under two others, seen from below or from
above: an invariant of stable equivalence through connected surfaces.
-/
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Basic
import Canon.Lemmas.Virtual.CoherentPairs
import Canon.Lemmas.Virtual.FlipPairs

/-!
# Components under several others

A closed curve `γ` in a thickened space passes over a disjoint closed curve `α` when some map from
the complement of `α` to the punctured plane, equal to `1` on the lower boundary, winds around the
origin along `γ`: the number of times that `γ` passes over `α`, counted with signs, is not zero.
The relation is carried along by homeomorphisms which keep the lower boundary below and by cutting
and capping, so the components of a link in a thickened surface form a directed graph that the
moves of stable equivalence keep.  A diffeomorphism which exchanges the two boundary surfaces
reverses all the arrows.  On a connected surface there is no other diffeomorphism, whence an
invariant of stable equivalence through connected surfaces.

## Main results

* `ConnectedStablyDiffeomorphic.isTwiceLow_iff`: whether two components lie under two others each,
  seen from below or from above, is an invariant of stable equivalence through connected surfaces.
-/

open scoped Manifold ContDiff
open Set Virtual Virtual.SurfaceLink

noncomputable section

namespace FurtherNotions.StableSurfaceLink

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The closed curve `γ` passes over the closed curve `α`, which it does not meet: a map from the
complement of `α` to the punctured plane, equal to `1` on the lower boundary, winds around the
origin along `γ`. -/
def PassesOver (α γ : ℝ → S × unitInterval) : Prop :=
  ∃ (f : S × unitInterval → ℂ) (k : ℤ), ContinuousOn f (range α)ᶜ ∧ (∀ p ∉ range α, f p ≠ 0) ∧
    (∀ x, f (x, 0) = 1) ∧ k ≠ 0 ∧ WindsAlong f γ k

/-- A curve which can be lowered to the lower boundary without meeting `α` does not pass over
`α`. -/
theorem not_passesOver_of_lowered {α γ : ℝ → S × unitInterval} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hlow : ∀ (t : ℝ) (s : unitInterval), s ≤ (γ t).2 → ((γ t).1, s) ∉ range α) :
    ¬ PassesOver α γ := by
  rintro ⟨f, k, hf, hf0, hf1, hk, hw⟩
  exact hk (hw.unique (windsAlong_zero_of_lowered hf hf0 hf1 hγ hper hlow))

/-- A homeomorphism which keeps the lower boundary below carries the relation along. -/
theorem PassesOver.image_homeomorph {α γ : ℝ → S × unitInterval} (h : PassesOver α γ)
    (Φ : S × unitInterval ≃ₜ S' × unitInterval) (hΦ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0) :
    PassesOver (fun t => Φ (α t)) fun t => Φ (γ t) := by
  obtain ⟨f, k, hf, hf0, hf1, hk, φ, hφ, hφe, hφk⟩ := h
  have hmem : ∀ q ∉ range fun t => Φ (α t), Φ.symm q ∉ range α := by
    rintro q hq ⟨t, ht⟩
    exact hq ⟨t, by simp only [ht, Φ.apply_symm_apply]⟩
  refine ⟨f ∘ Φ.symm, k, hf.comp Φ.symm.continuous.continuousOn hmem,
    fun q hq => hf0 _ (hmem q hq), fun y => ?_, hk, φ, hφ, fun t => ?_, hφk⟩
  · have h2 : (Φ.symm (y, 0)).2 = 0 := (hΦ (Φ.symm (y, 0))).1 (by rw [Φ.apply_symm_apply])
    have h3 : Φ.symm (y, 0) = ((Φ.symm (y, 0)).1, 0) := Prod.ext rfl h2
    simp only [Function.comp_apply]
    rw [h3]
    exact hf1 _
  · simp only [Function.comp_apply, Φ.symm_apply_apply]
    exact hφe t

/-- The relation before and after a homeomorphism which keeps the lower boundary below. -/
theorem passesOver_homeomorph_iff {α γ : ℝ → S × unitInterval}
    (Φ : S × unitInterval ≃ₜ S' × unitInterval) (hΦ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0) :
    PassesOver (fun t => Φ (α t)) (fun t => Φ (γ t)) ↔ PassesOver α γ := by
  refine ⟨fun h => ?_, fun h => h.image_homeomorph Φ hΦ⟩
  have h2 := h.image_homeomorph Φ.symm fun q => by
    rw [← hΦ (Φ.symm q), Φ.apply_symm_apply]
  simpa only [Φ.symm_apply_apply] using h2

/-- The map `g × id`, for a homeomorphism `g` between open subsets, carries the relation along. -/
theorem PassesOver.image_openPartialHomeomorph [T2Space S] [CompactSpace S] [T2Space S']
    {α γ : ℝ → S × unitInterval} (h : PassesOver α γ) (hα : IsClosed (range α))
    (hγ : IsClosed (range γ)) (hα0 : ∀ t, (α t).2 ≠ 0) (hγ0 : ∀ t, (γ t).2 ≠ 0)
    (g : OpenPartialHomeomorph S S') (hαg : ∀ t, (α t).1 ∈ g.source)
    (hγg : ∀ t, (γ t).1 ∈ g.source) :
    PassesOver (fun t => (g (α t).1, (α t).2)) fun t => (g (γ t).1, (γ t).2) := by
  obtain ⟨f, k, hf, hf0, hf1, hk, φ, hφ, hφe, hφk⟩ := h
  obtain ⟨f', hf', hf'0, hf'1, hf'L⟩ := exists_map_openPartialHomeomorph
    (L := range α ∪ range γ) subset_union_left hα (hα.union hγ)
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩); exacts [hα0 t, hγ0 t]) hf hf0 hf1 g
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩); exacts [hαg t, hγg t])
  rw [← range_comp] at hf' hf'0
  exact ⟨f', k, hf', hf'0, hf'1, hk, φ, hφ,
    fun t => (hf'L _ (Or.inr ⟨t, rfl⟩)).trans (hφe t), hφk⟩

/-- The `i`-th curve of a family lies under two others. -/
def IsLow {ι : Type*} (L : ι → ℝ → S × unitInterval) (i : ι) : Prop :=
  ∃ j j', j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧ PassesOver (L i) (L j) ∧ PassesOver (L i) (L j')

/-- Two different curves of the family lie under two others each. -/
def HasTwoLow {ι : Type*} (L : ι → ℝ → S × unitInterval) : Prop :=
  ∃ i i', i ≠ i' ∧ IsLow L i ∧ IsLow L i'

/-- A relabelling which respects the relation between the curves respects the property. -/
theorem hasTwoLow_iff_of_equiv {ι ι' : Type*} {L : ι → ℝ → S × unitInterval}
    {L' : ι' → ℝ → S' × unitInterval} (e : ι' ≃ ι)
    (h : ∀ i j, PassesOver (L' i) (L' j) ↔ PassesOver (L (e i)) (L (e j))) :
    HasTwoLow L' ↔ HasTwoLow L := by
  have hlow : ∀ i, IsLow L' i ↔ IsLow L (e i) := fun i => by
    constructor
    · rintro ⟨j, j', hj, hj', hjj, h₁, h₂⟩
      exact ⟨e j, e j', e.injective.ne hj, e.injective.ne hj', e.injective.ne hjj, (h _ _).1 h₁,
        (h _ _).1 h₂⟩
    · rintro ⟨j, j', hj, hj', hjj, h₁, h₂⟩
      refine ⟨e.symm j, e.symm j', fun h' => hj ?_, fun h' => hj' ?_, e.symm.injective.ne hjj,
        (h _ _).2 ?_, (h _ _).2 ?_⟩
      · rw [← h', e.apply_symm_apply]
      · rw [← h', e.apply_symm_apply]
      · rwa [e.apply_symm_apply]
      · rwa [e.apply_symm_apply]
  constructor
  · rintro ⟨i, i', hi, h₁, h₂⟩
    exact ⟨e i, e i', e.injective.ne hi, (hlow _).1 h₁, (hlow _).1 h₂⟩
  · rintro ⟨i, i', hi, h₁, h₂⟩
    refine ⟨e.symm i, e.symm i', e.symm.injective.ne hi, (hlow _).2 ?_, (hlow _).2 ?_⟩
    · rwa [e.apply_symm_apply]
    · rwa [e.apply_symm_apply]

/-- Turning a thickened space upside down. -/
def turn (S : Type*) [TopologicalSpace S] : S × unitInterval ≃ₜ S × unitInterval :=
  (Homeomorph.refl S).prodCongr unitInterval.symmHomeomorph

/-- The family of curves seen from above. -/
def turned {ι : Type*} (L : ι → ℝ → S × unitInterval) (i : ι) (t : ℝ) : S × unitInterval :=
  turn S (L i t)

/-- Turning exchanges the lower and the upper boundary. -/
theorem snd_turn_eq_zero_iff (p : S × unitInterval) : (turn S p).2 = 0 ↔ p.2 = 1 :=
  unitInterval.symm_eq_zero

/-- Turning exchanges the upper and the lower boundary. -/
theorem snd_turn_eq_one_iff (p : S × unitInterval) : (turn S p).2 = 1 ↔ p.2 = 0 :=
  unitInterval.symm_eq_one

/-- Turning twice is the identity. -/
theorem turn_turn (p : S × unitInterval) : turn S (turn S p) = p :=
  Prod.ext rfl (unitInterval.symm_symm _)

/-- Families which correspond under a homeomorphism that keeps the lower boundary below have the
property together. -/
theorem hasTwoLow_iff_of_homeomorph {ι ι' : Type*} {L : ι → ℝ → S × unitInterval}
    {L' : ι' → ℝ → S' × unitInterval} (Φ : S × unitInterval ≃ₜ S' × unitInterval)
    (hΦ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0) (e : ι' ≃ ι) (hL : ∀ j t, L' j t = Φ (L (e j) t)) :
    HasTwoLow L' ↔ HasTwoLow L :=
  hasTwoLow_iff_of_equiv e fun i j => by
    rw [funext (hL i), funext (hL j)]
    exact passesOver_homeomorph_iff Φ hΦ

/-- Families which correspond under a map `g × id`, for a homeomorphism `g` between open subsets,
have the property together. -/
theorem hasTwoLow_iff_of_openPartialHomeomorph [T2Space S] [CompactSpace S] [T2Space S']
    [CompactSpace S'] {ι ι' : Type*} {L : ι → ℝ → S × unitInterval}
    {L' : ι' → ℝ → S' × unitInterval} (hL : ∀ i, IsClosed (range (L i)))
    (hL' : ∀ i, IsClosed (range (L' i))) (h0 : ∀ i t, (L i t).2 ≠ 0)
    (g : OpenPartialHomeomorph S S')
    (hsrc : ∀ i t, (L i t).1 ∈ g.source) (e : ι' ≃ ι)
    (hLL' : ∀ j t, L' j t = (g (L (e j) t).1, (L (e j) t).2)) :
    HasTwoLow L' ↔ HasTwoLow L := by
  refine hasTwoLow_iff_of_equiv e fun i j => ⟨fun h => ?_, fun h => ?_⟩
  · have h0' : ∀ i t, (L' i t).2 ≠ 0 := fun i t => hLL' i t ▸ h0 (e i) t
    have htgt : ∀ i t, (L' i t).1 ∈ g.symm.source := fun i t =>
      hLL' i t ▸ g.map_source (hsrc (e i) t)
    have h1 := h.image_openPartialHomeomorph (hL' i) (hL' j) (h0' i) (h0' j) g.symm (htgt i)
      (htgt j)
    have h2 : ∀ i, (fun t => (g.symm (L' i t).1, (L' i t).2)) = L (e i) := fun i =>
      funext fun t => by
        rw [hLL']
        exact Prod.ext (g.left_inv (hsrc (e i) t)) rfl
    rwa [h2, h2] at h1
  · rw [funext (hLL' i), funext (hLL' j)]
    exact h.image_openPartialHomeomorph (hL _) (hL _) (h0 _) (h0 _) g (hsrc _) (hsrc _)

/-- Two components of the link of `P` lie under two others each, seen from below or from above. -/
def IsTwiceLow (P : SurfaceLink) : Prop :=
  HasTwoLow (fun i => P.link i) ∨ HasTwoLow (turned fun i => P.link i)

/-- A homeomorphism which keeps the two boundary surfaces keeps the property. -/
theorem isTwiceLow_iff_of_homeomorph {P Q : SurfaceLink}
    (Φ : P.S × unitInterval ≃ₜ Q.S × unitInterval) (hΦ₀ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0)
    (hΦ₁ : ∀ p, (Φ p).2 = 1 ↔ p.2 = 1) (e : Fin Q.n ≃ Fin P.n)
    (hL : ∀ j t, Q.link j t = Φ (P.link (e j) t)) : IsTwiceLow Q ↔ IsTwiceLow P := by
  refine or_congr (hasTwoLow_iff_of_homeomorph Φ hΦ₀ e hL)
    (hasTwoLow_iff_of_homeomorph ((turn P.S).trans (Φ.trans (turn Q.S))) (fun p => ?_) e
      fun j t => ?_)
  · exact (snd_turn_eq_zero_iff _).trans ((hΦ₁ _).trans (snd_turn_eq_one_iff p))
  · show turn Q.S (Q.link j t) = turn Q.S (Φ (turn P.S (turn P.S (P.link (e j) t))))
    rw [turn_turn, hL]

/-- A homeomorphism which exchanges the two boundary surfaces keeps the property. -/
theorem isTwiceLow_iff_of_homeomorph_of_exchange {P Q : SurfaceLink}
    (Φ : P.S × unitInterval ≃ₜ Q.S × unitInterval) (hΦ₀ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 1)
    (hΦ₁ : ∀ p, (Φ p).2 = 1 ↔ p.2 = 0) (e : Fin Q.n ≃ Fin P.n)
    (hL : ∀ j t, Q.link j t = Φ (P.link (e j) t)) : IsTwiceLow Q ↔ IsTwiceLow P := by
  refine (or_congr
    (hasTwoLow_iff_of_homeomorph ((turn P.S).trans Φ) (fun p => ?_) e fun j t => ?_)
    (hasTwoLow_iff_of_homeomorph (Φ.trans (turn Q.S)) (fun p => ?_) e fun j t => ?_)).trans
      or_comm
  · exact (hΦ₀ _).trans (snd_turn_eq_one_iff p)
  · show Q.link j t = Φ (turn P.S (turn P.S (P.link (e j) t)))
    rw [turn_turn, hL]
  · exact (snd_turn_eq_zero_iff _).trans (hΦ₁ p)
  · show turn Q.S (Q.link j t) = turn Q.S (Φ (P.link (e j) t))
    rw [hL]

variable {P Q : SurfaceLink}

/-- Isotopies keep the property. -/
theorem isTwiceLow_iff_of_isIsotopic (h : P.IsIsotopic Q) : IsTwiceLow P ↔ IsTwiceLow Q := by
  obtain ⟨L, h₁, h₂, hE, rfl⟩ := h
  obtain ⟨σ, Φ, h0, h1, hΦ⟩ := P.exists_perm_homeomorph_of_equivalent L h₁ hE
  have key : ∀ b : unitInterval, (∀ x, Φ (x, b) = (x, b)) → ∀ p, (Φ p).2 = b ↔ p.2 = b := by
    intro b hb p
    constructor
    · intro hp
      have h2 : Φ p = Φ ((Φ p).1, b) := by
        rw [hb]
        exact Prod.ext rfl hp
      rw [Φ.injective h2]
    · intro hp
      have h2 : p = (p.1, b) := Prod.ext rfl hp
      rw [h2, hb]
  exact (isTwiceLow_iff_of_homeomorph (Q := P.withLink L h₁ h₂) Φ (key 0 h0) (key 1 h1) σ
    fun j t => (hΦ j t).symm).symm

/-- On a connected surface a diffeomorphism of thickened surfaces keeps or exchanges the two
boundary surfaces. -/
theorem keeps_or_exchanges [ConnectedSpace P.S]
    (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval)) :
    ((∀ p, (Φ p).2 = 0 ↔ p.2 = 0) ∧ ∀ p, (Φ p).2 = 1 ↔ p.2 = 1) ∨
      (∀ p, (Φ p).2 = 0 ↔ p.2 = 1) ∧ ∀ p, (Φ p).2 = 1 ↔ p.2 = 0 := by
  have hb : ∀ (x : P.S) (b : unitInterval), b = 0 ∨ b = 1 → (Φ (x, b)).2 = 0 ∨ (Φ (x, b)).2 = 1 :=
    fun x b h => (snd_diffeomorph_mem_iff Φ (x, b)).2 h
  have hne := snd_apply_zero_ne_snd_apply_one Φ
  -- the values at the two ends decide
  have key : ∀ a b : unitInterval, a = 0 ∨ a = 1 → b = 0 ∨ b = 1 → (∀ x, (Φ (x, 0)).2 = a) →
      (∀ x, (Φ (x, 1)).2 = b) → (∀ p, (Φ p).2 = a ↔ p.2 = 0) ∧ ∀ p, (Φ p).2 = b ↔ p.2 = 1 := by
    intro a b ha hb' h0 h1
    have hab : ∀ x : P.S, a ≠ b := fun x h => hne x ((h0 x).trans (h.trans (h1 x).symm))
    constructor
    · rintro ⟨x, s⟩
      refine ⟨fun h => ?_, fun h => (show s = 0 from h) ▸ h0 x⟩
      refine ((snd_diffeomorph_mem_iff Φ (x, s)).1 (h ▸ ha)).resolve_right fun h' => ?_
      exact hab x (h.symm.trans ((show s = 1 from h') ▸ h1 x))
    · rintro ⟨x, s⟩
      refine ⟨fun h => ?_, fun h => (show s = 1 from h) ▸ h1 x⟩
      refine ((snd_diffeomorph_mem_iff Φ (x, s)).1 (h ▸ hb')).resolve_left fun h' => ?_
      exact hab x (((show s = 0 from h') ▸ h0 x).symm.trans h)
  rcases isClopen_iff.1 (isClopen_setOf_snd_eq_one Φ (Or.inl rfl)) with h0 | h0
  · have h0' : ∀ x, (Φ (x, 0)).2 = 0 := fun x =>
      (hb x 0 (Or.inl rfl)).resolve_right fun h => (h0 ▸ h : x ∈ (∅ : Set P.S))
    exact Or.inl (key 0 1 (Or.inl rfl) (Or.inr rfl) h0' fun x =>
      (hb x 1 (Or.inr rfl)).resolve_left fun h => hne x ((h0' x).trans h.symm))
  · have h0' : ∀ x, (Φ (x, 0)).2 = 1 := fun x => (h0 ▸ mem_univ x : x ∈ {x | (Φ (x, 0)).2 = 1})
    exact Or.inr (key 1 0 (Or.inr rfl) (Or.inl rfl) h0' fun x =>
      (hb x 1 (Or.inr rfl)).resolve_right fun h => hne x ((h0' x).trans h.symm)).symm

/-- Oriented diffeomorphisms of connected thickened surfaces keep the property. -/
theorem isTwiceLow_iff_of_isOrientedDiffeomorphic [ConnectedSpace P.S]
    (h : P.IsOrientedDiffeomorphic Q) : IsTwiceLow P ↔ IsTwiceLow Q := by
  obtain ⟨Φ, σ, -, hΦ⟩ := h
  have hL : ∀ j t, Q.link j t = Φ.toHomeomorph (P.link (σ.symm j) t) := fun j t => by
    have h1 := hΦ (σ.symm j) t
    rw [σ.apply_symm_apply] at h1
    exact h1.symm
  rcases keeps_or_exchanges Φ with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact (isTwiceLow_iff_of_homeomorph Φ.toHomeomorph h₀ h₁ σ.symm hL).symm
  · exact (isTwiceLow_iff_of_homeomorph_of_exchange Φ.toHomeomorph h₀ h₁ σ.symm hL).symm

/-- Destabilisations keep the property. -/
theorem isTwiceLow_iff_of_isVerticalDestabilisation (h : P.IsVerticalDestabilisation Q) :
    IsTwiceLow P ↔ IsTwiceLow Q := by
  obtain ⟨c, g, hn, hcut, hmiss, hlink⟩ := h
  have hsrc : ∀ i t, (P.link i t).1 ∈ g.toOpenPartialHomeomorph.source := fun i t => by
    change (P.link i t).1 ∈ g.source
    rw [hcut.1]
    exact hmiss i t
  have hL : ∀ j t, Q.link j t =
      (g.toOpenPartialHomeomorph (P.link (finCongr hn.symm j) t).1,
        (P.link (finCongr hn.symm j) t).2) := by
    intro j t
    have h1 := hlink (Fin.cast hn.symm j) t
    rw [Fin.cast_cast, Fin.cast_eq_self] at h1
    exact h1
  have hcl : ∀ (R : SurfaceLink) (i : Fin R.n), IsClosed (range (R.link i)) := fun R i =>
    (R.link.isCompact_range_component i).isClosed
  have hcl' : ∀ (R : SurfaceLink) (i : Fin R.n),
      IsClosed (range (turned (fun i => R.link i) i)) := fun R i => by
    have h1 := (turn R.S).isClosed_image.2 (hcl R i)
    rwa [← range_comp] at h1
  refine (or_congr
    (hasTwoLow_iff_of_openPartialHomeomorph (hcl P) (hcl Q) (fun i t h0 => ?_)
      g.toOpenPartialHomeomorph hsrc (finCongr hn.symm) hL)
    (hasTwoLow_iff_of_openPartialHomeomorph (hcl' P) (hcl' Q) (fun i t h0 => ?_)
      g.toOpenPartialHomeomorph hsrc (finCongr hn.symm) fun j t => ?_)).symm
  · have h1 := (P.mem_interior i t).1
    rw [h0] at h1
    exact lt_irrefl _ h1
  · have h1 := (P.mem_interior i t).2
    rw [(snd_turn_eq_zero_iff _).1 h0] at h1
    exact lt_irrefl _ h1
  · show turn Q.S (Q.link j t) = _
    rw [hL]
    rfl

/-- **Stable equivalence through connected surfaces** keeps the property that two components lie
under two others each, seen from below or from above. -/
theorem ConnectedStablyDiffeomorphic.isTwiceLow_iff (h : ConnectedStablyDiffeomorphic P Q) :
    IsTwiceLow P ↔ IsTwiceLow Q := by
  induction h with
  | rel P Q h =>
    have := h.1
    rcases h.2.2 with h | h | h
    · exact isTwiceLow_iff_of_isIsotopic h
    · exact isTwiceLow_iff_of_isOrientedDiffeomorphic h
    · exact isTwiceLow_iff_of_isVerticalDestabilisation h
  | refl P => exact Iff.rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q R _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FurtherNotions.StableSurfaceLink
