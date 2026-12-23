/-
Heights of the leaves of the universal cover from an invariant length.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSpaceOrder

/-!
# Heights from lengths

An additive length of the intervals of leaves of the universal cover of a foliated space is the
difference of the values of a function, since the universal cover is simply connected.  If the
length is invariant, then the deck transformations change this function by constants, and these form
a homomorphism from the fundamental group to the real numbers.

## Main results

* `exists_primitive`: functions with given local differences on a simply connected space.
* `LeafSpace.exists_height`: a length is a difference of heights.
* `LeafSpace.exists_hom_of_length`: the homomorphism.
-/

open Set Filter Topology FurtherProofs.GraphManifold
open scoped unitInterval

noncomputable section

namespace FurtherProofs.TautFoliation

/-- On a simply connected space there is a function with given differences of the values at nearby
points if there is one near every point. -/
theorem exists_primitive {E A : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [AddCommGroup A] (d : E → E → A)
    (h : ∀ z, ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ IsPreconnected U ∧
      ∃ h : E → A, ∀ v ∈ U, ∀ᶠ w in 𝓝 v, h w = h v + d v w) :
    ∃ f : E → A, ∀ z, ∀ᶠ w in 𝓝 z, f w = f z + d z w := by
  obtain ⟨z₀⟩ : Nonempty E := inferInstance
  obtain ⟨U, -, hU, -, k, hk⟩ := h z₀
  obtain ⟨f, hf, -⟩ := GermContinuation.exists_continuation
    (P := fun z f => ∀ᶠ w in 𝓝 z, f w = f z + d z w) (fun z f g hfg hf => by
      filter_upwards [hfg, hf] with w h h'
      rw [← h, ← hfg.self_of_nhds, h']) (fun z => by
      obtain ⟨U, hUo, hz, hUc, k, hk⟩ := h z
      refine ⟨U, hUo, hz, fun v hv f hf => ⟨fun w => k w + (f v - k v), ?_, fun w hw => ?_⟩,
        fun f g hf hg v hv hfg w hw => sub_eq_zero.1 ?_⟩
      · filter_upwards [hf, hk v hv] with w h h'
        rw [h, h']
        abel
      · filter_upwards [hk w hw] with u hu
        rw [hu]
        abel
      · refine (hUc.induction₂ (fun v w => f v - g v = f w - g w) (fun w hw =>
          nhdsWithin_le_nhds ?_) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
          hw hv).trans (sub_eq_zero.2 hfg.self_of_nhds)
        filter_upwards [hf w hw, hg w hw] with u h h'
        rw [h, h', add_sub_add_right_eq_sub]) (hk _ hU)
  exact ⟨f, hf⟩

/-- The signed length of the interval between two comparable points. -/
def signedLength {L : Type*} [PartialOrder L] (μ : L → L → ℝ) (a b : L) : ℝ :=
  open scoped Classical in if a ≤ b then μ a b else -μ b a

theorem signedLength_add {L : Type*} [PartialOrder L] {μ : L → L → ℝ}
    (hμ : ∀ a b c, a ≤ b → b ≤ c → μ a c = μ a b + μ b c) {a b c : L} (hab : a ≤ b ∨ b ≤ a)
    (hbc : b ≤ c ∨ c ≤ b) (hac : a ≤ c ∨ c ≤ a) :
    signedLength μ a c = signedLength μ a b + signedLength μ b c := by
  have h0 : ∀ a, μ a a = 0 := fun a => by linarith [hμ a a a le_rfl le_rfl]
  have h1 : ∀ {a b}, a ≤ b → signedLength μ a b = μ a b := fun h => if_pos h
  have h2 : ∀ {a b}, b ≤ a → signedLength μ a b = -μ b a := fun {a b} h => by
    obtain rfl | h := h.eq_or_lt
    · rw [h1 le_rfl, h0, neg_zero]
    · exact if_neg h.not_ge
  rcases hab with hab | hab <;> rcases hbc with hbc | hbc
  · rw [h1 hab, h1 hbc, h1 (hab.trans hbc), hμ a b c hab hbc]
  · rcases hac with hac | hac
    · rw [h1 hab, h2 hbc, h1 hac, hμ a c b hac hbc]
      ring
    · rw [h1 hab, h2 hbc, h2 hac, hμ c a b hac hab]
      ring
  · rcases hac with hac | hac
    · rw [h2 hab, h1 hbc, h1 hac, hμ b a c hab hac]
      ring
    · rw [h2 hab, h1 hbc, h2 hac, hμ b c a hbc hac]
      ring
  · rw [h2 hab, h2 hbc, h2 (hbc.trans hab), hμ c b a hbc hab]
    ring

universe u

variable {Y : Type u} [TopologicalSpace Y] [PathConnectedSpace Y]
  {F : Topology.Pseudogroup.CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)} {x : Y}
  [PartialOrder (LeafSpace F x)] {μ : LeafSpace F x → LeafSpace F x → ℝ}

open LeafSpace UniversalCover

/-- An additive length of the intervals of leaves of the universal cover is a difference of
heights. -/
theorem exists_height (hS : IsCoorientation F S)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m)
    (hμ : ∀ a b c, a ≤ b → b ≤ c → μ a c = μ a b + μ b c) :
    ∃ u : LeafSpace F x → ℝ, ∀ l m, l ≤ m → u m = u l + μ l m := by
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  have := simplyConnectedSpace (x₀ := x) hsc
  have : LocallyPathConnectedSpace (UniversalCover Y x) :=
    (isCoveringMap_proj hsc).isLocalHomeomorph.locallyPathConnectedSpace
  have h0 : ∀ a, μ a a = 0 := fun a => by linarith [hμ a a a le_rfl le_rfl]
  obtain ⟨f, hf⟩ := exists_primitive
    (fun z w : UniversalCover Y x => signedLength μ (mk F z.2) (mk F w.2)) fun z => by
      obtain ⟨B, f, hB, hz, hfm, hBf⟩ := exists_strictMono_box hS hsc hlt z
      refine ⟨range B, hB.isOpen_range, hz, isPreconnected_range hB.continuous,
        fun w => signedLength μ (f 0) (mk F w.2), ?_⟩
      rintro _ ⟨v, rfl⟩
      filter_upwards [hB.isOpen_range.mem_nhds ⟨v, rfl⟩]
      rintro _ ⟨w, rfl⟩
      rw [hBf, hBf]
      exact signedLength_add hμ ((le_total _ _).imp (hfm.monotone ·) (hfm.monotone ·))
        ((le_total _ _).imp (hfm.monotone ·) (hfm.monotone ·))
        ((le_total _ _).imp (hfm.monotone ·) (hfm.monotone ·))
  have hleaf : ∀ z w : UniversalCover Y x, mk F z.2 = mk F w.2 → f w = f z := fun z w hzw => by
    obtain ⟨δ, hδ, he⟩ := mk_eq_mk_iff.1 hzw
    obtain ⟨c, hc⟩ := exists_lift hsc he
    have hcl : IsLeafMap F fun r => (c r).proj := by simpa only [hc] using hδ
    have hm : ∀ r, mk F (c r).2 = mk F z.2 := fun r => by
      rw [← mk_eq_of_isLeafMap hsc (c.subpath 0 r) fun s φ hφ hs =>
        (Icc.continuous_convexComb 0 r).continuousAt.eventually (hcl _ φ hφ hs), c.source]
    have hl : IsLocallyConstant (f ∘ c) := (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
      filter_upwards [c.continuous.continuousAt.eventually (hf (c r))] with s hs
      simpa [signedLength, hm, h0] using hs
    simpa using hl.apply_eq_of_preconnectedSpace 1 0
  have hsurj : ∀ l : LeafSpace F x, ∃ z : UniversalCover Y x, mk F z.2 = l := Quot.exists_rep
  choose s hs using hsurj
  refine ⟨fun l => f (s l), fun l m hlm => ?_⟩
  obtain rfl | hlm := hlm.eq_or_lt
  · rw [h0, add_zero]
  obtain ⟨c, hc0, hc1, hc⟩ := exists_strictMono_of_lt hsc hlt hlm
  have hl : IsLocallyConstant fun t => f (c t) - μ l (mk F (c t).2) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      have h1 : ∀ t, l ≤ mk F (c t).2 := fun t =>
        hc0.symm.trans_le (hc.monotone unitInterval.nonneg')
      filter_upwards [c.continuous.continuousAt.eventually (hf (c t))] with r hr
      have h2 := signedLength_add hμ (.inl (h1 t))
        ((le_total t r).imp (hc.monotone ·) (hc.monotone ·)) (.inl (h1 r))
      rw [signedLength, if_pos (h1 r), signedLength, if_pos (h1 t)] at h2
      rw [hr, h2]
      ring
  have h1 := hl.apply_eq_of_preconnectedSpace 1 0
  simp only [hc0, hc1, h0] at h1
  have h2 := hleaf (c 0) (s l) (hc0.trans (hs l).symm)
  have h3 := hleaf (c 1) (s m) (hc1.trans (hs m).symm)
  linarith

/-- An invariant length gives a homomorphism from the fundamental group to the real numbers, whose
values are the lengths of the intervals between leaves and their translates. -/
theorem exists_hom_of_length [IsLeafOrder (LeafSpace F x)] (hS : IsCoorientation F S)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m)
    {ρ : FundamentalGroup Y x →* (LeafSpace F x ≃o LeafSpace F x)}
    (hμ : ∀ a b c, a ≤ b → b ≤ c → μ a c = μ a b + μ b c)
    (hρ : ∀ g a b, a ≤ b → μ (ρ g a) (ρ g b) = μ a b) :
    ∃ τ : FundamentalGroup Y x →* Multiplicative ℝ, ∀ g l, l ≤ ρ g l →
      (τ g).toAdd = μ l (ρ g l) := by
  obtain ⟨u, hu⟩ := exists_height hS hlt hμ
  have hconst : ∀ g l m, u (ρ g l) - u l = u (ρ g m) - u m := fun g l m => by
    induction IsLeafOrder.joined l m with
    | refl => rfl
    | @tail a b _ h ih =>
      rw [ih]
      rcases h with h | h
      · rw [hu _ _ h, hu _ _ ((ρ g).monotone h), hρ g _ _ h]
        ring
      · rw [hu _ _ h, hu _ _ ((ρ g).monotone h), hρ g _ _ h]
        ring
  let l₀ : LeafSpace F x := mk F (.refl x)
  refine ⟨.mk' (fun g => .ofAdd (u (ρ g l₀) - u l₀)) fun g h => ?_, fun g l hl => ?_⟩
  · rw [← ofAdd_add, map_mul, hconst g l₀ (ρ h l₀)]
    exact congrArg Multiplicative.ofAdd (sub_add_sub_cancel _ _ _).symm
  · show u (ρ g l₀) - u l₀ = _
    rw [hconst g l₀ l, hu _ _ hl, add_sub_cancel_left]

end FurtherProofs.TautFoliation
