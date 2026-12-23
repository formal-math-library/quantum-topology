/-
Cutting a manifold along a compact set with a band and capping the two ends by points.
-/
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Caps
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Polar

/-!
# Cutting along the middle of a band

Let the product of a compact space `F` with the real line be embedded as an open subset, a band, of
a compact manifold.  Either half of the band is parametrised by polar coordinates on the model space
without a point.  Cut along the middle of the band, the manifold is completed by two points to a
compact manifold, oriented if it was.

## Main definitions and results

* `UniversalPairing.IsPolar`: polar coordinates.
* `UniversalPairing.centres`, `UniversalPairing.bandEnds`: the two centres, and the two halves of
  the band.
* `UniversalPairing.IsPolar.exists_isCapped_band`: existence.
-/

open Set Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E H}

/-- Polar coordinates about the point `c`: outside `c` the maps `p true` and `p false` are
bijections onto the two halves of the product of `F` with the line, the height being up to sign the
distance `ρ`. -/
structure IsPolar (c : H) (ρ : H → ℝ) (p : Bool → H → F × ℝ) : Prop where
  continuous : Continuous ρ
  isCompact : IsCompact {x | ρ x ≤ 1}
  apply_centre : ρ c = 0
  pos : ∀ x, x ≠ c → 0 < ρ x
  snd_eq : ∀ b x, (p b x).2 = sideSign b * ρ x
  injOn : ∀ b, InjOn (p b) {c}ᶜ
  exists_eq : ∀ b q, 0 < sideSign b * q.2 → ∃ x, x ≠ c ∧ p b x = q

/-- The centres of two copies. -/
def centres (c : H) : Set (H ⊕ H) := {Sum.inl c, Sum.inr c}

/-- A point of one of two copies. -/
def onSide {X : Type*} (b : Bool) (x : X) : X ⊕ X := if b then Sum.inl x else Sum.inr x

/-- The two halves of a band in polar coordinates. -/
def bandEnds (p : Bool → H → F × ℝ) (g : F × ℝ → P) : H ⊕ H → P :=
  Sum.elim (g ∘ p true) (g ∘ p false)

theorem exists_onSide {X : Type*} (z : X ⊕ X) : ∃ b x, onSide b x = z := by
  rcases z with x | x
  exacts [⟨true, x, rfl⟩, ⟨false, x, rfl⟩]

theorem onSide_injective {X : Type*} {b b' : Bool} {x x' : X} (h : onSide b x = onSide b' x') :
    b = b' ∧ x = x' := by
  cases b <;> cases b' <;> simp_all [onSide]

omit [TopologicalSpace H] in
theorem onSide_mem_centres_iff {b : Bool} {c x : H} : onSide b x ∈ centres c ↔ x = c := by
  cases b <;> simp [onSide, centres]

omit [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace F] in
@[simp]
theorem bandEnds_onSide (p : Bool → H → F × ℝ) (g : F × ℝ → P) (b : Bool) (x : H) :
    bandEnds p g (onSide b x) = g (p b x) := by
  cases b <;> rfl

namespace IsPolar

variable {c : H} {ρ : H → ℝ} {p : Bool → H → F × ℝ} (hp : IsPolar c ρ p) {g : F × ℝ → P}
include hp

omit [TopologicalSpace F] in
theorem sideSign_mul_snd (b : Bool) (x : H) : sideSign b * (p b x).2 = ρ x := by
  rw [hp.snd_eq, ← mul_assoc, sideSign_mul_self, one_mul]

omit [TopologicalSpace F] in
theorem abs_snd (b : Bool) (x : H) : |(p b x).2| = ρ x := by
  have h : 0 ≤ ρ x := by
    by_cases h : x = c
    · rw [h, hp.apply_centre]
    · exact (hp.pos x h).le
  rw [hp.snd_eq, abs_mul, abs_sideSign, one_mul, abs_of_nonneg h]

omit [TopologicalSpace F] in
/-- The points of the band off the middle are those of its halves. -/
theorem exists_onSide_eq {q : F × ℝ} (hq : q.2 ≠ 0) : ∃ b x, x ≠ c ∧ p b x = q := by
  rcases hq.lt_or_gt with h | h
  · exact ⟨false, hp.exists_eq false q (by simp [sideSign, h])⟩
  · exact ⟨true, hp.exists_eq true q (by simp [sideSign, h])⟩

omit [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace F] in
/-- The middle of the band and the points of its halves near to the centres. -/
theorem union_image_eq {J : Set ℝ} (hJ : 0 ∈ J) :
    g '' {q | q.2 = 0} ∪ bandEnds p g '' ({z | ∃ b x, onSide b x = z ∧ ρ x ∈ J} \ centres c) =
      g '' {q | |q.2| ∈ J} := by
  ext y
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨_, ⟨⟨b, x, rfl, hx⟩, -⟩, rfl⟩)
    · exact ⟨q, by rwa [mem_ofPred_eq, show q.2 = 0 from hq, abs_zero], rfl⟩
    · exact ⟨p b x, by rwa [mem_ofPred_eq, hp.abs_snd], (bandEnds_onSide p g b x).symm⟩
  · rintro ⟨q, hq, rfl⟩
    by_cases h : q.2 = 0
    · exact .inl ⟨q, h, rfl⟩
    · obtain ⟨b, x, hx, rfl⟩ := hp.exists_onSide_eq h
      exact .inr ⟨onSide b x, ⟨⟨b, x, rfl, by rwa [mem_ofPred_eq, hp.abs_snd] at hq⟩,
        fun h => hx (onSide_mem_centres_iff.1 h)⟩, bandEnds_onSide p g b x⟩

omit [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace F] in
theorem injOn_bandEnds (hg : Injective g) : InjOn (bandEnds p g) (centres c)ᶜ := by
  intro z hz w hw h
  obtain ⟨b, x, rfl⟩ := exists_onSide z
  obtain ⟨b', x', rfl⟩ := exists_onSide w
  rw [mem_compl_iff, onSide_mem_centres_iff] at hz hw
  rw [bandEnds_onSide, bandEnds_onSide] at h
  have h' := hg h
  have h2 := congrArg Prod.snd h'
  rw [hp.snd_eq, hp.snd_eq] at h2
  have h3 := hp.pos x hz
  have h4 := hp.pos x' hw
  obtain rfl : b = b' := by
    cases b <;> cases b' <;> simp [sideSign] at h2 ⊢ <;> linarith
  rw [hp.injOn b hz hw h']

/-- **A manifold is cut along the middle of a band and completed by two points.** -/
theorem exists_isCapped_band [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P] [T2Space H]
    [CompactSpace F] [Nonempty F] [IsManifold I ∞ P] (hg : IsOpenEmbedding g)
    (hl : ∀ b x, x ≠ c → IsLocalDiffeomorphAt I I ∞ (g ∘ p b) x)
    (hconn : IsPreconnected ({c}ᶜ : Set H)) (oP : Manifold.Orientation I P) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace H Q) (_ : IsManifold I ∞ Q)
      (i : H ⊕ H → Q) (f : P → Q) (oQ : Manifold.Orientation I Q), T2Space Q ∧ CompactSpace Q ∧
        IsCapped I (g '' {q | q.2 = 0}) (centres c) (bandEnds p g) i f ∧
        ∀ x ∉ g '' {q | q.2 = 0}, oP.PreservesAt oQ f x := by
  have hset : ∀ J : Set ℝ, {z | ∃ b x, onSide b x = z ∧ ρ x ∈ J} =
      Sum.elim ρ ρ ⁻¹' J := fun J => by
    ext z
    constructor
    · rintro ⟨b, x, rfl, hx⟩
      cases b <;> exact hx
    · intro hz
      obtain ⟨b, x, rfl⟩ := exists_onSide z
      exact ⟨b, x, rfl, by cases b <;> exact hz⟩
  have hρ : Continuous (Sum.elim ρ ρ) := hp.continuous.sumElim hp.continuous
  have hband : ∀ {J : Set ℝ}, g '' {q : F × ℝ | |q.2| ∈ J} = g '' (univ ×ˢ (abs ⁻¹' J)) :=
    fun {J} => congrArg (g '' ·) (by ext; simp)
  -- on either half the band has one sign
  have hsign : ∀ b, ∃ o : Manifold.Orientation I H, ∀ x, x ≠ c → o.PreservesAt oP (g ∘ p b) x := by
    intro b
    let w := (Module.finBasis ℝ E).orientation
    rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel I w) oP
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hconn (hl b) with h | h
    · exact ⟨_, h⟩
    · exact ⟨-Orientation.ofModel I w, fun x hx =>
        Orientation.preservesAt_neg_left_iff.2 (h x hx)⟩
  choose o ho using hsign
  obtain ⟨u⟩ := ‹Nonempty F›
  obtain ⟨e, he, -⟩ := hp.exists_eq true (u, 1) (by simp [sideSign])
  have hends : ∀ z ∉ centres c, ∃ b x, onSide b x = z ∧ x ≠ c := fun z hz => by
    obtain ⟨b, x, rfl⟩ := exists_onSide z
    exact ⟨b, x, rfl, fun h => hz (onSide_mem_centres_iff.2 h)⟩
  have hK : IsClosed (g '' {q : F × ℝ | q.2 = 0}) := by
    have : g '' {q : F × ℝ | q.2 = 0} = g '' (univ ×ˢ {0}) := congrArg (g '' ·) (by ext; simp)
    rw [this]
    exact ((isCompact_univ.prod isCompact_singleton).image hg.continuous).isClosed
  have hκK : ∀ z ∉ centres c, bandEnds p g z ∉ g '' {q | q.2 = 0} := by
    intro z hz ⟨q, hq, hqz⟩
    obtain ⟨b, x, rfl, hx⟩ := hends z hz
    rw [bandEnds_onSide] at hqz
    have := hp.abs_snd b x
    rw [← hg.injective hqz, show q.2 = 0 from hq, abs_zero] at this
    exact (hp.pos x hx).ne this
  have hκ : ∀ z ∉ centres c, IsLocalDiffeomorphAt I I ∞ (bandEnds p g) z := by
    intro z hz
    obtain ⟨b, x, rfl, hx⟩ := hends z hz
    cases b
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (hl false x hx)
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (hl true x hx)
  have hN : IsCompact (Sum.elim ρ ρ ⁻¹' Iic 1) := by
    have : Sum.elim ρ ρ ⁻¹' Iic 1 = Sum.inl '' {x | ρ x ≤ 1} ∪ Sum.inr '' {x | ρ x ≤ 1} := by
      ext z
      rcases z with x | x <;> simp
    rw [this]
    exact (hp.isCompact.image continuous_inl).union (hp.isCompact.image continuous_inr)
  have hclosed : IsClosed (g '' {q | q.2 = 0} ∪
      bandEnds p g '' (Sum.elim ρ ρ ⁻¹' Iic 1 \ centres c)) := by
    rw [← hset, hp.union_image_eq (by simp), hband]
    refine ((isCompact_univ.prod ?_).image hg.continuous).isClosed
    rw [show (abs ⁻¹' Iic (1 : ℝ)) = Icc (-1) 1 by ext; simp [abs_le]]
    exact isCompact_Icc
  have hopen : IsOpen (g '' {q | q.2 = 0} ∪
      bandEnds p g '' (Sum.elim ρ ρ ⁻¹' Iio 1 \ centres c)) := by
    rw [← hset, hp.union_image_eq (by simp), hband]
    exact hg.isOpenMap _ (isOpen_univ.prod (isOpen_Iio.preimage continuous_abs))
  obtain ⟨Q, h1, h2, h3, i, f, oQ, h4, h5, h6, -, h7⟩ := exists_isCapped (oP := oP)
    (oC := (o true).sum (o false)) hK ((Set.toFinite {Sum.inl c, Sum.inr c}).isClosed)
    ⟨onSide true e, fun h => he (onSide_mem_centres_iff.1 h)⟩ hκK hκ
    (hp.injOn_bandEnds hg.injective) (isOpen_Iio.preimage hρ) hN
    (by rintro z (rfl | rfl) <;> simp [hp.apply_centre]) (preimage_mono Iio_subset_Iic_self)
    hclosed hopen fun z hz => by
      obtain ⟨b, x, rfl, hx⟩ := hends z hz
      cases b
      · exact (Orientation.preservesAt_comp_inr_iff _ _ _ _ x).1 (ho false x hx)
      · exact (Orientation.preservesAt_comp_inl_iff _ _ _ _ x).1 (ho true x hx)
  exact ⟨Q, h1, h2, h3, i, f, oQ, h4, h5, h6, h7⟩

end IsPolar

end UniversalPairing
