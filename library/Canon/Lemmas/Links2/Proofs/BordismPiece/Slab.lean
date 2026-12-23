/-
The slab of a surface between two levels of a Morse function, in the proofs and officially.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Links2.Bordism.SlabEnds
import Canon.Lemmas.Links2.Proofs.BordismPiece.OrientedPiece
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Cut
import Canon.Published2.BordismSlab.Construction

/-!
# The slab between two levels

The proofs cut a surface along levels of a Morse function `f`.  The slab between the levels `a < b`
has the points with `a ≤ f ≤ b`, and near its ends its collars are given by charts of the two
levels.  It is the official slab with these collars.

The proofs build it from a collar that starts at the lower level and one that starts at the upper
level.  The result is the official slab with these collars exactly when `f` has unit speed on them
near the levels, as it has in the proofs; for other collars that start at the same points the slab
is equivalent to it.

## Main results

* `Published2.Links.BordismPiece.isSlab_iff`: the slabs.
* `Published2.Links.BordismPiece.isCollaredSlab_piece_iff`,
  `Published2.Links.BordismPiece.official_piece_equiv`: the slab with given collars.
-/

open Filter Function Set
open scoped Manifold ContDiff Topology
open BordismB.ClosedOrientedManifold (ofOther)
open Canon.Manifold (continuous_halfLineCoord halfLineCoord halfLineCoord_eq_zero
  halfLineCoord_nonneg)
open Canon.TQFT (CutLevel LowerEnd UpperEnd)
open Published2.Bordism (OrientedPiece)
open Published2.BordismSlab (IsCollaredSlab)
open Published2.Links.Bordism
open Unoriented.BordismB (eventually_of_strip exists_strip_of_eventually)

noncomputable section

namespace Published2.Links.BordismPiece

variable {X Y A B : Canon.ClosedOrientedManifold 1} {W : Canon.Bordism X Y} {f : W.carrier → ℝ}
  {a b m : ℝ}

/-- A piece of a bordism of the proofs as an official piece of the official bordism. -/
abbrev ofBordismPiece (P : W.Piece A B) :
    OrientedPiece (official W).orientation (ofOther A) (ofOther B) :=
  officialPiece (officialDiffeomorph W) (preserves_officialDiffeomorph W) P

/-- A level that is covered by the zero section of a collar on which the function has constant speed
is officially regular. -/
theorem isRegularValue_of_level (hf : ContMDiff (Canon.collarModel 1) 𝓘(ℝ, ℝ) ∞ f)
    {c : A.Collar → W.carrier} (hc : ContMDiff (Canon.collarModel 1) (Canon.collarModel 1) ∞ c)
    {σ : ℝ} (hσ : σ ≠ 0) (h : ∀ x, ∀ᶠ p in 𝓝 (x, 0), f (c p) = a + σ * halfLineCoord p.2)
    (hl : f ⁻¹' {a} ⊆ c '' {p | p.2 = 0}) :
    Manifold.IsRegularValue (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ (officialPoint W).symm) a := by
  refine isRegularValue_of_collar (φ := officialPoint W ∘ c ∘ Prod.swap)
    (hf.comp (officialDiffeomorph W).symm.contMDiff) hσ fun x hx => ?_
  obtain ⟨⟨y, t⟩, ht, hy⟩ := hl hx
  obtain rfl : t = 0 := ht
  refine ⟨(0, y), (congrArg (officialPoint W) hy).trans ((officialPoint W).apply_symm_apply x),
    ((officialDiffeomorph W).contMDiff.comp
      (hc.comp (contMDiff_snd.prodMk contMDiff_fst))).contMDiffAt, ?_⟩
  exact ((continuous_swap.tendsto ((0 : EuclideanHalfSpace 1), y)).eventually (h y)).mono
    fun p hp => (congrArg f ((officialPoint W).symm_apply_apply _)).trans hp

/-- When a piece of the proofs is an official slab. -/
theorem isSlab_ofBordismPiece_iff (hf : ContMDiff (Canon.collarModel 1) 𝓘(ℝ, ℝ) ∞ f)
    {P : W.Piece A B} :
    BordismSlab.IsSlab (f ∘ (officialPoint W).symm) a b (ofBordismPiece P) ↔
      a < b ∧ P.carrier = f ⁻¹' Icc a b ∧ f ⁻¹' {a} = P.inMap '' {p | p.2 = 0} ∧
        f ⁻¹' {b} = P.outMap '' {p | p.2 = 0} ∧
          (∀ x, ∀ᶠ p in 𝓝 (x, 0), f (P.inMap p) = a + halfLineCoord p.2) ∧
            ∀ y, ∀ᶠ p in 𝓝 (y, 0), f (P.outMap p) = b - halfLineCoord p.2 := by
  have hS : ∀ w, (f ∘ (officialPoint W).symm) (officialPoint W w) = f w := fun w =>
    congrArg f ((officialPoint W).symm_apply_apply w)
  have hr : range (ofBordismPiece P).incl = officialPoint W '' P.carrier :=
    range_officialPiece _ _ P
  have hI : (f ∘ (officialPoint W).symm) ⁻¹' Icc a b = officialPoint W '' (f ⁻¹' Icc a b) :=
    preimage_comp.trans ((officialPoint W).image_eq_preimage_symm _).symm
  constructor
  · intro h
    have key : ∀ {C : Canon.ClosedOrientedManifold 1} {c : ℝ}
        {k : EuclideanHalfSpace 1 × C.carrier → (ofBordismPiece P).carrier}
        {k' : C.Collar → W.carrier}, c ∈ Icc a b →
        (∀ p, (ofBordismPiece P).incl (k p) = officialPoint W (k' p.swap)) →
        {w | (f ∘ (officialPoint W).symm) ((ofBordismPiece P).incl w) = c} =
          k '' {p | p.1.1 0 = 0} → f ⁻¹' {c} = k' '' {p | p.2 = 0} := by
      intro C c k k' hc hk hl
      ext w
      constructor
      · intro hw
        obtain ⟨q, hq⟩ : officialPoint W w ∈ range (ofBordismPiece P).incl := by
          rw [h.range_incl, mem_preimage, hS, show f w = c from hw]
          exact hc
        have h1 : q ∈ k '' {p | p.1.1 0 = 0} := by
          rw [← hl, mem_ofPred_eq, hq, hS]
          exact hw
        obtain ⟨p, hp, rfl⟩ := h1
        exact ⟨p.swap, halfLineCoord_eq_zero.1 hp,
          (officialPoint W).injective ((hk p).symm.trans hq)⟩
      · rintro ⟨p, hp, rfl⟩
        have h1 : k p.swap ∈ k '' {p | p.1.1 0 = 0} :=
          ⟨p.swap, halfLineCoord_eq_zero.2 hp, rfl⟩
        rw [← hl, mem_ofPred_eq, hk, hS] at h1
        exact h1
    obtain ⟨ε, hε, h1⟩ := h.apply_inCollar
    obtain ⟨ε', hε', h2⟩ := h.apply_outCollar
    exact ⟨h.lt, (officialPoint W).injective.image_injective
      (hr.symm.trans (h.range_incl.trans hI)),
      key (left_mem_Icc.2 h.lt.le) (fun _ => rfl) h.preimage_left,
      key (right_mem_Icc.2 h.lt.le) (fun _ => rfl) h.preimage_right,
      fun x => (eventually_of_strip hε h1 x).mono fun p hp => (hS _).symm.trans hp,
      fun y => (eventually_of_strip hε' h2 y).mono fun p hp => (hS _).symm.trans hp⟩
  · rintro ⟨hab, hc, ha, hb, hin, hout⟩
    obtain ⟨ε, hε, h1⟩ := exists_strip_of_eventually (m := 1) hin
    obtain ⟨ε', hε', h2⟩ := exists_strip_of_eventually (m := 1) hout
    exact ⟨hab, isRegularValue_of_level hf P.contMDiff_inMap one_ne_zero
        (fun x => (hin x).mono fun p hp => by rw [hp, one_mul]) ha.subset,
      isRegularValue_of_level hf P.contMDiff_outMap (neg_ne_zero.2 one_ne_zero)
        (fun y => (hout y).mono fun p hp => by rw [hp, neg_one_mul, sub_eq_add_neg]) hb.subset,
      by rw [hr, hI, hc], ⟨ε, hε, fun p hp => (hS _).trans (h1 p hp)⟩,
      ⟨ε', hε', fun p hp => (hS _).trans (h2 p hp)⟩⟩

/-- The values of the function on a collar that has the germ of the chart of a cut level. -/
theorem eventually_apply_collar {l : CutLevel W f A a} {g : EuclideanHalfSpace 1 → ℝ}
    (hg : Continuous g) (h0 : g 0 = a) (hI : ∀ᶠ t in 𝓝 0, g t ∈ Icc 0 1) {c : A.Collar → W.carrier}
    {x : A.carrier} (h : c =ᶠ[𝓝 (x, 0)] fun p => l.chart (p.1, g p.2)) :
    ∀ᶠ p in 𝓝 (x, 0), f (c p) = g p.2 := by
  have h1 : Tendsto (fun p : A.carrier × EuclideanHalfSpace 1 => (p.1, g p.2)) (𝓝 (x, 0))
      (𝓝[univ ×ˢ Icc 0 1] (x, a)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ, nhds_prod_eq]
    exact tendsto_id.prodMap (tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hg.tendsto 0, hI⟩)
  filter_upwards [h, h1.eventually (l.apply_chart x)] with p hp hp'
  rw [hp]
  exact hp'

/-- **Slabs.**  A piece of a bordism is the slab of the proofs between two cut levels exactly when
it is the official slab between these levels and its collars are given by the charts of the
levels. -/
theorem isSlab_iff (hf : ContMDiff (Canon.collarModel 1) 𝓘(ℝ, ℝ) ∞ f) (hab : a < b)
    {P : W.Piece A B} {l₀ : CutLevel W f A a} {l₁ : CutLevel W f B b} :
    Canon.TQFT.IsSlab P l₀ l₁ ↔
      BordismSlab.IsSlab (f ∘ (officialPoint W).symm) a b (ofBordismPiece P) ∧
        (∀ x, P.inMap =ᶠ[𝓝 (x, 0)] fun p => l₀.chart (p.1, a + halfLineCoord p.2)) ∧
          ∀ y, P.outMap =ᶠ[𝓝 (y, 0)] fun p => l₁.chart (p.1, b - halfLineCoord p.2) := by
  rw [isSlab_ofBordismPiece_iff hf]
  constructor
  · intro h
    have h3 : ∀ᶠ t in 𝓝 (0 : EuclideanHalfSpace 1), halfLineCoord t < b - a :=
      continuous_halfLineCoord.continuousAt.eventually_lt_const (by simpa using hab)
    refine ⟨⟨hab, h.carrier_eq, h.level_left, h.level_right, fun x => ?_, fun y => ?_⟩,
      h.inMap_eq, h.outMap_eq⟩
    · exact eventually_apply_collar (g := fun t => a + halfLineCoord t)
        (continuous_const.add continuous_halfLineCoord) (by simp)
        (h3.mono fun t ht => ⟨by linarith [l₀.mem_Icc.1, halfLineCoord_nonneg t],
          by linarith [l₁.mem_Icc.2]⟩) (h.inMap_eq x)
    · exact eventually_apply_collar (g := fun t => b - halfLineCoord t)
        (continuous_const.sub continuous_halfLineCoord) (by simp)
        (h3.mono fun t ht => ⟨by linarith [l₀.mem_Icc.1],
          by linarith [l₁.mem_Icc.2, halfLineCoord_nonneg t]⟩) (h.outMap_eq y)
  · rintro ⟨⟨-, hc, ha, hb, -, -⟩, hin, hout⟩
    exact ⟨hc, ha, hb, hin, hout⟩

/-! ### The slab with given collars -/

variable (hf : Canon.IsAdaptedMorseFunction (Canon.collarModel 1) f W.inBoundary W.outBoundary)
  (lo : LowerEnd W f A a m) (hi : UpperEnd W f B b m) (h0 : 0 ≤ a) (ham : a < m) (hmb : m < b)
  (h1 : b ≤ 1)

/-- **The slab with given collars.**  The piece that the proofs build from a collar `lo` at the
lower level and a collar `hi` at the upper level is the official slab with these collars exactly
when the function has unit speed on them near the levels. -/
theorem isCollaredSlab_piece_iff :
    IsCollaredSlab (A := ofOther A) (B := ofOther B) (f ∘ (officialPoint W).symm) a b
        (officialPoint W ∘ lo.map ∘ Prod.swap) (officialPoint W ∘ hi.map ∘ Prod.swap)
        (ofBordismPiece (Canon.TQFT.piece hf lo hi h0 ham hmb h1)) ↔
      (∀ x, ∀ᶠ p in 𝓝 (x, 0), f (lo.map p) = a + halfLineCoord p.2) ∧
        ∀ y, ∀ᶠ p in 𝓝 (y, 0), f (hi.map p) = b - halfLineCoord p.2 := by
  constructor
  · intro h
    exact ((isSlab_ofBordismPiece_iff hf.isMorse.1).1 h.isSlab).2.2.2.2
  · intro h
    refine ⟨(isSlab_ofBordismPiece_iff hf.isMorse.1).2 ⟨ham.trans hmb, rfl, ?_, ?_, h⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩
    · exact lo.level_subset.antisymm (image_subset_iff.2 fun p hp => (lo.map_eq_iff p).2 hp)
    · exact hi.level_subset.antisymm (image_subset_iff.2 fun p hp => (hi.map_eq_iff p).2 hp)

/-- **Other collars.**  The piece of the proofs is equivalent to every official slab between the two
levels whose collars start at the same points. -/
theorem official_piece_equiv {φ : EuclideanHalfSpace 1 × A.carrier → (official W).carrier}
    {ψ : EuclideanHalfSpace 1 × B.carrier → (official W).carrier}
    {Q : OrientedPiece (official W).orientation (ofOther A) (ofOther B)}
    (hQ : IsCollaredSlab (f ∘ (officialPoint W).symm) a b φ ψ Q)
    (hlo : ∀ x, φ (0, x) = officialPoint W (lo.map (x, 0)))
    (hhi : ∀ y, ψ (0, y) = officialPoint W (hi.map (y, 0))) :
    (official (Canon.TQFT.piece hf lo hi h0 ham hmb h1).toBordism).Equiv Q.toBordismB := by
  obtain ⟨ε, hε, hin⟩ := hQ.inCollar_eq
  obtain ⟨ε', hε', hout⟩ := hQ.outCollar_eq
  obtain ⟨Ψ, hΨ, hΨ'⟩ := (ofBordismPiece
    (Canon.TQFT.piece hf lo hi h0 ham hmb h1)).exists_diffeomorph Q
      ((range_officialPiece _ _ _).trans
        (((officialPoint W).image_eq_preimage_symm _).trans hQ.isSlab.range_incl.symm))
  refine BordismB.equiv_of_boundary Ψ hΨ (fun x => ?_) fun y => ?_
  · rw [BordismB.halfLineMk_zero]
    exact Q.isDomain_incl.1 ((hΨ' _).trans ((hlo x).symm.trans (hin (0, x) hε).symm))
  · rw [BordismB.halfLineMk_zero]
    exact Q.isDomain_incl.1 ((hΨ' _).trans ((hhi y).symm.trans (hout (0, y) hε').symm))

end Published2.Links.BordismPiece
