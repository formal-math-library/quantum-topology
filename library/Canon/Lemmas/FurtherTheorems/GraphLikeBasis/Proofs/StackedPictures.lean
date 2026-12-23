/-
Two flat pictures on top of each other as one flat picture.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughBands
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.TrackPictures
import Canon.Lemmas.Skein.Relative.PartsMap
import Canon.Lemmas.Skein.Relative.Reedge
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box
import Canon.Lemmas.Skein.TangleStack

/-!
# Stacked pictures

Two flat pictures of which the first one ends in the strands with which the second one begins are
pressed into the lower and the upper part of a strip.  Their rectangles fit together at the common
strands, and there is one flat picture with the union of the two images.

## Main definitions

* `GilmerMasbaum.IsStacking g₁ g₂`: the changes of the levels press two strips into one.

## Main results

* `GilmerMasbaum.IsFlatPicture.stack`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W]
  {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- Framed points with distinct centres are the ends of the rectangles, one each. -/
theorem IsRelLinkParam.exists_endEquiv (h : IsRelLinkParam I N ξ b a)
    (hξ : Injective fun i => ξ i 0) :
    ∃ D : Fin k ≃ Fin m × Bool, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a (D i).1) (D i).2 (0, t) = ξ i t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  choose i hi using fun e : Fin m × Bool => h.exists_end_eq e.1 e.2
  have hinj : Injective i := fun e e' hee => by
    have h1 : endGerm (a e.1) e.2 (0, 0) = endGerm (a e'.1) e'.2 (0, 0) := by
      rw [hi e 0 h0, hi e' 0 h0, hee]
    rw [endGerm_eq_comp_endFlip (a e'.1)] at h1
    obtain ⟨e1, e2⟩ := h.eq_of_endGerm_eq hq (endFlip_mem hq) h1
    refine Prod.ext e1 ?_
    have e3 := congrArg Prod.fst e2
    revert e3
    cases e.2 <;> cases e'.2 <;> simp [endFlip]
  have hsurj : Surjective i := fun x => by
    obtain ⟨j, e, hje⟩ := h.exists_end_centre x
    exact ⟨(j, e), hξ ((hi (j, e) 0 h0).symm.trans hje)⟩
  refine ⟨(Equiv.ofBijective i ⟨hinj, hsurj⟩).symm, fun x t ht => ?_⟩
  have hx := (Equiv.ofBijective i ⟨hinj, hsurj⟩).apply_symm_apply x
  exact (hi _ t ht).trans (congrArg (fun y => ξ y t) hx)

omit [T2Space W] [IsManifold I ∞ W] in
/-- The middle lines of the strips across a seam are in those of the rectangles. -/
theorem IsSeamSystem.seamStrip_mem {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {P : Type} {l : ℕ} {B : ℝ × N → W} {γ : Fin l → ℝ → N}
    {κ ρ : ℝ} {r : P → ℝ × ℝ → W} {E : Fin l × Bool → P × Bool}
    (h : IsSeamSystem I J B γ κ ρ r E) (i : Fin l) {σ : ℝ} (hσ : |σ| ≤ ρ) :
    seamStrip B (γ i) κ (σ, 0) ∈ ⋃ p, (fun s => r p (s, 0)) '' Icc 0 1 := by
  obtain ⟨b, hb⟩ : ∃ b, seamSide b * |σ| = σ := by
    rcases abs_choice σ with e | e
    · exact ⟨true, by rw [e, seamSide, if_pos rfl, one_mul]⟩
    · exact ⟨false, by rw [e, seamSide, if_neg (by simp)]; ring⟩
  have h1 := h.germ (i, b) |σ| ⟨abs_nonneg σ, hσ⟩ 0 ⟨by norm_num, by norm_num⟩
  have h2 : seamStrip B (γ i) κ (σ, 0) = endGerm (r (E (i, b)).1) (E (i, b)).2 (|σ|, 0) := by
    rw [h1, seamStrip, mul_zero, mul_right_comm, hb, mul_comm]
  rw [h2]
  exact mem_iUnion.2 ⟨_, Canon.Skein.BoxAlgebra.endGerm_mem_middle _ _
    ⟨abs_nonneg σ, hσ.trans h.lt_one.le⟩⟩

end Skein

namespace GilmerMasbaum

open Skein (abs_seamSide arcSet bandRect bandSet endGerm seamSide uniqueDiffOn_bandRect)

variable {m n k : ℕ} {S : Set (ℝ × ℝ)} {N M : ℕ} {b : Fin N → ℝ × ℝ → ℝ × ℝ}
  {a : Fin M → ℝ × ℝ → ℝ × ℝ}

/-- The ends `D` of the rectangles of a flat picture are at the strands, one each, and they run
straight into the strip there, up to the depth `δ`. -/
structure IsPictureEnds (m n : ℕ) {M : ℕ} (a : Fin M → ℝ × ℝ → ℝ × ℝ)
    (D : Fin (m + n) ≃ Fin M × Bool) (δ : ℝ) : Prop where
  /-- The depth is positive. -/
  pos : 0 < δ
  /-- The ends at the lower edge. -/
  lower : ∀ r, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
    endGerm (a (D (Fin.castAdd n r)).1) (D (Fin.castAdd n r)).2 (s, t) =
      (strandPlace m r t, -24 + s)
  /-- The ends at the upper edge. -/
  upper : ∀ r, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
    endGerm (a (D (Fin.natAdd m r)).1) (D (Fin.natAdd m r)).2 (s, t) =
      (strandPlace n r (-t), 24 - s)

/-- The rectangles of a flat picture have their ends at the strands. -/
theorem IsFlatPicture.exists_isPictureEnds (h : IsFlatPicture m n S b a) :
    ∃ D δ, IsPictureEnds m n a D δ := by
  obtain ⟨D, hD⟩ := h.param.exists_endEquiv pictureEnd_zero_injective
  choose σ δ hσ hδ hend using fun e : Fin M × Bool => h.ends e.1 e.2
  obtain ⟨c, hc, hc1, hcl⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ e, c ≤ δ e := by
    refine ⟨Finset.univ.fold min (1 / 2) δ, (Finset.lt_fold_min _).2 ⟨by norm_num, fun e _ => hδ e⟩,
      lt_of_le_of_lt ((Finset.fold_min_le _).2 (Or.inl le_rfl)) (by norm_num), fun e =>
        (Finset.fold_min_le _).2 (Or.inr ⟨e, Finset.mem_univ _, le_rfl⟩)⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the direction of an end
  have key : ∀ x, ∀ s ∈ Icc (0 : ℝ) c, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a (D x).1) (D x).2 (s, t) = pictureEnd m n x t + (0, σ (D x) * s) :=
    fun x s hs t ht =>
      (hend (D x) s ⟨hs.1, hs.2.trans (hcl _)⟩ t ht).trans (by rw [hD x t ht])
  have hin : ∀ x, |(pictureEnd m n x 0).2 + σ (D x) * c| ≤ 24 := fun x => by
    obtain ⟨j, s, t, hs0, hs1, ht, he⟩ := Skein.endGerm_mem_arcSet a (D x).1 (D x).2
      (q := (c, 0)) ⟨⟨hc.le, hc1.le⟩, h0⟩
    have h3 := (h.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1
    rwa [he, key x c ⟨hc.le, le_rfl⟩ 0 h0, mem_pictureRegion_iff] at h3
  refine ⟨D, c, hc, fun r s hs t ht => ?_, fun r s hs t ht => ?_⟩ <;> rw [key _ s hs t ht]
  · have h1 := hin (Fin.castAdd n r)
    simp only [pictureEnd, Fin.append_left] at h1 ⊢
    rcases (abs_eq zero_le_one).1 (hσ (D (Fin.castAdd n r))) with e | e <;> rw [e] at h1 ⊢
    · simp
    · linarith [(abs_le.1 h1).1]
  · have h1 := hin (Fin.natAdd m r)
    simp only [pictureEnd, Fin.append_right] at h1 ⊢
    rcases (abs_eq zero_le_one).1 (hσ (D (Fin.natAdd m r))) with e | e <;> rw [e] at h1 ⊢
    · linarith [(abs_le.1 h1).2]
    · exact Prod.ext (add_zero _) (by simp only [Prod.snd_add]; ring)

/-- Reading a rectangle from an end keeps the transversals. -/
theorem seamSide_mul_mem {β : Bool} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    seamSide β * t ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, abs_seamSide, one_mul]
  exact abs_le.2 ht

namespace IsPictureEnds

variable {D : Fin (m + n) ≃ Fin M × Bool} {δ : ℝ}

/-- The points of an end of a rectangle. -/
theorem apply_eq (hD : IsPictureEnds m n a D δ) {x : Fin (m + n)} {j : Fin M} {β : Bool}
    (hx : D x = (j, β)) {q : ℝ × ℝ} (hq : q ∈ bandRect) (hβ : q.1 = if β then 1 else 0) :
    a j q = pictureEnd m n x (seamSide β * q.2) := by
  have e : a j q = endGerm (a j) β (0, seamSide β * q.2) := by
    cases β <;> simp only [endGerm, seamSide, Bool.false_eq_true, if_false, if_true] at hβ ⊢ <;>
      exact congrArg (a j) (Prod.ext (by simp [hβ]) (by simp))
  have hs : seamSide β * q.2 ∈ Icc (-1 : ℝ) 1 := seamSide_mul_mem hq.2
  have hδ : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hD.pos.le⟩
  rw [e]
  induction x using Fin.addCases with
  | left r =>
    have := hD.lower r 0 hδ _ hs
    rw [hx, add_zero] at this
    rw [this, pictureEnd, Fin.append_left]
  | right r =>
    have := hD.upper r 0 hδ _ hs
    rw [hx, sub_zero] at this
    rw [this, pictureEnd, Fin.append_right]

/-- A point of a rectangle is on the lower edge when it is in an end there. -/
theorem snd_eq_neg_iff (hD : IsPictureEnds m n a D δ) (h : IsFlatPicture m n S b a) (j : Fin M)
    {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    (a j q).2 = -24 ↔ ∃ r β, D (Fin.castAdd n r) = (j, β) ∧ q.1 = if β then 1 else 0 := by
  constructor
  · intro hv
    obtain ⟨β, hβ⟩ : ∃ β : Bool, q.1 = if β then 1 else 0 := by
      have := (h.param.2.2.2.2.2.2.1 j q hq).2.1 (by
        rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff, hv]; norm_num)
      exact this.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
    obtain ⟨x, hx⟩ := D.surjective (j, β)
    have e := hD.apply_eq hx hq hβ
    induction x using Fin.addCases with
    | left r => exact ⟨r, β, hx, hβ⟩
    | right r =>
      rw [e, pictureEnd, Fin.append_right] at hv
      norm_num at hv
  · rintro ⟨r, β, hx, hβ⟩
    rw [hD.apply_eq hx hq hβ, pictureEnd, Fin.append_left]

/-- A point of a rectangle is on the upper edge when it is in an end there. -/
theorem snd_eq_iff (hD : IsPictureEnds m n a D δ) (h : IsFlatPicture m n S b a) (j : Fin M)
    {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    (a j q).2 = 24 ↔ ∃ r β, D (Fin.natAdd m r) = (j, β) ∧ q.1 = if β then 1 else 0 := by
  constructor
  · intro hv
    obtain ⟨β, hβ⟩ : ∃ β : Bool, q.1 = if β then 1 else 0 := by
      have := (h.param.2.2.2.2.2.2.1 j q hq).2.1 (by
        rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff, hv]; norm_num)
      exact this.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
    obtain ⟨x, hx⟩ := D.surjective (j, β)
    have e := hD.apply_eq hx hq hβ
    induction x using Fin.addCases with
    | left r =>
      rw [e, pictureEnd, Fin.append_left] at hv
      norm_num at hv
    | right r => exact ⟨r, β, hx, hβ⟩
  · rintro ⟨r, β, hx, hβ⟩
    rw [hD.apply_eq hx hq hβ, pictureEnd, Fin.append_right]

end IsPictureEnds

/-! ### The strip as a manifold with boundary -/

section Strip

variable [hF : Fact ((-24 : ℝ) < 24)]

/-- The plane pressed into the strip. -/
def intoStrip (q : ℝ × ℝ) : ℝ × Icc (-24 : ℝ) 24 := (q.1, projIcc (-24) 24 hF.out.le q.2)

/-- The strip in the plane. -/
def ofStrip (w : ℝ × Icc (-24 : ℝ) 24) : ℝ × ℝ := (w.1, w.2)

omit hF in
/-- The strip in the plane is the strip. -/
theorem ofStrip_mem (w : ℝ × Icc (-24 : ℝ) 24) : ofStrip w ∈ pictureRegion := w.2.2

/-- On the strip nothing is pressed. -/
theorem ofStrip_intoStrip {q : ℝ × ℝ} (hq : q ∈ pictureRegion) : ofStrip (intoStrip q) = q := by
  rw [ofStrip, intoStrip, projIcc_of_mem _ hq]

/-- On the strip nothing is pressed. -/
theorem intoStrip_ofStrip (w : ℝ × Icc (-24 : ℝ) 24) : intoStrip (ofStrip w) = w := by
  rw [ofStrip, intoStrip, projIcc_val]

/-- The inclusion of the strip is smooth. -/
theorem contMDiff_ofStrip :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ ofStrip :=
  contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

/-- The pressing is smooth on the strip. -/
theorem contMDiffOn_intoStrip :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞ intoStrip pictureRegion :=
  contDiff_fst.contMDiff.contMDiffOn.prodMk
    (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq)

/-- The inclusion of the strip is immersed. -/
theorem injective_mfderiv_ofStrip (w : ℝ × Icc (-24 : ℝ) 24) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ofStrip w) := by
  have h1 := HasMFDerivWithinAt.comp (s := univ) w ((contMDiffOn_intoStrip _
    (ofStrip_mem w)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      ((contMDiff_ofStrip w).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
        fun w _ => ofStrip_mem w
  have h2 := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 h1)
    ((hasMFDerivAt_id w).congr_of_eventuallyEq (Filter.Eventually.of_forall intoStrip_ofStrip))
  intro x y e
  have h3 := fun z => congrArg (fun A : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] _ => A z) h2
  exact (h3 x).symm.trans ((congrArg _ e).trans (h3 y))

/-- The boundary of the strip. -/
theorem mem_boundary_strip_iff {w : ℝ × Icc (-24 : ℝ) 24} :
    w ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (-24 : ℝ) 24) ↔ |(w.2 : ℝ)| = 24 := by
  rw [boundary_product, abs_eq (by norm_num)]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inr (congrArg Subtype.val h)
    · exact Or.inl (congrArg Subtype.val h)
  · rintro (h | h)
    · exact ⟨mem_univ _, Or.inr (Subtype.ext h)⟩
    · exact ⟨mem_univ _, Or.inl (Subtype.ext h)⟩

end Strip

/-! ### Stacking -/

/-- The changes `g₁` and `g₂` of the levels *stack* two strips in one, the first one below: they
keep the levels near the lower and near the upper edge, and near the common edge they are the two
halves of one change `h` of the levels. -/
structure IsStacking (g₁ g₂ : ℝ → ℝ) : Prop where
  /-- The lower change of levels is smooth. -/
  contDiff_lower : ContDiff ℝ ∞ g₁
  /-- The upper change of levels is smooth. -/
  contDiff_upper : ContDiff ℝ ∞ g₂
  /-- The lower change of levels increases. -/
  deriv_lower : ∀ v, 0 < deriv g₁ v
  /-- The upper change of levels increases. -/
  deriv_upper : ∀ v, 0 < deriv g₂ v
  /-- Near the lower edge the levels are kept. -/
  lower_eq : ∀ v ∈ Icc (-24 : ℝ) (-20), g₁ v = v
  /-- Near the upper edge the levels are kept. -/
  upper_eq : ∀ v ∈ Icc (20 : ℝ) 24, g₂ v = v
  /-- Near the common edge there is one change of the levels. -/
  seam : ∃ (h : ℝ → ℝ) (ρ : ℝ), ContDiff ℝ ∞ h ∧ 0 < ρ ∧ ∀ s ∈ Icc (0 : ℝ) ρ,
    g₂ (-24 + s) = h s ∧ g₁ (24 - s) = h (-s)

namespace IsStacking

variable {g₁ g₂ : ℝ → ℝ} (hg : IsStacking g₁ g₂)
include hg

/-- The lower change of levels is strictly increasing. -/
theorem strictMono_lower : StrictMono g₁ := strictMono_of_deriv_pos hg.deriv_lower

/-- The upper change of levels is strictly increasing. -/
theorem strictMono_upper : StrictMono g₂ := strictMono_of_deriv_pos hg.deriv_upper

/-- The common edge. -/
theorem edge_eq : g₂ (-24) = g₁ 24 := by
  obtain ⟨h, ρ, -, hρ, hs⟩ := hg.seam
  obtain ⟨e₁, e₂⟩ := hs 0 ⟨le_rfl, hρ.le⟩
  simpa using e₁.trans (by simpa using e₂.symm)

/-- The common edge is in the middle part. -/
theorem edge_mem : g₁ 24 ∈ Ioo (-20 : ℝ) 20 := by
  have h1 := hg.strictMono_lower (show (-20 : ℝ) < 24 by norm_num)
  have h2 := hg.strictMono_upper (show (-24 : ℝ) < 20 by norm_num)
  rw [hg.lower_eq _ (by constructor <;> norm_num)] at h1
  rw [hg.upper_eq 20 (by constructor <;> norm_num), hg.edge_eq] at h2
  exact ⟨h1, h2⟩

/-- The lower strip in the strip. -/
theorem lower_mem {v : ℝ} (hv : v ∈ Icc (-24 : ℝ) 24) : g₁ v ∈ Icc (-24 : ℝ) (g₁ 24) :=
  ⟨(hg.lower_eq (-24) (by constructor <;> norm_num)).symm.le.trans
    (hg.strictMono_lower.monotone hv.1), hg.strictMono_lower.monotone hv.2⟩

/-- The upper strip in the strip. -/
theorem upper_mem {v : ℝ} (hv : v ∈ Icc (-24 : ℝ) 24) : g₂ v ∈ Icc (g₁ 24) 24 :=
  ⟨hg.edge_eq.symm.le.trans (hg.strictMono_upper.monotone hv.1),
    (hg.strictMono_upper.monotone hv.2).trans (hg.upper_eq 24 (by constructor <;> norm_num)).le⟩

/-- The two strips meet in the common edge. -/
theorem eq_of_apply_eq {v w : ℝ} (hv : v ∈ Icc (-24 : ℝ) 24) (hw : w ∈ Icc (-24 : ℝ) 24)
    (h : g₁ v = g₂ w) : v = 24 ∧ w = -24 := by
  have hl := (hg.lower_mem hv).2
  have hu := (hg.upper_mem hw).1
  exact ⟨hg.strictMono_lower.injective (le_antisymm hl (hu.trans h.ge)),
    hg.strictMono_upper.injective (hg.edge_eq ▸ le_antisymm (h.ge.trans hl) hu)⟩

end IsStacking

/-- A smooth function is near zero one which stays near its value at zero. -/
theorem exists_bounded_germ {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {lo hi : ℝ} (h0 : h 0 ∈ Ioo lo hi) :
    ∃ (h' : ℝ → ℝ) (ρ : ℝ), ContDiff ℝ ∞ h' ∧ 0 < ρ ∧ (∀ s, h' s ∈ Ioo lo hi) ∧
      ∀ s, |s| ≤ ρ → h' s = h s := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hh.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds h0))
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨fun s => h (χ s * s), r / 4, hh.comp (χ.contDiff.mul contDiff_id), by linarith,
    fun s => hball _ ?_, fun s hs => ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Real.norm_of_nonneg χ.nonneg]
    by_cases hs : s ∈ Metric.ball (0 : ℝ) (r / 2)
    · rw [mem_ball_zero_iff] at hs
      nlinarith [χ.le_one (x := s), χ.nonneg (x := s), norm_nonneg s]
    · rw [χ.zero_of_le_dist (not_lt.1 hs), zero_mul]
      exact hr
  · have h1 : χ s = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact hs)
    simp only [h1, one_mul]

/-- A change of the levels is immersed. -/
theorem injective_mfderiv_levels {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ v, 0 < deriv g v)
    (z : ℝ × ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Prod.map id g) z) := by
  have h1 : HasFDerivAt (Prod.map id g : ℝ × ℝ → ℝ × ℝ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv g z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hasFDerivAt_fst.prodMk
      ((hg.differentiable (by simp) z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd)
  rw [mfderiv_eq_fderiv, h1.fderiv]
  intro w w' e
  have e2 : deriv g z.2 * w.2 = deriv g z.2 * w'.2 := congrArg Prod.snd e
  have e1 := congrArg Prod.fst e
  exact Prod.ext e1 (mul_left_cancel₀ (hd z.2).ne' e2)

/-- Immersed rectangles stay immersed after a change of the levels. -/
theorem injective_mfderivWithin_levels {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ v, 0 < deriv g v)
    {r : ℝ × ℝ → ℝ × ℝ} (hr : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ r bandRect) {q : ℝ × ℝ}
    (hq : q ∈ bandRect)
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) r bandRect q)) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Prod.map id g ∘ r) bandRect q) := by
  rw [mfderiv_comp_mfderivWithin (I' := 𝓘(ℝ, ℝ × ℝ)) (s := bandRect) q
    ((contDiff_id.prodMap hg).contMDiff.mdifferentiableAt (by simp))
    ((hr q hq).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_bandRect q hq).uniqueMDiffWithinAt]
  exact (injective_mfderiv_levels hg hd _).comp hi

/-- The rectangle after a map, read from its ends. -/
theorem endGerm_comp {X Y : Type*} (f : X → Y) (r : ℝ × ℝ → X) (β : Bool) (q : ℝ × ℝ) :
    endGerm (fun q => f (r q)) β q = f (endGerm r β q) := by
  cases β <;> rfl

section Seam

variable {g₁ g₂ : ℝ → ℝ} {S₁ S₂ : Set (ℝ × ℝ)} {N₁ M₁ N₂ M₂ : ℕ}
  {b₁ : Fin N₁ → ℝ × ℝ → ℝ × ℝ} {a₁ : Fin M₁ → ℝ × ℝ → ℝ × ℝ}
  {b₂ : Fin N₂ → ℝ × ℝ → ℝ × ℝ} {a₂ : Fin M₂ → ℝ × ℝ → ℝ × ℝ}
  {D₁ : Fin (m + n) ≃ Fin M₁ × Bool} {D₂ : Fin (n + k) ≃ Fin M₂ × Bool} {δ₁ δ₂ : ℝ}

/-- The rectangles of two pictures in the strip. -/
def stackedRect (g₁ g₂ : ℝ → ℝ) (a₁ : Fin M₁ → ℝ × ℝ → ℝ × ℝ) (a₂ : Fin M₂ → ℝ × ℝ → ℝ × ℝ) :
    Fin M₁ ⊕ Fin M₂ → ℝ × ℝ → ℝ × ℝ :=
  Sum.elim (fun j q => Prod.map id g₁ (a₁ j q)) fun j q => Prod.map id g₂ (a₂ j q)

/-- The ends of the rectangles at the common edge. -/
def seamEnd (D₁ : Fin (m + n) ≃ Fin M₁ × Bool) (D₂ : Fin (n + k) ≃ Fin M₂ × Bool)
    (ib : Fin n × Bool) : (Fin M₁ ⊕ Fin M₂) × Bool :=
  if ib.2 then (Sum.inr (D₂ (Fin.castAdd k ib.1)).1, (D₂ (Fin.castAdd k ib.1)).2)
  else (Sum.inl (D₁ (Fin.natAdd m ib.1)).1, (D₁ (Fin.natAdd m ib.1)).2)

/-- The ends at the common edge from below. -/
theorem inl_mem_range_seamEnd {j : Fin M₁} {β : Bool} :
    (Sum.inl j, β) ∈ range (seamEnd D₁ D₂) ↔ ∃ i, D₁ (Fin.natAdd m i) = (j, β) := by
  constructor
  · rintro ⟨⟨i, x⟩, e⟩
    cases x
    · simp only [seamEnd, Bool.false_eq_true, if_false, Prod.mk.injEq, Sum.inl.injEq] at e
      exact ⟨i, Prod.ext e.1 e.2⟩
    · simp [seamEnd] at e
  · exact fun ⟨i, hi⟩ => ⟨(i, false), by simp [seamEnd, hi]⟩

/-- The ends at the common edge from above. -/
theorem inr_mem_range_seamEnd {j : Fin M₂} {β : Bool} :
    (Sum.inr j, β) ∈ range (seamEnd D₁ D₂) ↔ ∃ i, D₂ (Fin.castAdd k i) = (j, β) := by
  constructor
  · rintro ⟨⟨i, x⟩, e⟩
    cases x
    · simp [seamEnd] at e
    · simp only [seamEnd, if_true, Prod.mk.injEq, Sum.inr.injEq] at e
      exact ⟨i, Prod.ext e.1 e.2⟩
  · exact fun ⟨i, hi⟩ => ⟨(i, true), by simp [seamEnd, hi]⟩

/-- The strands of a cable are embedded and disjoint. -/
theorem strandPlace_eq_strandPlace {i i' : Fin n} {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : strandPlace n i t = strandPlace n i' t') :
    i = i' ∧ t = t' :=
  Skein.cableStrand_eq_cableStrand ht ht' (by simpa [strandPlace] using h)

/-- The places of a strand are a smooth function. -/
theorem contDiff_strandPlace (i : Fin n) : ContDiff ℝ ∞ (strandPlace n i) := by
  rw [funext (strandPlace_eq_add i)]
  fun_prop

/-- The stacked rectangles lie in the strip. -/
theorem stackedRect_mem (hg : IsStacking g₁ g₂) (h₁ : IsFlatPicture m n S₁ b₁ a₁)
    (h₂ : IsFlatPicture n k S₂ b₂ a₂) (p : Fin M₁ ⊕ Fin M₂) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    stackedRect g₁ g₂ a₁ a₂ p q ∈ pictureRegion := by
  rcases p with j | j
  · obtain ⟨hl, hu⟩ := hg.lower_mem (h₁.param.2.2.2.2.2.2.1 j q hq).1
    exact ⟨hl, hu.trans (by linarith [hg.edge_mem.2])⟩
  · obtain ⟨hl, hu⟩ := hg.upper_mem (h₂.param.2.2.2.2.2.2.1 j q hq).1
    exact ⟨le_trans (by linarith [hg.edge_mem.1]) hl, hu⟩

/-- **The rectangles of two stacked pictures meet along the common edge.** -/
theorem exists_isSeamSystem [Fact ((-24 : ℝ) < 24)] (hg : IsStacking g₁ g₂)
    (h₁ : IsFlatPicture m n S₁ b₁ a₁) (h₂ : IsFlatPicture n k S₂ b₂ a₂)
    (hD₁ : IsPictureEnds m n a₁ D₁ δ₁) (hD₂ : IsPictureEnds n k a₂ D₂ δ₂) :
    ∃ (B : ℝ × ℝ → ℝ × Icc (-24 : ℝ) 24) (ρ : ℝ),
      Skein.IsSeamSystem (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) B (fun i t => strandPlace n i (-t)) 1 ρ
        (fun p q => intoStrip (stackedRect g₁ g₂ a₁ a₂ p q)) (seamEnd D₁ D₂) := by
  obtain ⟨h, ρ₀, hh, hρ₀, hseam⟩ := hg.seam
  have hh0 : h 0 = g₁ 24 := by simpa using (hseam 0 ⟨le_rfl, hρ₀.le⟩).2.symm
  obtain ⟨h', ρ₁, hh', hρ₁, hbd, heq⟩ := exists_bounded_germ hh (lo := -24) (hi := 24) (by
    rw [hh0]
    exact ⟨by linarith [hg.edge_mem.1], by linarith [hg.edge_mem.2]⟩)
  obtain ⟨ρ, hρ, hρ0, hρ1, hρδ₁, hρδ₂, hρ12⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ ρ₁ ∧ ρ ≤ δ₁ ∧
      ρ ≤ δ₂ ∧ ρ < 1 :=
    ⟨min (min (min ρ₀ ρ₁) (min δ₁ δ₂)) (1 / 2), lt_min (lt_min (lt_min hρ₀ hρ₁)
      (lt_min hD₁.pos hD₂.pos)) (by norm_num), by simp, by simp, by simp, by simp,
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have hmem₁ : ∀ j, ∀ q ∈ bandRect, (a₁ j q).2 ∈ Icc (-24 : ℝ) 24 := fun j q hq =>
    (h₁.param.2.2.2.2.2.2.1 j q hq).1
  have hmem₂ : ∀ j, ∀ q ∈ bandRect, (a₂ j q).2 ∈ Icc (-24 : ℝ) 24 := fun j q hq =>
    (h₂.param.2.2.2.2.2.2.1 j q hq).1
  have hin : ∀ p, ∀ q ∈ bandRect, stackedRect g₁ g₂ a₁ a₂ p q ∈ pictureRegion := fun p _ hq =>
    stackedRect_mem hg h₁ h₂ p hq
  have hsm : ∀ p, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (stackedRect g₁ g₂ a₁ a₂ p) bandRect :=
    Sum.rec (fun j => (contDiff_id.prodMap hg.contDiff_lower).contMDiff.comp_contMDiffOn
        (h₁.param.2.2.1 j))
      fun j => (contDiff_id.prodMap hg.contDiff_upper).contMDiff.comp_contMDiffOn
        (h₂.param.2.2.1 j)
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  refine ⟨fun p => intoStrip (p.2, h' p.1), ρ, ⟨?_, fun i => ?_, fun y y' e => ?_,
    fun i t ht t' ht' e => ?_, hρ, hρ12, ?_, fun p => ?_, fun p q hq => ?_, ?_, ?_, ?_⟩⟩
  · exact contMDiffOn_intoStrip.comp_contMDiff (contMDiff_snd.prodMk_space
      (hh'.contMDiff.comp contMDiff_fst)) fun p => Ioo_subset_Icc_self (hbd p.1)
  · exact ((contDiff_strandPlace i).comp contDiff_neg).contMDiff.contMDiffOn
  · exact congrArg Prod.fst e
  · exact neg_injective (strandPlace_eq_strandPlace (hneg t ht) (hneg t' ht') e).2
  · rintro ⟨i, x⟩ ⟨i', x'⟩ e
    cases x <;> cases x' <;> simp only [seamEnd, Bool.false_eq_true, if_false, if_true,
      Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
    · rw [Fin.natAdd_injective _ _ (D₁.injective (Prod.ext e.1 e.2))]
    · rw [Fin.castAdd_injective _ _ (D₂.injective (Prod.ext e.1 e.2))]
  · exact contMDiffOn_intoStrip.comp (hsm p) (hin p)
  · have hR : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (stackedRect g₁ g₂ a₁ a₂ p)
        bandRect q) := by
      rcases p with j | j
      · exact injective_mfderivWithin_levels hg.contDiff_lower hg.deriv_lower (h₁.param.2.2.1 j) hq
          (h₁.param.2.2.2.1 j q hq)
      · exact injective_mfderivWithin_levels hg.contDiff_upper hg.deriv_upper (h₂.param.2.2.1 j) hq
          (h₂.param.2.2.2.1 j q hq)
    have e := mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (s := bandRect) (x := q)
      (f₁ := ofStrip ∘ intoStrip ∘ stackedRect g₁ g₂ a₁ a₂ p)
      (fun q hq => ofStrip_intoStrip (hin p q hq)) (ofStrip_intoStrip (hin p q hq))
    rw [mfderiv_comp_mfderivWithin (I' := 𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (s := bandRect) q
      ((contMDiff_ofStrip _).mdifferentiableAt (by simp))
      ((contMDiffOn_intoStrip.comp (hsm p) (hin p) q hq).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_bandRect q hq).uniqueMDiffWithinAt] at e
    rw [← e] at hR
    exact Injective.of_comp (f := mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ofStrip _) hR
  · have hs' : ∀ s ∈ Icc (0 : ℝ) ρ, h' s = g₂ (-24 + s) ∧ h' (-s) = g₁ (24 - s) := fun s hs => by
      have h0 := hseam s ⟨hs.1, hs.2.trans hρ0⟩
      have hle : |s| ≤ ρ₁ := (abs_of_nonneg hs.1).le.trans (hs.2.trans hρ1)
      exact ⟨(heq s hle).trans h0.1.symm, (heq (-s) (by rwa [abs_neg])).trans h0.2.symm⟩
    rintro ⟨i, x⟩ s hs t ht
    cases x
    · have e := hD₁.upper i s ⟨hs.1, hs.2.trans hρδ₁⟩ t ht
      simp only [seamEnd, Bool.false_eq_true, if_false, seamSide, neg_neg, one_mul, mul_one,
        neg_mul, (hs' s hs).2]
      exact (endGerm_comp (fun z => intoStrip (Prod.map id g₁ z)) _ _ _).trans
        (congrArg (fun z => intoStrip (Prod.map id g₁ z)) e)
    · have e := hD₂.lower i s ⟨hs.1, hs.2.trans hρδ₂⟩ t ht
      simp only [seamEnd, if_true, seamSide, neg_neg, one_mul, mul_one, neg_mul, (hs' s hs).1]
      exact (endGerm_comp (fun z => intoStrip (Prod.map id g₂ z)) _ _ _).trans
        (congrArg (fun z => intoStrip (Prod.map id g₂ z)) e)
  · have hcross : ∀ j j', ∀ q ∈ bandRect, ∀ q' ∈ bandRect,
        Prod.map id g₁ (a₁ j q) = Prod.map id g₂ (a₂ j' q') → ∃ i β β',
          seamEnd D₁ D₂ (i, false) = (Sum.inl j, β) ∧ seamEnd D₁ D₂ (i, true) = (Sum.inr j', β') ∧
            q.1 = (if β then 1 else 0) ∧ q'.1 = (if β' then 1 else 0) := by
      intro j j' q hq q' hq' e
      obtain ⟨e1, e2⟩ : (a₁ j q).1 = (a₂ j' q').1 ∧ g₁ (a₁ j q).2 = g₂ (a₂ j' q').2 :=
        Prod.ext_iff.1 e
      obtain ⟨hl, hu⟩ := hg.eq_of_apply_eq (hmem₁ j q hq) (hmem₂ j' q' hq') e2
      obtain ⟨i, β, hi, hβ⟩ := (hD₁.snd_eq_iff h₁ j hq).1 hl
      obtain ⟨i', β', hi', hβ'⟩ := (hD₂.snd_eq_neg_iff h₂ j' hq').1 hu
      rw [hD₁.apply_eq hi hq hβ, hD₂.apply_eq hi' hq' hβ', pictureEnd, pictureEnd,
        Fin.append_right, Fin.append_left] at e1
      obtain rfl := (strandPlace_eq_strandPlace (hneg _ (seamSide_mul_mem hq.2))
        (seamSide_mul_mem hq'.2) e1).1
      exact ⟨i, β, β', by simp [seamEnd, hi], by simp [seamEnd, hi'], hβ, hβ'⟩
    intro p p' q hq q' hq' e
    have e0 := (ofStrip_intoStrip (hin p q hq)).symm.trans
      ((congrArg ofStrip e).trans (ofStrip_intoStrip (hin p' q' hq')))
    rcases p with j | j <;> rcases p' with j' | j'
    · obtain ⟨rfl, rfl⟩ := h₁.param.2.2.2.2.1 j j' q hq q' hq'
        (injective_id.prodMap hg.strictMono_lower.injective e0)
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨i, β, β', e1, e2, e3, e4⟩ := hcross j j' q hq q' hq' e0
      exact Or.inr ⟨i, false, β, β', e1, e2, e3, e4⟩
    · obtain ⟨i, β, β', e1, e2, e3, e4⟩ := hcross j' j q' hq' q hq e0.symm
      exact Or.inr ⟨i, true, β', β, e2, e1, e4, e3⟩
    · obtain ⟨rfl, rfl⟩ := h₂.param.2.2.2.2.1 j j' q hq q' hq'
        (injective_id.prodMap hg.strictMono_upper.injective e0)
      exact Or.inl ⟨rfl, rfl⟩
  · intro p q hq
    have e0 := congrArg Prod.snd (ofStrip_intoStrip (hin p q hq))
    rw [mem_boundary_strip_iff, show ((intoStrip (stackedRect g₁ g₂ a₁ a₂ p q)).2 : ℝ) =
      (stackedRect g₁ g₂ a₁ a₂ p q).2 from e0]
    rcases p with j | j
    · have h1 : |g₁ (a₁ j q).2| = 24 ↔ (a₁ j q).2 = -24 := by
        have h0 := hg.lower_eq (-24) (by constructor <;> norm_num)
        obtain ⟨hl, hu⟩ := hg.lower_mem (hmem₁ j q hq)
        refine ⟨fun e => hg.strictMono_lower.injective (h0.symm ▸ ?_), fun e => by
          rw [e, h0]; norm_num⟩
        rcases (abs_eq (by norm_num)).1 e with e | e
        · linarith [hg.edge_mem.2]
        · exact e
      refine h1.trans ((hD₁.snd_eq_neg_iff h₁ j hq).trans ⟨?_, ?_⟩)
      · rintro ⟨r, β, hr, hβ⟩
        refine ⟨β, hβ, fun hm => ?_⟩
        obtain ⟨i, hi⟩ := inl_mem_range_seamEnd.1 hm
        have := congrArg Fin.val (D₁.injective (hi.trans hr.symm))
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · rintro ⟨β, hβ, hm⟩
        obtain ⟨x, hx⟩ := D₁.surjective (j, β)
        induction x using Fin.addCases with
        | left r => exact ⟨r, β, hx, hβ⟩
        | right i => exact absurd (inl_mem_range_seamEnd.2 ⟨i, hx⟩) hm
    · have h1 : |g₂ (a₂ j q).2| = 24 ↔ (a₂ j q).2 = 24 := by
        have h0 := hg.upper_eq 24 (by constructor <;> norm_num)
        obtain ⟨hl, hu⟩ := hg.upper_mem (hmem₂ j q hq)
        refine ⟨fun e => hg.strictMono_upper.injective (h0.symm ▸ ?_), fun e => by
          rw [e, h0]; norm_num⟩
        rcases (abs_eq (by norm_num)).1 e with e | e
        · exact e
        · linarith [hg.edge_mem.1]
      refine h1.trans ((hD₂.snd_eq_iff h₂ j hq).trans ⟨?_, ?_⟩)
      · rintro ⟨r, β, hr, hβ⟩
        refine ⟨β, hβ, fun hm => ?_⟩
        obtain ⟨i, hi⟩ := inr_mem_range_seamEnd.1 hm
        have := congrArg Fin.val (D₂.injective (hi.trans hr.symm))
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · rintro ⟨β, hβ, hm⟩
        obtain ⟨x, hx⟩ := D₂.surjective (j, β)
        induction x using Fin.addCases with
        | left i => exact absurd (inr_mem_range_seamEnd.2 ⟨i, hx⟩) hm
        | right r => exact ⟨r, β, hx, hβ⟩

/-- A free end of a stacked picture is one of the two pictures, and near it the levels are kept. -/
theorem exists_freeEnd (hg : IsStacking g₁ g₂) (hD₁ : IsPictureEnds m n a₁ D₁ δ₁)
    (hD₂ : IsPictureEnds n k a₂ D₂ δ₂) {e : (Fin M₁ ⊕ Fin M₂) × Bool}
    (he : e ∉ range (seamEnd D₁ D₂)) : ∃ (x : Fin (m + k)) (σ δ : ℝ), |σ| = 1 ∧ 0 < δ ∧
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (stackedRect g₁ g₂ a₁ a₂ e.1) e.2 (s, t) = pictureEnd m k x t + (0, σ * s) := by
  obtain ⟨j | j, β⟩ := e
  · obtain ⟨x, hx⟩ := D₁.surjective (j, β)
    induction x using Fin.addCases with
    | right i => exact absurd (inl_mem_range_seamEnd.2 ⟨i, hx⟩) he
    | left r =>
      refine ⟨Fin.castAdd k r, 1, min δ₁ 4, abs_one, lt_min hD₁.pos (by norm_num),
        fun s hs t ht => ?_⟩
      have h1 := hD₁.lower r s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht
      rw [hx] at h1
      refine (endGerm_comp (Prod.map id g₁) (a₁ j) β (s, t)).trans ?_
      rw [h1, Prod.map_apply, hg.lower_eq _ ⟨by linarith [hs.1], by
        linarith [hs.2.trans (min_le_right _ _)]⟩, pictureEnd, Fin.append_left]
      simp
  · obtain ⟨x, hx⟩ := D₂.surjective (j, β)
    induction x using Fin.addCases with
    | left i => exact absurd (inr_mem_range_seamEnd.2 ⟨i, hx⟩) he
    | right r =>
      refine ⟨Fin.natAdd m r, -1, min δ₂ 4, by simp, lt_min hD₂.pos (by norm_num),
        fun s hs t ht => ?_⟩
      have h1 := hD₂.upper r s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht
      rw [hx] at h1
      refine (endGerm_comp (Prod.map id g₂) (a₂ j) β (s, t)).trans ?_
      rw [h1, Prod.map_apply, hg.upper_eq _ ⟨by linarith [hs.2.trans (min_le_right _ _)], by
        linarith [hs.1]⟩, pictureEnd, Fin.append_right]
      simp [sub_eq_add_neg]

/-- Every strand at the edges is a free end of the stacked picture. -/
theorem exists_freeEnd_eq (hg : IsStacking g₁ g₂) (hD₁ : IsPictureEnds m n a₁ D₁ δ₁)
    (hD₂ : IsPictureEnds n k a₂ D₂ δ₂) (x : Fin (m + k)) :
    ∃ e, e ∉ range (seamEnd D₁ D₂) ∧
      endGerm (stackedRect g₁ g₂ a₁ a₂ e.1) e.2 (0, 0) = pictureEnd m k x 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  induction x using Fin.addCases with
  | left r =>
    refine ⟨(Sum.inl (D₁ (Fin.castAdd n r)).1, (D₁ (Fin.castAdd n r)).2), fun hm => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := inl_mem_range_seamEnd.1 hm
      have := congrArg Fin.val (D₁.injective hi)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · refine (endGerm_comp (Prod.map id g₁) _ _ _).trans ?_
      rw [hD₁.lower r 0 ⟨le_rfl, hD₁.pos.le⟩ 0 h0, Prod.map_apply, add_zero,
        hg.lower_eq (-24) (by constructor <;> norm_num), pictureEnd, Fin.append_left, id]
  | right r =>
    refine ⟨(Sum.inr (D₂ (Fin.natAdd n r)).1, (D₂ (Fin.natAdd n r)).2), fun hm => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := inr_mem_range_seamEnd.1 hm
      have := congrArg Fin.val (D₂.injective hi)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · refine (endGerm_comp (Prod.map id g₂) _ _ _).trans ?_
      rw [hD₂.upper r 0 ⟨le_rfl, hD₂.pos.le⟩ 0 h0, Prod.map_apply, sub_zero,
        hg.upper_eq 24 (by constructor <;> norm_num), pictureEnd, Fin.append_right, id]

/-- **The rectangles of two stacked pictures** and closed bands sweep out a picture. -/
theorem exists_stackedParam (hg : IsStacking g₁ g₂) (h₁ : IsFlatPicture m n S₁ b₁ a₁)
    (h₂ : IsFlatPicture n k S₂ b₂ a₂) :
    ∃ (N M : ℕ) (c : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      Skein.IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion (pictureEnd m k) c a ∧
      bandSet c ∪ arcSet a = Prod.map id g₁ '' arcSet a₁ ∪ Prod.map id g₂ '' arcSet a₂ ∧
      {z | ∃ i s, c i (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} =
        Prod.map id g₁ '' {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a₁ j (s, 0) = z} ∪
          Prod.map id g₂ '' {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a₂ j (s, 0) = z} ∧
      ∀ j e, ∃ σ δ : ℝ, |σ| = 1 ∧ 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a j) e (s, t) = endGerm (a j) e (0, t) + (0, σ * s) := by
  have : Fact ((-24 : ℝ) < 24) := ⟨by norm_num⟩
  obtain ⟨D₁, δ₁, hD₁⟩ := h₁.exists_isPictureEnds
  obtain ⟨D₂, δ₂, hD₂⟩ := h₂.exists_isPictureEnds
  obtain ⟨B, ρ, hsys⟩ := exists_isSeamSystem hg h₁ h₂ hD₁ hD₂
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hend : ∀ x t, ofStrip (intoStrip (pictureEnd m k x t)) = pictureEnd m k x t := fun x t =>
    ofStrip_intoStrip (mem_pictureRegion_iff.2 (abs_snd_pictureEnd x t).le)
  obtain ⟨N, M, c, a, hp, hset, hrun, hends⟩ := hsys.exists_relLinkParam
    (ξ := fun x t => intoStrip (pictureEnd m k x t))
    (fun e he => by
      obtain ⟨x, σ, δ, -, hδ, hx⟩ := exists_freeEnd hg hD₁ hD₂ he
      refine ⟨x, fun t ht => (endGerm_comp intoStrip _ _ _).trans ?_⟩
      rw [hx 0 ⟨le_rfl, hδ.le⟩ t ht, mul_zero]
      exact congrArg intoStrip (add_zero _))
    (fun x => by
      obtain ⟨e, he, hx⟩ := exists_freeEnd_eq hg hD₁ hD₂ x
      exact ⟨e, he, (endGerm_comp intoStrip _ _ _).trans (congrArg intoStrip hx)⟩)
  choose e ν he hν hends using hends
  obtain ⟨c', hp', hval, hset'⟩ := hp.exists_map_on (f := ofStrip) (K := univ)
    (I' := 𝓘(ℝ, ℝ × ℝ)) (N' := pictureRegion) (ξ' := pictureEnd m k) (subset_univ _)
    (by simp) contMDiff_ofStrip.contMDiffOn
    (fun x _ => by rw [mfderivWithin_univ]; exact injective_mfderiv_ofStrip x)
    (LeftInverse.injective intoStrip_ofStrip).injOn
    (fun x _ => ⟨ofStrip_mem x, by
      rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff,
        Skein.regionBoundary_univ_eq_boundary, mem_boundary_strip_iff]
      rfl⟩) fun i t _ => hend i t
  obtain ⟨φ, δφ, hδφ, hφ, hφd, hφI, hpφ, hsetφ, hgerm⟩ := hp'.exists_endSpeeds hν
  have hin : ∀ p, ∀ q ∈ bandRect, ofStrip (intoStrip (stackedRect g₁ g₂ a₁ a₂ p q)) =
      stackedRect g₁ g₂ a₁ a₂ p q := fun p q hq => ofStrip_intoStrip (stackedRect_mem hg h₁ h₂ p hq)
  refine ⟨N, M, c', _, hpφ, ?_, ?_, fun j ζ => ?_⟩
  · rw [hsetφ, hset', hset, image_iUnion, iUnion_sum, ← Skein.arcBandSet_eq_arcSet a₁,
      ← Skein.arcBandSet_eq_arcSet a₂]
    simp only [image_image, Skein.arcBandSet, image_iUnion]
    exact congrArg₂ _ (iUnion_congr fun j => image_congr (hin (.inl j)))
      (iUnion_congr fun j => image_congr (hin (.inr j)))
  · have hmid : {z | ∃ i s, c i (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} =
        ⋃ p, (fun s => intoStrip (stackedRect g₁ g₂ a₁ a₂ p (s, 0))) '' Icc 0 1 := by
      rw [← Skein.iUnion_middle_coreDom, Canon.Skein.BoxAlgebra.iUnion_middle_eq_of_runsAlong hrun,
        iUnion_sum]
      refine union_eq_left.2 (iUnion_subset fun i => ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      exact hsys.seamStrip_mem i (abs_le.2 ⟨hσ.1.le, hσ.2.le⟩)
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ bandRect := fun s hs => ⟨hs, h0⟩
    have h2 : {z | ∃ i s, c' i (s, 0) = z} ∪
        {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, ofStrip (a j (φ j s, 0)) = z} =
          ofStrip '' ({z | ∃ i s, c i (s, 0) = z} ∪
            {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z}) := by
      have hz : |(0 : ℝ)| ≤ 1 := by simp
      rw [image_union]
      refine congrArg₂ _ ?_ ?_
      · ext z
        constructor
        · rintro ⟨i, s, rfl⟩
          exact ⟨_, ⟨i, s, rfl⟩, (hval i s 0 hz).symm⟩
        · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
          exact ⟨i, s, hval i s 0 hz⟩
      · ext z
        constructor
        · rintro ⟨j, s, hs, rfl⟩
          exact ⟨_, ⟨j, φ j s, hφI j ▸ mem_image_of_mem _ hs, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨j, s, hs, rfl⟩, rfl⟩
          obtain ⟨u, hu, rfl⟩ := (hφI j).symm.subset hs
          exact ⟨j, u, hu, rfl⟩
    have h3 : ∀ {l : ℕ} (a : Fin l → ℝ × ℝ → ℝ × ℝ) (g : ℝ → ℝ),
        Prod.map id g '' {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} =
          ⋃ j, (fun s => Prod.map id g (a j (s, 0))) '' Icc 0 1 := fun a g => by
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨_, ⟨j, s, hs, rfl⟩, rfl⟩
        exact mem_iUnion.2 ⟨j, s, hs, rfl⟩
      · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hz
        exact ⟨_, ⟨j, s, hs, rfl⟩, rfl⟩
    refine h2.trans ?_
    rw [hmid, image_iUnion, iUnion_sum, h3, h3]
    simp only [image_image]
    exact congrArg₂ _ (iUnion_congr fun j => image_congr fun s hs => hin (.inl j) _ (h1 s hs))
      (iUnion_congr fun j => image_congr fun s hs => hin (.inr j) _ (h1 s hs))
  · obtain ⟨x, σ, δ, hσ, hδ, hx⟩ := exists_freeEnd hg hD₁ hD₂ (he j ζ)
    have key : ∀ s ∈ Icc (0 : ℝ) (min (min δ δφ) 1), ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (fun p => ofStrip (a j (φ j p.1, p.2))) ζ (s, t) =
          pictureEnd m k x t + (0, σ * s) := fun s hs t ht => by
      obtain ⟨hs1, hs2, hs3⟩ : s ≤ δ ∧ s ≤ δφ ∧ s ≤ 1 := by
        simpa only [le_min_iff, and_assoc] using hs.2
      rw [(hgerm j ζ s ⟨hs.1, hs2⟩).2 t, ← hx s ⟨hs.1, hs1⟩ t ht]
      refine (endGerm_comp ofStrip (a j) ζ _).trans ?_
      rw [hends j ζ s ⟨hs.1, hs3⟩ t ht, Skein.endGerm_eq_comp_endFlip,
        Skein.endGerm_eq_comp_endFlip]
      exact hin _ _ (Skein.endFlip_mem ⟨⟨hs.1, hs3⟩, ht⟩)
    have hpos : 0 < min (min δ δφ) 1 := lt_min (lt_min hδ hδφ) one_pos
    refine ⟨σ, _, hσ, hpos, fun s hs t ht => ?_⟩
    rw [key s hs t ht, key 0 ⟨le_rfl, hpos.le⟩ t ht, mul_zero]
    exact congrArg (· + _) (add_zero _).symm

/-- The middle lines of two families of closed bands. -/
theorem middle_append {X : Type*} {l l' : ℕ} (b : Fin l → ℝ × ℝ → X) (c : Fin l' → ℝ × ℝ → X) :
    {z | ∃ i s, Fin.append b c i (s, 0) = z} =
      {z | ∃ i s, b i (s, 0) = z} ∪ {z | ∃ i s, c i (s, 0) = z} := by
  ext z
  constructor
  · rintro ⟨i, s, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, s, by rw [Fin.append_left]⟩
    | right i => exact Or.inr ⟨i, s, by rw [Fin.append_right]⟩
  · rintro (⟨i, s, rfl⟩ | ⟨i, s, rfl⟩)
    · exact ⟨Fin.castAdd l' i, s, by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd l i, s, by rw [Fin.append_right]⟩

/-- The interior of the strip. -/
theorem mem_interior_pictureRegion_iff {z : ℝ × ℝ} :
    z ∈ interior pictureRegion ↔ z.2 ∈ Ioo (-24 : ℝ) 24 := by
  rw [show pictureRegion = Prod.snd ⁻¹' Icc (-24 : ℝ) 24 from rfl,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Icc]
  rfl

/-- **Two stacked flat pictures are a flat picture.** -/
theorem IsFlatPicture.stack (hg : IsStacking g₁ g₂) (h₁ : IsFlatPicture m n S₁ b₁ a₁)
    (h₂ : IsFlatPicture n k S₂ b₂ a₂) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture m k (Prod.map id g₁ '' S₁ ∪ Prod.map id g₂ '' S₂) b a ∧
      bandSet b ∪ arcSet a = Prod.map id g₁ '' (bandSet b₁ ∪ arcSet a₁) ∪
        Prod.map id g₂ '' (bandSet b₂ ∪ arcSet a₂) := by
  obtain ⟨N, M, c, a, hp, hset, hmid, hends⟩ := exists_stackedParam hg h₁ h₂
  -- the closed bands of the two pictures
  have hb₁ : Skein.IsBandFamily 𝓘(ℝ, ℝ × ℝ) fun i q => Prod.map id g₁ (b₁ i q) :=
    h₁.param.1.comp_of_injOn (contDiff_id.prodMap hg.contDiff_lower).contMDiff
      (injective_id.prodMap hg.strictMono_lower.injective).injOn
      (fun x _ => injective_mfderiv_levels hg.contDiff_lower hg.deriv_lower x)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have hb₂ : Skein.IsBandFamily 𝓘(ℝ, ℝ × ℝ) fun i q => Prod.map id g₂ (b₂ i q) :=
    h₂.param.1.comp_of_injOn (contDiff_id.prodMap hg.contDiff_upper).contMDiff
      (injective_id.prodMap hg.strictMono_upper.injective).injOn
      (fun x _ => injective_mfderiv_levels hg.contDiff_upper hg.deriv_upper x)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have hB₁ : bandSet (fun i q => Prod.map id g₁ (b₁ i q)) = Prod.map id g₁ '' bandSet b₁ :=
    Skein.TangleStack.bandSet_comp (Prod.map id g₁) b₁
  have hB₂ : bandSet (fun i q => Prod.map id g₂ (b₂ i q)) = Prod.map id g₂ '' bandSet b₂ :=
    Skein.TangleStack.bandSet_comp (Prod.map id g₂) b₂
  have hi₁ : ∀ z ∈ bandSet b₁, z.2 ∈ Ioo (-24 : ℝ) 24 := fun z ⟨i, s, t, ht, e⟩ =>
    e ▸ mem_interior_pictureRegion_iff.1 (h₁.param.2.1 i s t ht)
  have hi₂ : ∀ z ∈ bandSet b₂, z.2 ∈ Ioo (-24 : ℝ) 24 := fun z ⟨i, s, t, ht, e⟩ =>
    e ▸ mem_interior_pictureRegion_iff.1 (h₂.param.2.1 i s t ht)
  have hr₁ : ∀ z ∈ bandSet b₁ ∪ arcSet a₁, z.2 ∈ Icc (-24 : ℝ) 24 := fun z hz =>
    hz.elim (fun h => Ioo_subset_Icc_self (hi₁ z h)) fun ⟨j, s, t, h0, h1, ht, e⟩ =>
      e ▸ (h₁.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩).1
  have hr₂ : ∀ z ∈ bandSet b₂ ∪ arcSet a₂, z.2 ∈ Icc (-24 : ℝ) 24 := fun z hz =>
    hz.elim (fun h => Ioo_subset_Icc_self (hi₂ z h)) fun ⟨j, s, t, h0, h1, ht, e⟩ =>
      e ▸ (h₂.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩).1
  -- a closed band meets nothing else
  have hoff₁ : ∀ z ∈ bandSet b₁, ∀ w ∈ bandSet b₂ ∪ arcSet a₂,
      Prod.map id g₁ z ≠ Prod.map id g₂ w := fun z hz w hw e =>
    (hi₁ z hz).2.ne (hg.eq_of_apply_eq (hr₁ z (Or.inl hz)) (hr₂ w hw) (Prod.ext_iff.1 e).2).1
  have hoff₂ : ∀ z ∈ bandSet b₁ ∪ arcSet a₁, ∀ w ∈ bandSet b₂,
      Prod.map id g₁ z ≠ Prod.map id g₂ w := fun z hz w hw e =>
    (hi₂ w hw).1.ne' (hg.eq_of_apply_eq (hr₁ z hz) (hr₂ w (Or.inl hw)) (Prod.ext_iff.1 e).2).2
  have hp₂ := hp.append_bands hb₂ (fun i s t ht => mem_interior_pictureRegion_iff.2 ?_)
    (disjoint_left.2 ?_)
  rotate_left
  · obtain ⟨hl, hu⟩ := hi₂ _ ⟨i, s, t, ht, rfl⟩
    have h1 := hg.strictMono_upper hl
    have h2 := hg.strictMono_upper hu
    rw [hg.edge_eq] at h1
    rw [hg.upper_eq 24 (by constructor <;> norm_num)] at h2
    exact ⟨(show -24 < g₁ 24 by linarith [hg.edge_mem.1]).trans h1, h2⟩
  · rw [hB₂, hset]
    rintro _ ⟨w, hw, rfl⟩ (⟨z, hz, e⟩ | ⟨z, ⟨j, s, t, h0, h1, ht, rfl⟩, e⟩)
    · exact hoff₂ z (Or.inr hz) w hw e
    · obtain ⟨i, s', t', ht', rfl⟩ := hw
      exact h₂.param.2.2.2.2.2.1 i j s' t' ht' (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩
        (injective_id.prodMap hg.strictMono_upper.injective e).symm
  have hp₁ := hp₂.append_bands hb₁ (fun i s t ht => mem_interior_pictureRegion_iff.2 ?_)
    (disjoint_left.2 ?_)
  rotate_left
  · obtain ⟨hl, hu⟩ := hi₁ _ ⟨i, s, t, ht, rfl⟩
    have h1 := hg.strictMono_lower hl
    rw [hg.lower_eq (-24) (by constructor <;> norm_num)] at h1
    exact ⟨h1, (hg.strictMono_lower hu).trans (show g₁ 24 < 24 by linarith [hg.edge_mem.2])⟩
  · rw [hB₁, Skein.TangleStack.bandSet_append, union_assoc, hB₂, hset]
    rintro _ ⟨z, hz, rfl⟩ (⟨w, hw, e⟩ | ⟨w, ⟨j, s, t, h0, h1, ht, rfl⟩, e⟩ | ⟨w, hw, e⟩)
    · exact hoff₁ z hz w (Or.inl hw) e.symm
    · obtain ⟨i, s', t', ht', rfl⟩ := hz
      exact h₁.param.2.2.2.2.2.1 i j s' t' ht' (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩
        (injective_id.prodMap hg.strictMono_lower.injective e).symm
    · exact hoff₁ z hz w (Or.inr hw) e.symm
  have hall : bandSet (Fin.append (fun i q => Prod.map id g₁ (b₁ i q))
      (Fin.append (fun i q => Prod.map id g₂ (b₂ i q)) c)) ∪ arcSet a =
      Prod.map id g₁ '' (bandSet b₁ ∪ arcSet a₁) ∪ Prod.map id g₂ '' (bandSet b₂ ∪ arcSet a₂) := by
    rw [Skein.TangleStack.bandSet_append, Skein.TangleStack.bandSet_append, hB₁, hB₂, union_assoc,
      union_assoc, hset, image_union, image_union]
    ac_rfl
  refine ⟨_, M, _, a, ⟨hp₁, ?_, ?_, ?_, ?_, hends⟩, hall⟩
  · rw [middle_append, middle_append, union_assoc, union_assoc, hmid, ← h₁.core_eq, ← h₂.core_eq,
      image_union, image_union]
    have h3 : ∀ {l : ℕ} (b : Fin l → ℝ × ℝ → ℝ × ℝ) (g : ℝ → ℝ),
        {z | ∃ i s, Prod.map id g (b i (s, 0)) = z} =
          Prod.map id g '' {z | ∃ i s, b i (s, 0) = z} := fun b g => by
      ext z
      exact ⟨fun ⟨i, s, e⟩ => ⟨_, ⟨i, s, rfl⟩, e⟩, fun ⟨_, ⟨i, s, e⟩, e'⟩ => ⟨i, s, by rw [e, e']⟩⟩
    rw [h3, h3]
    ac_rfl
  · rw [hall]
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    exacts [h₁.over_interval z hz, h₂.over_interval z hz]
  · rw [hall, ← h₁.below]
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, hv⟩
      · have h1 : z.2 ≤ -23 := by
          by_contra hc
          have h2 := hg.strictMono_lower (not_le.1 hc)
          rw [hg.lower_eq (-23) (by constructor <;> norm_num)] at h2
          exact h2.not_ge hv
        have h2 : Prod.map id g₁ z = z :=
          Prod.ext rfl (hg.lower_eq _ ⟨(hr₁ z hz).1, by linarith⟩)
        rw [h2]
        exact ⟨hz, h1⟩
      · have h1 := (hg.upper_mem (hr₂ z hz)).1
        have h2 : g₂ z.2 ≤ -23 := hv
        linarith [hg.edge_mem.1]
    · rintro ⟨hz, hv⟩
      have h2 : Prod.map id g₁ p = p :=
        Prod.ext rfl (hg.lower_eq _ ⟨(hr₁ p hz).1, le_trans hv (by norm_num)⟩)
      exact ⟨Or.inl ⟨p, hz, h2⟩, hv⟩
  · rw [hall, ← h₂.above]
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, hv⟩
      · have h1 := (hg.lower_mem (hr₁ z hz)).2
        have h2 : 23 ≤ g₁ z.2 := hv
        linarith [hg.edge_mem.2]
      · have h1 : 23 ≤ z.2 := by
          by_contra hc
          have h2 := hg.strictMono_upper (not_le.1 hc)
          rw [hg.upper_eq 23 (by constructor <;> norm_num)] at h2
          exact h2.not_ge hv
        have h2 : Prod.map id g₂ z = z :=
          Prod.ext rfl (hg.upper_eq _ ⟨by linarith, (hr₂ z hz).2⟩)
        rw [h2]
        exact ⟨hz, h1⟩
    · rintro ⟨hz, hv⟩
      have h2 : Prod.map id g₂ p = p :=
        Prod.ext rfl (hg.upper_eq _ ⟨le_trans (by norm_num) hv, (hr₂ p hz).2⟩)
      exact ⟨Or.inr ⟨p, hz, h2⟩, hv⟩

end Seam

end GilmerMasbaum

end
