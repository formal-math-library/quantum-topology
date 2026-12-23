/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanSlide
import Canon.Lemmas.FurtherTheorems.SLnInjective.ReversalClosed
import Canon.Lemmas.FurtherTheorems.SLnInjective.ReversalVertex
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesPair

/-!
# The middle third of a strand reversed

For `n = 2` a strand has the same class as the strand with the opposite direction in its middle
third, which is bounded by two vertices.

## Main results

* `FurtherTheorems.SLnInjective.exists_reversed`: the theorem.
-/

open CategoryTheory MonoidalCategory Pivotal

noncomputable section

namespace FurtherTheorems.SLnInjective

section Braided

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {R Q : Type*}
  [CommRing R] [AddCommGroup Q] [Module R Q] {X X' : C} [ExactPairing X X'] [ExactPairing X' X]
  {p : Rˣ} {z κ δ : R}

/-- A circle on the left of a strand has the value of a circle. -/
theorem IsSkeinFunctional.leftPartialTrace_id {l : (X ⟶ X) → Q}
    (h : IsSkeinFunctional X X' p z κ δ l)
    (hX : leftPartialTrace X X' (β_ X X).hom = Pivotal.rightPartialTrace X X' (β_ X X).hom) :
    l (leftPartialTrace X X' (𝟙 (X ⊗ X))) = δ • l (𝟙 X) := by
  have h1 := h.circle (ρ_ X).inv (ρ_ X).hom
  rw [← rightTrace_dual_id hX, Iso.inv_hom_id] at h1
  rw [← h1]
  congr 1
  have h2 := BraidedCategory.braiding_naturality_left (rightTrace X' X (𝟙 X')) X
  rw [braiding_tensorUnit_left] at h2
  have h3 : rightTrace X' X (𝟙 X') ▷ X = η_ X' X ▷ X ≫ ε_ X X' ▷ X := by
    rw [rightTrace, id_whiskerRight, Category.id_comp, comp_whiskerRight]
  have h4 : (λ_ X).inv ≫ (rightTrace X' X (𝟙 X') ▷ X) ≫ (λ_ X).hom =
      (ρ_ X).inv ≫ X ◁ rightTrace X' X (𝟙 X') ≫ (ρ_ X).hom := by
    rw [← cancel_mono (ρ_ X).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h2]
    simp
  rw [← h4, h3]
  simp [leftPartialTrace]

end Braided

section Closing

open TangleB

attribute [local instance] FT.strandPairing FT.strandPairing'

/-- **A downward strand that closes one of two upward strands.**  If a function satisfies the
relations between webs, then it has the value of a circle on two parallel strands and of a kink on
their braiding. -/
theorem exists_closing (R Q : Type*) [CommRing R] [AddCommGroup Q] [Module R Q] (n : ℕ)
    (p : Rˣ) : ∃ (f : FT.of [false] ⟶ FT.of [true] ⊗ FT.of [false, false])
      (g : FT.of [true] ⊗ FT.of [false, false] ⟶ FT.of [false]),
      ∀ l : (FT.of [false] ⟶ FT.of [false]) → Q, IsWebFunctional n p l →
        l (f ≫ FT.of [true] ◁ 𝟙 (FT.of [false, false]) ≫ g) = ((-1) ^ (n - 1) *
          ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) • l (𝟙 _) ∧
        l (f ≫ FT.of [true] ◁ (β_ (FT.of [false]) (FT.of [false])).hom ≫ g) =
          ((-1) ^ (n - 1) * ((p ^ (n ^ 2 - 1) : Rˣ) : R)) • l (𝟙 _) := by
  let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
  let _ : ExactPairing (FT.of [true]) (FT.of [false]) := FT.strandPairing' false
  have hX := Homfly.twist_eq_leftPartialTrace.symm.trans Homfly.twist_eq_rightPartialTrace
  refine ⟨(λ_ (FT.of [false])).inv ≫ η_ (FT.of [true]) (FT.of [false]) ▷ FT.of [false] ≫
    (α_ (FT.of [true]) (FT.of [false]) (FT.of [false])).hom,
    (α_ (FT.of [true]) (FT.of [false]) (FT.of [false])).inv ≫
      ε_ (FT.of [false]) (FT.of [true]) ▷ FT.of [false] ≫ (λ_ (FT.of [false])).hom,
    fun l h => ⟨?_, ?_⟩⟩
  · refine Eq.trans (congrArg l ?_) ((h false).leftPartialTrace_id hX)
    simp only [leftPartialTrace, Category.assoc]
    rfl
  · refine Eq.trans (congrArg l ?_) (h false).kink_id
    refine Eq.trans ?_ hX
    simp only [leftPartialTrace, Category.assoc]

end Closing

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.WebPicture TangleB

/-- The picture of a single upward strand consists of rays. -/
theorem mem_tanglePicture_strand {x : TangentPair (𝓡 3) Space} :
    x ∈ tanglePicture (FramedTangleB.strands [false]) ↔
      x.1 0 ∈ Icc (0 : ℝ) 1 ∧ x ∈ upRay !₂[x.1 0, -1 / 2, 0] !₂[1, 0, 0] := by
  have hs : (FramedTangleB.strands [false]).framing = _ :=
    FramedTangleB.framing_eq_of_isBlackboard _ ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  have hdir (r : ℝ) : boxCoord (0, 0, r) = r • (!₂[1, 0, 0] : Space) := by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
  have hup : boxCoord (0, -1, 0) = upVector := by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
  have hpt (z : ℝ) : boxCoord (1 / 2, 0, z) = !₂[z, -1 / 2, 0] := by
    rw [boxCoord_apply]
    norm_num
  constructor
  · rintro ⟨⟨p1, p2, z⟩, ⟨v1, v2, v3⟩, f, hv, hf, b, r, hb, rfl⟩
    obtain ⟨rfl, rfl, hz, rfl, rfl, h⟩ := (mem_orientedCarrier_strands_singleton false _).1 hv
    rw [hs] at hf
    obtain ⟨y, -, e⟩ := hf
    obtain rfl : (0, -1, 0) = f := congrArg Prod.snd e
    refine ⟨hz, v3, b, r * v3, h, hb, tangentPair_ext (hpt z) (hdir v3) ?_⟩
    show b • boxCoord (0, -1, 0) + r • boxCoord (0, 0, v3) = _
    rw [hdir, hup, smul_smul]
  · rintro ⟨hz, a, b, r, ha, hb, h⟩
    obtain ⟨z, hz'⟩ : ∃ z, z = x.1 0 := ⟨_, rfl⟩
    rw [← hz'] at h hz
    subst h
    have hv := (mem_orientedCarrier_strands_singleton false ((1 / 2, 0, z), (0, 0, a))).2
      ⟨rfl, rfl, hz, rfl, rfl, ha⟩
    refine ⟨(1 / 2, 0, z), (0, 0, a), (0, -1, 0), hv, ?_, b, r / a, hb,
      tangentPair_ext (hpt z).symm ?_ ?_⟩
    · rw [hs]
      exact ⟨_, mem_carrier_of_mem_orientedCarrier hv, rfl⟩
    · rw [hdir]
    · rw [hdir, hup, smul_smul, div_mul_cancel₀ _ ha.ne']

/-- The coordinates of a box around the middle of a straight strand, with the middle at the level
`c`. -/
def strandBox (c : ℝ) (p : Space) : Space :=
  !₂[(p 0 - c) / 2, (p 1 + 1 / 2) / 2, p 2]

/-- The change of coordinates is smooth. -/
theorem contDiff_strandBox (c : ℝ) : ContDiff ℝ ∞ (strandBox c) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [((hp 0).sub contDiff_const).div_const 2, ((hp 1).add contDiff_const).div_const 2, hp 2]

/-- Its differential. -/
theorem fderiv_strandBox (c : ℝ) (p v : Space) :
    fderiv ℝ (strandBox c) p v = !₂[v 0 / 2, v 1 / 2, v 2] := by
  have h : HasDerivAt (fun t : ℝ => strandBox c (p + t • v)) !₂[v 0 / 2, v 1 / 2, v 2] 0 := by
    have hl (i : Fin 3) (a : ℝ) : HasDerivAt (fun t : ℝ => (p + t • v) i + a) (v i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)).add_const a
    exact EuclideanSurface.hasDerivAt_vec3 ((hl 0 (-c)).div_const 2) ((hl 1 (1 / 2)).div_const 2)
      (by simpa using hl 2 0)
  exact ((contDiff_strandBox c).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt v |>.unique h

/-- The change of coordinates is injective. -/
theorem injective_strandBox (c : ℝ) : Function.Injective (strandBox c) := fun p q h => by
  have h0 : (p 0 - c) / 2 = (q 0 - c) / 2 := congrArg (fun p : Space => p 0) h
  have h1 : (p 1 + 1 / 2) / 2 = (q 1 + 1 / 2) / 2 := congrArg (fun p : Space => p 1) h
  have h2 : strandBox c p 2 = strandBox c q 2 := by rw [h]
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact h2

/-- The change of coordinates preserves the orientation. -/
theorem preserves_strandBox (c : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (strandBox c) := by
  have e : strandBox c = boxMap fun z => ((z.1 - 1 / 2) / 2, z.2.1, (z.2.2 - c) / 2) := by
    funext p
    ext i
    fin_cases i
    · rfl
    · show (p 1 + 1 / 2) / 2 = -((-p 1 - 1 / 2) / 2)
      ring
    · exact (neg_neg (p 2)).symm
  have hd : Differentiable ℝ fun z : ℝ × ℝ × ℝ => ((z.1 - 1 / 2) / 2, z.2.1, (z.2.2 - c) / 2) := by
    fun_prop
  rw [e]
  refine preserves_boxMap hd fun z => ⟨1 / 2, 0, 1 / 2, by norm_num, by norm_num, fun v => ?_⟩
  refine (hd z).hasFDerivAt.hasLineDerivAt v |>.unique ?_
  have h1 (a b r : ℝ) : HasDerivAt (fun t : ℝ => (a + t * b - r) / 2) (b / 2) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).sub_const r).div_const 2
  have h2 (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  rw [show (1 / 2 * v.1 + 0 * v.2.2, v.2.1, 1 / 2 * v.2.2) = (v.1 / 2, v.2.1, v.2.2 / 2) from
    Prod.ext (by ring) (Prod.ext rfl (by ring))]
  exact (h1 z.1 v.1 (1 / 2)).prodMk ((h2 z.2.1 v.2.1).prodMk (h1 z.2.2 v.2.2 c))

/-- A straight strand is the line at the place `0`. -/
theorem straight_eq_upLine : straight = upLine 0 := by
  refine congrArg (fun γ => framedPoints (spaceCurve γ) univ) (funext fun t => ?_)
  simp

/-- The rays of a straight strand. -/
theorem mem_straight_iff {x : TangentPair (𝓡 3) Space} :
    x ∈ straight ↔ x ∈ upRay !₂[x.1 0, 0, 0] !₂[1, 0, 0] := by
  rw [straight_eq_upLine, upLine_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    have : x.1 0 = t := congrArg (fun p : Space => p 0) (fst_of_mem_upRay ht)
    rwa [this]
  · exact fun h => ⟨_, h⟩

/-- The rays of a straight strand in the other direction. -/
theorem mem_reverseDirection_straight_iff {x : TangentPair (𝓡 3) Space} :
    x ∈ reverseDirection straight ↔ x ∈ upRay !₂[x.1 0, 0, 0] ((-1 : ℝ) • !₂[1, 0, 0]) := by
  rw [neg_one_smul, ← reverseDirection_upRay]
  exact mem_straight_iff

/-- The factor of the sink next to a source in which one of two strands is closed. -/
theorem sum_reversal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (p : Rˣ) (x : M)
    {y : Equiv.Perm (Fin 2) → M} (h1 : y 1 = ((-1) ^ (2 - 1) *
      ∑ k ∈ Finset.range 2, (((p ^ 2) ^ (((2 : ℕ) : ℤ) - 1 - 2 * k) : Rˣ) : R)) • x)
    (h2 : y (Equiv.swap 0 1) = ((-1) ^ (2 - 1) * ((p ^ (2 ^ 2 - 1) : Rˣ) : R)) • x) :
    ∑ σ : Equiv.Perm (Fin 2), ((-((p ^ 2 : Rˣ) : R)) ^ Nat.choose 2 2 *
      (-((p ^ (1 - ((2 : ℕ) : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) • y σ = x := by
  have e : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have e' : Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 ∧
    Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
  rw [e, Finset.sum_pair (by decide), e'.1, e'.2, h1, h2, smul_smul, smul_smul, ← add_smul]
  convert one_smul R x
  have h3 : ((p⁻¹ : Rˣ) : R) * p = 1 := p.inv_mul
  have e1 : ((2 : ℕ) : ℤ) - 1 - 2 * (0 : ℕ) = 1 := by norm_num
  have e2 : ((2 : ℕ) : ℤ) - 1 - 2 * (1 : ℕ) = -1 := by norm_num
  have e3 : (1 : ℤ) - (2 : ℕ) = -1 := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, e1, e2, e3]
  simp only [zpow_one, zpow_neg, Units.val_pow_eq_pow_val, Nat.choose_self, pow_zero, mul_one,
    ← inv_pow]
  linear_combination (((p⁻¹ : Rˣ) : R) * p + 1 - (p : R) ^ 4) * h3

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}
  {W : FramedWeb (𝓡∂ 2) S 2} {c : ℝ}

/-- The box is in the ball. -/
theorem strandBox_mem (hc : c ∈ Ioo (0 : ℝ) 1) {p : Space} (hp : p ∈ tangleBox 1 1) (i : Fin 3) :
    |strandBox c p i| ≤ 1 := by
  obtain ⟨z, ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩, rfl⟩ := hp
  rw [abs_le]
  fin_cases i
  · show -1 ≤ (z.2.2 - c) / 2 ∧ (z.2.2 - c) / 2 ≤ 1
    constructor <;> linarith [hc.1, hc.2]
  · show -1 ≤ (-z.1 + 1 / 2) / 2 ∧ (-z.1 + 1 / 2) / 2 ≤ 1
    constructor <;> linarith
  · show -1 ≤ -z.2.1 ∧ -z.2.1 ≤ 1
    constructor <;> linarith

/-- The width and the height of a single strand are `1`. -/
theorem strand_size : (FramedTangleB.strands [false]).width = 1 ∧
    (FramedTangleB.strands [false]).height = 1 := by
  constructor <;> simp [FramedTangleB.strands, TangleB.strands]

/-- The image of a ray in the new coordinates. -/
theorem tangentPairMap_strandBox (c : ℝ) (p : Space) (s : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (strandBox c) '' upRay p (s • !₂[1, 0, 0]) =
      upRay (strandBox c p) (s • !₂[1, 0, 0]) := by
  rw [tangentPairMap_image_upRay (b := 1) (c := 0) one_pos]
  · have e : fderiv ℝ (strandBox c) p (s • !₂[1, 0, 0]) = (1 / 2 : ℝ) • s • !₂[1, 0, 0] := by
      rw [fderiv_strandBox]
      ext i
      fin_cases i <;> simp
      ring
    rw [e, upRay_smul _ _ (by norm_num)]
  · rw [fderiv_strandBox]
    ext i
    fin_cases i <;> simp

/-- The axis of the box. -/
theorem strandBox_axis (c t : ℝ) : strandBox c !₂[t, -1 / 2, 0] = !₂[(t - c) / 2, 0, 0] := by
  ext i
  fin_cases i
  · rfl
  · show (-1 / 2 + 1 / 2) / 2 = (0 : ℝ)
    norm_num
  · rfl

/-- **A straight strand is a plugged strand.** -/
theorem isPlugged_strandBox (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hW : W.HasPicture φ standardBall straight ∅ fun _ => ∅) (hc : c ∈ Ioo (0 : ℝ) 1) :
    IsPlugged (φ ∘ strandBox c) (FramedTangleB.strands [false]) W := by
  have hφ' := isOrientedChart_of_isOrientedBall hφ
  rw [IsPlugged, strand_size.1, strand_size.2]
  have hK : strandBox c '' tangleBox 1 1 ⊆ {p | ∀ i, |p i| < 3} := by
    rintro _ ⟨p, hp, rfl⟩ i
    exact (strandBox_mem hc hp i).trans_lt (by norm_num)
  refine hφ'.hasPicture_comp (contDiff_strandBox c) (injective_strandBox c).injOn (O := univ) hK
    (subset_univ _) (mapsTo_image _ _) (fun _ _ => mem_univ _) (subset_univ _)
    (hasPicture_congr (hW.mono hφ.2.2 (hK.trans fun p hp i => (hp i).le)) ?_ (by simp))
  ext x
  refine and_congr_left fun hx => ?_
  obtain ⟨p, hp, hpx⟩ := hx
  rw [mem_straight_iff]
  constructor
  · intro h
    have h1 := hpx.trans (fst_of_mem_upRay h)
    have hp1 : (p 1 + 1 / 2) / 2 = 0 := congrArg (fun p : Space => p 1) h1
    have hp2 : strandBox c p 2 = 0 := by rw [h1]; rfl
    have hpe : p = !₂[p 0, -1 / 2, 0] := by
      ext i
      fin_cases i
      · rfl
      · show p 1 = -1 / 2
        linarith
      · exact hp2
    rw [← h1, ← one_smul ℝ (!₂[1, 0, 0] : Space), ← tangentPairMap_strandBox] at h
    obtain ⟨y, hy, rfl⟩ := h
    have hyp := fst_of_mem_upRay hy
    refine ⟨y, mem_tanglePicture_strand.2 ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨z, ⟨-, -, hz⟩, rfl⟩ := hp
      rw [hyp]
      exact hz
    · rw [hyp, ← hpe]
      rwa [one_smul] at hy
  · rintro ⟨y, hy, rfl⟩
    have h1 := (mem_tanglePicture_strand.1 hy).2
    rw [← one_smul ℝ (!₂[1, 0, 0] : Space)] at h1
    have h2 := mem_image_of_mem (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (strandBox c)) h1
    rw [tangentPairMap_strandBox, strandBox_axis, one_smul] at h2
    exact h2

/-- **The middle third of a strand reversed.**  For `n = 2` a web which is a straight strand in a
ball has the same class as a web which is near the middle of this ball the strand in the other
direction, and agrees with it outside the ball. -/
theorem exists_reversed [T2Space S] (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hW : W.HasPicture φ standardBall straight ∅ fun _ => ∅) {R : Type*} [CommRing R] (q : Rˣ) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (η : ℝ), 0 < η ∧ W'.states = W.states ∧
      FramedWeb.AgreeOutside (φ '' standardBall) W W' ∧
      W'.HasPicture φ {p | p ∈ standardBall ∧ |p 0| < η} (reverseDirection straight) ∅
        (fun _ => ∅) ∧
      StatedSLnSkein.mk o R q W = StatedSLnSkein.mk o R q W' := by
  have hmem : ∀ σ : Equiv.Perm (Fin 2), FT.IsMember (if σ = 1 then 𝟙 (FT.of [false, false]) else
      (β_ (FT.of [false]) (FT.of [false])).hom) (isStrandFamily_permBraid σ).braid := fun σ => by
    split_ifs with h
    · exact h ▸ isMember_permBraid_one
    · exact isMember_permBraid_swap h
  obtain ⟨f, g, hfg⟩ := exists_closing R (StatedSLnSkein 2 o R q) 2 (q ^ 2)
  obtain ⟨N, M, T, ψ, c, η, hη, hηc, hcη, hsh, hpl, hend, hT, hlev, hslab⟩ :=
    exists_closed_braids hmem f g
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨hη.trans hηc, by linarith⟩
  -- the box
  have hφ' := isOrientedChart_of_isOrientedBall hφ
  have hmap : MapsTo (strandBox c) standardBall standardBall := fun p hp i => by
    have h0 := abs_le.1 (hp 0)
    have h1 := abs_le.1 (hp 1)
    rw [abs_le]
    fin_cases i
    · show -3 ≤ (p 0 - c) / 2 ∧ (p 0 - c) / 2 ≤ 3
      constructor <;> linarith [hc.1, hc.2]
    · show -3 ≤ (p 1 + 1 / 2) / 2 ∧ (p 1 + 1 / 2) / 2 ≤ 3
      constructor <;> linarith
    · exact abs_le.1 (hp 2)
  have hφ₁ : IsOrientedBall (thickenedOrientation o) (φ ∘ strandBox c) :=
    ⟨hφ.1.comp (contDiff_strandBox c).contMDiff, fun p => (hφ.2.1 _).comp (preserves_strandBox c p)
      (hφ.1.mdifferentiable (by simp) _) ((contDiff_strandBox c).contMDiff.mdifferentiable
        (by simp) _), hφ.2.2.comp (injective_strandBox c).injOn hmap⟩
  have hφ₁' : IsOrientedChart o (φ ∘ strandBox c) (strandBox c ⁻¹' {p | ∀ i, |p i| < 3}) :=
    hφ'.comp (contDiff_strandBox c) (hφ'.isOpen.preimage (contDiff_strandBox c).continuous)
      (injective_strandBox c).injOn (mapsTo_preimage _ _) fun p _ => preserves_strandBox c p
  have hbox (σ : Equiv.Perm (Fin 2)) : tangleBox (T σ).width (T σ).height = tangleBox 1 1 := by
    rw [← (hend σ).width, ← (hend σ).height, strand_size.1, strand_size.2]
  have hQ : tangleBox (FramedTangleB.strands [false]).width (FramedTangleB.strands [false]).height ⊆
      strandBox c ⁻¹' {p | ∀ i, |p i| < 3} := by
    rw [strand_size.1, strand_size.2]
    exact fun p hp i => (strandBox_mem hc hp i).trans_lt (by norm_num)
  have hp := isPlugged_strandBox hφ hW hc
  have hs := isPlain_strands [false]
  -- the class as a function of the tangle
  obtain ⟨l, hl, hlW⟩ := hp.exists_isWebFunctional hφ₁ hφ₁' hQ hs
    (FramedTangleB.strands_hasEnds [false]) q
  obtain ⟨hl1, hl2⟩ := hfg l hl
  choose V hV hVv hVs hVa using fun σ => hp.exists_replace hφ₁' hQ hs (hpl σ) (hend σ)
  have hVl (σ : Equiv.Perm (Fin 2)) := hlW _ (V σ) ⟨_, _, T σ, hpl σ, hend σ, hT σ, hV σ, hVa σ⟩
  have hlid := hlW (𝟙 (FT.of [false])) W ⟨_, _, _, hs, ⟨rfl, rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩, FramedHom.isClassOf_mk _ _, hp, rfl, rfl, fun _ => rfl⟩
  rw [hlid] at hl1 hl2
  rw [strand_size.1, strand_size.2] at hVa
  -- the sink next to the source
  obtain ⟨hΦ, hΦV, hΦa⟩ := hsh.hasPicture_comp hφ₁.1 hφ₁.2.1 hbox (hφ₁'.injOn.mono (by
    rwa [strand_size.1, strand_size.2] at hQ)) hV fun i j => ⟨(hVa i).1.symm.trans (hVa j).1,
      (hVa i).2.1.symm.trans (hVa j).2.1, fun k => ((hVa i).2.2 k).symm.trans ((hVa j).2.2 k)⟩
  obtain ⟨W', hW', hW's, hW'a⟩ := exists_sinkSource_two hΦ (hΦV 1)
  refine ⟨W', η / 2, half_pos hη, hW's.trans (hVs 1), ?_, ?_, ?_⟩
  · have h1 : (φ ∘ strandBox c) '' tangleBox 1 1 ⊆ φ '' standardBall := by
      rw [image_comp]
      refine image_mono ?_
      rintro _ ⟨p, hp, rfl⟩ i
      exact (strandBox_mem hc hp i).trans (by norm_num)
    have h2 : ((φ ∘ strandBox c) ∘ ψ) '' standardBall ⊆ φ '' standardBall := by
      refine Subset.trans ?_ h1
      rintro _ ⟨p, hp, rfl⟩
      refine mem_image_of_mem _ (hbox 1 ▸ ?_)
      exact ⟨_, openBox_subset_closedBox _ _ (hsh.mem_box 1 p hp), boxCoord.apply_symm_apply _⟩
    have h3 := agreeOutside_mono (hVa 1) h1
    have h4 := agreeOutside_mono hW'a h2
    exact ⟨h3.1.trans h4.1, h3.2.1.trans h4.2.1, fun k => (h3.2.2 k).trans (h4.2.2 k)⟩
  · -- the level of the middle
    set u : Space → Space := fun p => !₂[2 * p 0 + c, 2 * p 1 - 1 / 2, p 2] with hu
    have hu1 (p : Space) : strandBox c (u p) = p := by
      ext i
      fin_cases i
      · show (2 * p 0 + c - c) / 2 = p 0
        ring
      · show (2 * p 1 - 1 / 2 + 1 / 2) / 2 = p 1
        ring
      · rfl
    have hlev' : ∀ p : Space, |p 0| < η / 2 → |u p 0 - c| < η := fun p hp => by
      show |2 * p 0 + c - c| < η
      rw [add_sub_cancel_right, abs_mul, abs_two]
      linarith
    have hψu : ∀ p ∈ standardBall, |p 0| < η / 2 → φ p ∈ ((φ ∘ strandBox c) ∘ ψ) '' standardBall →
        ∃ s ∈ standardBall, ((φ ∘ strandBox c) ∘ ψ) s = φ p ∧ |s 0| < 1 / 2 ∧ p 1 < 0 := by
      rintro p hp hp0 ⟨s, hs, hsp⟩
      have h1 : ψ s ∈ tangleBox 1 1 := hbox 1 ▸
        ⟨_, openBox_subset_closedBox _ _ (hsh.mem_box 1 s hs), boxCoord.apply_symm_apply _⟩
      have h2 := hφ.2.2 (fun i => (strandBox_mem hc h1 i).trans (by norm_num)) hp hsp
      have h3 : ψ s = u p := injective_strandBox c (h2.trans (hu1 p).symm)
      obtain ⟨h4, h5⟩ := hlev s hs (h3 ▸ hlev' p hp0)
      rw [h3] at h5
      have h6 : 2 * p 1 - 1 / 2 < -1 / 2 := h5
      exact ⟨s, hs, hsp, h4, by linarith⟩
    -- points on the axis
    have hrev : ∀ z ∈ reverseDirection straight, z.1 = !₂[z.1 0, 0, 0] := fun z hz =>
      fst_of_mem_upRay (mem_reverseDirection_straight_iff.1 hz)
    have hubox : ∀ p : Space, |p 0| < η / 2 → p = !₂[p 0, 0, 0] → u p ∈ tangleBox 1 1 := by
      intro p hp0 hpe
      have h1 := abs_lt.1 hp0
      refine ⟨(1 / 2, 0, 2 * p 0 + c), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ?_, ?_⟩, ?_⟩
      · show 0 ≤ 2 * p 0 + c
        linarith
      · show 2 * p 0 + c ≤ 1
        linarith
      · rw [hpe]
        ext i
        fin_cases i
        · rfl
        · show -(1 / 2) = 2 * 0 - 1 / 2
          norm_num
        · exact neg_zero
    have key : ∀ p ∈ standardBall, |p 0| < η / 2 →
        ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = φ p → (x ∈ W'.frames ↔
          ∃ z ∈ reverseDirection straight, z.1 = p ∧ tangentPairMap φ z = x) := by
      intro p hp hp0 x hx
      by_cases hΦp : φ p ∈ ((φ ∘ strandBox c) ∘ ψ) '' standardBall
      · obtain ⟨s, hs, hsp, hs0, hp1⟩ := hψu p hp hp0 hΦp
        refine iff_of_false (fun h => ?_) ?_
        · obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := hW'.1.subset ⟨h, show x.1 ∈ _ from hx ▸ hΦp⟩
          obtain rfl := hΦ.2.2 hyB hs (hx.trans hsp.symm)
          rw [abs_lt] at hs0
          rcases mem_sinkSource_two.1 hy with ⟨i, t, ht, a, b, r, -, -, rfl⟩ |
            ⟨i, t, ht, a, b, r, -, -, rfl⟩
          · have h1 : -(1 / 2) < t := hs0.1
            linarith
          · have h1 : t < 1 / 2 := hs0.2
            linarith
        · rintro ⟨z, hz, rfl, -⟩
          have h1 : z.1 1 = 0 := congrArg (fun p : Space => p 1) (hrev z hz)
          exact hp1.ne h1
      have h1 : x ∈ W'.frames ↔ x ∈ (V 1).frames :=
        ⟨fun h => (hW'a.1.superset ⟨h, fun h' => hΦp (hx ▸ h')⟩).1,
          fun h => (hW'a.1.subset ⟨h, fun h' => hΦp (hx ▸ h')⟩).1⟩
      rw [h1]
      by_cases hb : u p ∈ tangleBox 1 1
      · have h2 : u p ∉ ψ '' standardBall := by
          rintro ⟨s, hs, hsp⟩
          refine hΦp ⟨s, hs, ?_⟩
          show φ (strandBox c (ψ s)) = φ p
          rw [hsp, hu1]
        have h3 (y : TangentPair (𝓡 3) Space) : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
            (φ ∘ strandBox c) y = tangentPairMap φ (tangentPairMap (J' := 𝓡 3) (strandBox c) y) :=
          tangentPairMap_comp_apply (hφ.1.mdifferentiable (by simp) _)
            ((contDiff_strandBox c).contMDiff.mdifferentiable (by simp) _)
        have hdir : -EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = (-1 : ℝ) • !₂[1, 0, 0] := by
          ext i
          fin_cases i <;> simp
        constructor
        · intro h
          obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := (hV 1).1.subset ⟨h, u p, hbox 1 ▸ hb, by
            rw [hx]
            exact congrArg φ (hu1 p)⟩
          rw [hbox 1] at hyB
          have hyp : strandBox c y.1 = p :=
            hφ.2.2 (fun i => (strandBox_mem hc hyB i).trans (by norm_num)) hp hx
          have hyu : y.1 = u p := injective_strandBox c (hyp.trans (hu1 p).symm)
          have h4 := (hslab 1 y (hyu ▸ hlev' p hp0) (hyu ▸ h2)).1 hy
          rw [hdir] at h4
          have h5 := mem_image_of_mem (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (strandBox c)) h4
          rw [tangentPairMap_strandBox, strandBox_axis] at h5
          exact ⟨_, mem_reverseDirection_straight_iff.2 h5, hyp, (h3 y).symm⟩
        · rintro ⟨z, hz, rfl, rfl⟩
          have h4 := mem_reverseDirection_straight_iff.1 hz
          rw [← hrev z hz, ← hu1 z.1, ← tangentPairMap_strandBox] at h4
          obtain ⟨y, hy, hyz⟩ := h4
          have hyu := fst_of_mem_upRay hy
          have h5 : u z.1 = !₂[y.1 0, -1 / 2, 0] := by
            rw [hyu, hrev z hz]
            ext i
            fin_cases i
            · rfl
            · show 2 * (0 : ℝ) - 1 / 2 = -1 / 2
              norm_num
            · rfl
          have h6 := (hslab 1 y (hyu ▸ hlev' _ hp0) (hyu ▸ h2)).2 (by rwa [hdir, ← h5])
          have h7 := ((hV 1).1.superset ⟨y, ⟨h6, show y.1 ∈ _ from hyu ▸ hbox 1 ▸ hb⟩, rfl⟩).1
          rwa [h3, hyz] at h7
      · have h2 : φ p ∉ (φ ∘ strandBox c) '' tangleBox 1 1 := by
          rintro ⟨b, hb', hbp⟩
          have h3 := hφ.2.2 (fun i => (strandBox_mem hc hb' i).trans (by norm_num)) hp hbp
          exact hb (injective_strandBox c (h3.trans (hu1 p).symm) ▸ hb')
        refine iff_of_false (fun h => hb (hubox p hp0 ?_)) ?_
        · obtain ⟨z, ⟨hz, hzB⟩, rfl⟩ := hW.1.subset
            ⟨((hVa 1).1.superset ⟨h, fun h' => h2 (hx ▸ h')⟩).1, p, hp, hx.symm⟩
          obtain rfl := hφ.2.2 hzB hp hx
          exact fst_of_mem_upRay (mem_straight_iff.1 hz)
        · rintro ⟨z, hz, rfl, -⟩
          exact hb (hubox _ hp0 (hrev z hz))
    refine ⟨?_, ?_, fun k => ?_⟩
    · ext x
      constructor
      · rintro ⟨hx, p, hp, hpx⟩
        obtain ⟨z, hz, rfl, hzx⟩ := (key p hp.1 hp.2 x hpx.symm).1 hx
        exact ⟨z, ⟨hz, hp⟩, hzx⟩
      · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
        exact ⟨(key z.1 hp.1 hp.2 _ rfl).2 ⟨z, hz, rfl, rfl⟩, mem_image_of_mem _ hp⟩
    · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
      rintro _ ⟨hv, p, hp, rfl⟩
      by_cases hΦp : φ p ∈ ((φ ∘ strandBox c) ∘ ψ) '' standardBall
      · obtain ⟨s, hs, hsp, hs0, -⟩ := hψu p hp.1 hp.2 hΦp
        obtain ⟨s', ⟨hs', hsB⟩, he⟩ := hW'.2.1.subset ⟨hv, hΦp⟩
        obtain rfl := hΦ.2.2 hsB hs (he.trans hsp.symm)
        rcases hs' with rfl | rfl <;> norm_num [abs_lt] at hs0
      · have h1 := (hW'a.2.1.superset ⟨hv, hΦp⟩).1
        rw [hVv] at h1
        have h2 := hW.2.1.subset ⟨h1, mem_image_of_mem _ hp.1⟩
        rw [empty_inter, image_empty] at h2
        exact h2
    · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem, hW's, hVs]
      rintro _ ⟨hv, p, hp, rfl⟩
      have h1 := (hW.2.2 k).subset ⟨hv, mem_image_of_mem _ hp.1⟩
      rw [empty_inter, image_empty] at h1
      exact h1
  · have h1 : FramedWeb.IsBallMove o (fun i : Option (Equiv.Perm (Fin 2)) => i.elim W' V)
        (fun i => i.elim (sinkSource 2) braid) fun i => i.elim sinkSourceVertices fun _ => ∅ := by
      refine ⟨_, hΦ, fun i => ?_, fun i j => ?_⟩
      · cases i
        exacts [hW', hΦV _]
      · have h2 (i : Option (Equiv.Perm (Fin 2))) : FramedWeb.AgreeOutside
            (((φ ∘ strandBox c) ∘ ψ) '' standardBall) (V 1) (i.elim W' V) := by
          cases i
          exacts [hW'a, hΦa _ _]
        exact ⟨(h2 i).1.symm.trans (h2 j).1, (h2 i).2.1.symm.trans (h2 j).2.1,
          fun k => ((h2 i).2.2 k).symm.trans ((h2 j).2.2 k)⟩
    rw [mk_sinkSource (v := q) h1]
    refine (sum_reversal (q ^ 2) _ ?_ ?_).symm
    · rw [← hl1, ← hVl 1, if_pos rfl]
    · rw [← hl2, ← hVl, if_neg (by decide)]

end FurtherTheorems.SLnInjective
