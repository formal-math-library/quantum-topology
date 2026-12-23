/-
The linearised equation in the charts along a disc as that in another frame.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PieceTerms
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TameEnds

/-!
# The linearised equation in the charts along a disc

The charts along a disc give a linearised equation in the complex frame of the structure.  In any
frame of a tame target it is the linearised equation of the disc there.

## Main definition

* `KnotContact.FramedTarget.standard`: the target with the complex frame of its structure.

## Main results

* `KnotContact.FramedTarget.isComplex_standard`: this frame is complex.
* `KnotContact.IsDisc.isInvertible_linearised_iff`,
  `KnotContact.IsDisc.isFredholm_isOnto_linearised_iff`: the linearised equation in another frame.
-/

open Set Filter Topology
open scoped ContDiff
open ScaledHalfPlane (BorderedOperator IsWeight scale)

noncomputable section

namespace KnotContact

open Compactness (punctured)
open Gluing (Motion)

namespace FramedTarget

/-- The target with the complex frame of its structure. -/
def standard (F : FramedTarget) : FramedTarget :=
  { F with frame := complexFrame F.acs }

variable {F : FramedTarget}

theorem isComplex_standard (h : ContDiffOn ℝ ∞ F.acs {y | y.2 ≠ 0})
    (hJ : ∀ y : Phase, y.2 ≠ 0 → IsTamed (F.acs y)) : F.standard.IsComplex := by
  refine .of_eq_complexify (complexFrame_eq F.acs) h hJ contDiffOn_const (fun _ _ e e' h => ?_)
    fun _ e e' => ?_
  · rw [horizontalFrame_apply, horizontalFrame_apply] at h
    exact injective_toSpace (congrArg Prod.fst h)
  · rw [horizontalFrame_apply, horizontalFrame_apply]
    simp [liouvillePairing]

/-- Where the structure does not see the scale of covectors, neither does its complex frame. -/
theorem standard_frame_scaleFibre {c : ℝ} {y : Phase}
    (h : ∀ v, F.acs (scaleFibre c y) (scaleFibre c v) = scaleFibre c (F.acs y v)) (ζ : Vec) :
    F.standard.frame (scaleFibre c y) ζ = scaleFibre c (F.standard.frame y ζ) := by
  have h1 (e : Fin 3 → ℝ) : horizontalFrame e = scaleFibre c (horizontalFrame e) := by
    rw [horizontalFrame_apply]
    exact Prod.ext rfl (smul_zero c).symm
  have h2 := h (horizontalFrame fun i => (ζ i).im)
  rw [← h1] at h2
  change horizontalFrame (fun i => (ζ i).re) + F.acs (scaleFibre c y)
    (horizontalFrame fun i => (ζ i).im) = scaleFibre c (horizontalFrame (fun i => (ζ i).re) +
      F.acs y (horizontalFrame fun i => (ζ i).im))
  rw [h2]
  conv_lhs => rw [h1]
  exact Prod.ext rfl (smul_add c _ _).symm

end FramedTarget

namespace IsDisc

variable {k : ℕ} {x : Fin k → ℝ} {F : FramedTarget} {L : Set Phase} {u : ℂ → Phase} {r : Vec}
  {N : Phase → Phase} {U : Option (Fin k) → ℂ → Phase} {κ : Option (Fin k) → ℝ} {X : Finset ℂ}

section Charts

variable (hu : IsDisc L F.acs x u (U none) fun i => U (some i))
  (hU : ∀ e, IsCylinderMap (U e) (κ e)) (hκ : ∀ e, κ e ≠ 0) (hF : F.IsTame L)
  (hJ : ∀ y : Phase, y.2 ≠ 0 → IsTamed (F.acs y)) (hN : IsRetraction L N)
  (hL : ∀ y ∈ L, (fderiv ℝ N y).ker = (F.boundary y).range) {J : Phase → Phase →L[ℝ] Phase}
  (hJF : EqOn J F.acs punctured) (hX : (F.problem x u r).IsMarkedBy X)
include hu hF hJ hX

include hU hκ in
/-- The changes between the frame of the target and the complex frame are bounded. -/
private theorem exists_isBoundedChange_standard
    (hp : ∃ C, ∀ z ∈ upperHalf \ X, scale X z * ‖F.potential u z‖ ≤ C) :
    ∃ C, FramedTarget.IsBoundedChange F F.standard X C u ∧
      FramedTarget.IsBoundedChange F.standard F X C u ∧
        ∀ z ∈ upperHalf \ X, scale X z * ‖F.potential u z‖ ≤ C := by
  have hF' := FramedTarget.isComplex_standard hF.contDiffOn_acs hJ
  obtain ⟨B, -, -, ρ, hρ, hi⟩ := hF.exists_boundary
  obtain ⟨C₁, hC₁⟩ := hu.exists_isBoundedChange (P := F.problem x u r) hU hκ hX hF.toIsComplex hF'
    hρ fun c y hc hy h => ⟨(hi c y hc hy h).2.1,
      FramedTarget.standard_frame_scaleFibre (hi c y hc hy h).1⟩
  obtain ⟨C₂, hC₂⟩ := hu.exists_isBoundedChange (P := F.problem x u r) hU hκ hX hF' hF.toIsComplex
    hρ fun c y hc hy h => ⟨FramedTarget.standard_frame_scaleFibre (hi c y hc hy h).1,
      (hi c y hc hy h).2.1⟩
  obtain ⟨C₃, hC₃⟩ := hp
  have hle₁ : C₁ ≤ max C₁ (max C₂ C₃) := le_max_left _ _
  have hle₂ : C₂ ≤ max C₁ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₃ : C₃ ≤ max C₁ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨_, fun z hz => ⟨(hC₁ z hz).1.trans hle₁, (hC₁ z hz).2.trans hle₁⟩,
    fun z hz => ⟨(hC₂ z hz).1.trans hle₂, (hC₂ z hz).2.trans hle₂⟩,
    fun z hz => (hC₃ z hz).trans hle₃⟩

include hJF

include hL in
omit hJ in
/-- The boundary spaces of the charts are those of the target. -/
private theorem change_mem_iff {s : ℝ} (hs : (s : ℂ) ∉ X) (v : Vec) :
    FramedTarget.change F F.standard u s v ∈ (F.boundaryFrame u s).range ↔
      v ∈ boundarySpace N J (u s) := by
  have h0 : (u s).2 ≠ 0 := hu.fibre_ne_zero _ (hX.sdiff_eq ▸ ⟨by simp [upperHalf], hs⟩)
  have hi := hF.isInvertible h0
  have h1 : F.standard.frame (u s) v ∈ (F.boundary (u s)).range ↔ v ∈ boundarySpace N J (u s) := by
    rw [← hL _ (hu.boundary s fun i h => hs ((hX.2 s).2 ⟨i, h⟩)), boundarySpace,
      complexFrame_congr (hJF h0)]
    rfl
  rw [← h1]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, hi.inverse.bijective.injective he⟩
  · rintro ⟨e, he⟩
    exact ⟨e, congrArg (F.frame (u s)).inverse he⟩

include hN in
/-- The term of order zero in the charts. -/
private theorem linearTerm_eq {z : ℂ} (hz : z ∈ upperHalf \ X) :
    linearTerm N J u z = F.standard.potential u z := by
  have hz' : z ∈ puncturedHalf x := hX.sdiff_eq ▸ hz
  exact linearTerm_eq_linearPotential hN.contDiffOn hF.contDiffOn_acs hJF hz.1
    ((hu.contDiffOn.differentiableOn (by simp) z hz').mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hz')) (hu.fibre_ne_zero z hz')
      ((FramedTarget.isComplex_standard hF.contDiffOn_acs hJ).isInvertible (hu.fibre_ne_zero z hz'))
      (hu.holomorphic z hz')

/-- Complex multiples of vectors in the two frames. -/
private theorem smul_inverse_eq {z : ℂ} (hz : z ∈ upperHalf \ X) (c : ℂ) (v : Phase) :
    c • (F.frame (u z)).inverse v =
      FramedTarget.change F F.standard u z (c • (complexFrame J (u z)).inverse v) := by
  have hF' := FramedTarget.isComplex_standard hF.contDiffOn_acs hJ
  have hz' : z ∈ puncturedHalf x := hX.sdiff_eq ▸ hz
  have h0 := hu.fibre_ne_zero z hz'
  have h1 := fun v => (hF.map_potential hF' rfl hu.contDiffOn hu.fibre_ne_zero hz' v).1
  have h2 (c : ℂ) (v : Vec) : c • v = c.re • v + c.im • Complex.I • v :=
    funext fun i => Complex.ext (by simp [sub_eq_add_neg]) (by simp [add_comm])
  rw [h2 c ((complexFrame J (u z)).inverse v), map_add, map_smul, map_smul, h1, ← h2,
    complexFrame_congr (hJF h0)]
  exact congrArg _ (congrArg (F.frame (u z)).inverse
    ((hF'.isInvertible h0).self_apply_inverse _).symm)

end Charts

/-- **The linearised equation in the charts along a disc**, in the frame of a tame target. -/
theorem isInvertible_linearised_iff (hu : IsDisc L F.acs x u (U none) fun i => U (some i))
    (hU : ∀ e, IsCylinderMap (U e) (κ e)) (hκ : ∀ e, κ e ≠ 0) (hF : F.IsTame L)
    (hJ : ∀ y : Phase, y.2 ≠ 0 → IsTamed (F.acs y)) (hN : IsRetraction L N)
    (hL : ∀ y ∈ L, (fderiv ℝ N y).ker = (F.boundary y).range) {J : Phase → Phase →L[ℝ] Phase}
    (hJF : EqOn J F.acs punctured) (hX : (F.problem x u r).IsMarkedBy X)
    (hp : ∃ C, ∀ z ∈ upperHalf \ X, scale X z * ‖F.potential u z‖ ≤ C) {C : ℝ} {w : ℂ → ℝ}
    (hw : IsWeight X C w) {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q] (m : Motion V)
    {ψ : V → ℂ → Vec} (hψ : ∀ j, ∀ z ∈ upperHalf \ X, ψ j z =
      (Complex.I * (m.part z (Pi.single j 1)).1 - (m.part z (Pi.single j 1)).2) •
        (F.frame (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I))
    {f f' : Q → ℂ →₀ (Vec →L[ℝ] ℝ)} (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf \ X)
    (hf' : ∀ i z, f' i z = (f i z).comp (FramedTarget.change F.standard F u z)) :
    (∃ M, (⟨X, w, fun s => (F.boundaryFrame u s).range, F.potential u, ψ, f'⟩ :
        BorderedOperator 3 V Q).IsInvertible M) ↔
      ∃ M, (Gluing.linearised N J X w u m f).IsInvertible M := by
  have hF' := FramedTarget.isComplex_standard hF.contDiffOn_acs hJ
  have h0 : ∀ z ∈ upperHalf \ (X : Set ℂ), (u z).2 ≠ 0 := hX.sdiff_eq ▸ hu.fibre_ne_zero
  obtain ⟨C₁, h₁, h₂, h₃⟩ := hu.exists_isBoundedChange_standard hU hκ hF hJ hX hp
  have hsum (i : Q) (g : ℂ → Vec) : ((f' i).sum fun z ℓ => ℓ (g z)) =
      (f i).sum fun z ℓ => ℓ (FramedTarget.change F.standard F u z (g z)) := by
    refine (Finsupp.sum_of_support_subset _ (fun z hz => ?_) _ fun _ _ => rfl).trans
      (Finset.sum_congr rfl fun z _ => by rw [hf']; rfl)
    rw [Finsupp.mem_support_iff] at hz ⊢
    exact fun h => hz (by rw [hf', h, ContinuousLinearMap.zero_comp])
  refine hF.toIsComplex.isInvertible_iff hF' rfl hu.contDiffOn hu.fibre_ne_zero hX.1 hX.sdiff_eq hw
    h₁ h₂ h₃ (fun s hs => hu.change_mem_iff hF hL hJF hX hs)
    (fun z hz => hu.linearTerm_eq hF hJ hN hJF hX hz)
    (fun j z hz => (hψ j z hz).trans (hu.smul_inverse_eq hF hJ hJF hX hz _ _))
    (fun i v => ?_) fun i v => (hsum i v).symm
  refine (hsum i _).trans (Finset.sum_congr rfl fun z hz => congrArg _ ?_)
  exact DFunLike.congr_fun (hF'.change_change hF.toIsComplex (h0 z (hf i z hz))) (v z)

/-- **The linearised equation in the charts along a disc** is Fredholm, if that in the frame of a
tame target is, and it is onto with the motions of the disc, if the other one is. -/
theorem isFredholm_isOnto_linearised_iff (hu : IsDisc L F.acs x u (U none) fun i => U (some i))
    (hU : ∀ e, IsCylinderMap (U e) (κ e)) (hκ : ∀ e, κ e ≠ 0) (hF : F.IsTame L)
    (hJ : ∀ y : Phase, y.2 ≠ 0 → IsTamed (F.acs y)) (hN : IsRetraction L N)
    (hL : ∀ y ∈ L, (fderiv ℝ N y).ker = (F.boundary y).range) {J : Phase → Phase →L[ℝ] Phase}
    (hJF : EqOn J F.acs punctured) (hX : (F.problem x u r).IsMarkedBy X)
    (hp : ∃ C, ∀ z ∈ upperHalf \ X, scale X z * ‖F.potential u z‖ ≤ C) {C : ℝ} {w : ℂ → ℝ}
    (hw : IsWeight X C w) {V Q : Type*} [Fintype V] [DecidableEq V] (m : Motion V)
    {ψ : V → ℂ → Vec} (hψ : ∀ j, ∀ z ∈ upperHalf \ X, ψ j z =
      (Complex.I * (m.part z (Pi.single j 1)).1 - (m.part z (Pi.single j 1)).2) •
        (F.frame (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I))
    (f f' : Q → ℂ →₀ (Vec →L[ℝ] ℝ)) :
    ((ScaledHalfPlane.operator X w (fun s => (F.boundaryFrame u s).range)
        (F.potential u)).IsFredholm ↔
      (ScaledHalfPlane.operator X w (fun s => boundarySpace N J (u s))
        (linearTerm N J u)).IsFredholm) ∧
    ((⟨X, w, fun s => (F.boundaryFrame u s).range, F.potential u, ψ, f'⟩ :
        BorderedOperator 3 V Q).IsOnto ↔ (Gluing.linearised N J X w u m f).IsOnto) := by
  have hF' := FramedTarget.isComplex_standard hF.contDiffOn_acs hJ
  obtain ⟨C₁, h₁, h₂, h₃⟩ := hu.exists_isBoundedChange_standard hU hκ hF hJ hX hp
  exact ⟨hF.toIsComplex.isFredholm_iff hF' rfl hu.contDiffOn hu.fibre_ne_zero hX.1 hX.sdiff_eq hw
    h₁ h₂ h₃ (fun s hs => hu.change_mem_iff hF hL hJF hX hs)
      fun z hz => hu.linearTerm_eq hF hJ hN hJF hX hz,
    hF.toIsComplex.isOnto_iff hF' rfl hu.contDiffOn hu.fibre_ne_zero hX.1 hX.sdiff_eq hw
      h₁ h₂ h₃ (fun s hs => hu.change_mem_iff hF hL hJF hX hs)
      (fun z hz => hu.linearTerm_eq hF hJ hN hJF hX hz)
      fun j z hz => (hψ j z hz).trans (hu.smul_inverse_eq hF hJ hJF hX hz _ _)⟩

end IsDisc

end KnotContact

end
