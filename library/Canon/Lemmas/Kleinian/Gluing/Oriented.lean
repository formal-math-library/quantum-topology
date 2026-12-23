/-
Gluing data made orientation-preserving.
-/
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Kleinian.Gluing.CylinderPeriod
import Canon.Lemmas.Kleinian.Gluing.ReversingParity
import Mathlib.GroupTheory.IndexNormal

/-!
# Oriented gluing data

From gluing data with orientation-reversing elements one gets data whose groups only preserve the
orientation.  The groups become their preserving parts.  A disc whose stabiliser has no reversing
element gets a second copy, moved by a reversing element of its group; when its group has none
either, the group gets a mirror image and the copy lives there.  Paired discs are doubled
together, since the pairing maps respect the parity of the elements that they intertwine.

## Main definitions

* `Kleinian.Gluing.GluingData.oriented`: the oriented data.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.oriented`: they are valid.
* `Kleinian.Gluing.GluingData.IsAtoroidal.oriented`: they are atoroidal.
-/

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate ENNReal Pointwise
open Kleinian.Deformation
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere)

noncomputable section

namespace Kleinian.Gluing

/-- Orientation is invariant under conjugation. -/
theorem conj_mem_orientationPreserving_iff {m g : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    m * g * m⁻¹ ∈ orientationPreserving ↔ g ∈ orientationPreserving := by
  rw [← orientationSign_eq_one_iff, ← orientationSign_eq_one_iff, map_mul, map_mul, map_inv,
    mul_comm (orientationSign m), mul_inv_cancel_right]

/-- The orientation-preserving isometries have index two. -/
theorem index_orientationPreserving :
    (orientationPreserving : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)).index = 2 := by
  refine Subgroup.index_eq_two_iff.2 ⟨reflection, fun b => ?_⟩
  simp [mul_mem_orientationPreserving_iff, reflection_notMem_orientationPreserving,
    xor_iff_iff_not]

/-- Conjugation carries the stabiliser of a set to that of its image. -/
theorem conj_mem_setStabiliser_image_iff {U : Set (OnePoint ℂ)}
    {m z : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    m * z * m⁻¹ ∈ setStabiliser (sphereMap m '' U) ↔ z ∈ setStabiliser U := by
  have hi : Injective (sphereMap m) :=
    Function.LeftInverse.injective (sphereMap_inv_apply m)
  rw [mem_setStabiliser, mem_setStabiliser, image_image]
  simp only [sphereMap_mul, sphereMap_inv_apply]
  rw [← image_image (sphereMap m), hi.image_injective.eq_iff]

/-- Conjugation of a loxodromic by any isometry is loxodromic. -/
theorem IsLoxodromic.conj {r : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : IsLoxodromic r)
    (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) : IsLoxodromic (m * r * m⁻¹) := by
  obtain ⟨A, rfl, hA⟩ := hr
  have key : ∀ (M B : SL(2, ℂ)), ¬((B.val.trace ^ 2).im = 0 ∧ 0 ≤ (B.val.trace ^ 2).re ∧
      (B.val.trace ^ 2).re ≤ 4) →
      IsLoxodromic (moebius M * moebius B * (moebius M)⁻¹) := fun M B hB => by
    refine ⟨M * B * M⁻¹, by rw [map_mul, map_mul, map_inv], ?_⟩
    rwa [show (M * B * M⁻¹).val.trace = B.val.trace by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
      simp]
  obtain ⟨M, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection m
  · exact key M A hA
  · have e : reflection * moebius A * reflection⁻¹ =
        moebius (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) := by
      rw [← reflection_mul_moebius_mul_reflection, inv_eq_of_mul_eq_one_left
        reflection_mul_reflection]
    rw [mul_inv_rev, show moebius M * reflection * moebius A * (reflection⁻¹ * (moebius M)⁻¹) =
      moebius M * (reflection * moebius A * reflection⁻¹) * (moebius M)⁻¹ by group, e]
    refine key _ _ fun h => hA ?_
    rw [show (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A).val.trace =
      conj A.val.trace by simp [Matrix.trace_fin_two], ← map_pow, Complex.conj_re,
      Complex.conj_im, neg_eq_zero] at h
    exact h

/-- The image of a null set of the sphere by an isometry is null. -/
theorem volume_coe_preimage_sphereMap_image {S : Set (OnePoint ℂ)}
    (hS : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' S) = 0) (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' (sphereMap m '' S)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem] at hS ⊢
  suffices h : ∀ᵐ z : ℂ, sphereMap m⁻¹ (z : OnePoint ℂ) ∉ S by
    filter_upwards [h] with z hz
    rintro ⟨x, hx, e⟩
    rw [← e, sphereMap_inv_apply] at hz
    exact hz hx
  have key : ∀ A : SL(2, ℂ), ∀ᵐ z : ℂ, moebiusAtInfinity A (z : OnePoint ℂ) ∉ S := fun A => by
    filter_upwards [ae_comp_moebiusMap A hS, ae_denom_ne_zero A] with z h1 h2
    rwa [moebiusAtInfinity_coe_of_ne h2]
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection m⁻¹
  · exact (key A).mono fun z hz => by rwa [hA, sphereMap_moebius]
  · exact (measurePreserving_conj.quasiMeasurePreserving.ae (key A)).mono fun z hz => by
      rwa [hA, sphereMap_mul, sphereMap_moebius, sphereMap_reflection, OnePoint.map_some]

/-- A finite area surface moved by an isometry, for a group containing the conjugates of the
preserving elements. -/
theorem HasFiniteArea.image {G G' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {U : Set (OnePoint ℂ)} (hf : HasFiniteArea G U) (m : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hG : ∀ g ∈ G, g ∈ orientationPreserving → m * g * m⁻¹ ∈ G') :
    HasFiniteArea G' (sphereMap m '' U) := by
  obtain ⟨A, h, D, hd, hi, himg, hD, hDm, hfin, hcov⟩ := hf
  have hcov' : ∀ {A' : SL(2, ℂ)} {h' : ℂ → ℂ} {D' : Set ℂ},
      (∀ x, moebiusAtInfinity A x ∈ ((↑) ∘ h) '' D →
        moebiusAtInfinity A' (sphereMap m x) ∈ ((↑) ∘ h') '' D') →
      ∀ y ∈ sphereMap m '' U, ∃ g ∈ G' ⊓ setStabiliser (sphereMap m '' U),
        g ∈ orientationPreserving ∧ moebiusAtInfinity A' (sphereMap g y) ∈ ((↑) ∘ h') '' D' := by
    rintro A' h' D' hA' _ ⟨x, hx, rfl⟩
    obtain ⟨g, ⟨hgG, hgU⟩, hgo, hgx⟩ := hcov x hx
    refine ⟨m * g * m⁻¹, ⟨hG g hgG hgo, conj_mem_setStabiliser_image_iff.2 hgU⟩,
      conj_mem_orientationPreserving_iff.2 hgo, ?_⟩
    rw [sphereMap_mul, sphereMap_mul, sphereMap_inv_apply]
    exact hA' _ hgx
  obtain ⟨M, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection m
  · have e : ∀ x, moebiusAtInfinity (A * M⁻¹) (sphereMap (moebius M) x) = moebiusAtInfinity A x :=
      fun x => by rw [sphereMap_moebius, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
    refine ⟨A * M⁻¹, h, D, hd, hi, ?_, hD, hDm, hfin, hcov' fun x hx => by rwa [e]⟩
    rw [himg, image_image]
    simp only [e]
  set Ac := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A
  set σ : ℂ → ℂ := fun z => -conj z with hσdef
  have hσ : Involutive σ := fun z => by simp [σ]
  have hσim : ∀ z, (σ z).im = z.im := fun z => by simp [σ]
  set h' : ℂ → ℂ := fun z => conj (h (σ z))
  have e : ∀ x, moebiusAtInfinity (Ac * M⁻¹) (sphereMap (moebius M * reflection) x) =
      conjSphere (moebiusAtInfinity A x) := fun x => by
    rw [moebiusAtInfinity_mul, sphereMap_mul, sphereMap_moebius, moebiusAtInfinity_inv_apply,
      sphereMap_reflection, ← conjSphere_eq_map, conjSphere_moebiusAtInfinity_map]
  have hmp : MeasurePreserving σ volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℂ)).comp measurePreserving_conj
  have himage : ∀ S : Set ℂ, conjSphere '' (((↑) ∘ h) '' S) = ((↑) ∘ h') '' (σ '' S) := fun S => by
    rw [image_image, image_image]
    exact image_congr fun z _ => by simp [h', hσ z, conjSphere_eq_map]
  have hup : σ '' {z : ℂ | 0 < z.im} = {z : ℂ | 0 < z.im} := by
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ (show 0 < (σ w).im by rw [hσim]; exact hw),
      fun hz => ⟨σ z, show 0 < (σ z).im by rw [hσim]; exact hz, hσ z⟩⟩
  refine ⟨Ac * M⁻¹, h', σ '' D, fun z hz => ?_,
    fun a ha b hb hab => hσ.injective (hi (show 0 < (σ a).im by rw [hσim]; exact ha)
      (show 0 < (σ b).im by rw [hσim]; exact hb) ((starRingEnd ℂ).injective hab)), ?_,
    hup ▸ image_mono hD, ?_, ?_,
    hcov' fun x hx => by rw [e, ← himage]; exact mem_image_of_mem _ hx⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    have hz' : 0 < (conj (-z)).im := by simpa using hz
    have hd' := DifferentiableAt.conj_conj
      (hd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hz'))
    rw [Complex.conj_conj] at hd'
    have := hd'.comp z (differentiable_neg (𝕜 := ℂ)).differentiableAt
    simpa [h', σ, Function.comp_def] using this
  · rw [← hup, ← himage, himg, image_image, image_image]
    simp only [e]
  · rw [show σ '' D = σ ⁻¹' D from congrFun (image_eq_preimage_of_inverse hσ hσ) D]
    exact hmp.measurable hDm
  · rw [show σ '' D = σ ⁻¹' D from congrFun (image_eq_preimage_of_inverse hσ hσ) D]
    have := (hmp.restrict_preimage hDm).lintegral_comp
      (f := fun z : ℂ => ENNReal.ofReal (1 / z.im ^ 2)) (by fun_prop)
    simp only [hσim] at this
    rwa [this]

namespace GluingData

variable {I J : Type*} (𝒢 : GluingData I J)

/-- A reversing element of a group, or the reflection if it has none. -/
def reverser (i : I) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  open Classical in
  if h : ∃ g ∈ 𝒢.G i, g ∉ orientationPreserving then h.choose else reflection

theorem reverser_notMem (i : I) : 𝒢.reverser i ∉ orientationPreserving := by
  rw [reverser]
  split_ifs with h
  exacts [h.choose_spec.2, reflection_notMem_orientationPreserving]

theorem reverser_mem {i : I} (h : ¬𝒢.G i ≤ orientationPreserving) : 𝒢.reverser i ∈ 𝒢.G i := by
  have h' : ∃ g ∈ 𝒢.G i, g ∉ orientationPreserving := SetLike.not_le_iff_exists.1 h
  rw [reverser, dif_pos h']
  exact h'.choose_spec.1

theorem reverser_eq_reflection {i : I} (h : 𝒢.G i ≤ orientationPreserving) :
    𝒢.reverser i = reflection :=
  dif_neg fun ⟨_, hg, hg'⟩ => hg' (h hg)

/-- The groups of the oriented data: the groups and the mirror images of the preserving ones. -/
abbrev OrientedPieces := I ⊕ {i // 𝒢.G i ≤ orientationPreserving}

/-- The discs of the oriented data: the discs and second copies of those with preserving
stabilisers. -/
abbrev OrientedDiscs := J ⊕ {j // 𝒢.stab j ≤ orientationPreserving}

/-- The group underlying a group of the oriented data. -/
def pieceBase : 𝒢.OrientedPieces → I := Sum.elim id Subtype.val

/-- The disc underlying a disc of the oriented data. -/
def discBase : 𝒢.OrientedDiscs → J := Sum.elim id Subtype.val

/-- The isometry carrying a group to its copy. -/
def pieceMove : 𝒢.OrientedPieces → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  Sum.elim (fun _ => 1) fun i => 𝒢.reverser i

/-- The isometry carrying a disc to its copy. -/
def discMove : 𝒢.OrientedDiscs → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  Sum.elim (fun _ => 1) fun j => 𝒢.reverser (𝒢.piece j)

/-- The group to which a disc of the oriented data belongs. -/
def orientedPiece : 𝒢.OrientedDiscs → 𝒢.OrientedPieces :=
  open Classical in
  Sum.elim (fun j => .inl (𝒢.piece j)) fun j =>
    if h : 𝒢.G (𝒢.piece j) ≤ orientationPreserving then .inr ⟨𝒢.piece j, h⟩
    else .inl (𝒢.piece j)

theorem pieceBase_orientedPiece (y : 𝒢.OrientedDiscs) :
    𝒢.pieceBase (𝒢.orientedPiece y) = 𝒢.piece (𝒢.discBase y) := by
  cases y with
  | inl j => rfl
  | inr j => simp only [orientedPiece, Sum.elim_inr]; split_ifs <;> rfl

/-- The move of a disc is that of its group followed by an element of the group. -/
theorem exists_discMove_eq (y : 𝒢.OrientedDiscs) :
    ∃ a ∈ 𝒢.G (𝒢.piece (𝒢.discBase y)), 𝒢.discMove y = 𝒢.pieceMove (𝒢.orientedPiece y) * a := by
  cases y with
  | inl j => exact ⟨1, one_mem _, by simp [discMove, orientedPiece, pieceMove]⟩
  | inr j =>
    simp only [orientedPiece, discMove, discBase, Sum.elim_inr]
    split_ifs with h
    · exact ⟨1, one_mem _, by simp [pieceMove]⟩
    · exact ⟨_, 𝒢.reverser_mem h, by simp [pieceMove]⟩

/-- A disc is moved by a reversing isometry exactly when it is a second copy. -/
theorem discMove_mem_iff (y : 𝒢.OrientedDiscs) :
    𝒢.discMove y ∈ orientationPreserving ↔ y.isLeft := by
  cases y <;> simp [discMove, 𝒢.reverser_notMem, one_mem]

variable {𝒢}

/-- The pairing maps respect parity. -/
theorem IsValid.parity (hv : 𝒢.IsValid) {j : J} {h h' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hh : h ∈ 𝒢.stab j) (hc : 𝒢.Carries j h h') :
    h ∈ orientationPreserving ↔ h' ∈ orientationPreserving :=
  (hv.quasiconformal j).orientationPreserving_iff (hv.isJordanDisc j).isOpen
    (hv.isJordanDisc j).isConnected.nonempty (hv.continuousOn j)
    (LeftInvOn.injOn (f₁' := 𝒢.f (𝒢.τ j)) fun x hx => hv.leftInv j x hx)
    (mem_setStabiliser.1 hh.2) hc

/-- Paired discs have preserving stabilisers together. -/
theorem IsValid.stab_τ_le (hv : 𝒢.IsValid) {j : J} (h : 𝒢.stab j ≤ orientationPreserving) :
    𝒢.stab (𝒢.τ j) ≤ orientationPreserving := fun g hg => by
  obtain ⟨g', hg', hc⟩ := hv.exists_carries (𝒢.τ j) g hg
  rw [hv.τ_τ] at hg'
  exact (hv.parity hg hc).2 (h hg')

/-- The pairing of the discs and their copies. -/
def IsValid.orientedPairing (hv : 𝒢.IsValid) : 𝒢.OrientedDiscs → 𝒢.OrientedDiscs :=
  Sum.map 𝒢.τ fun j : {j // 𝒢.stab j ≤ orientationPreserving} => ⟨𝒢.τ j, hv.stab_τ_le j.2⟩

/-- **The oriented data.** -/
def oriented (𝒢 : GluingData I J) (hv : 𝒢.IsValid) :
    GluingData 𝒢.OrientedPieces 𝒢.OrientedDiscs where
  G x := (𝒢.G (𝒢.pieceBase x) ⊓ orientationPreserving).map
    (MulAut.conj (𝒢.pieceMove x)).toMonoidHom
  piece := 𝒢.orientedPiece
  U y := sphereMap (𝒢.discMove y) '' 𝒢.U (𝒢.discBase y)
  τ := hv.orientedPairing
  f y x := sphereMap (𝒢.discMove (hv.orientedPairing y))
    (𝒢.f (𝒢.discBase y) (sphereMap (𝒢.discMove y)⁻¹ x))

variable (hv : 𝒢.IsValid)

theorem mem_oriented_G {x : 𝒢.OrientedPieces} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    g ∈ (𝒢.oriented hv).G x ↔
      (𝒢.pieceMove x)⁻¹ * g * 𝒢.pieceMove x ∈ 𝒢.G (𝒢.pieceBase x) ∧
        g ∈ orientationPreserving := by
  simp only [oriented, Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨a, ⟨ha, hao⟩, rfl⟩
    exact ⟨by simpa [mul_assoc] using ha, conj_mem_orientationPreserving_iff.2 hao⟩
  · rintro ⟨ha, hao⟩
    refine ⟨_, ⟨ha, ?_⟩, by group⟩
    have := conj_mem_orientationPreserving_iff (m := (𝒢.pieceMove x)⁻¹) (g := g)
    rw [inv_inv] at this
    exact this.2 hao

/-- The group of a disc, seen from the disc. -/
theorem mem_oriented_G_piece {y : 𝒢.OrientedDiscs} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    g ∈ (𝒢.oriented hv).G ((𝒢.oriented hv).piece y) ↔
      (𝒢.discMove y)⁻¹ * g * 𝒢.discMove y ∈ 𝒢.G (𝒢.piece (𝒢.discBase y)) ∧
        g ∈ orientationPreserving := by
  obtain ⟨a, ha, e⟩ := 𝒢.exists_discMove_eq y
  change g ∈ (𝒢.oriented hv).G (𝒢.orientedPiece y) ↔ _
  rw [mem_oriented_G, 𝒢.pieceBase_orientedPiece, e, mul_inv_rev,
    show a⁻¹ * (𝒢.pieceMove (𝒢.orientedPiece y))⁻¹ * g * (𝒢.pieceMove (𝒢.orientedPiece y) * a) =
      a⁻¹ * ((𝒢.pieceMove (𝒢.orientedPiece y))⁻¹ * g * 𝒢.pieceMove (𝒢.orientedPiece y)) * a by
        group, Subgroup.mul_mem_cancel_right _ ha, Subgroup.mul_mem_cancel_left _ (inv_mem ha)]

theorem mem_oriented_stab {y : 𝒢.OrientedDiscs} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    g ∈ (𝒢.oriented hv).stab y ↔
      (𝒢.discMove y)⁻¹ * g * 𝒢.discMove y ∈ 𝒢.stab (𝒢.discBase y) ∧
        g ∈ orientationPreserving := by
  show g ∈ (𝒢.oriented hv).G _ ∧ g ∈ setStabiliser (sphereMap _ '' _) ↔ _
  rw [mem_oriented_G_piece]
  have e : g = 𝒢.discMove y * ((𝒢.discMove y)⁻¹ * g * 𝒢.discMove y) * (𝒢.discMove y)⁻¹ := by
    group
  conv_lhs => enter [2]; rw [e, conj_mem_setStabiliser_image_iff]
  simp only [stab, Subgroup.mem_inf]
  tauto

/-- The pairing of the copies. -/
theorem discBase_τ (y : 𝒢.OrientedDiscs) :
    𝒢.discBase ((𝒢.oriented hv).τ y) = 𝒢.τ (𝒢.discBase y) := by cases y <;> rfl

theorem isLeft_τ (y : 𝒢.OrientedDiscs) : ((𝒢.oriented hv).τ y).isLeft = y.isLeft := by
  cases y <;> rfl

theorem oriented_f (y : 𝒢.OrientedDiscs) (x : OnePoint ℂ) :
    (𝒢.oriented hv).f y x = sphereMap (𝒢.discMove ((𝒢.oriented hv).τ y))
      (𝒢.f (𝒢.discBase y) (sphereMap (𝒢.discMove y)⁻¹ x)) := rfl

/-- Intertwined elements of the copies. -/
theorem oriented_carries {y : 𝒢.OrientedDiscs} {h h' : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    (𝒢.oriented hv).Carries y h h' ↔ 𝒢.Carries (𝒢.discBase y)
      ((𝒢.discMove y)⁻¹ * h * 𝒢.discMove y)
      ((𝒢.discMove ((𝒢.oriented hv).τ y))⁻¹ * h' * 𝒢.discMove ((𝒢.oriented hv).τ y)) := by
  refine forall_mem_image.trans (forall₂_congr fun x _ => ?_)
  simp only [oriented_f, sphereMap_mul, sphereMap_inv_apply]
  constructor
  · intro e
    rw [← e, sphereMap_inv_apply]
  · intro e
    rw [e, sphereMap_apply_inv]

/-- The domain of a copy is the moved domain. -/
theorem oriented_domain (x : 𝒢.OrientedPieces) :
    (𝒢.oriented hv).domain x = sphereMap (𝒢.pieceMove x) '' 𝒢.domain (𝒢.pieceBase x) := by
  ext u
  simp only [domain, mem_iUnion, mem_image]
  constructor
  · rintro ⟨y, rfl, g, hg, _, ⟨v, hv', rfl⟩, rfl⟩
    obtain ⟨a, ha, e⟩ := 𝒢.exists_discMove_eq y
    rw [mem_oriented_G_piece] at hg
    have hk : a * ((𝒢.discMove y)⁻¹ * g * 𝒢.discMove y) ∈
        𝒢.G (𝒢.pieceBase ((𝒢.oriented hv).piece y)) :=
      (𝒢.pieceBase_orientedPiece y).symm ▸ mul_mem ha hg.1
    refine ⟨_, ⟨𝒢.discBase y, (𝒢.pieceBase_orientedPiece y).symm, _, hk, v, hv', rfl⟩, ?_⟩
    show sphereMap (𝒢.pieceMove (𝒢.orientedPiece y)) _ = _
    rw [← sphereMap_mul, ← mul_assoc, ← e, ← sphereMap_mul]
    congr 1
    group
  · rintro ⟨_, ⟨j, hj, k, hk, v, hv', rfl⟩, rfl⟩
    -- the copy that is met
    suffices h : ∃ y : 𝒢.OrientedDiscs, 𝒢.orientedPiece y = x ∧ 𝒢.discBase y = j ∧
        ∃ s ∈ 𝒢.stab j, (𝒢.pieceMove x * k * s * (𝒢.discMove y)⁻¹) ∈ orientationPreserving by
      obtain ⟨y, hy, rfl, s, hs, ho⟩ := h
      obtain ⟨a, ha, e⟩ := 𝒢.exists_discMove_eq y
      refine ⟨y, hy, _, (mem_oriented_G hv).2 ⟨?_, ho⟩, _,
        ⟨sphereMap s⁻¹ v, ?_, rfl⟩, ?_⟩
      · subst hy
        rw [𝒢.pieceBase_orientedPiece] at hk ⊢
        rw [e, mul_inv_rev, show (𝒢.pieceMove (𝒢.orientedPiece y))⁻¹ *
          (𝒢.pieceMove (𝒢.orientedPiece y) * k * s *
            (a⁻¹ * (𝒢.pieceMove (𝒢.orientedPiece y))⁻¹)) *
              𝒢.pieceMove (𝒢.orientedPiece y) = k * s * a⁻¹ by group]
        exact mul_mem (mul_mem hk hs.1) (inv_mem ha)
      · exact (mem_setStabiliser.1 (inv_mem hs).2) ▸ mem_image_of_mem _ hv'
      · rw [sphereMap_mul, sphereMap_inv_apply, sphereMap_mul, sphereMap_mul, sphereMap_apply_inv]
    rcases x with i | ⟨i, hi⟩
    · obtain rfl : 𝒢.piece j = i := hj
      by_cases hko : k ∈ orientationPreserving
      · exact ⟨.inl j, rfl, rfl, 1, one_mem _, by simpa [pieceMove, discMove] using hko⟩
      have hG : ¬𝒢.G (𝒢.piece j) ≤ orientationPreserving := fun h => hko (h hk)
      by_cases hs : 𝒢.stab j ≤ orientationPreserving
      · refine ⟨.inr ⟨j, hs⟩, by simp [orientedPiece, hG], rfl, 1, one_mem _, ?_⟩
        simp [pieceMove, discMove, mul_mem_orientationPreserving_iff, hko, 𝒢.reverser_notMem]
      · obtain ⟨s, hs, hso⟩ := SetLike.not_le_iff_exists.1 hs
        exact ⟨.inl j, rfl, rfl, s, hs, by
          simp [pieceMove, discMove, mul_mem_orientationPreserving_iff, hko, hso]⟩
    · obtain rfl : 𝒢.piece j = i := hj
      refine ⟨.inr ⟨j, inf_le_left.trans hi⟩, by simp [orientedPiece, hi], rfl, 1, one_mem _, ?_⟩
      simp [pieceMove, discMove, mul_mem_orientationPreserving_iff, 𝒢.reverser_notMem, hi hk]

/-- **The oriented data are valid.** -/
theorem IsValid.oriented (hv : 𝒢.IsValid) : (𝒢.oriented hv).IsValid where
  discrete x := by
    have := hv.discrete (𝒢.pieceBase x)
    suffices h : ∃ c : SL(2, ℂ) → SL(2, ℂ), Continuous c ∧ Injective c ∧
        ∀ A, (𝒢.pieceMove x)⁻¹ * moebius A * 𝒢.pieceMove x = moebius (c A) by
      obtain ⟨c, hc, hci, hcA⟩ := h
      exact DiscreteTopology.of_continuous_injective
        (f := fun A : (((𝒢.oriented hv).G x).comap moebius) =>
          (⟨c A, show moebius (c A) ∈ 𝒢.G (𝒢.pieceBase x) from
            hcA A ▸ ((mem_oriented_G hv).1 A.2).1⟩ : (𝒢.G (𝒢.pieceBase x)).comap moebius))
        ((hc.comp continuous_subtype_val).subtype_mk _)
        fun A B h => Subtype.ext (hci (congrArg Subtype.val h))
    rcases x with i | ⟨i, hi⟩
    · exact ⟨id, continuous_id, injective_id, fun A => by simp [pieceMove]⟩
    · refine ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ), ?_, fun A B h => ?_, fun A => ?_⟩
      · exact Continuous.subtype_mk
          (continuous_subtype_val.matrix_map Complex.continuous_conj) _
      · refine Matrix.SpecialLinearGroup.ext _ _ fun a b => (starRingEnd ℂ).injective ?_
        exact congrArg (fun M : SL(2, ℂ) => M a b) h
      · simp only [pieceMove, Sum.elim_inr, 𝒢.reverser_eq_reflection hi,
          inv_eq_of_mul_eq_one_left reflection_mul_reflection,
          reflection_mul_moebius_mul_reflection]
  virtuallyTorsionFree x := by
    obtain ⟨N, hN, hfin, hN'⟩ := hv.virtuallyTorsionFree (𝒢.pieceBase x)
    set φ : (𝒢.oriented hv).G x →* 𝒢.G (𝒢.pieceBase x) :=
      ((MulAut.conj (𝒢.pieceMove x)⁻¹).toMonoidHom.comp
        ((𝒢.oriented hv).G x).subtype).codRestrict _ fun g => by
          simpa using ((mem_oriented_G hv).1 g.2).1
    have hφ : Injective φ := fun a b h => Subtype.ext <|
      (MulAut.conj (𝒢.pieceMove x)⁻¹).injective (congrArg Subtype.val h)
    refine ⟨N.comap φ, hN.comap φ, ⟨?_⟩, fun g hg => ⟨((mem_oriented_G hv).1 g.2).2, fun hf =>
      hφ (((hN' _ hg).2 (φ.isOfFinOrder hf)).trans (map_one φ).symm)⟩⟩
    rw [Subgroup.index_comap]
    exact fun h => hfin.index_ne_zero
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_index_of_normal _ _))
  isJordanDisc y := by
    obtain ⟨ψ, e⟩ := hv.isJordanDisc (𝒢.discBase y)
    exact ⟨ψ.trans (sphereHomeomorph (𝒢.discMove y)), by
      show sphereMap _ '' _ = _
      rw [e, ← image_comp]; rfl⟩
  precise y z hyz g hg hne := by
    obtain ⟨_, ⟨_, ⟨v, hv', rfl⟩, rfl⟩, w, hw, e⟩ := hne
    have hg' := (mem_oriented_G_piece hv).1 hg
    obtain ⟨a, ha, ea⟩ := 𝒢.exists_discMove_eq y
    obtain ⟨b, hb, eb⟩ := 𝒢.exists_discMove_eq z
    change 𝒢.orientedPiece y = 𝒢.orientedPiece z at hyz
    have hp : 𝒢.piece (𝒢.discBase y) = 𝒢.piece (𝒢.discBase z) := by
      rw [← 𝒢.pieceBase_orientedPiece, hyz, 𝒢.pieceBase_orientedPiece]
    rw [← hyz] at eb
    rw [← hp] at hb
    have hk : (𝒢.discMove z)⁻¹ * g * 𝒢.discMove y ∈ 𝒢.G (𝒢.piece (𝒢.discBase y)) := by
      have hk' := mul_mem (mul_mem (inv_mem hb) (mul_mem (mul_mem ha hg'.1) (inv_mem ha))) ha
      rw [ea] at hk'
      rw [ea, eb]
      convert hk' using 1
      group
    obtain ⟨hyz', hs⟩ := hv.precise _ _ hp _ hk
      ⟨w, ⟨v, hv', by rw [sphereMap_mul, sphereMap_mul, ← e, sphereMap_inv_apply]⟩, hw⟩
    suffices hyeq : y = z by
      subst hyeq
      exact ⟨rfl, (mem_oriented_stab hv).2 ⟨hs, hg'.2⟩⟩
    have hpar : (𝒢.discMove z)⁻¹ * g * 𝒢.discMove y ∈ orientationPreserving →
        (y.isLeft ↔ z.isLeft) := fun h => by
      simp only [mul_mem_orientationPreserving_iff, inv_mem_iff, hg'.2, iff_true,
        discMove_mem_iff] at h
      exact h.symm
    rcases y with j | ⟨j, hj⟩ <;> rcases z with j' | ⟨j', hj'⟩ <;>
      simp only [discBase, Sum.elim_inl, Sum.elim_inr, id_eq] at hyz' <;> subst hyz'
    · rfl
    · simp at hpar
      exact (hpar (hj' hs)).elim
    · simp at hpar
      exact (hpar (hj hs)).elim
    · rfl
  frontier_subset y := by
    obtain ⟨a, ha, e⟩ := 𝒢.exists_discMove_eq y
    show frontier (sphereHomeomorph (𝒢.discMove y) '' _) ⊆ _
    rw [← (sphereHomeomorph _).image_frontier]
    rintro _ ⟨v, hv', rfl⟩ hmem
    change sphereMap _ v ∈ (𝒢.oriented hv).domain (𝒢.orientedPiece y) at hmem
    rw [oriented_domain, 𝒢.pieceBase_orientedPiece, e, sphereMap_mul] at hmem
    obtain ⟨u, hu, hu'⟩ := hmem
    refine hv.frontier_subset _ hv' ?_
    have : u = sphereMap a v :=
      (Function.LeftInverse.injective (sphereMap_inv_apply _)) hu'
    rw [this] at hu
    simp only [domain, mem_iUnion] at hu ⊢
    obtain ⟨j, hj, k, hk, t, ht, hte⟩ := hu
    exact ⟨j, hj, a⁻¹ * k, mul_mem (inv_mem ha) hk, t, ht, by
      rw [sphereMap_mul, hte, sphereMap_inv_apply]⟩
  null x := by
    rw [oriented_domain, show (sphereMap (𝒢.pieceMove x) '' 𝒢.domain (𝒢.pieceBase x))ᶜ =
      sphereMap (𝒢.pieceMove x) '' (𝒢.domain (𝒢.pieceBase x))ᶜ from
      (image_compl_eq (sphereHomeomorph (𝒢.pieceMove x)).bijective).symm]
    exact volume_coe_preimage_sphereMap_image (hv.null _) _
  connected x := by
    rw [oriented_domain, show (sphereMap (𝒢.pieceMove x) '' 𝒢.domain (𝒢.pieceBase x))ᶜ =
      sphereMap (𝒢.pieceMove x) '' (𝒢.domain (𝒢.pieceBase x))ᶜ from
      (image_compl_eq (sphereHomeomorph (𝒢.pieceMove x)).bijective).symm]
    exact (hv.connected _).image _ (continuous_sphereMap _).continuousOn
  finiteArea y := (hv.finiteArea (𝒢.discBase y)).image _ fun g hg hgo =>
    (mem_oriented_G_piece hv).2
      ⟨by simpa [mul_assoc] using hg, conj_mem_orientationPreserving_iff.2 hgo⟩
  τ_τ := by
    rintro (j | ⟨j, hj⟩)
    · exact congrArg Sum.inl (hv.τ_τ j)
    · exact congrArg Sum.inr (Subtype.ext (hv.τ_τ j))
  τ_ne := by
    rintro (j | ⟨j, hj⟩) h
    · exact hv.τ_ne j (Sum.inl.inj h)
    · exact hv.τ_ne j (congrArg Subtype.val (Sum.inr.inj h))
  mapsTo y := by
    rintro _ ⟨v, hv', rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [sphereMap_inv_apply, discBase_τ]
    exact hv.mapsTo _ hv'
  leftInv y := by
    rintro _ ⟨v, hv', rfl⟩
    have e : (𝒢.oriented hv).τ ((𝒢.oriented hv).τ y) = y := by
      rcases y with j | ⟨j, hj⟩
      · exact congrArg Sum.inl (hv.τ_τ j)
      · exact congrArg Sum.inr (Subtype.ext (hv.τ_τ j))
    rw [oriented_f, oriented_f, e, sphereMap_inv_apply, sphereMap_inv_apply, discBase_τ,
      hv.leftInv _ _ hv']
  continuousOn y := by
    refine (continuous_sphereMap _).comp_continuousOn ((hv.continuousOn _).comp
      (continuous_sphereMap _).continuousOn ?_)
    rintro _ ⟨v, hv', rfl⟩
    rwa [sphereMap_inv_apply]
  quasiconformal y := (hv.quasiconformal _).conj_isometries (hv.isJordanDisc _).isOpen
    (hv.continuousOn _)
    (LeftInvOn.injOn (f₁' := 𝒢.f (𝒢.τ (𝒢.discBase y))) fun x hx => hv.leftInv _ x hx)
    (g := 𝒢.discMove y) (g' := 𝒢.discMove ((𝒢.oriented hv).τ y))
    (by rw [discMove_mem_iff, discMove_mem_iff, isLeft_τ])
  exists_carries y h hh := by
    obtain ⟨hs, ho⟩ := (mem_oriented_stab hv).1 hh
    obtain ⟨k, hk, hc⟩ := hv.exists_carries _ _ hs
    set m := 𝒢.discMove ((𝒢.oriented hv).τ y)
    refine ⟨m * k * m⁻¹, (mem_oriented_stab hv).2 ⟨by
      rw [discBase_τ]; simpa [m, mul_assoc] using hk,
      conj_mem_orientationPreserving_iff.2 ((hv.parity hs hc).1 ?_)⟩,
      (oriented_carries hv).2 (by simpa [m, mul_assoc] using hc)⟩
    have := conj_mem_orientationPreserving_iff (m := (𝒢.discMove y)⁻¹) (g := h)
    rw [inv_inv] at this
    exact this.2 ho

/-- **The oriented data are atoroidal.** -/
theorem IsAtoroidal.oriented (ha : 𝒢.IsAtoroidal) : (𝒢.oriented hv).IsAtoroidal where
  acyclic x hx := by
    let c : 𝒢.OrientedDiscs × (UpperHalfSpace ≃ᵢ UpperHalfSpace) →
        J × (UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun p =>
      (𝒢.discBase p.1, (𝒢.discMove p.1)⁻¹ * p.2 * 𝒢.discMove p.1)
    refine ha.acyclic (c x) (Relation.TransGen.lift c (fun p q hpq => ?_) x x hx)
    obtain ⟨k, g, d, h, h', a, b, a', b', hl, hp, hk, hg, hgk, ha0, hb0, hh, he, hcar, hq1, hq,
      hql, hd, ha0', hb0', he'⟩ := hpq
    obtain ⟨ap, hap, eap⟩ := 𝒢.exists_discMove_eq p.1
    obtain ⟨ak, hak, eak⟩ := 𝒢.exists_discMove_eq k
    change 𝒢.orientedPiece k = 𝒢.orientedPiece p.1 at hk
    have hbase : 𝒢.piece (𝒢.discBase k) = 𝒢.piece (𝒢.discBase p.1) := by
      rw [← 𝒢.pieceBase_orientedPiece, hk, 𝒢.pieceBase_orientedPiece]
    have hgG := ((mem_oriented_G_piece hv).1 hg).1
    have hlox : ∀ {z : 𝒢.OrientedDiscs} {s : UpperHalfSpace ≃ᵢ UpperHalfSpace},
        IsLoxodromic s → IsLoxodromic ((𝒢.discMove z)⁻¹ * s * 𝒢.discMove z) := fun {z s} hs => by
      simpa using hs.conj (𝒢.discMove z)⁻¹
    refine ⟨𝒢.discBase k, (𝒢.discMove p.1)⁻¹ * g * 𝒢.discMove k,
      (𝒢.discMove q.1)⁻¹ * d * 𝒢.discMove q.1, (𝒢.discMove k)⁻¹ * h * 𝒢.discMove k,
      (𝒢.discMove q.1)⁻¹ * h' * 𝒢.discMove q.1, a, b, a', b', hlox hl,
      ((mem_oriented_stab hv).1 hp).1, hbase, ?_, ?_, ha0, hb0, ((mem_oriented_stab hv).1 hh).1,
      ?_, ?_, (congrArg 𝒢.discBase hq1).trans (discBase_τ hv k), ((mem_oriented_stab hv).1 hq).1,
      hlox hql,
      ((mem_oriented_stab hv).1 hd).1, ha0', hb0', ?_⟩
    · show _ ∈ 𝒢.G (𝒢.piece (𝒢.discBase p.1))
      rw [hbase] at hak
      rw [hk] at eak
      rw [eap] at hgG
      rw [eap, eak]
      convert mul_mem (mul_mem hgG (inv_mem hap)) hak using 1
      group
    · intro e
      refine hgk ?_
      show sphereMap g '' (sphereMap _ '' _) = sphereMap _ '' _
      change sphereMap _ '' _ = 𝒢.U (𝒢.discBase p.1) at e
      rw [← e, image_image, image_image]
      simp only [sphereMap_mul, sphereMap_apply_inv]
    · show ((𝒢.discMove p.1)⁻¹ * p.2 * 𝒢.discMove p.1) ^ a = _
      have : ∀ (m s : UpperHalfSpace ≃ᵢ UpperHalfSpace) (n : ℤ),
          (m⁻¹ * s * m) ^ n = m⁻¹ * s ^ n * m := fun m s n => by
        simpa using conj_zpow (a := m⁻¹) (b := s) (i := n)
      rw [this, this, he]
      group
    · rw [hq1]
      exact (oriented_carries hv).1 hcar
    · show ((𝒢.discMove q.1)⁻¹ * q.2 * 𝒢.discMove q.1) ^ a' = _
      have : ∀ (m s : UpperHalfSpace ≃ᵢ UpperHalfSpace) (n : ℤ),
          (m⁻¹ * s * m) ^ n = m⁻¹ * s ^ n * m := fun m s n => by
        simpa using conj_zpow (a := m⁻¹) (b := s) (i := n)
      rw [this, this, he']
      group
  relIndex_eq_zero y z hzy g hg hne := by
    obtain ⟨ay, hay, eay⟩ := 𝒢.exists_discMove_eq y
    obtain ⟨az, haz, eaz⟩ := 𝒢.exists_discMove_eq z
    change 𝒢.orientedPiece z = 𝒢.orientedPiece y at hzy
    have hbase : 𝒢.piece (𝒢.discBase z) = 𝒢.piece (𝒢.discBase y) := by
      rw [← 𝒢.pieceBase_orientedPiece, hzy, 𝒢.pieceBase_orientedPiece]
    set my := 𝒢.discMove y
    set mz := 𝒢.discMove z
    have hgG : my⁻¹ * g * mz ∈ 𝒢.G (𝒢.piece (𝒢.discBase y)) := by
      have h1 := ((mem_oriented_G_piece hv).1 hg).1
      rw [hbase] at haz
      rw [hzy] at eaz
      simp only [my, mz] at *
      rw [eay] at h1
      rw [eay, eaz]
      convert mul_mem (mul_mem h1 (inv_mem hay)) haz using 1
      group
    have himg : sphereMap g '' (sphereMap mz '' 𝒢.U (𝒢.discBase z)) =
        sphereMap my '' (sphereMap (my⁻¹ * g * mz) '' 𝒢.U (𝒢.discBase z)) := by
      simp only [image_image, sphereMap_mul, sphereMap_apply_inv]
    have h0 := ha.relIndex_eq_zero (𝒢.discBase y) (𝒢.discBase z) hbase _ hgG fun e => hne (by
      show sphereMap g '' (sphereMap mz '' _) = sphereMap my '' _
      rw [himg, e])
    set H := setStabiliser (sphereMap (my⁻¹ * g * mz) '' 𝒢.U (𝒢.discBase z))
    set K := 𝒢.stab (𝒢.discBase y) ⊓ orientationPreserving
    have hK : (𝒢.oriented hv).stab y = K.map (MulAut.conj my).toMonoidHom := by
      ext s
      rw [mem_oriented_stab, Subgroup.mem_map]
      constructor
      · intro hs
        refine ⟨my⁻¹ * s * my, ⟨hs.1, ?_⟩, by simp [mul_assoc]⟩
        have := conj_mem_orientationPreserving_iff (m := my⁻¹) (g := s)
        rw [inv_inv] at this
        exact this.2 hs.2
      · rintro ⟨t, ⟨ht, hto⟩, rfl⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact ⟨by simpa [my, mul_assoc] using ht, conj_mem_orientationPreserving_iff.2 hto⟩
    have hH : setStabiliser (sphereMap g '' (sphereMap mz '' 𝒢.U (𝒢.discBase z))) =
        H.map (MulAut.conj my).toMonoidHom := by
      rw [himg]
      ext s
      rw [Subgroup.mem_map]
      constructor
      · intro hs
        refine ⟨my⁻¹ * s * my, ?_, by simp [mul_assoc]⟩
        rw [← conj_mem_setStabiliser_image_iff (m := my)]
        simpa [mul_assoc] using hs
      · rintro ⟨t, ht, rfl⟩
        exact conj_mem_setStabiliser_image_iff.2 ht
    show (setStabiliser (sphereMap g '' (sphereMap mz '' 𝒢.U (𝒢.discBase z)))).relIndex _ = 0
    rw [hH, hK, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj my).injective]
    by_contra h1
    have hKfin : K.relIndex (𝒢.stab (𝒢.discBase y)) ≠ 0 := by
      rw [show K = orientationPreserving ⊓ 𝒢.stab (𝒢.discBase y) from inf_comm _ _,
        Subgroup.inf_relIndex_right]
      have : (orientationPreserving : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)).Normal :=
        Subgroup.normal_of_index_eq_two index_orientationPreserving
      intro e
      have := e ▸ Subgroup.relIndex_dvd_index_of_normal
        (orientationPreserving : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
        (𝒢.stab (𝒢.discBase y))
      rw [index_orientationPreserving] at this
      simp at this
    exact Subgroup.relIndex_ne_zero_trans h1 hKfin h0

end GluingData

end Kleinian.Gluing
