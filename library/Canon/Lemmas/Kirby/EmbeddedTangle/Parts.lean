/-
Parts of a Kirby tangle in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStack
import Canon.Lemmas.Kirby.EmbeddedTangle.Heights
import Canon.Lemmas.Kirby.EmbeddedTangle.Pieces
import Canon.Lemmas.Tangle.CarrierJets
import Canon.Lemmas.Tangle.CircleShift
import Canon.Lemmas.Tangle.ClosedCurves
import Canon.Lemmas.Tangle.EvenExamples
import Canon.Lemmas.Tangle.MorseWordWindow

/-!
# Parts of a Kirby tangle in the cube

A Kirby tangle may consist, in a smaller box, of a copy of another Kirby tangle, and of any strands
and disks outside.  This is so for the lower and the upper half of a vertical juxtaposition, and for
two Kirby tangles in the left and in the right half of the cube.

## Main definitions

* `Kirby.CubeTangle.HasPart`: a Kirby tangle contains a copy of another one.

## Main results

* `Kirby.mem_halfPlanes_of_inter_subset`: half planes are local.
* `Kirby.CubeTangle.HasPart.mem_halfPlanes`: the half planes of a part are half planes of the whole.
* `Kirby.CubeTangle.HasPart.image_mem_closedComponents`: so are its closed components.
-/

open Function Metric Set TangleB Manifold Topology
open scoped ContDiff

noncomputable section

namespace Kirby

/-- If the part of a tangle in an open set `U` is carried into another tangle by `φ`, then its
velocities are carried to multiples of velocities of this one. -/
theorem exists_mem_jets_of_image_subset {a c a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : Differentiable ℝ φ) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (h : φ '' (T.carrier ∩ U) ⊆ T'.carrier) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hjU : j.1 ∈ U) :
    ∃ (l : ℝ) (w : ℝ × ℝ × ℝ), (φ j.1, w) ∈ T'.jets ∧ fderiv ℝ φ j.1 j.2 = l • w := by
  have key : ∀ {γ : ℝ → ℝ × ℝ × ℝ} {S : Set ℝ} {t : ℝ}, ContDiff ℝ ∞ γ → UniqueDiffWithinAt ℝ S t →
      t ∈ S → (∀ t ∈ S, γ t ∈ T.carrier) → γ t ∈ U → ∃ (l : ℝ) (w : ℝ × ℝ × ℝ),
        (φ (γ t), w) ∈ T'.jets ∧ fderiv ℝ φ (γ t) (deriv γ t) = l • w :=
    fun {γ S t} hγ hS ht hm htU => T'.exists_mem_jets_of_hasDerivWithinAt
      (β := φ ∘ γ) ((hφ _).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt hS
      (h (mem_image_of_mem _ ⟨hm t ht, htU⟩)) <| by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hγ.continuous.continuousAt (hU.mem_nhds htU))] with t ht htU
        exact h (mem_image_of_mem _ ⟨hm t ht, htU⟩)
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨i, t, rfl⟩
  · exact key (T.arc_contDiff i) (uniqueDiffOn_Icc zero_lt_one t ht) ht
      (fun t ht => T.arc_mem_carrier i ht) hjU
  · exact key (T.circle_contDiff i) uniqueDiffWithinAt_univ (mem_univ t)
      (fun t _ => T.circle_mem_carrier i t) hjU

/-- **Half planes are local.**  If the part of a tangle in an open set belongs to another tangle,
then so do the half planes of the blackboard framing. -/
theorem mem_halfPlanes_of_inter_subset {a c a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} (hT : T.IsBlackboard) (hT' : T'.IsBlackboard)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (h : T.carrier ∩ U ⊆ T'.carrier)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ halfPlanes T) (hqU : q.1 ∈ U) :
    q ∈ halfPlanes T' := by
  obtain ⟨ν, v, hν, hv, s, r, hs, e⟩ := hq
  obtain rfl : ν = (0, -1, 0) := FramedTangleB.isBlackboard_iff_forall_mem_framing.1 hT _ hν
  obtain ⟨u, hu, k, hk, rfl⟩ := T.exists_mem_jets_of_mem_orientedCarrier hv
  obtain ⟨l, w, hw, hl⟩ := exists_mem_jets_of_image_subset differentiable_id hU
    (by rwa [image_id]) hu hqU
  rw [fderiv_id, ContinuousLinearMap.id_apply] at hl
  have hp : q.1 ∈ T'.carrier := T'.carrier_eq_image_jets ▸ ⟨_, hw, rfl⟩
  refine ⟨(0, -1, 0), w, ?_, T'.jets_subset_orientedCarrier hw, s, r * (k⁻¹ * l), hs, ?_⟩
  · rw [FramedTangleB.framing_eq_of_isBlackboard _ hT']
    exact ⟨q.1, hp, rfl⟩
  · rw [e, mul_smul, mul_smul, ← hl, smul_smul k⁻¹, inv_mul_cancel₀ hk.ne', one_smul]

namespace CubeTangle

variable {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ} {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {L L' : CubeTangle X₁ Y₁}
  {K K' : CubeTangle X Y} {C : Set (ℝ × ℝ × ℝ)} {𝒞 : Set (Set (ℝ × ℝ × ℝ))}

/-- Affine changes `(x, y, z) ↦ (k x + m, y, k' z + m')` of two coordinates, which carry the cube
into itself. -/
def IsPartMap (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  MapsTo φ (openBox 1 1) (openBox 1 1) ∧ ∃ k m k' m' : ℝ, k ≠ 0 ∧ k' ≠ 0 ∧
    ∀ q, φ q = (k * q.1 + m, q.2.1, k' * q.2.2 + m')

/-- The Kirby tangle `K` consists of the image of `L` under `φ`, and of the strands `C` and the
disks `𝒞` outside of the image of the cube. -/
structure HasPart (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : CubeTangle X₁ Y₁) (K : CubeTangle X Y)
    (C : Set (ℝ × ℝ × ℝ)) (𝒞 : Set (Set (ℝ × ℝ × ℝ))) : Prop where
  undotted_eq : K.undotted = φ '' L.undotted ∪ C
  disks_eq : K.disks = (φ '' ·) '' L.disks ∪ 𝒞
  disjoint : Disjoint C (φ '' openBox 1 1)
  disjoint_disk : ∀ Δ ∈ 𝒞, Disjoint Δ (φ '' openBox 1 1)

/-! ### The maps of parts -/

/-- A map of a part has an inverse of the same form. -/
theorem IsPartMap.exists_inverse (hφ : IsPartMap φ) :
    ContDiff ℝ ∞ φ ∧ ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiff ℝ ∞ ψ ∧ (∀ q, ψ (φ q) = q) ∧ ∀ q, φ (ψ q) = q := by
  obtain ⟨-, k, m, k', m', hk, hk', e⟩ := hφ
  obtain rfl : φ = _ := funext e
  refine ⟨by fun_prop, fun q => ((q.1 - m) / k, q.2.1, (q.2.2 - m') / k'), by fun_prop, fun q => ?_,
    fun q => ?_⟩ <;> ext <;> simp [hk, hk', mul_div_cancel₀]

theorem IsPartMap.injective (hφ : IsPartMap φ) : Injective φ := by
  obtain ⟨-, ψ, -, h, -⟩ := hφ.exists_inverse
  exact LeftInverse.injective h

/-- The derivative of a map of a part. -/
theorem IsPartMap.exists_fderiv_eq (hφ : IsPartMap φ) (p : ℝ × ℝ × ℝ) : ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
    ∀ v, fderiv ℝ φ p v = (a * v.1, v.2.1, b * v.2.2) := by
  obtain ⟨-, k, m, k', m', hk, hk', e⟩ := hφ
  obtain rfl : φ = _ := funext e
  refine ⟨k, k', hk, hk', fun v => ?_⟩
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  exact DFunLike.congr_fun (((h.fst.const_mul k).add_const m).prodMk
    (h.snd.fst.prodMk ((h.snd.snd.const_mul k').add_const m'))).fderiv v

theorem IsPartMap.fderiv_apply (hφ : IsPartMap φ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ φ p (0, -1, 0) = (0, -1, 0) := by
  obtain ⟨a, b, -, -, h⟩ := hφ.exists_fderiv_eq p
  simp [h]

/-- Isotopies of the cube are isotopies of the part. -/
theorem IsPartMap.isSupportedFamily (hφ : IsPartMap φ) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily (openBox 1 1) Θ) : ∃ R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsSupportedFamily (φ '' openBox 1 1) R ∧ ∀ t q, R t (φ q) = φ (Θ t q) := by
  obtain ⟨h, ψ, hψ, h₁, h₂⟩ := hφ.exists_inverse
  obtain ⟨a, b, ⟨Θ', c, d⟩, S, hS, hSO, e⟩ := hΘ
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => (p.1, ψ p.2) :=
    contDiff_fst.prodMk (hψ.comp contDiff_snd)
  refine ⟨fun t q => φ (Θ t (ψ q)), ⟨h.comp (a.comp hs), fun q => by simp only [b, h₂],
    ⟨fun t q => φ (Θ' t (ψ q)), h.comp (c.comp hs), fun t q => ?_⟩, φ '' S,
    hS.image h.continuous, image_mono hSO, fun t q hq => ?_⟩, fun t q => by simp only [h₁]⟩
  · simp only [h₁, (d t _).1, (d t _).2, h₂, and_self]
  · simp only [e t _ fun h => hq ⟨_, h, h₂ q⟩, h₂]

/-! ### What the whole inherits from a part -/

/-- The velocities of a part are velocities of the whole, up to factors. -/
theorem HasPart.exists_mem_jets (h : HasPart φ L K C 𝒞) (hφ : IsPartMap φ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ L.toKirbyTangle.jets) :
    ∃ (l : ℝ) (w : ℝ × ℝ × ℝ), (φ j.1, w) ∈ K.toKirbyTangle.jets ∧ fderiv ℝ φ j.1 j.2 = l • w :=
  exists_mem_jets_of_image_subset (hφ.exists_inverse.1.differentiable (by simp)) isOpen_univ
    (by rw [inter_univ]; exact fun _ hx => h.undotted_eq.symm.subset (Or.inl hx)) hj (mem_univ _)

/-- The half planes of a part are half planes of the whole. -/
theorem HasPart.mem_halfPlanes (h : HasPart φ L K C 𝒞) (hφ : IsPartMap φ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ halfPlanes L.toKirbyTangle.toFramedTangleB) :
    pushPair φ q ∈ halfPlanes K.toKirbyTangle.toFramedTangleB := by
  obtain ⟨ν, v, hν, hv, s, r, hs, e⟩ := hq
  obtain rfl : ν = (0, -1, 0) := FramedTangleB.isBlackboard_iff_forall_mem_framing.1
    L.toKirbyTangle.isBlackboard _ hν
  obtain ⟨u, hu, k, hk, rfl⟩ := L.toKirbyTangle.exists_mem_jets_of_mem_orientedCarrier hv
  obtain ⟨l, w, hw, hl⟩ := h.exists_mem_jets hφ hu
  rw [map_smul] at hl
  refine ⟨(0, -1, 0), w, ?_, K.toKirbyTangle.jets_subset_orientedCarrier hw, s, r * (k⁻¹ * l), hs,
    ?_⟩
  · rw [FramedTangleB.framing_eq_of_isBlackboard _ K.toKirbyTangle.isBlackboard]
    exact ⟨φ q.1, K.toKirbyTangle.carrier_eq_image_jets ▸ mem_image_of_mem _ hw, rfl⟩
  · rw [pushPair, e, map_add, map_smul, map_smul, hφ.fderiv_apply, mul_smul, mul_smul, ← hl,
      smul_smul k⁻¹, inv_mul_cancel₀ hk.ne', one_smul]

/-- The part of a tangle in an open set of the smaller cube. -/
theorem HasPart.undotted_inter_image (h : HasPart φ L K C 𝒞) (hφ : Injective φ)
    {S : Set (ℝ × ℝ × ℝ)} (hS : S ⊆ openBox 1 1) : K.undotted ∩ φ '' S = φ '' (L.undotted ∩ S) := by
  rw [h.undotted_eq, union_inter_distrib_right, image_inter hφ,
    (h.disjoint.mono_right (image_mono hS)).inter_eq, union_empty]

/-- The closed components of a part are closed components of the whole. -/
theorem HasPart.image_mem_closedComponents (h : HasPart φ L K C 𝒞) (hφ : IsPartMap φ)
    {S : Set (ℝ × ℝ × ℝ)} (hS : S ∈ L.closedComponents) : φ '' S ∈ K.closedComponents := by
  obtain ⟨hs, ψ, hψ, h₁, h₂⟩ := hφ.exists_inverse
  have him : ∀ S, φ '' S = ψ ⁻¹' S := congrFun (image_eq_preimage_of_inverse h₁ h₂)
  obtain ⟨hb, hc, hcl, U, hU, e⟩ := L.toKirbyTangle.exists_range_circle_eq_iff.1 hS
  rw [L.width_eq, L.height_eq] at hb
  refine K.toKirbyTangle.exists_range_circle_eq_iff.2 ⟨?_, hc.image φ hs.continuous.continuousOn,
    him S ▸ hcl.preimage hψ.continuous, φ '' (U ∩ openBox 1 1),
    him _ ▸ (hU.inter (isOpen_openBox 1 1)).preimage hψ.continuous, ?_⟩
  · rw [K.width_eq, K.height_eq]
    exact (image_mono hb).trans (image_subset_iff.2 hφ.1)
  · refine (h.undotted_inter_image hφ.injective inter_subset_right).trans (congrArg (φ '' ·) ?_)
    rw [← inter_assoc]
    exact (congrArg (· ∩ _) e).trans (inter_eq_left.2 hb)

theorem nonempty_of_mem_disks {Δ : Set (ℝ × ℝ × ℝ)} (h : Δ ∈ K.disks) : Δ.Nonempty := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨_, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩

/-! ### The halves of a Kirby tangle -/

theorem isPartMap_lower : IsPartMap fun q => (q.1, q.2.1, q.2.2 / 2) :=
  ⟨fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, half_pos h.2.2.2.2.1,
    (half_lt_self h.2.2.2.2.1).trans h.2.2.2.2.2⟩, 1, 0, 1 / 2, 0, one_ne_zero, one_half_pos.ne',
      fun q => by simp [div_eq_inv_mul]⟩

theorem isPartMap_upper : IsPartMap fun q => (q.1, q.2.1, (q.2.2 + 1) / 2) :=
  ⟨fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.1],
    by linarith [h.2.2.2.2.2]⟩, 1, 0, 1 / 2, 1 / 2, one_ne_zero, one_half_pos.ne',
      fun q => by simp [div_eq_inv_mul, mul_add]⟩

theorem isPartMap_left : IsPartMap fun q => (q.1 / 2, q.2) :=
  ⟨fun _ h => ⟨half_pos h.1, (half_lt_self h.1).trans h.2.1, h.2.2⟩, 1 / 2, 0, 1, 0,
    one_half_pos.ne', one_ne_zero, fun q => by simp [div_eq_inv_mul]⟩

theorem isPartMap_right : IsPartMap fun q => ((q.1 + 1) / 2, q.2) :=
  ⟨fun _ h => ⟨by linarith [h.1], by linarith [h.2.1], h.2.2⟩, 1 / 2, 1 / 2, 1, 0,
    one_half_pos.ne', one_ne_zero, fun q => by simp [div_eq_inv_mul, mul_add]⟩

/-- The points of a Kirby tangle in the cube. -/
theorem mem_of_mem_undotted {p : ℝ × ℝ × ℝ} (hp : p ∈ K.undotted) :
    p.1 ∈ Ioo 0 1 ∧ p.2.1 ∈ Ioo (-1) 1 ∧ p.2.2 ∈ Icc 0 1 := by
  rcases K.toKirbyTangle.mem_openBox_or_eq_endPoint hp with h | ⟨e, rfl⟩
  · rw [K.width_eq, K.height_eq] at h
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩
  · have h := K.toKirbyTangle.endPoint_mem_endLines e
    rw [K.width_eq, K.height_eq] at h
    refine ⟨⟨h.1, h.2.1⟩, by simp [h.2.2.1], ?_⟩
    rcases h.2.2.2 with h | h <;> simp [h]

/-- Two copies on different sides of a plane. -/
theorem hasPart_of_forall {ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {M : CubeTangle X₂ Y₂}
    (P : ℝ × ℝ × ℝ → Prop) (h : ∀ p ∈ openBox 1 1, P (φ p))
    (h' : ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → 0 ≤ p.2.2 → p.2.2 ≤ 1 → ¬P (ψ p))
    (hu : K.undotted = φ '' L.undotted ∪ ψ '' M.undotted)
    (hd : K.disks = (φ '' ·) '' L.disks ∪ (ψ '' ·) '' M.disks) :
    HasPart φ L K (ψ '' M.undotted) ((ψ '' ·) '' M.disks) := by
  refine ⟨hu, hd, disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    obtain ⟨h₁, -, h₂⟩ := mem_of_mem_undotted hp
    exact h' p h₁.1.le h₁.2.le h₂.1 h₂.2 (e ▸ h q hq)
  · rintro _ ⟨Δ, hΔ, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    obtain ⟨h₁, h₂, -, -, h₃, h₄⟩ := subset_openBox_of_mem_disks hΔ hp
    exact h' p h₁.le h₂.le h₃.le h₄.le (e ▸ h q hq)

/-- The lower half of a vertical juxtaposition. -/
theorem IsStack.hasPart_lower {K₁ : CubeTangle X Z} {K₂ : CubeTangle Z Y} (h : K₁.IsStack K₂ K) :
    HasPart (fun q => (q.1, q.2.1, q.2.2 / 2)) K₁ K
      ((fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' K₂.undotted)
      (((fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' ·) '' K₂.disks) :=
  hasPart_of_forall (·.2.2 < 1 / 2) (fun _ h => div_lt_div_of_pos_right h.2.2.2.2.2 two_pos)
    (fun _ _ _ h _ => (div_le_div_of_nonneg_right (by linarith) two_pos.le).not_gt) h.1 h.2

/-- The upper half of a vertical juxtaposition. -/
theorem IsStack.hasPart_upper {K₁ : CubeTangle X Z} {K₂ : CubeTangle Z Y} (h : K₁.IsStack K₂ K) :
    HasPart (fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) K₂ K
      ((fun q => (q.1, q.2.1, q.2.2 / 2)) '' K₁.undotted)
      (((fun q => (q.1, q.2.1, q.2.2 / 2)) '' ·) '' K₁.disks) :=
  hasPart_of_forall (1 / 2 < ·.2.2)
    (fun _ h => div_lt_div_of_pos_right (by linarith [h.2.2.2.2.1]) two_pos)
    (fun _ _ _ _ h => (div_le_div_of_nonneg_right h two_pos.le).not_gt) (h.1.trans (union_comm _ _))
      (h.2.trans (union_comm _ _))

/-- The left half of the cube. -/
theorem IsHalves.hasPart_left {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂}
    (h : K₁.IsHalves K₂ K) :
    HasPart (fun q => (q.1 / 2, q.2)) K₁ K ((fun q => ((q.1 + 1) / 2, q.2)) '' K₂.undotted)
      (((fun q => ((q.1 + 1) / 2, q.2)) '' ·) '' K₂.disks) :=
  hasPart_of_forall (·.1 < 1 / 2) (fun _ h => div_lt_div_of_pos_right h.2.1 two_pos)
    (fun _ h _ _ _ => (div_le_div_of_nonneg_right (by linarith) two_pos.le).not_gt) h.1 h.2

/-- The right half of the cube. -/
theorem IsHalves.hasPart_right {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂}
    (h : K₁.IsHalves K₂ K) :
    HasPart (fun q => ((q.1 + 1) / 2, q.2)) K₂ K ((fun q => (q.1 / 2, q.2)) '' K₁.undotted)
      (((fun q => (q.1 / 2, q.2)) '' ·) '' K₁.disks) :=
  hasPart_of_forall (1 / 2 < ·.1) (fun _ h => div_lt_div_of_pos_right (by linarith [h.1]) two_pos)
    (fun _ _ h _ _ => (div_le_div_of_nonneg_right h two_pos.le).not_gt) (h.1.trans (union_comm _ _))
      (h.2.trans (union_comm _ _))

end CubeTangle

end Kirby

end
