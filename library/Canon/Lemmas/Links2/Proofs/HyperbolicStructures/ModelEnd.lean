/-
Ends of hyperbolic structures that develop by the model deformation of a cusp.
-/
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspTubeLift
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.CuspFrame
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.DevelopingPair

/-!
# Ends with the model deformation as developing map

The model deformation `Hyperbolic.cuspDev w` of a cusp is the identity for `w = 0`, and for `w ≠ 0`
it covers a deleted neighbourhood of a geodesic.  A structure that develops near a cusp by this
model, after a change of coordinates in the universal covering, has a cusp there for `w = 0` and an
end of generalized Dehn surgery for `w ≠ 0`.

## Main definitions

* `Published2.Links.HyperbolicStructures.IsModelMap`: a change of coordinates after which the
  developing map is the model.
* `Published2.Links.HyperbolicStructures.IsModelEnd`: the end is described by such a change of
  coordinates.

## Main statements

* `Published2.Links.HyperbolicStructures.IsModelEnd.isCuspEnd`
* `Published2.Links.HyperbolicStructures.IsModelEnd.isTubeEnd`
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.HyperbolicStructures

/-- A local homeomorphism followed by which a map is open makes this map open. -/
theorem isOpen_image_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {d : B → C} (hd : IsLocalHomeomorph d) {ψ : A → B} {e : A → C}
    (he : IsOpenMap e) {V : Set A} (hV : IsOpen V) (hψ : ContinuousOn ψ V)
    (h : ∀ x ∈ V, d (ψ x) = e x) : IsOpen (ψ '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨φ, hφx, rfl⟩ := hd (ψ x)
  have hW : IsOpen (V ∩ ψ ⁻¹' φ.source) := hψ.isOpen_inter_preimage hV φ.open_source
  have hsub : e '' (V ∩ ψ ⁻¹' φ.source) ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← h y hy.1]
    exact φ.map_source hy.2
  refine mem_of_superset ((φ.symm.isOpen_image_of_subset_source (he _ hW) hsub).mem_nhds
    ⟨e x, ⟨x, ⟨hx, hφx⟩, rfl⟩, by rw [← h x hx]; exact φ.left_inv hφx⟩) ?_
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y, hy.1, by rw [← h y hy.1]; exact (φ.left_inv hy.2).symm⟩

/-- A map that intertwines a translation and an isometry intertwines their powers. -/
theorem apply_shift_zpow {ψ : UpperHalfSpace → UpperHalfSpace} {c : ℝ} {u : ℂ}
    {m : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : ∀ p, c < p.t → ψ (shift u p) = m (ψ p)) (i : ℤ)
    {p : UpperHalfSpace} (hp : c < p.t) : ψ (shift (i * u) p) = (m ^ i) (ψ p) := by
  induction i with
  | zero =>
    rw [Int.cast_zero, zero_mul, zpow_zero]
    exact congrArg ψ (UpperHalfSpace.ext (add_zero _) rfl)
  | succ i ih =>
    have e : shift (((i : ℤ) + 1 : ℤ) * u) p = shift u (shift ((i : ℤ) * u) p) :=
      UpperHalfSpace.ext (by simp only [shift, mk_z]; push_cast; ring) rfl
    rw [e, h (shift ((i : ℤ) * u) p) hp, ih, add_comm, zpow_one_add, IsometryEquiv.mul_apply]
  | pred i ih =>
    have e : shift ((-(i : ℤ) : ℤ) * u) p = shift u (shift ((-(i : ℤ) - 1 : ℤ) * u) p) :=
      UpperHalfSpace.ext (by simp only [shift, mk_z]; push_cast; ring) rfl
    refine m.injective ?_
    rw [← h (shift ((-(i : ℤ) - 1 : ℤ) * u) p) hp, ← e, ih, ← IsometryEquiv.mul_apply,
      ← zpow_one_add, add_sub_cancel]

/-! ### The depth of a developed point -/

/-- The reciprocal of the height of a point before the model deformation, as a function of the
developed point. It vanishes on the axis of the deformation. -/
def depth (w : ℂ) (p : UpperHalfSpace) : ℝ := ‖w * p.z + 1‖ / p.t

/-- The depth depends continuously on the point. -/
theorem continuous_depth (w : ℂ) : Continuous (depth w) := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  exact ((hz.const_mul w).add continuous_const).norm.div ht fun p => p.t_pos.ne'

/-- The depth of a developed point is the reciprocal of its height. -/
theorem depth_cuspDev (w : ℂ) (p : UpperHalfSpace) : depth w (cuspDev w p) = 1 / p.t := by
  rw [depth, cuspDev_t_eq, ← div_div, div_self (norm_ne_zero_iff.2 (mul_cuspDev_z_add_one_ne w p))]

/-- The holonomy of the model keeps the depth. -/
theorem depth_cuspHolMatrix_smul (w x : ℂ) (p : UpperHalfSpace) :
    depth w (cuspHolMatrix w x • p) = depth w p := by
  have hz : w * (cuspHolMatrix w x • p).z + 1 = Complex.exp (w * x) * (w * p.z + 1) := by
    rw [cuspHolMatrix, affineMatrix_smul_z]
    linear_combination mul_expSlope (w * x)
  rw [depth, hz, cuspHolMatrix, affineMatrix_smul_t, norm_mul, Complex.norm_exp, depth,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The depth of the developed point depends continuously on the point. -/
theorem continuous_depth_dev (P : DevelopingPair S.homeomorph) (k : SL(2, ℂ)) (w : ℂ) :
    Continuous fun q => depth w (k⁻¹ • P.dev q) :=
  (continuous_depth w).comp ((moebius k⁻¹).continuous.comp P.continuous_dev)

/-! ### Changes of coordinates -/

/-- After the change of coordinates `ψ`, defined above the height `c`, the structure `P` develops by
the model deformation with parameter `w`, in the coordinate `k`, and `m` and `l` are the
translations by `u` and `v`. -/
structure IsModelMap (P : DevelopingPair S.homeomorph) (m l : S.Γ) (k : SL(2, ℂ)) (w : ℂ) (c : ℝ)
    (u v : ℂ) (ψ : UpperHalfSpace → UpperHalfSpace) : Prop where
  pos : 0 < c
  continuousOn : ContinuousOn ψ {p | c < p.t}
  dev_apply : ∀ p, c < p.t → P.dev (ψ p) = k • cuspDev w p
  apply_fst : ∀ p, c < p.t → ψ (shift u p) = (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)
  apply_snd : ∀ p, c < p.t → ψ (shift v p) = (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)

section

variable {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g k : SL(2, ℂ)} {w : ℂ} {c : ℝ} {u v : ℂ}
  {ψ : UpperHalfSpace → UpperHalfSpace}

/-- The image of the points above a height is invariant under an isometry that the change of
coordinates turns into a translation. -/
theorem apply_mem_image_iff {t : ℝ} (ht : c ≤ t) {γ : S.Γ} {x : ℂ} (hγ : ∀ p, c < p.t →
    ψ (shift x p) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) (p : UpperHalfSpace) :
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ ψ '' {p | t < p.t} ↔ p ∈ ψ '' {p | t < p.t} := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    refine ⟨shift (-x) q, hq, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).injective ?_⟩
    rw [← hγ (shift (-x) q) (ht.trans_lt hq), ← hqp]
    exact congrArg ψ (UpperHalfSpace.ext (neg_add_cancel_right _ _) rfl)
  · rintro ⟨q, hq, rfl⟩
    exact ⟨shift x q, hq, hγ q (ht.trans_lt hq)⟩

namespace IsModelMap

variable (h : IsModelMap P m l k w c u v ψ)

include h

/-- The map intertwines the translations and the group of the cusp. -/
theorem apply_shift (i j : ℤ) {p : UpperHalfSpace} (hp : c < p.t) :
    ψ (shift (i * u + j * v) p) =
      ((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p) := by
  have e : shift (i * u + j * v) p = shift (i * u) (shift (j * v) p) :=
    UpperHalfSpace.ext (by simp only [shift, mk_z]; ring) rfl
  rw [e, apply_shift_zpow h.apply_fst i (p := shift (j * v) p) hp,
    apply_shift_zpow h.apply_snd j hp]
  rfl

/-- The map is open. -/
theorem isOpen_image {V : Set UpperHalfSpace} (hV : IsOpen V) (hVc : ∀ p ∈ V, c < p.t) :
    IsOpen (ψ '' V) :=
  isOpen_image_of_comp (isLocalHomeomorph_dev P)
    ((moebius k).toHomeomorph.isOpenMap.comp (isLocalHomeomorph_cuspDev w).isOpenMap) hV
    (h.continuousOn.mono hVc) fun p hp => h.dev_apply p (hVc p hp)

/-- The holonomy of an element that the change of coordinates turns into the translation by `x` is
that of the model. -/
theorem hol_eq {γ : S.Γ} {x : ℂ} (hγ : ∀ p, c < p.t →
    ψ (shift x p) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) :
    P.hol γ = moebius (k * cuspHolMatrix w x * k⁻¹) := by
  have hV : IsOpen {p : UpperHalfSpace | c < p.t} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_coords)
  refine isometryEquiv_eq_of_eqOn
    ((isLocalHomeomorph_dev P).isOpenMap _ (h.isOpen_image hV fun p hp => hp)) ?_ ?_
  · exact ⟨_, _, ⟨UpperHalfSpace.mk 0 (c + 1) (by linarith [h.pos]), lt_add_one c, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [← P.dev_apply]
    show P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) = _
    rw [← hγ p hp, h.dev_apply (shift x p) hp, h.dev_apply p hp, moebius_apply, mul_smul, mul_smul,
      inv_smul_smul]
    exact congrArg (k • ·) (cuspDev_shift w x p)

/-- The depth of the developed point is invariant under the elements that the change of coordinates
turns into translations. -/
theorem depth_dev_apply {γ : S.Γ} {x : ℂ} (hγ : ∀ p, c < p.t →
    ψ (shift x p) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) (q : UpperHalfSpace) :
    depth w (k⁻¹ • P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q)) = depth w (k⁻¹ • P.dev q) := by
  have e : P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) = P.hol γ (P.dev q) := P.dev_apply γ q
  rw [e, h.hol_eq hγ, moebius_apply, mul_smul, mul_smul, inv_smul_smul, depth_cuspHolMatrix_smul]

/-- The depth of the developed point is the reciprocal of the height. -/
theorem depth_dev {p : UpperHalfSpace} (hp : c < p.t) :
    depth w (k⁻¹ • P.dev (ψ p)) = 1 / p.t := by
  rw [h.dev_apply p hp, inv_smul_smul, depth_cuspDev]

end IsModelMap

/-- Near a cusp with coordinate `g` the structure `P` develops by the model deformation with
parameter `w`: the change of coordinates `ψ` maps the points above the height `c`, modulo the
translations by `u` and `v`, onto a neighbourhood of the cusp. -/
structure IsModelEnd (P : DevelopingPair S.homeomorph) (m l : S.Γ) (g k : SL(2, ℂ)) (w : ℂ) (c : ℝ)
    (u v : ℂ) (ψ : UpperHalfSpace → UpperHalfSpace) : Prop extends
    IsModelMap P m l k w c u v ψ where
  linearIndependent : LinearIndependent ℝ ![u, v]
  eq_shift : ∀ p q, c < p.t → c < q.t → ∀ γ : S.Γ,
    ψ p = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ q) → ∃ i j : ℤ, p = shift (i * u + j * v) q
  exists_apply : ∀ t ≥ c, ∃ T, ∀ p, T < p.t →
    ∃ (γ : S.Γ) (q : UpperHalfSpace), t < q.t ∧
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = ψ q

namespace IsModelEnd

variable (h : IsModelEnd P m l g k w c u v ψ)

include h

/-- Only the group of the cusp does not move the image off itself. -/
theorem exists_eq_zpow {γ : S.Γ} {p q : UpperHalfSpace} (hp : c < p.t) (hq : c < q.t)
    (hγ : ψ p = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ q)) : ∃ i j : ℤ, γ = m ^ i * l ^ j := by
  obtain ⟨i, j, rfl⟩ := h.eq_shift p q hp hq γ hγ
  refine ⟨i, j, ?_⟩
  rw [h.apply_shift i j hq] at hγ
  have h1 := S.free _ (γ⁻¹ * (m ^ i * l ^ j)).2 (ψ q) (by
    show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ (((m ^ i * l ^ j : S.Γ) :
      UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ q)) = _
    rw [hγ, IsometryEquiv.inv_apply_self])
  exact inv_mul_eq_one.1 (Subtype.ext h1)

variable {a b : ℂ} (hg : IsCuspFrame m l g a b)

include hg

/-- The map is injective. -/
theorem injOn : InjOn ψ {p | c < p.t} := by
  intro p hp q hq hpq
  obtain ⟨i, j, rfl⟩ := h.eq_shift p q hp hq 1 hpq
  have hij : ¬ (i ≠ 0 ∨ j ≠ 0) := fun hne =>
    zpow_mul_zpow_apply_ne hg.apply_fst hg.apply_snd hg.linearIndependent hne (ψ q)
      ((h.apply_shift i j hq).symm.trans hpq)
  push Not at hij
  rw [hij.1, hij.2]
  exact UpperHalfSpace.ext (by simp [shift]) rfl

/-- The image of the points above a height contains the points above some height about the cusp. -/
theorem exists_forall_mem_image {t : ℝ} (ht : c ≤ t) :
    ∃ T, ∀ p, T < p.t → g • p ∈ ψ '' {p | t < p.t} := by
  obtain ⟨T, hT⟩ := h.exists_apply t ht
  refine ⟨max 0 T, fun p hp => hg.smul_mem_of_forall_exists
    (h.isOpen_image (isOpen_lt continuous_const (continuous_snd.comp continuous_coords))
      fun p hp => ht.trans_lt hp) (apply_mem_image_iff ht h.apply_fst)
    (apply_mem_image_iff ht h.apply_snd) ?_ (le_max_left 0 T) (fun p hp => ?_) hp⟩
  · rintro γ _ ⟨q, hq, rfl⟩ ⟨p, hp, hpq⟩
    exact h.exists_eq_zpow (ht.trans_lt hp) (ht.trans_lt hq) hpq
  · obtain ⟨γ, q, hq, hqp⟩ := hT p ((le_max_right 0 T).trans_lt hp)
    exact ⟨γ, q, hq, hqp.symm⟩

/-- High points are mapped deep into the horoballs about the cusp. -/
theorem exists_forall_lt (T : ℝ) : ∃ t ≥ c, ∀ p, t < p.t → T < (g⁻¹ • ψ p).t := by
  have hc := h.pos
  have hset : ∀ s ∈ Ioc 0 (1 / c), {q ∈ ψ '' {p | c < p.t} | depth w (k⁻¹ • P.dev q) < s} =
      ψ '' {p | 1 / s < p.t} := fun s hs => by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hps⟩
      rw [h.depth_dev hp] at hps
      exact ⟨p, (one_div_lt hs.1 p.t_pos).2 hps, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : c < p.t := ((le_one_div hc hs.1).2 hs.2).trans_lt hp
      exact ⟨⟨p, hp', rfl⟩, by rw [h.depth_dev hp']; exact (one_div_lt hs.1 p.t_pos).1 hp⟩
  have hle : ∀ s ∈ Ioc 0 (1 / c), c ≤ 1 / s := fun s hs => (le_one_div hc hs.1).2 hs.2
  have hconn : ∀ s ∈ Ioc 0 (1 / c),
      IsPreconnected {q ∈ ψ '' {p | c < p.t} | depth w (k⁻¹ • P.dev q) < s} := fun s hs => by
    rw [hset s hs]
    refine IsPreconnected.image ?_ _ (h.continuousOn.mono fun p hp => (hle s hs).trans_lt hp)
    have := isPreconnected_image_smul_setOf_lt_t 1 (one_div_pos.2 hs.1).le
    simpa using this
  have hdeep : ∀ s ∈ Ioc 0 (1 / c), ∃ T, ∀ p, T < p.t →
      g • p ∈ ψ '' {p | c < p.t} ∧ depth w (k⁻¹ • P.dev (g • p)) < s := fun s hs => by
    obtain ⟨T, hT⟩ := h.exists_forall_mem_image hg (hle s hs)
    exact ⟨T, fun p hp => (hset s hs).superset (hT p hp)⟩
  obtain ⟨s, hs, hsT⟩ := hg.exists_forall_lt_inv_smul_t (continuous_depth_dev P k w)
    (h.depth_dev_apply h.apply_fst) (h.depth_dev_apply h.apply_snd) (by
      rintro _ ⟨p, hp, rfl⟩
      exact (one_div_pos.2 p.t_pos).trans_eq (h.depth_dev hp).symm) (one_div_pos.2 hc) hconn hdeep T
  refine ⟨1 / s, hle s hs, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := (hset s hs).superset (mem_image_of_mem ψ hp)
  exact hsT _ h1 h2

/-- A neighbourhood of the cusp between two horoballs. -/
theorem exists_horoball_subset : ∃ (g₂ : SL(2, ℂ)) (t : ℝ), c ≤ t ∧
    horoball g₂ ⊆ ψ '' {p | t < p.t} ∧ ψ '' {p | t < p.t} ⊆ horoball g := by
  obtain ⟨t, ht, ht1⟩ := h.exists_forall_lt hg 1
  obtain ⟨T, hT⟩ := h.exists_forall_mem_image hg ht
  refine ⟨g * dilationMatrix (max T 1) (by positivity), t, ht, ?_, ?_⟩
  · rw [horoball_mul_dilationMatrix]
    rintro _ ⟨p, hp, rfl⟩
    exact hT p ((le_max_left _ _).trans_lt hp)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ht1 p hp, smul_inv_smul g _⟩

omit hg in
/-- The group of the cusp keeps the neighbourhood. -/
theorem image_image_eq {t : ℝ} (ht : c ≤ t) :
    (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' (ψ '' {p | t < p.t}) = ψ '' {p | t < p.t} ∧
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' (ψ '' {p | t < p.t}) = ψ '' {p | t < p.t} := by
  have key : ∀ {γ : S.Γ} {N : Set UpperHalfSpace},
      (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N ↔ p ∈ N) →
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N := fun {γ N} hN => by
    ext q
    obtain ⟨p, rfl⟩ := (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).surjective q
    rw [(γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).injective.mem_set_image, hN]
  exact ⟨key (apply_mem_image_iff ht h.apply_fst), key (apply_mem_image_iff ht h.apply_snd)⟩

/-- The end is a cusp if the parameter of the model is zero. -/
theorem isCuspEnd (hw : w = 0) : P.IsCuspEnd m l := by
  subst hw
  obtain ⟨g₂, t, ht, h2, h1⟩ := h.exists_horoball_subset hg
  have ht0 : 0 < t := h.pos.trans_le ht
  have hdev : ∀ p ∈ {p : UpperHalfSpace | t < p.t}, P.dev (ψ p) = k • p := fun p hp => by
    rw [h.dev_apply p (ht.trans_lt hp), cuspDev_zero]
  refine ⟨g, g₂, k * dilationMatrix t ht0, ψ '' {p | t < p.t}, h2, h1, (h.image_image_eq ht).1,
    (h.image_image_eq ht).2, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hdev p hp, hdev q hq] at hpq
    rw [smul_left_cancel k hpq]
  · rw [image_image, image_congr hdev, horoball_mul_dilationMatrix]

/-- The end covers a deleted tube if the parameter of the model is not zero. -/
theorem isTubeEnd (hw : w ≠ 0) : P.IsTubeEnd m l (w * u) (w * v) := by
  obtain ⟨g₂, t, ht, h2, h1⟩ := h.exists_horoball_subset hg
  have ht0 : 0 < t := h.pos.trans_le ht
  set A : Set UpperHalfSpace := {p | t < p.t} with hA
  have hAc : ∀ p ∈ A, c < p.t := fun p hp => ht.trans_lt hp
  have hAo : IsOpen A := isOpen_lt continuous_const (continuous_snd.comp continuous_coords)
  let φ : OpenPartialHomeomorph UpperHalfSpace UpperHalfSpace :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      (((h.injOn hg).mono hAc).toPartialEquiv ψ A) (h.continuousOn.mono hAc)
      (fun V hV => by
        have hV' := h.isOpen_image (hAo.isOpenEmbedding_subtypeVal.isOpenMap V hV) (by
          rintro _ ⟨x, -, rfl⟩
          exact hAc x x.2)
        exact (congrArg IsOpen (image_image ψ Subtype.val V)).mp hV') hAo
  have hφ : ∀ p ∈ A, φ.symm (ψ p) = p := fun p hp => φ.left_inv hp
  have hφA : ∀ q ∈ ψ '' A, φ.symm q ∈ A ∧ ψ (φ.symm q) = q := fun q hq =>
    ⟨φ.map_target hq, φ.right_inv hq⟩
  have hdev : ∀ q ∈ ψ '' A, P.dev q = k • cuspDev w (φ.symm q) := fun q hq => by
    rw [← h.dev_apply _ (hAc _ (hφA q hq).1), (hφA q hq).2]
  have himage : P.dev '' (ψ '' A) = (fun p => k • p) '' (cuspDev w '' A) := by
    rw [image_image, image_image]
    exact image_congr fun p hp => h.dev_apply p (hAc p hp)
  have haxial : ∀ {γ : S.Γ} {x : ℂ}, P.hol γ = moebius (k * cuspHolMatrix w x * k⁻¹) → ∀ p,
      P.hol γ ((k * affineMatrix 0 (-1 / w)) • p) =
        (k * affineMatrix 0 (-1 / w)) • UpperHalfSpace.axial (w * x) p := fun {γ x} hγ p => by
    rw [hγ, axial_eq_affineMatrix_smul, moebius_apply, ← mul_smul, ← mul_smul]
    congr 1
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [cuspHolMatrix_mul_affineMatrix hw]
  refine ⟨g, g₂, k * affineMatrix 0 (-1 / w), Real.arsinh (1 / (‖w‖ * t)), ψ '' A,
    fun q => cuspTubeLog w (φ.symm q), h2, h1, (h.image_image_eq ht).1, (h.image_image_eq ht).2,
    ?_, ?_, fun p => ⟨haxial (h.hol_eq h.apply_fst) p, haxial (h.hol_eq h.apply_snd) p⟩, ?_, ?_, ?_⟩
  · rw [himage, image_cuspDev_setOf_lt_t_eq_thickening_diff hw ht0]
    ext x
    obtain ⟨q, rfl⟩ : ∃ q, k • q = x := ⟨_, smul_inv_smul k x⟩
    rw [(MulAction.injective k).mem_set_image, Set.mem_sdiff, Set.mem_sdiff,
      mem_thickening_smul_setOf_z_eq_zero_iff, mem_thickening_smul_setOf_z_eq_zero_iff,
      mul_inv_rev, mul_smul, inv_smul_smul]
    refine and_congr Iff.rfl (not_congr ?_)
    simp only [mul_smul]
    rw [← image_image (fun p => k • p) (fun p => affineMatrix 0 (-1 / w) • p),
      (MulAction.injective k).mem_set_image]
  · have hcomp : ((ψ '' A).domRestrict P.dev) =
        (moebius k).toHomeomorph ∘ A.domRestrict (cuspDev w) ∘ φ.toHomeomorphSourceTarget.symm :=
      funext fun x => hdev x x.2
    rw [hcomp, himage]
    have h1 := ((isCoveringMapOn_domRestrict_cuspDev_image hw t).comp_homeomorph
      φ.toHomeomorphSourceTarget.symm).homeomorph_comp (moebius k).toHomeomorph
    rwa [← Homeomorph.image_eq_preimage_symm] at h1
  · exact (continuous_cuspTubeLog hw).comp_continuousOn φ.continuousOn_symm
  · intro q hq
    rw [hdev q hq, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_cuspDev_z hw]
  · rintro _ ⟨p, hp, rfl⟩
    simp only [← h.apply_fst p (hAc p hp), ← h.apply_snd p (hAc p hp), hφ p hp,
      hφ (shift u p) hp, hφ (shift v p) hp]
    exact ⟨cuspTubeLog_mk_add w u p, cuspTubeLog_mk_add w v p⟩

end IsModelEnd

end

end Published2.Links.HyperbolicStructures

end
