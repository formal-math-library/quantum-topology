/-
The complement of two sets separated by a hyperplane: its fundamental group is a free product.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Complements of two sets separated by a hyperplane

Let `A` and `B` be subsets of a real normed space `E` that lie on the two sides of a hyperplane
`φ = c`, with a margin: `φ ≤ c - ε` on `A` and `c + ε ≤ φ` on `B`.  If the complements of `A` and
of `B` are path-connected, then so is the complement of `A ∪ B`, and its fundamental group is the
free product of the fundamental groups of the complements of `A` and of `B`
(`SeparatedComplement.nonempty_mulEquiv_coprod`).

The complement of `A ∪ B` is the union of the part `U` below the level `c + ε` and the part `V`
above the level `c - ε`; their intersection is a slab, which is convex.  The part `U` is the open
half-space `φ < c + ε` without `A`, and it is homeomorphic to the complement of `A` by a
homeomorphism that squeezes the region `c - ε ≤ φ` into the slab along a vector `e` with
`φ e = 1` (`SeparatedComplement.complHomeomorph`).  The theorem of Seifert and van Kampen for a
simply connected intersection (`FundamentalGroup.exists_coprod_mulEquiv_of_isOpen_union`) gives
the free product.
-/

open Set

/-- A homeomorphism induces an isomorphism of the fundamental groups at corresponding base
points. -/
theorem FundamentalGroup.nonempty_mulEquiv_apply_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (e x)) :=
  ⟨MulEquiv.ofBijective (FundamentalGroup.map (e : C(X, Y)) x)
    (FundamentalGroup.map_homeomorph_bijective e x)⟩

namespace SeparatedComplement

/-! ### Squeezing a half-line into an interval -/

/-- The increasing map of the real line onto the open half-line below `c₁` that is the identity
up to `c₀` and sends `c₀ + u`, `u ≥ 0`, to `c₀ + (c₁ - c₀) u / (c₁ - c₀ + u)`. -/
noncomputable def squeeze (c₀ c₁ s : ℝ) : ℝ :=
  min s c₀ + (c₁ - c₀) * max (s - c₀) 0 / (c₁ - c₀ + max (s - c₀) 0)

/-- The inverse of `squeeze c₀ c₁` on the half-line below `c₁`: the identity up to `c₀`, and
`c₀ + w ↦ c₀ + (c₁ - c₀) w / (c₁ - c₀ - w)` for `0 ≤ w < c₁ - c₀`. -/
noncomputable def unsqueeze (c₀ c₁ r : ℝ) : ℝ :=
  min r c₀ + (c₁ - c₀) * max (r - c₀) 0 / (c₁ - c₀ - max (r - c₀) 0)

variable {c₀ c₁ s r : ℝ}

/-- Squeezing does not move the points up to `c₀`. -/
theorem squeeze_of_le (h : s ≤ c₀) : squeeze c₀ c₁ s = s := by
  unfold squeeze
  rw [min_eq_left h, max_eq_right (sub_nonpos.2 h)]
  simp

/-- The inverse of squeezing does not move the points up to `c₀`. -/
theorem unsqueeze_of_le (h : r ≤ c₀) : unsqueeze c₀ c₁ r = r := by
  unfold unsqueeze
  rw [min_eq_left h, max_eq_right (sub_nonpos.2 h)]
  simp

/-- The formula for squeezing above `c₀`. -/
theorem squeeze_of_ge (h : c₀ ≤ s) :
    squeeze c₀ c₁ s = c₀ + (c₁ - c₀) * (s - c₀) / (c₁ - c₀ + (s - c₀)) := by
  unfold squeeze
  rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]

/-- The formula for the inverse of squeezing above `c₀`. -/
theorem unsqueeze_of_ge (h : c₀ ≤ r) :
    unsqueeze c₀ c₁ r = c₀ + (c₁ - c₀) * (r - c₀) / (c₁ - c₀ - (r - c₀)) := by
  unfold unsqueeze
  rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]

/-- Squeezed points lie below `c₁`. -/
theorem squeeze_lt (hc : c₀ < c₁) (s : ℝ) : squeeze c₀ c₁ s < c₁ := by
  rcases le_total s c₀ with h | h
  · rw [squeeze_of_le h]
    linarith
  · rw [squeeze_of_ge h]
    have hu : 0 ≤ s - c₀ := sub_nonneg.2 h
    have hd : 0 < c₁ - c₀ + (s - c₀) := by linarith
    have : (c₁ - c₀) * (s - c₀) / (c₁ - c₀ + (s - c₀)) < c₁ - c₀ := by
      rw [div_lt_iff₀ hd]
      nlinarith
    linarith

/-- Squeezing keeps the points from `c₀` on above `c₀`. -/
theorem le_squeeze_of_ge (hc : c₀ < c₁) (h : c₀ ≤ s) : c₀ ≤ squeeze c₀ c₁ s := by
  rw [squeeze_of_ge h]
  have hu : 0 ≤ s - c₀ := sub_nonneg.2 h
  have : 0 ≤ (c₁ - c₀) * (s - c₀) / (c₁ - c₀ + (s - c₀)) :=
    div_nonneg (mul_nonneg (by linarith) hu) (by linarith)
  linarith

/-- Squeezing and then applying the inverse formula gives the point back. -/
theorem unsqueeze_squeeze (hc : c₀ < c₁) (s : ℝ) : unsqueeze c₀ c₁ (squeeze c₀ c₁ s) = s := by
  rcases le_total s c₀ with h | h
  · rw [squeeze_of_le h, unsqueeze_of_le h]
  · have hu : 0 ≤ s - c₀ := sub_nonneg.2 h
    have hd : c₁ - c₀ + (s - c₀) ≠ 0 := by
      have : 0 < c₁ - c₀ + (s - c₀) := by linarith
      exact this.ne'
    have he : c₁ - c₀ ≠ 0 := by
      have : 0 < c₁ - c₀ := by linarith
      exact this.ne'
    rw [unsqueeze_of_ge (le_squeeze_of_ge hc h), squeeze_of_ge h]
    have h2 : c₁ - c₀ - (c₀ + (c₁ - c₀) * (s - c₀) / (c₁ - c₀ + (s - c₀)) - c₀) =
        (c₁ - c₀) ^ 2 / (c₁ - c₀ + (s - c₀)) := by
      field_simp
      ring
    rw [h2]
    field_simp
    ring

/-- Applying the inverse formula to a point below `c₁` and then squeezing gives the point
back. -/
theorem squeeze_unsqueeze (hc : c₀ < c₁) (hr : r < c₁) :
    squeeze c₀ c₁ (unsqueeze c₀ c₁ r) = r := by
  rcases le_total r c₀ with h | h
  · rw [unsqueeze_of_le h, squeeze_of_le h]
  · have hw : 0 ≤ r - c₀ := sub_nonneg.2 h
    have hw' : 0 < c₁ - c₀ - (r - c₀) := by linarith
    have he : c₁ - c₀ ≠ 0 := by
      have : 0 < c₁ - c₀ := by linarith
      exact this.ne'
    have hge : c₀ ≤ unsqueeze c₀ c₁ r := by
      rw [unsqueeze_of_ge h]
      have := div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c₁ - c₀) hw) hw'.le
      linarith
    rw [squeeze_of_ge hge, unsqueeze_of_ge h]
    have h2 : c₁ - c₀ + (c₀ + (c₁ - c₀) * (r - c₀) / (c₁ - c₀ - (r - c₀)) - c₀) =
        (c₁ - c₀) ^ 2 / (c₁ - c₀ - (r - c₀)) := by
      field_simp
      ring
    rw [h2]
    field_simp
    ring

/-- Squeezing after a continuous function is continuous. -/
theorem continuous_squeeze_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (hc : c₀ < c₁) : Continuous fun x => squeeze c₀ c₁ (f x) := by
  unfold squeeze
  refine (hf.min continuous_const).add (Continuous.div (continuous_const.mul
    ((hf.sub continuous_const).max continuous_const))
    (continuous_const.add ((hf.sub continuous_const).max continuous_const)) fun x => ?_)
  have : 0 ≤ max (f x - c₀) 0 := le_max_right _ _
  have : 0 < c₁ - c₀ + max (f x - c₀) 0 := by linarith
  exact this.ne'

/-- The inverse formula of squeezing after a continuous function with values below `c₁` is
continuous. -/
theorem continuous_unsqueeze_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hc : c₀ < c₁) (h : ∀ x, f x < c₁) :
    Continuous fun x => unsqueeze c₀ c₁ (f x) := by
  unfold unsqueeze
  refine (hf.min continuous_const).add (Continuous.div (continuous_const.mul
    ((hf.sub continuous_const).max continuous_const))
    (continuous_const.sub ((hf.sub continuous_const).max continuous_const)) fun x => ?_)
  have : max (f x - c₀) 0 < c₁ - c₀ := max_lt (by linarith [h x]) (by linarith)
  have : 0 < c₁ - c₀ - max (f x - c₀) 0 := by linarith
  exact this.ne'

/-! ### Squeezing a normed space into a half-space -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E →L[ℝ] ℝ) (e : E)

/-- The map of `E` onto the open half-space `φ < c₁` that moves every point along the vector `e`
so that its level `φ` is squeezed; it is the identity on the half-space `φ ≤ c₀`. -/
noncomputable def push (c₀ c₁ : ℝ) (x : E) : E := x + (squeeze c₀ c₁ (φ x) - φ x) • e

/-- The inverse of `push` on the half-space `φ < c₁`. -/
noncomputable def pull (c₀ c₁ : ℝ) (x : E) : E := x + (unsqueeze c₀ c₁ (φ x) - φ x) • e

variable {φ e}

/-- The level of a pushed point is the squeezed level. -/
theorem apply_push (he : φ e = 1) (x : E) : φ (push φ e c₀ c₁ x) = squeeze c₀ c₁ (φ x) := by
  simp [push, he]

/-- The level of a pulled point is given by the inverse formula of squeezing. -/
theorem apply_pull (he : φ e = 1) (x : E) : φ (pull φ e c₀ c₁ x) = unsqueeze c₀ c₁ (φ x) := by
  simp [pull, he]

/-- Pushing and then pulling gives the point back. -/
theorem pull_push (he : φ e = 1) (hc : c₀ < c₁) (x : E) :
    pull φ e c₀ c₁ (push φ e c₀ c₁ x) = x := by
  have h := apply_push (c₀ := c₀) (c₁ := c₁) he x
  unfold pull
  rw [h, unsqueeze_squeeze hc]
  unfold push
  rw [add_assoc, ← add_smul]
  simp

/-- Pulling a point of the half-space `φ < c₁` and then pushing gives the point back. -/
theorem push_pull (he : φ e = 1) (hc : c₀ < c₁) {x : E} (hx : φ x < c₁) :
    push φ e c₀ c₁ (pull φ e c₀ c₁ x) = x := by
  have h := apply_pull (c₀ := c₀) (c₁ := c₁) he x
  unfold push
  rw [h, squeeze_unsqueeze hc hx]
  unfold pull
  rw [add_assoc, ← add_smul]
  simp

/-- Pushing does not move the points of the half-space `φ ≤ c₀`. -/
theorem push_of_le {x : E} (h : φ x ≤ c₀) : push φ e c₀ c₁ x = x := by
  simp [push, squeeze_of_le h]

/-- Pulling does not move the points of the half-space `φ ≤ c₀`. -/
theorem pull_of_le {x : E} (h : φ x ≤ c₀) : pull φ e c₀ c₁ x = x := by
  simp [pull, unsqueeze_of_le h]

/-- For a set `A` in the half-space `φ ≤ c₀` and a level `c₁ > c₀`, the complement of `A` is
homeomorphic to the open half-space `φ < c₁` without `A`: the region `c₀ ≤ φ` is squeezed into
the slab `c₀ ≤ φ < c₁` along a vector `e` with `φ e = 1`. -/
noncomputable def complHomeomorph (he : φ e = 1) (hc : c₀ < c₁) {A : Set E}
    (hA : ∀ a ∈ A, φ a ≤ c₀) : ↥(Aᶜ) ≃ₜ ↥({x | φ x < c₁} \ A) where
  toFun y := ⟨push φ e c₀ c₁ y, by
    refine ⟨?_, fun h => y.2 ?_⟩
    · rw [mem_ofPred_eq, apply_push he]
      exact squeeze_lt hc _
    · have h1 := pull_push (c₀ := c₀) (c₁ := c₁) he hc (y : E)
      rw [pull_of_le (hA _ h)] at h1
      rw [← h1]
      exact h⟩
  invFun z := ⟨pull φ e c₀ c₁ z, fun h => z.2.2 (by
    have h1 := push_pull (c₀ := c₀) he hc z.2.1
    rw [push_of_le (hA _ h)] at h1
    rw [← h1]
    exact h)⟩
  left_inv y := Subtype.ext (pull_push he hc y.1)
  right_inv z := Subtype.ext (push_pull he hc z.2.1)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.add (((continuous_squeeze_comp
      (φ.continuous.comp continuous_subtype_val) hc).sub
      (φ.continuous.comp continuous_subtype_val)).smul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.add (((continuous_unsqueeze_comp
      (φ.continuous.comp continuous_subtype_val) hc fun z => z.2.1).sub
      (φ.continuous.comp continuous_subtype_val)).smul continuous_const)

/-- The points of the complement of a set `C` that lie in a set `P`, as a subspace of that
complement, form the same space as `P` without `A`, if `A` is the part of `C` in `P`. -/
def inclHomeomorph {A C P : Set E} (hAC : A ⊆ C) (hC : ∀ x ∈ C, x ∈ P → x ∈ A) :
    ↥{x : ↥(Cᶜ) | (x : E) ∈ P} ≃ₜ ↥(P \ A) where
  toFun x := ⟨x.1.1, x.2, fun h => x.1.2 (hAC h)⟩
  invFun z := ⟨⟨z.1, fun h => z.2.2 (hC _ h z.2.1)⟩, z.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-! ### The free product -/

open FundamentalGroup in
/-- **The group of the complement of two sets separated by a hyperplane.**  Let `A` and `B` be
subsets of a real normed space with `φ ≤ c - ε` on `A` and `c + ε ≤ φ` on `B`, for a continuous
linear functional `φ` with `φ e = 1` and some `ε > 0`.  If the complements of `A` and of `B` are
path-connected, then the complement of `A ∪ B` is path-connected, and its fundamental group at
any base point is isomorphic to the free product of the fundamental groups of the complements of
`A` and of `B`, at any base points. -/
theorem nonempty_mulEquiv_coprod {A B : Set E} (he : φ e = 1) {c ε : ℝ} (hε : 0 < ε)
    (hA : ∀ a ∈ A, φ a ≤ c - ε) (hB : ∀ b ∈ B, c + ε ≤ φ b) (hAc : IsPathConnected Aᶜ)
    (hBc : IsPathConnected Bᶜ) :
    IsPathConnected (A ∪ B)ᶜ ∧ ∀ (x : ↥(A ∪ B)ᶜ) (a : ↥Aᶜ) (b : ↥Bᶜ),
      Nonempty (FundamentalGroup ↥(A ∪ B)ᶜ x ≃*
        Monoid.Coprod (FundamentalGroup ↥Aᶜ a) (FundamentalGroup ↥Bᶜ b)) := by
  have : PathConnectedSpace ↥Aᶜ := isPathConnected_iff_pathConnectedSpace.1 hAc
  have : PathConnectedSpace ↥Bᶜ := isPathConnected_iff_pathConnectedSpace.1 hBc
  -- the two half-spaces and the two parts of the complement
  set P : Set E := {y | φ y < c + ε} with hP
  set Q : Set E := {y | (-φ) y < -c + ε} with hQ
  have hPo : IsOpen P := isOpen_lt φ.continuous continuous_const
  have hQo : IsOpen Q := isOpen_lt (-φ).continuous continuous_const
  set U : Set ↥(A ∪ B)ᶜ := {x | (x : E) ∈ P} with hU
  set V : Set ↥(A ∪ B)ᶜ := {x | (x : E) ∈ Q} with hV
  have hUo : IsOpen U := hPo.preimage continuous_subtype_val
  have hVo : IsOpen V := hQo.preimage continuous_subtype_val
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : φ (x : E) < c + ε
    · exact Or.inl hx
    · refine Or.inr ?_
      show (-φ) (x : E) < -c + ε
      rw [neg_apply]
      linarith
  -- the parts are the complements of `A` and of `B`
  have eU : ↥U ≃ₜ ↥Aᶜ :=
    (inclHomeomorph (A := A) (C := A ∪ B) (P := P) subset_union_left fun x hx hxP => by
      rcases hx with hx | hx
      · exact hx
      · have h1 := hB x hx
        have h2 : φ x < c + ε := hxP
        linarith).trans
      (complHomeomorph he (by linarith : c - ε < c + ε) hA).symm
  have heB : (-φ) (-e) = 1 := by simp [he]
  have eV : ↥V ≃ₜ ↥Bᶜ :=
    (inclHomeomorph (A := B) (C := A ∪ B) (P := Q) subset_union_right fun x hx hxQ => by
      rcases hx with hx | hx
      · have h1 := hA x hx
        have h2 : (-φ) x < -c + ε := hxQ
        rw [neg_apply] at h2
        linarith
      · exact hx).trans
      (complHomeomorph heB (by linarith : -(c + ε) < -c + ε) fun b hb => by
        rw [neg_apply]
        linarith [hB b hb]).symm
  have hUc : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.2
    (eU.symm.surjective.pathConnectedSpace eU.symm.continuous)
  have hVc : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.2
    (eV.symm.surjective.pathConnectedSpace eV.symm.continuous)
  -- the intersection is a slab
  have hslab : Convex ℝ (P ∩ Q) :=
    (convex_halfSpace_lt φ.toLinearMap.isLinear _).inter
      (convex_halfSpace_lt (-φ).toLinearMap.isLinear _)
  have hy₀ : c • e ∈ P ∩ Q := by
    constructor
    · show φ (c • e) < c + ε
      rw [map_smul, he, smul_eq_mul, mul_one]
      linarith
    · show (-φ) (c • e) < -c + ε
      rw [neg_apply, map_smul, he, smul_eq_mul, mul_one]
      linarith
  have hy₀C : c • e ∈ (A ∪ B)ᶜ := by
    rintro (h | h)
    · have h1 := hA _ h
      rw [map_smul, he, smul_eq_mul, mul_one] at h1
      linarith
    · have h1 := hB _ h
      rw [map_smul, he, smul_eq_mul, mul_one] at h1
      linarith
  have : ContractibleSpace ↥(P ∩ Q) := hslab.contractibleSpace ⟨_, hy₀⟩
  let eS : ↥(U ∩ V) ≃ₜ ↥(P ∩ Q) :=
    { toFun := fun x => ⟨x.1.1, x.2.1, x.2.2⟩
      invFun := fun z => ⟨⟨z.1, fun h => by
        rcases h with h | h
        · have h1 := hA _ h
          have h2 : (-φ) z.1 < -c + ε := z.2.2
          rw [neg_apply] at h2
          linarith
        · have h1 := hB _ h
          have h2 : φ z.1 < c + ε := z.2.1
          linarith⟩, z.2.1, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  have : SimplyConnectedSpace ↥(U ∩ V) := eS.toHomotopyEquiv.simplyConnectedSpace
  have hUVc : IsPathConnected (U ∩ V) := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  -- the base point in the slab
  set x₀ : ↥(A ∪ B)ᶜ := ⟨c • e, hy₀C⟩ with hx₀
  have hx₀U : x₀ ∈ U := hy₀.1
  have hx₀V : x₀ ∈ V := hy₀.2
  have hXc : IsPathConnected (univ : Set ↥(A ∪ B)ᶜ) := by
    rw [← hUV]
    exact hUc.union hVc ⟨x₀, hx₀U, hx₀V⟩
  have hX : PathConnectedSpace ↥(A ∪ B)ᶜ := pathConnectedSpace_iff_univ.2 hXc
  refine ⟨isPathConnected_iff_pathConnectedSpace.2 hX, fun x a b => ?_⟩
  obtain ⟨e₀, -, -⟩ := exists_coprod_mulEquiv_of_isOpen_union hUo hVo hUV hUc hVc hUVc hx₀U hx₀V
    inferInstance
  obtain ⟨e₁'⟩ := nonempty_mulEquiv_apply_homeomorph eU ⟨x₀, hx₀U⟩
  obtain ⟨e₂'⟩ := nonempty_mulEquiv_apply_homeomorph eV ⟨x₀, hx₀V⟩
  have e₁ : FundamentalGroup ↥U ⟨x₀, hx₀U⟩ ≃* FundamentalGroup ↥Aᶜ a :=
    e₁'.trans (fundamentalGroupMulEquivOfPathConnected _ a)
  have e₂ : FundamentalGroup ↥V ⟨x₀, hx₀V⟩ ≃* FundamentalGroup ↥Bᶜ b :=
    e₂'.trans (fundamentalGroupMulEquivOfPathConnected _ b)
  exact ⟨((fundamentalGroupMulEquivOfPathConnected x x₀).trans e₀.symm).trans
    (MulEquiv.coprodCongr e₁ e₂)⟩

end SeparatedComplement
