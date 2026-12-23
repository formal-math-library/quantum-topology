/-
Cutting a closed 3-manifold along a level surface and gluing it again.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Gluing along a level surface

Let `h` be a smooth function on a closed 3-manifold `Y`, and let `Ψ` be a diffeomorphism of the slab
`|h| < d` which preserves `h`.  The closed manifold `N` is obtained from the two open pieces
`h < d` and `-d < h` of `Y` by gluing the point `y` of the second one to the point `Ψ y` of the
first one, for `|h y| < d`.  So the two sides of the level surface `h = 0` are the same in `Y` and
in `N`, and the surface is glued to itself by `Ψ`.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsSlabMap`: the conditions on `Ψ`.
* `FurtherProofs.KuperbergHennings.IsLevelGluing`: the manifold `N` with the maps of the two
  pieces.

## Main results

* `FurtherProofs.KuperbergHennings.IsSlabMap.exists_isLevelGluing`: the manifold `N` exists.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The maps `Ψ` and `Ψ'` of the closed manifold `Y` are inverse diffeomorphisms of the slab
`|h| < d` which preserve the function `h` and the orientation. -/
structure IsSlabMap (Y : BordismB.ClosedOrientedManifold 3) (h : Y.carrier → ℝ) (d : ℝ)
    (Ψ Ψ' : Y.carrier → Y.carrier) : Prop where
  /-- The map preserves `h`. -/
  apply_eq : ∀ y, |h y| < d → h (Ψ y) = h y
  /-- The inverse map preserves `h`. -/
  apply_inv_eq : ∀ y, |h y| < d → h (Ψ' y) = h y
  /-- The maps are inverse to each other. -/
  left_inv : ∀ y, |h y| < d → Ψ' (Ψ y) = y
  /-- The maps are inverse to each other. -/
  right_inv : ∀ y, |h y| < d → Ψ (Ψ' y) = y
  /-- The map is smooth. -/
  contMDiffAt : ∀ y, |h y| < d → ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ y
  /-- The inverse map is smooth. -/
  contMDiffAt_inv : ∀ y, |h y| < d → ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ' y
  /-- The map preserves the orientation. -/
  preservesAt : ∀ y, |h y| < d → Y.orientation.PreservesAt Y.orientation Ψ y

/-- The closed manifold `N` is glued from the pieces `h < d` and `-d < h` of the closed manifold
`Y` along the slab `|h| < d` by the map `Ψ`.  The maps `j₁` and `j₂` are the inclusions of the two
pieces (their values elsewhere play no role), and `k` is the function on `N` which `h` induces. -/
structure IsLevelGluing (Y N : BordismB.ClosedOrientedManifold 3) (h : Y.carrier → ℝ) (d : ℝ)
    (Ψ : Y.carrier → Y.carrier) (j₁ j₂ : Y.carrier → N.carrier) (k : N.carrier → ℝ) : Prop where
  /-- The function on the glued manifold is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k
  /-- The inclusion of the first piece is a local diffeomorphism. -/
  isLocalDiffeomorphAt_fst : ∀ y, h y < d → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j₁ y
  /-- The inclusion of the second piece is a local diffeomorphism. -/
  isLocalDiffeomorphAt_snd : ∀ y, -d < h y → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j₂ y
  /-- The inclusion of the first piece preserves the orientation. -/
  preservesAt_fst : ∀ y, h y < d → Y.orientation.PreservesAt N.orientation j₁ y
  /-- The inclusion of the second piece preserves the orientation. -/
  preservesAt_snd : ∀ y, -d < h y → Y.orientation.PreservesAt N.orientation j₂ y
  /-- The inclusion of the first piece is injective. -/
  injOn_fst : InjOn j₁ {y | h y < d}
  /-- The inclusion of the second piece is injective. -/
  injOn_snd : InjOn j₂ {y | -d < h y}
  /-- The function on the glued manifold is `h` on the first piece. -/
  apply_fst : ∀ y, h y < d → k (j₁ y) = h y
  /-- The function on the glued manifold is `h` on the second piece. -/
  apply_snd : ∀ y, -d < h y → k (j₂ y) = h y
  /-- A point `y` of the second piece is glued to the point `Ψ y` of the first piece. -/
  snd_eq : ∀ y, |h y| < d → j₂ y = j₁ (Ψ y)
  /-- The points at which the function is less than `d` are those of the first piece. -/
  exists_fst : ∀ q, k q < d → ∃ y, h y < d ∧ j₁ y = q
  /-- The points at which the function is greater than `-d` are those of the second piece. -/
  exists_snd : ∀ q, -d < k q → ∃ y, -d < h y ∧ j₂ y = q

variable {Y : BordismB.ClosedOrientedManifold 3} {h : Y.carrier → ℝ} {d : ℝ}
  {Ψ Ψ' : Y.carrier → Y.carrier}

section Retract

variable {V : TopologicalSpace.Opens Y.carrier} {r : Y.carrier → V}

/-- A map onto an open subset which is the identity on it is a local diffeomorphism there. -/
private theorem isLocalDiffeomorphAt_retract (hr : ∀ y ∈ V, (r y : Y.carrier) = y) {y : Y.carrier}
    (hy : y ∈ V) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ r y := by
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := (Subtype.val : V → Y.carrier))
    (w := ⟨y, hy⟩) (Manifold.isLocalDiffeomorph_subtype_val V _) ?_
  rw [show r ∘ Subtype.val = id from funext fun x => Subtype.ext (hr x x.2)]
  exact (Diffeomorph.refl (𝓡 3) V ∞).isLocalDiffeomorph _

/-- A map onto an open subset which is the identity on it preserves the orientation there. -/
private theorem preservesAt_retract (hr : ∀ y ∈ V, (r y : Y.carrier) = y) {y : Y.carrier}
    (hy : y ∈ V) : Y.orientation.PreservesAt (Y.orientation.restrictOpens V) r y := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : V → Y.carrier))
    (w := ⟨y, hy⟩) (Y.orientation.restrictOpens_preserves V _) ?_
    ((isLocalDiffeomorphAt_retract hr hy).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [show r ∘ Subtype.val = id from funext fun x => Subtype.ext (hr x x.2)]
  exact Manifold.Orientation.preservesAt_id _ _

end Retract

/-- The two pieces of a closed manifold can be glued along a slab. -/
theorem IsSlabMap.exists_isLevelGluing (hΨ : IsSlabMap Y h d Ψ Ψ')
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hd : 0 < d) {y₀ : Y.carrier} (hy₀ : h y₀ = 0) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (j₁ j₂ : Y.carrier → N.carrier) (k : N.carrier → ℝ),
      IsLevelGluing Y N h d Ψ j₁ j₂ k := by
  classical
  let V₁ : TopologicalSpace.Opens Y.carrier :=
    ⟨{y | h y < d}, isOpen_lt hh.continuous continuous_const⟩
  let V₂ : TopologicalSpace.Opens Y.carrier :=
    ⟨{y | -d < h y}, isOpen_lt continuous_const hh.continuous⟩
  have hV₁ : ∀ y, y ∈ V₁ ↔ h y < d := fun y => Iff.rfl
  have hV₂ : ∀ y, y ∈ V₂ ↔ -d < h y := fun y => Iff.rfl
  obtain ⟨r₁, hr₁⟩ : ∃ r : Y.carrier → V₁, ∀ y ∈ V₁, (r y : Y.carrier) = y :=
    ⟨fun y => if hy : y ∈ V₁ then ⟨y, hy⟩ else ⟨y₀, by simp [hV₁, hy₀, hd]⟩,
      fun y hy => by simp only [dif_pos hy]⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : Y.carrier → V₂, ∀ y ∈ V₂, (r y : Y.carrier) = y :=
    ⟨fun y => if hy : y ∈ V₂ then ⟨y, hy⟩ else ⟨y₀, by simp [hV₂, hy₀, hd]⟩,
      fun y hy => by simp only [dif_pos hy]⟩
  have hsm₂ : ∀ x : V₂, h x < d → ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x : V₂ => r₁ (Ψ x)) x :=
    fun x hx => by
    have hx' : |h x| < d := abs_lt.2 ⟨x.2, hx⟩
    refine ((isLocalDiffeomorphAt_retract hr₁ ?_).contMDiffAt).comp x
      ((hΨ.contMDiffAt x hx').comp x contMDiff_subtype_val.contMDiffAt)
    rw [hV₁, hΨ.apply_eq x hx']
    exact hx
  have hsm₁ : ∀ x : V₁, -d < h x → ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x : V₁ => r₂ (Ψ' x)) x :=
    fun x hx => by
    have hx' : |h x| < d := abs_lt.2 ⟨hx, x.2⟩
    refine ((isLocalDiffeomorphAt_retract hr₂ ?_).contMDiffAt).comp x
      ((hΨ.contMDiffAt_inv x hx').comp x contMDiff_subtype_val.contMDiffAt)
    rw [hV₂, hΨ.apply_inv_eq x hx']
    exact hx
  have h₁ : ∀ x : V₂, h x < d → (r₁ (Ψ x) : Y.carrier) = Ψ x := fun x hx =>
    hr₁ _ (by rw [hV₁, hΨ.apply_eq x (abs_lt.2 ⟨x.2, hx⟩)]; exact hx)
  have h₂ : ∀ x : V₁, -d < h x → (r₂ (Ψ' x) : Y.carrier) = Ψ' x := fun x hx =>
    hr₂ _ (by rw [hV₂, hΨ.apply_inv_eq x (abs_lt.2 ⟨hx, x.2⟩)]; exact hx)
  let D : Manifold.OpenGluing V₂ V₁ :=
    { U := ⟨{x | h x < d}, isOpen_lt (hh.continuous.comp continuous_subtype_val) continuous_const⟩
      V := ⟨{x | -d < h x}, isOpen_lt continuous_const (hh.continuous.comp continuous_subtype_val)⟩
      σ := fun x => r₁ (Ψ x)
      τ := fun x => r₂ (Ψ' x)
      σ_mem := fun x hx => by
        show -d < h (r₁ (Ψ x))
        rw [h₁ x hx, hΨ.apply_eq x (abs_lt.2 ⟨x.2, hx⟩)]
        exact x.2
      τ_mem := fun x hx => by
        show h (r₂ (Ψ' x)) < d
        rw [h₂ x hx, hΨ.apply_inv_eq x (abs_lt.2 ⟨hx, x.2⟩)]
        exact x.2
      τ_σ := fun x hx => Subtype.ext (by
        have hx' : |h x| < d := abs_lt.2 ⟨x.2, hx⟩
        have h3 := h₂ (r₁ (Ψ x)) (by rw [h₁ x hx, hΨ.apply_eq x hx']; exact x.2)
        rw [h3, h₁ x hx, hΨ.left_inv x hx'])
      σ_τ := fun x hx => Subtype.ext (by
        have hx' : |h x| < d := abs_lt.2 ⟨hx, x.2⟩
        have h3 := h₁ (r₂ (Ψ' x)) (by rw [h₂ x hx, hΨ.apply_inv_eq x hx']; exact x.2)
        rw [h3, h₂ x hx, hΨ.right_inv x hx'])
      continuousOn_σ := fun x hx => (hsm₂ x hx).continuousAt.continuousWithinAt
      continuousOn_τ := fun x hx => (hsm₁ x hx).continuousAt.continuousWithinAt }
  have hD : D.IsSmooth (𝓡 3) ∞ := ⟨hsm₂, hsm₁⟩
  have hD1 : D.IsSmooth (𝓡 3) 1 :=
    ⟨fun x hx => (hsm₂ x hx).of_le (by simp), fun x hx => (hsm₁ x hx).of_le (by simp)⟩
  have := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡 3) 1 D.Space := .of_le (n := ∞) (by simp)
  have hT2 : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ⟨{z | 0 < h z}, {z | h z < 0},
      isOpen_lt continuous_const (hh.continuous.comp continuous_subtype_val),
      isOpen_lt (hh.continuous.comp continuous_subtype_val) continuous_const, ?_, ?_, ?_⟩
    · exact hd.trans_le (not_lt.1 hx)
    · exact (not_lt.1 hy).trans_lt (neg_neg_of_pos hd)
    · intro z hz hzU hz'
      have hz1 : h (r₁ (Ψ z)) < 0 := hz'
      rw [h₁ z hzU, hΨ.apply_eq z (abs_lt.2 ⟨z.2, hzU⟩)] at hz1
      exact lt_asymm hz hz1
  have hcompact : CompactSpace D.Space := by
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' {y | 0 ≤ h y})
      (K₂ := Subtype.val ⁻¹' {y | h y ≤ 0})
      ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2
        (isClosed_le continuous_const hh.continuous).isCompact)
      ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2
        (isClosed_le hh.continuous continuous_const).isCompact) (fun x => ?_) fun x => ?_
    · rw [Subtype.range_coe]
      exact fun y hy => (neg_neg_of_pos hd).trans_le hy
    · rw [Subtype.range_coe]
      exact fun y hy => lt_of_le_of_lt hy hd
    · obtain hx | hx := le_or_gt 0 (h x)
      · exact .inl hx
      · refine .inr ⟨hx.trans hd, ?_⟩
        show h (r₁ (Ψ x)) ≤ 0
        rw [h₁ x (hx.trans hd), hΨ.apply_eq x (abs_lt.2 ⟨x.2, hx.trans hd⟩)]
        exact hx.le
    · obtain hx | hx := le_or_gt (h x) 0
      · exact .inl hx
      · have hx1 : -d < h x := (neg_neg_of_pos hd).trans hx
        refine .inr ⟨hx1, ?_⟩
        show 0 ≤ h (r₂ (Ψ' x))
        rw [h₂ x hx1, hΨ.apply_inv_eq x (abs_lt.2 ⟨hx1, x.2⟩)]
        exact hx.le
  obtain ⟨oS, ho₂, ho₁⟩ := Manifold.OpenGluing.exists_orientation hD1
    (Y.orientation.restrictOpens V₂) (Y.orientation.restrictOpens V₁) fun x hx => by
      have hx' : |h x| < d := abs_lt.2 ⟨x.2, hx⟩
      have hx1 : Ψ x ∈ V₁ := by rw [hV₁, hΨ.apply_eq x hx']; exact hx
      have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : V₂ → Y.carrier) x :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have h4 := (hΨ.contMDiffAt x hx').mdifferentiableAt (by simp)
      exact Manifold.Orientation.PreservesAt.comp (f := Ψ ∘ Subtype.val)
        (preservesAt_retract hr₁ hx1)
        ((hΨ.preservesAt x hx').comp (Y.orientation.restrictOpens_preserves V₂ x) h4 h3)
        ((isLocalDiffeomorphAt_retract hr₁ hx1).mdifferentiableAt (by simp)) (h4.comp x h3)
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := D.Space, orientation := oS }
  have hdesc : ∀ x ∈ D.U, h x = h (D.σ x) := fun x hx => by
    show h x = h (r₁ (Ψ x))
    rw [h₁ x hx, hΨ.apply_eq x (abs_lt.2 ⟨x.2, hx⟩)]
  let k : N.carrier → ℝ := D.desc (fun x => h x) (fun x => h x)
  have hk₁ : ∀ x : V₁, k (D.inr x) = h x := D.desc_inr hdesc
  have hk₂ : ∀ x : V₂, k (D.inl x) = h x := fun x => rfl
  refine ⟨N, fun y => D.inr (r₁ y), fun y => D.inl (r₂ y), k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact Manifold.OpenGluing.contMDiff_desc hD hdesc (hh.comp contMDiff_subtype_val)
      (hh.comp contMDiff_subtype_val)
  · exact fun y hy => (isLocalDiffeomorphAt_retract hr₁ hy).comp _ _
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _)
  · exact fun y hy => (isLocalDiffeomorphAt_retract hr₂ hy).comp _ _
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _)
  · exact fun y hy => (ho₁ _).comp (preservesAt_retract hr₁ hy)
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_retract hr₁ hy).mdifferentiableAt (by simp))
  · exact fun y hy => (ho₂ _).comp (preservesAt_retract hr₂ hy)
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_retract hr₂ hy).mdifferentiableAt (by simp))
  · intro x hx y hy hxy
    rw [← hr₁ x hx, ← hr₁ y hy, D.inr_injective hxy]
  · intro x hx y hy hxy
    rw [← hr₂ x hx, ← hr₂ y hy, D.inl_injective hxy]
  · exact fun y hy => (hk₁ _).trans (congrArg h (hr₁ y hy))
  · exact fun y hy => (hk₂ _).trans (congrArg h (hr₂ y hy))
  · intro y hy
    have hy₂ : y ∈ V₂ := (abs_lt.1 hy).1
    have h3 : r₂ y ∈ D.U := by
      show h (r₂ y) < d
      rw [hr₂ y hy₂]
      exact (abs_lt.1 hy).2
    refine (D.inr_σ h3).symm.trans (congrArg D.inr ?_)
    show r₁ (Ψ (r₂ y)) = r₁ (Ψ y)
    rw [hr₂ y hy₂]
  · intro q hq
    obtain ⟨x | x, rfl⟩ := D.surjective_proj q
    · have hx : h x < d := hq
      exact ⟨Ψ x, by rw [hΨ.apply_eq x (abs_lt.2 ⟨x.2, hx⟩)]; exact hx, D.inr_σ hx⟩
    · exact ⟨x, x.2, congrArg D.inr (Subtype.ext (hr₁ x x.2))⟩
  · intro q hq
    obtain ⟨x | x, rfl⟩ := D.surjective_proj q
    · exact ⟨x, x.2, congrArg D.inl (Subtype.ext (hr₂ x x.2))⟩
    · have hx : -d < h x := by rwa [← hk₁]
      exact ⟨Ψ' x, by rw [hΨ.apply_inv_eq x (abs_lt.2 ⟨hx, x.2⟩)]; exact hx,
        (D.inr_of_mem (y := x) hx).symm⟩

end FurtherProofs.KuperbergHennings
