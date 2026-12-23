/-
The data of a connected sum of a trisection with one of the four-sphere.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Blocks
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Sums of trisections

`HandleCalculus.IsSumData` records the data in the definition of a stabilisation for any two
triples of sets.  The data can be moved by diffeomorphisms and by a reflection of the two balls,
and they matter only up to radius two.

## Main results

* `HandleCalculus.isStabilisation_iff`: stabilisations by sum data.
* `HandleCalculus.IsSumData.map`, `HandleCalculus.IsSumData.mapTarget`: transport.
* `HandleCalculus.IsSumData.exists_diffeomorph`: sums along balls that agree up to radius two.
-/

open Set Function Metric Filter Manifold Module Topology
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

/-- The inversion in the unit sphere of `ℝ⁴`. -/
abbrev inv₄ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  EuclideanGeometry.inversion 0 1

theorem inv₄_eq_smul (x : EuclideanSpace ℝ (Fin 4)) : inv₄ x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [inv₄, EuclideanGeometry.inversion]

theorem norm_inv₄ (x : EuclideanSpace ℝ (Fin 4)) : ‖inv₄ x‖ = 1 / ‖x‖ :=
  BordismB.norm_inversion_zero x

theorem inv₄_ne_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) : inv₄ x ≠ 0 := fun e =>
  hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)

theorem inv₄_inv₄ (x : EuclideanSpace ℝ (Fin 4)) : inv₄ (inv₄ x) = x :=
  EuclideanGeometry.inversion_inversion 0 one_ne_zero x

theorem inv₄_mem_sectorBlock_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) {c : Fin 3} :
    inv₄ x ∈ sectorBlock c ↔ x ∈ sectorBlock c := by
  rw [inv₄_eq_smul]
  exact smul_mem_sectorBlock_iff (inv_pos.2 (pow_pos (norm_pos_iff.2 hx) 2))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]

/-- The triple `T'` is the sum of `T` and `T₀` along the positive chart `φ` and the negative chart
`ψ`, through the maps `j` and `j₀`. -/
structure IsSumData (o : Manifold.Orientation (𝓡 4) M) (oN : Manifold.Orientation (𝓡 4) N)
    (T : Fin 3 → Set M) (T₀ : Fin 3 → Set N) (T' : Fin 3 → Set M)
    (φ : EuclideanSpace ℝ (Fin 4) → M) (ψ : EuclideanSpace ℝ (Fin 4) → N) (j : M → M)
    (j₀ : N → M) : Prop where
  /-- The ball of the manifold. -/
  left : IsTrisectionChart T φ
  /-- The ball of the second summand. -/
  right : IsTrisectionChart T₀ ψ
  /-- The first ball is positive and the second negative for one orientation of `ℝ⁴`. -/
  exists_orientation : ∃ oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
    (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ ∧
      (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses oN ψ
  /-- The first map is a local diffeomorphism off the centre. -/
  smooth : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j {φ 0}ᶜ
  /-- The first map is injective off the centre. -/
  injOn : InjOn j {φ 0}ᶜ
  /-- The second map is a local diffeomorphism off the centre. -/
  smooth₀ : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j₀ {ψ 0}ᶜ
  /-- The second map is injective off the centre. -/
  injOn₀ : InjOn j₀ {ψ 0}ᶜ
  /-- The first map preserves orientation. -/
  preserves : ∀ x, x ≠ φ 0 → o.PreservesAt o j x
  /-- The second map preserves orientation. -/
  preserves₀ : ∀ y, y ≠ ψ 0 → oN.PreservesAt o j₀ y
  /-- The two maps cover the manifold. -/
  cover : j '' {φ 0}ᶜ ∪ j₀ '' {ψ 0}ᶜ = univ
  /-- They meet on the punctured ball. -/
  overlap : j '' {φ 0}ᶜ ∩ j₀ '' {ψ 0}ᶜ = j '' (φ '' {0}ᶜ)
  /-- On the punctured ball they are glued by the inversion. -/
  glue : ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → j (φ x) = j₀ (ψ (inv₄ x))
  /-- The pieces of the sum. -/
  pieces : ∀ c, T' c = j '' (T c \ {φ 0}) ∪ j₀ '' (T₀ c \ {ψ 0})

/-- A stabilisation is a sum with a trisection of genus one of the four-sphere. -/
theorem isStabilisation_iff {o : Manifold.Orientation (𝓡 4) M} {T T' : Fin 3 → Set M} :
    IsStabilisation o T T' ↔ ∃ i T₀ φ ψ j j₀, IsTrisection 1 (Pi.single i 1) T₀ ∧
      IsSumData o (Manifold.sphereOrientation 4) T T₀ T' φ ψ j j₀ := by
  constructor
  · rintro ⟨i, T₀, φ, ψ, j, j₀, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨i, T₀, φ, ψ, j, j₀, h0, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩
  · rintro ⟨i, T₀, φ, ψ, j, j₀, h0, h⟩
    exact ⟨i, T₀, φ, ψ, j, j₀, h0, h.left, h.right, h.exists_orientation, h.smooth, h.injOn,
      h.smooth₀, h.injOn₀, h.preserves, h.preserves₀, h.cover, h.overlap, h.glue, h.pieces⟩

namespace IsSumData

variable {o : Manifold.Orientation (𝓡 4) M} {oN : Manifold.Orientation (𝓡 4) N}
  {T T' : Fin 3 → Set M} {T₀ : Fin 3 → Set N} {φ : EuclideanSpace ℝ (Fin 4) → M}
  {ψ : EuclideanSpace ℝ (Fin 4) → N} {j : M → M} {j₀ : N → M}

/-- A common value of the two maps comes from the punctured ball. -/
theorem exists_of_eq (h : IsSumData o oN T T₀ T' φ ψ j j₀) {x : M} {y : N} (hx : x ≠ φ 0)
    (hy : y ≠ ψ 0) (e : j x = j₀ y) : ∃ v, v ≠ 0 ∧ x = φ v ∧ y = ψ (inv₄ v) := by
  obtain ⟨_, ⟨v, hv, rfl⟩, e'⟩ : j x ∈ j '' (φ '' {0}ᶜ) :=
    h.overlap ▸ ⟨mem_image_of_mem _ hx, ⟨y, hy, e.symm⟩⟩
  have hv' : φ v ≠ φ 0 := fun e => hv (h.left.1.injective e)
  refine ⟨v, hv, (h.injOn hv' hx e').symm, h.injOn₀ hy ?_ ?_⟩
  · exact fun e => inv₄_ne_zero hv (h.right.1.injective e)
  · rw [← e, ← e', h.glue v hv]

/-- The first map carries a piece exactly into the piece of the sum. -/
theorem apply_mem_iff (h : IsSumData o oN T T₀ T' φ ψ j j₀) {x : M} (hx : x ≠ φ 0) (c : Fin 3) :
    j x ∈ T' c ↔ x ∈ T c := by
  rw [h.pieces c]
  refine ⟨?_, fun hc => Or.inl ⟨x, ⟨hc, hx⟩, rfl⟩⟩
  rintro (⟨a, ⟨ha, ha0⟩, e⟩ | ⟨y, ⟨hy, hy0⟩, e⟩)
  · rwa [← h.injOn ha0 hx e]
  · obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq hx hy0 e.symm
    exact (h.left.2.2 c).symm.subset ((inv₄_mem_sectorBlock_iff hv).1 ((h.right.2.2 c).subset hy))

/-- The second map carries a piece exactly into the piece of the sum. -/
theorem apply₀_mem_iff (h : IsSumData o oN T T₀ T' φ ψ j j₀) {y : N} (hy : y ≠ ψ 0) (c : Fin 3) :
    j₀ y ∈ T' c ↔ y ∈ T₀ c := by
  rw [h.pieces c]
  refine ⟨?_, fun hc => Or.inr ⟨y, ⟨hc, hy⟩, rfl⟩⟩
  rintro (⟨a, ⟨ha, ha0⟩, e⟩ | ⟨b, ⟨hb, hb0⟩, e⟩)
  · obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq ha0 hy e
    exact (h.right.2.2 c).symm.subset ((inv₄_mem_sectorBlock_iff hv).2 ((h.left.2.2 c).subset ha))
  · rwa [← h.injOn₀ hb0 hy e]

/-- Sum data move along a diffeomorphism of the manifold. -/
theorem map (h : IsSumData o oN T T₀ T' φ ψ j j₀) {F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M}
    (hF : o.Preserves o F) :
    IsSumData o oN (fun c => F '' T c) T₀ T' (F ∘ φ) ψ (j ∘ F.symm) j₀ := by
  have hsymm : o.Preserves o F.symm :=
    hF.of_inverse F.apply_symm_apply (F.contMDiff.mdifferentiable (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp))
  have hne : ∀ {x : M}, x ≠ F (φ 0) → F.symm x ≠ φ 0 := fun {x} hx e =>
    hx (by rw [← e, F.apply_symm_apply])
  have hset : F.symm '' {F (φ 0)}ᶜ = {φ 0}ᶜ := by
    ext x
    refine ⟨fun ⟨y, hy, e⟩ => e ▸ hne hy, fun hx => ⟨F x, ?_, F.symm_apply_apply x⟩⟩
    exact fun e => hx (F.injective e)
  refine ⟨⟨F.toHomeomorph.isOpenEmbedding.comp h.left.1,
      fun x => IsLocalDiffeomorphAt.comp _ _ (h.left.2.1 x) (F.isLocalDiffeomorph _),
      fun c => by ext x; exact (F.injective.mem_set_image).trans (Set.ext_iff.1 (h.left.2.2 c) x)⟩,
    h.right, ?_, fun x => IsLocalDiffeomorphAt.comp _ _ (F.symm.isLocalDiffeomorph x.1)
      (h.smooth ⟨_, hne x.2⟩),
    fun a ha b hb e => F.symm.injective (h.injOn (hne ha) (hne hb) e), h.smooth₀, h.injOn₀,
    fun x hx => (h.preserves _ (hne hx)).comp (hsymm x)
      ((h.smooth ⟨_, hne hx⟩).contMDiffAt.mdifferentiableAt (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp) x),
    h.preserves₀, ?_, ?_, fun x hx => ?_, fun c => ?_⟩
  · obtain ⟨oE, h1, h2⟩ := h.exists_orientation
    exact ⟨oE, hF.comp h1 (F.contMDiff.mdifferentiable (by simp))
      (h.left.2.1.contMDiff.mdifferentiable (by simp)), h2⟩
  · rw [image_comp, comp_apply, hset, h.cover]
  · rw [image_comp, comp_apply, hset, h.overlap, image_image, image_image]
    simp [F.symm_apply_apply]
  · simp [F.symm_apply_apply, h.glue x hx]
  · rw [h.pieces c, image_comp]
    congr 2
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨F x, ⟨mem_image_of_mem _ hx, fun e => hx0 (F.injective e)⟩, F.symm_apply_apply x⟩
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hy0⟩, rfl⟩
      rw [F.symm_apply_apply]
      exact ⟨hy, fun e => hy0 (congrArg F e)⟩

/-- The sum moves along a diffeomorphism of the manifold. -/
theorem mapTarget (h : IsSumData o oN T T₀ T' φ ψ j j₀) {G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M}
    (hG : o.Preserves o G) :
    IsSumData o oN T T₀ (fun c => G '' T' c) φ ψ (G ∘ j) (G ∘ j₀) := by
  refine ⟨h.left, h.right, h.exists_orientation,
    fun x => IsLocalDiffeomorphAt.comp _ _ (h.smooth x) (G.isLocalDiffeomorph _),
    fun a ha b hb e => h.injOn ha hb (G.injective e),
    fun x => IsLocalDiffeomorphAt.comp _ _ (h.smooth₀ x) (G.isLocalDiffeomorph _),
    fun a ha b hb e => h.injOn₀ ha hb (G.injective e),
    fun x hx => (hG _).comp (h.preserves x hx) (G.contMDiff.mdifferentiable (by simp) _)
      ((h.smooth ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp)),
    fun x hx => (hG _).comp (h.preserves₀ x hx) (G.contMDiff.mdifferentiable (by simp) _)
      ((h.smooth₀ ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp)), ?_, ?_,
    fun x hx => congrArg G (h.glue x hx), fun c => ?_⟩
  · rw [image_comp, image_comp, ← image_union, h.cover, image_univ]
    exact G.surjective.range_eq
  · rw [image_comp G j, image_comp G j₀, image_comp G j, ← h.overlap]
    exact (image_inter G.injective).symm
  · rw [h.pieces c, image_union, image_comp, image_comp]

end IsSumData

/-- The reflection of `ℝ⁴` in the first coordinate. -/
def reflect : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ.reflection

theorem reflect_apply (x : EuclideanSpace ℝ (Fin 4)) :
    reflect x = x - (2 * x 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
  rw [reflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [EuclideanSpace.inner_single_left, two_mul, add_smul]
  abel

theorem reflect_mem_sectorBlock_iff {x : EuclideanSpace ℝ (Fin 4)} {c : Fin 3} :
    reflect x ∈ sectorBlock c ↔ x ∈ sectorBlock c := by
  simp [sectorBlock, reflect_apply]

theorem inv₄_reflect (x : EuclideanSpace ℝ (Fin 4)) : inv₄ (reflect x) = reflect (inv₄ x) := by
  rw [inv₄_eq_smul, inv₄_eq_smul, reflect.norm_map, map_smul]

/-- The reflection carries a constant orientation to the opposite one. -/
theorem preserves_reflect (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves
      (Manifold.Orientation.ofModel (𝓡 4) (-oE)) reflect := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
    reflect.toContinuousLinearEquiv oE
  have hd : LinearMap.det (reflect.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
    have hne : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ≠ 0 := fun e => by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) e
    have h2 := Submodule.det_reflection (𝕜 := ℝ)
      (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hne, pow_one] at h2
    show LinearMap.det (reflect.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0
    exact h2.trans_lt (by norm_num)
  have e := (_root_.Orientation.map_eq_neg_iff_det_neg oE reflect.toLinearEquiv
    (Fintype.card_fin _)).2 hd
  exact e ▸ h

omit [IsManifold (𝓡 4) ∞ M] in
/-- A chart followed after the reflection is a chart of the opposite parity. -/
theorem IsTrisectionChart.comp_reflect {T : Fin 3 → Set M} {φ : EuclideanSpace ℝ (Fin 4) → M}
    (hφ : IsTrisectionChart T φ) : IsTrisectionChart T (φ ∘ reflect) :=
  ⟨hφ.1.comp reflect.toHomeomorph.isOpenEmbedding,
    fun x => IsLocalDiffeomorphAt.comp _ _
      (reflect.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hφ.2.1 _),
    fun c => by
      ext x
      exact (Set.ext_iff.1 (hφ.2.2 c) (reflect x)).trans reflect_mem_sectorBlock_iff⟩

/-- Reflecting a chart negates the orientation of `ℝ⁴`. -/
theorem preserves_comp_reflect {o : Manifold.Orientation (𝓡 4) M}
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ)
    (h : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ) :
    (Manifold.Orientation.ofModel (𝓡 4) (-oE)).Preserves o (φ ∘ reflect) := by
  have h1 := preserves_reflect (-oE)
  rw [show -(-oE) = oE from _root_.Orientation.neg_neg_eq oE] at h1
  exact h.comp h1 (hφ.contMDiff.mdifferentiable (by simp))
    (reflect.toContinuousLinearEquiv.differentiable.mdifferentiable)

namespace IsSumData

variable {o : Manifold.Orientation (𝓡 4) M} {oN : Manifold.Orientation (𝓡 4) N}
  {T T' T'' : Fin 3 → Set M} {T₀ : Fin 3 → Set N} {φ φ' : EuclideanSpace ℝ (Fin 4) → M}
  {ψ ψ' : EuclideanSpace ℝ (Fin 4) → N} {j j' : M → M} {j₀ j₀' : N → M}

/-- The two balls of sum data may be reflected together. -/
theorem comp_reflect (h : IsSumData o oN T T₀ T' φ ψ j j₀) :
    IsSumData o oN T T₀ T' (φ ∘ reflect) (ψ ∘ reflect) j j₀ := by
  have h0 : reflect 0 = (0 : EuclideanSpace ℝ (Fin 4)) := map_zero _
  refine ⟨h.left.comp_reflect, h.right.comp_reflect, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun x hx => ?_, ?_⟩
  · obtain ⟨oE, h1, h2⟩ := h.exists_orientation
    exact ⟨-oE, preserves_comp_reflect h.left.2.1 h1, preserves_comp_reflect h.right.2.1 h2⟩
  all_goals try simp only [comp_apply, h0]
  · exact h.smooth
  · exact h.injOn
  · exact h.smooth₀
  · exact h.injOn₀
  · exact h.preserves
  · exact h.preserves₀
  · exact h.cover
  · rw [h.overlap, show (fun a => φ (reflect a)) = φ ∘ reflect from rfl, image_comp φ reflect]
    congr 2
    ext x
    exact ⟨fun hx => ⟨reflect.symm x, fun e => hx (by
      rw [← reflect.apply_symm_apply x, e]; exact h0), reflect.apply_symm_apply x⟩,
      fun ⟨y, hy, e⟩ => e ▸ fun e' => hy (reflect.injective (e'.trans h0.symm))⟩
  · rw [← inv₄_reflect]
    exact h.glue _ fun e => hx (reflect.injective (e.trans h0.symm))
  · exact h.pieces

/-- Sum data may be assumed positive for any given orientation of `ℝ⁴`. -/
theorem exists_positive (h : IsSumData o oN T T₀ T' φ ψ j j₀)
    (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    ∃ φ₁ ψ₁, IsSumData o oN T T₀ T' φ₁ ψ₁ j j₀ ∧
      (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves o φ₁ ∧
        (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses oN ψ₁ := by
  obtain ⟨oE', h1, h2⟩ := h.exists_orientation
  rcases _root_.Orientation.eq_or_eq_neg oE oE' (Fintype.card_fin _) with e | e
  · exact ⟨φ, ψ, h, e ▸ h1, e ▸ h2⟩
  · exact ⟨_, _, h.comp_reflect, e ▸ preserves_comp_reflect h.left.2.1 h1,
      e ▸ preserves_comp_reflect h.right.2.1 h2⟩

/-- Every point of a sum lies in one of the two parts outside the balls of radius one half. -/
theorem exists_outside (h : IsSumData o oN T T₀ T' φ ψ j j₀) (z : M) :
    (∃ x ∉ φ '' closedBall 0 (1 / 2), j x = z) ∨
      ∃ y ∉ ψ '' closedBall 0 (1 / 2), j₀ y = z := by
  rcases h.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · by_cases hK : x ∈ φ '' closedBall 0 (1 / 2)
    · obtain ⟨v, hv, rfl⟩ := hK
      have hv0 : v ≠ 0 := fun e => hx (congrArg φ e)
      refine Or.inr ⟨_, ?_, (h.glue v hv0).symm⟩
      rintro ⟨w, hw, e⟩
      rw [h.right.1.injective e, mem_closedBall_zero_iff, norm_inv₄,
        div_le_iff₀ (norm_pos_iff.2 hv0)] at hw
      rw [mem_closedBall_zero_iff] at hv
      linarith
    · exact Or.inl ⟨x, hK, rfl⟩
  · by_cases hK : y ∈ ψ '' closedBall 0 (1 / 2)
    · obtain ⟨w, hw, rfl⟩ := hK
      have hw0 : w ≠ 0 := fun e => hy (congrArg ψ e)
      refine Or.inl ⟨φ (inv₄ w), ?_, by rw [h.glue _ (inv₄_ne_zero hw0), inv₄_inv₄]⟩
      rintro ⟨u, hu, e⟩
      rw [h.left.1.injective e, mem_closedBall_zero_iff, norm_inv₄,
        div_le_iff₀ (norm_pos_iff.2 hw0)] at hu
      rw [mem_closedBall_zero_iff] at hw
      linarith
    · exact Or.inr ⟨y, hK, rfl⟩

/-- The comparison map between two sums along balls that agree up to radius two. -/
theorem exists_sumMap (h : IsSumData o oN T T₀ T' φ ψ j j₀)
    (h' : IsSumData o oN T T₀ T'' φ' ψ' j' j₀') (e₁ : EqOn φ φ' (ball 0 2))
    (e₂ : EqOn ψ ψ' (ball 0 2)) :
    ∃ f : M → M, (∀ x ∉ φ '' closedBall 0 (1 / 2), f (j x) = j' x) ∧
      ∀ y ∉ ψ '' closedBall 0 (1 / 2), f (j₀ y) = j₀' y := by
  have hk₁ : ∀ x ∉ φ '' closedBall 0 (1 / 2), x ≠ φ 0 := fun x hx e =>
    hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hk₂ : ∀ y ∉ ψ '' closedBall 0 (1 / 2), y ≠ ψ 0 := fun y hy e =>
    hy ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have key : ∀ x ∉ φ '' closedBall 0 (1 / 2), ∀ y ∉ ψ '' closedBall 0 (1 / 2),
      j x = j₀ y → j' x = j₀' y := by
    intro x hx y hy e
    obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq (hk₁ x hx) (hk₂ y hy) e
    have hvpos := norm_pos_iff.2 hv
    have h1 : 1 / 2 < ‖v‖ := lt_of_not_ge fun hle => hx ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩
    have h2 : 1 / 2 < 1 / ‖v‖ := lt_of_not_ge fun hle =>
      hy ⟨_, mem_closedBall_zero_iff.2 (by rwa [norm_inv₄]), rfl⟩
    have hv2 : ‖v‖ < 2 := by
      rw [lt_div_iff₀ hvpos] at h2
      linarith
    have hw2 : ‖inv₄ v‖ < 2 := by
      rw [norm_inv₄, div_lt_iff₀ hvpos]
      linarith
    rw [e₁ (mem_ball_zero_iff.2 hv2), e₂ (mem_ball_zero_iff.2 hw2)]
    exact h'.glue v hv
  have hex : ∀ z : M, ∃ w : M,
      (∀ x ∉ φ '' closedBall 0 (1 / 2), j x = z → j' x = w) ∧
        ∀ y ∉ ψ '' closedBall 0 (1 / 2), j₀ y = z → j₀' y = w := by
    intro z
    rcases h.exists_outside z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨j' x, fun a ha e => by rw [h.injOn (hk₁ a ha) (hk₁ x hx) e],
        fun b hb e => (key x hx b hb e.symm).symm⟩
    · exact ⟨j₀' y, fun a ha e => key a ha y hy e,
        fun b hb e => by rw [h.injOn₀ (hk₂ b hb) (hk₂ y hy) e]⟩
  choose f hf₁ hf₂ using hex
  exact ⟨f, fun x hx => (hf₁ _ x hx rfl).symm, fun y hy => (hf₂ _ y hy rfl).symm⟩

/-- **Sums along balls that agree up to radius two** are carried to each other, piece to piece,
by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph [T2Space M] [T2Space N] (h : IsSumData o oN T T₀ T' φ ψ j j₀)
    (h' : IsSumData o oN T T₀ T'' φ' ψ' j' j₀') (e₁ : EqOn φ φ' (ball 0 2))
    (e₂ : EqOn ψ ψ' (ball 0 2)) :
    ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, o.Preserves o F ∧ ∀ c, F '' T' c = T'' c := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_sumMap h h' e₁ e₂
  obtain ⟨g, hg₁, hg₂⟩ := exists_sumMap h' h e₁.symm e₂.symm
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2) ⊆ ball 0 2 :=
    closedBall_subset_ball (by norm_num)
  have hK₁ := ((e₁.mono hsub).image_eq).symm
  have hK₂ := ((e₂.mono hsub).image_eq).symm
  rw [hK₁] at hg₁
  rw [hK₂] at hg₂
  have hgf : ∀ z, g (f z) = z := fun z => by
    rcases h.exists_outside z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hf₁ x hx, hg₁ x hx]
    · rw [hf₂ y hy, hg₂ y hy]
  have hfg : ∀ z, f (g z) = z := fun z => by
    rcases h'.exists_outside z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hK₁] at hx
      rw [hg₁ x hx, hf₁ x hx]
    · rw [hK₂] at hy
      rw [hg₂ y hy, hf₂ y hy]
  have h0 : φ 0 = φ' 0 := e₁ (mem_ball_self two_pos)
  have h0' : ψ 0 = ψ' 0 := e₂ (mem_ball_self two_pos)
  have hk₁ : ∀ x ∉ φ '' closedBall 0 (1 / 2), x ≠ φ 0 := fun x hx e =>
    hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hk₂ : ∀ y ∉ ψ '' closedBall 0 (1 / 2), y ≠ ψ 0 := fun y hy e =>
    hy ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have ho₁ : IsOpen (φ '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall _ _).image h.left.1.continuous).isClosed.isOpen_compl
  have ho₂ : IsOpen (ψ '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall _ _).image h.right.1.continuous).isClosed.isOpen_compl
  have hmem : ∀ z c, f z ∈ T'' c ↔ z ∈ T' c := fun z c => by
    rcases h.exists_outside z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hf₁ x hx, h.apply_mem_iff (hk₁ x hx), h'.apply_mem_iff (h0 ▸ hk₁ x hx)]
    · rw [hf₂ y hy, h.apply₀_mem_iff (hk₂ y hy), h'.apply₀_mem_iff (h0' ▸ hk₂ y hy)]
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f z ∧ o.PreservesAt o f z := by
    intro z
    rcases h.exists_outside z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hev : f ∘ j =ᶠ[𝓝 x] j' := eventually_of_mem (ho₁.mem_nhds hx) fun a ha => hf₁ a ha
      have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j' x := h'.smooth ⟨x, h0 ▸ hk₁ x hx⟩
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (h.smooth ⟨x, hk₁ x hx⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev.symm)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (h.preserves x (hk₁ x hx))
        ((h'.preserves x (h0 ▸ hk₁ x hx)).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((h.smooth ⟨x, hk₁ x hx⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
    · have hev : f ∘ j₀ =ᶠ[𝓝 y] j₀' := eventually_of_mem (ho₂.mem_nhds hy) fun a ha => hf₂ a ha
      have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j₀' y := h'.smooth₀ ⟨y, h0' ▸ hk₂ y hy⟩
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (h.smooth₀ ⟨y, hk₂ y hy⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev.symm)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (h.preserves₀ y (hk₂ y hy))
        ((h'.preserves₀ y (h0' ▸ hk₂ y hy)).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((h.smooth₀ ⟨y, hk₂ y hy⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun z => (hloc z).1
  refine ⟨hl.diffeomorphOfBijective ⟨LeftInverse.injective hgf, RightInverse.surjective hfg⟩,
    fun z => (hloc z).2, fun c => ?_⟩
  show f '' T' c = T'' c
  ext z
  refine ⟨fun ⟨w, hw, e⟩ => e ▸ (hmem w c).2 hw, fun hz => ⟨g z, ?_, hfg z⟩⟩
  rw [← hmem (g z) c, hfg]
  exact hz

end IsSumData

end HandleCalculus
