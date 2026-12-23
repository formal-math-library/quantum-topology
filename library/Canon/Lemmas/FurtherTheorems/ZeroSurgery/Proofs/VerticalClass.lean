/-
The class of a vertical sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.SidePush
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalSheet

/-!
# The class of a vertical sheet

A function to the circle without a lift on `R₊` gives a vertical sheet map without lifts on the two
parts of the edge.

## Main results

* `FurtherTheorems.ZeroSurgery.not_exists_lift_vertical`
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.SuturedManifold Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : M ≃ₜ γ.rPlus × HeightInterval}
  {ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {O : Set M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o₀ : Manifold.Orientation (𝓡 3) X} {P : Piece X} {e : M → X}
  {g : X → ℂ}

/-- A function with a lift after the flattening of `R₊` has a lift. -/
theorem exists_lift_of_flatten (hc : γ.IsSideCopy o₀ P.height P.sign e) (hg : Continuous g)
    (hg1 : ∀ x ∈ P.rPlus, ‖g x‖ = 1) {θ : γ.rPlus → ℝ} (hθ : Continuous θ)
    (h : ∀ p, (Circle.exp (θ p) : ℂ) = g (e (flatten γ (γ.rPlusToBoundary p)))) :
    ∃ θ : X → ℝ, ContinuousOn θ P.rPlus ∧ ∀ x ∈ P.rPlus, (Circle.exp (θ x) : ℂ) = g x := by
  -- the points of the boundary
  have hex : ∀ x : P.rPlus, ∃ y : (𝓡∂ 3).boundary M, e y = x := fun x => by
    obtain ⟨q, hq, h⟩ := hc.image_boundary.superset x.2.1
    exact ⟨⟨q, hq⟩, h⟩
  choose κ hκ using hex
  have hκc : Continuous κ :=
    (hc.isEmbedding.comp IsEmbedding.subtypeVal).isInducing.continuous_iff.2
      (continuous_subtype_val.congr fun x => (hκ x).symm)
  have hκt : ∀ x i z t, κ x = γ.collarToBoundary i (z, t) → 0 ≤ t := fun x i z t h =>
    (sign_collar_nonneg_iff hc i z t).1 (by
      have h1 := x.2.2
      rw [← hκ, h] at h1
      exact h1)
  have hmem : ∀ (f : ℝ → ℝ), (∀ t, 0 ≤ t → 0 ≤ f t) → ∀ x, e (γ.collarLift f (κ x)) ∈ P.rPlus :=
    fun f hf x => by
      refine ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.collarLift f (κ x)).2), ?_⟩
      by_cases h : ∃ i, κ x ∈ range (γ.collarToBoundary i)
      · obtain ⟨i, ⟨z, t⟩, h⟩ := h
        rw [← h, γ.collarLift_apply]
        exact (sign_collar_nonneg_iff hc i z _).2 (hf t (hκt x i z t h.symm))
      · push Not at h
        rw [γ.collarLift_of_notMem f h, hκ]
        exact x.2.2
  -- into the part that is flattened
  have hS : ∀ x, (γ.collarLift (shiftPos 5) (κ x) : M) ∈ γ.rPlus := fun x => by
    by_cases h : ∃ i, κ x ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, h⟩ := h
      have ht := hκt x i z t h.symm
      rw [← h, γ.collarLift_apply, γ.collarToBoundary_mem_rPlus_iff, shiftPos]
      rcases le_or_gt 1 t with h1 | h1
      · linarith [le_max_left 0 (1 - |t - 1| / 6)]
      · have h2 := le_max_right 0 (1 - |t - 1| / 6)
        rw [abs_of_neg (by linarith)] at h2 ⊢
        linarith
    · push Not at h
      rw [γ.collarLift_of_notMem _ h]
      obtain ⟨δ, ⟨hδ, -⟩, -, -, hm⟩ := hc.exists_width
      rcases γ.boundary_eq.subset (κ x).2 with ((h1 | h1) | h1) | h1
      · exact h1
      · have h2 := x.2.2
        rw [← hκ] at h2
        linarith [hm _ h1]
      · exact absurd h1 (hc.tori_eq ▸ notMem_empty _)
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h1
        exact absurd ⟨p, Subtype.ext hp⟩ (h i)
  let S : P.rPlus → γ.rPlus := fun x => ⟨_, hS x⟩
  have hlift : ∀ {Y : Type} [TopologicalSpace Y] {f : Y → ℝ → ℝ}, Continuous (uncurry f) →
      (∀ u t, 7 ≤ |t| → f u t = t) →
      Continuous fun p : Y × P.rPlus => γ.collarLift (f p.1) (κ p.2) :=
    fun hf h7 => (γ.continuous_collarLift hf h7).comp
      (continuous_fst.prodMk (hκc.comp continuous_snd))
  have hSc : Continuous S := (continuous_subtype_val.comp ((hlift (Y := Unit)
    (f := fun _ => shiftPos 5) (continuous_shiftPos.comp (continuous_const.prodMk continuous_snd))
    fun _ _ => shiftPos_of_le).comp (Continuous.prodMk_right ()))).subtype_mk _
  -- the motion to the identity
  let ρ : I → ℝ → ℝ := fun s t => (1 - s) * flattenPos (shiftPos 5 t) + s * t
  have hρc : Continuous (uncurry ρ) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (contDiff_flattenPos.continuous.comp (continuous_shiftPos.comp
        (continuous_const.prodMk continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  have hρ7 : ∀ s t, 7 ≤ |t| → ρ s t = t := fun s t ht => by
    show (1 - (s : ℝ)) * flattenPos (shiftPos 5 t) + s * t = t
    rw [shiftPos_of_le ht, flattenPos_of_ge (by linarith)]
    ring
  have hρ0 : ∀ s t, 0 ≤ t → 0 ≤ ρ s t := fun s t ht => by
    have h1 : 0 ≤ flattenPos (shiftPos 5 t) := by
      rw [show (0 : ℝ) = flattenPos 0 from (flattenPos_of_le (by norm_num)).symm]
      refine monotone_flattenPos (ht.trans ?_)
      rw [shiftPos]
      linarith [le_max_left 0 (1 - |t - 1| / 6)]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) h1) (mul_nonneg s.2.1 ht)
  let Q : I × P.rPlus → P.rPlus := fun p => ⟨_, hmem (ρ p.1) (hρ0 p.1) p.2⟩
  have hQ : Continuous Q :=
    (hc.contMDiff.continuous.comp (continuous_subtype_val.comp (hlift hρc hρ7))).subtype_mk _
  let G : P.rPlus → Circle := fun x => ⟨g x, mem_sphere_zero_iff_norm.2 (hg1 x x.2)⟩
  have hG : Continuous G := (hg.comp continuous_subtype_val).subtype_mk _
  have hQ1 : ∀ x, Q (1, x) = x := fun x => Subtype.ext (by
    show e (γ.collarLift (ρ 1) (κ x)) = x
    rw [γ.collarLift_eq_self fun i z t _ => by simp [ρ], hκ])
  have hQ0 : ∀ x, (Q (0, x) : X) = e (flatten γ (γ.rPlusToBoundary (S x))) := fun x => by
    show e (γ.collarLift (ρ 0) (κ x)) =
      e (γ.collarLift flattenPos (γ.collarLift (shiftPos 5) (κ x)))
    rw [γ.collarLift_collarLift, show ρ 0 = fun t => flattenPos (shiftPos 5 t) from
      funext fun t => by simp [ρ]]
  obtain ⟨θ', hθ'⟩ := Circle.exists_lift_of_homotopy ⟨fun p : I × P.rPlus => G (Q p), hG.comp hQ⟩
    ⟨fun x => θ (S x), hθ.comp hSc⟩ fun x => Circle.ext ((h (S x)).trans (congrArg g (hQ0 x).symm))
  refine ⟨extend Subtype.val θ' 0, continuousOn_iff_continuous_domRestrict.2 (θ'.continuous.congr
    fun x => (Subtype.val_injective.extend_apply _ _ x).symm), fun x hx => ?_⟩
  rw [show x = ((⟨x, hx⟩ : P.rPlus) : X) from rfl, Subtype.val_injective.extend_apply, hθ']
  show ((G (Q (1, _)) : Circle) : ℂ) = _
  rw [hQ1]

/-- **The class of a vertical sheet.**  A function without a lift on `R₊` gives a vertical sheet
map without lifts on the two parts of the edge. -/
theorem not_exists_lift_vertical (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) (hg : Continuous g) (hg1 : ∀ x ∈ P.rPlus, ‖g x‖ = 1)
    (hgl : ¬ ∃ θ : X → ℝ, ContinuousOn θ P.rPlus ∧ ∀ x ∈ P.rPlus, (Circle.exp (θ x) : ℂ) = g x)
    {α : X → ℂ} (hαe : ∀ q, α (e q) = g (e (vertical γ E q))) :
    (¬ ∃ θ : X → ℝ, ContinuousOn θ P.rPlus ∧ ∀ x ∈ P.rPlus, (Circle.exp (θ x) : ℂ) = α x) ∧
      ¬ ∃ θ : X → ℝ, ContinuousOn θ P.rMinus ∧ ∀ x ∈ P.rMinus, (Circle.exp (θ x) : ℂ) = α x := by
  obtain ⟨δ, ⟨hδ, -⟩, -, hP, hm⟩ := hc.exists_width
  have hb : ∀ y : (𝓡∂ 3).boundary M, P.height (e y) = 0 := fun y =>
    hc.image_boundary.subset (mem_image_of_mem e y.2)
  -- a map to a part of the edge along which the projection rests
  have key : ∀ (R : Set X) (f : γ.rPlus → (𝓡∂ 3).boundary M), Continuous f → (∀ p, e (f p) ∈ R) →
      (∀ p, γ.rPlusToBoundary (E (f p)).1 = γ.rPlusToBoundary p) →
      ¬ ∃ θ : X → ℝ, ContinuousOn θ R ∧ ∀ x ∈ R, (Circle.exp (θ x) : ℂ) = α x := by
    rintro R f hf hfR hfE ⟨θ, hθ, h⟩
    refine hgl (exists_lift_of_flatten hc hg hg1 (θ := fun p => θ (e (f p)))
      (hθ.comp_continuous (hc.contMDiff.continuous.comp (continuous_subtype_val.comp hf)) hfR)
      fun p => ?_)
    rw [h _ (hfR p), hαe, vertical, hfE]
  refine ⟨key _ γ.rPlusToBoundary γ.continuous_rPlusToBoundary
    (fun p => ⟨hb _, hδ.le.trans (hP _ p.2)⟩) fun p => hE.proj_rPlus p.2,
    key _ (fun p => ψ (γ.rPlusToBoundary p)) (ψ.continuous.comp γ.continuous_rPlusToBoundary)
      (fun p => ⟨hb _, ?_⟩) fun p => ?_⟩
  · linarith [hm _ ((hE.bottom_mem (γ.rPlusToBoundary p)).2 p.2)]
  · rw [hE.proj_rMinus ((hE.bottom_mem (γ.rPlusToBoundary p)).2 p.2), ψ.symm_apply_apply]

end FurtherTheorems.ZeroSurgery

end
