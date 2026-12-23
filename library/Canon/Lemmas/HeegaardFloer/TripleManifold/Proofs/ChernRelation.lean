/-
Relative classes of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.Domain
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.PeriodForm
import Canon.Lemmas.HeegaardFloer.TripleManifold.Signature
import Canon.Lemmas.HeegaardFloer.TripleManifold.VertexFibre

/-!
# Relative classes of the four-manifold of a Heegaard triple

A rational class of degree two of the four-manifold of a pointed Heegaard triple, relative to the
boundary, has primitives on the two halves of the manifold on both sides of the wall.  On the
surface over the last vertex they are dual to a combination `A` of the circles of the first system
and to a combination `B` of those of the second one, and their difference extends over the wall, so
`A - B` is a combination of the circles of the third system.  The square of the class is the
intersection number of `B` and `A`, and its value on a chain of the wall is the intersection number
of the boundary of the chain with `B`.

## Main results

* `FloerAnalysis.TripleManifold.exists_relation`: the relation of a relative class.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer SingularSimplex Bruschlinsky Module
open FundamentalGroup SingularCochain
open BordismPresentation.SignatureLayer hiding circleClass
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open PlanarDomain (planeOrientation)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- The values of a closed cochain on the closed curves of a surface are intersection numbers with a
class. -/
theorem exists_dual_class {S : Type} [TopologicalSpace S] {d : ℕ} (hS : Surface.IsOfType S d 0 0)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hn : Q.Nondegenerate)
    [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] {X : Type} [TopologicalSpace X] (f : C(S, X)) {V : Set X}
    (hf : ∀ p, f p ∈ V) {θ : singularCochain X ℚ 1}
    (hθ : IsVanishingOn (singularCoboundary ℚ X ℚ 1 θ) V) :
    ∃ A : H1 S →ₗ[ℤ] ℚ, ∀ γ : C(Circle, S),
      θ (ofPath (circleLoop (f.comp γ))) = Q (circleClass ℚ γ) A := by
  have h1 : singularCochainMap ℚ ℚ 1 f θ ∈ singularCocyclesB ℚ S ℚ 1 := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((hθ.singularCochainMap ℚ f).mono fun p _ => hf p)
  rw [singularCocycles_one_eq] at h1
  obtain ⟨Φ, hΦ⟩ := exists_functional hS ⟨_, h1⟩
  obtain ⟨A, hA⟩ := (Q.flip.toDual (LinearMap.BilinForm.nondegenerate_flip_iff.2 hn)).surjective Φ
  refine ⟨A, fun γ => (hΦ γ).trans ?_⟩
  rw [← hA, LinearMap.BilinForm.toDual_def]
  rfl

/-- The value of a closed cochain on a chain with boundary in closed curves of a surface. -/
theorem linearCombination_eq_of_dual_class {S : Type} [TopologicalSpace S] {d : ℕ}
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} {X : Type} [TopologicalSpace X] {f : C(S, X)}
    {θ : singularCochain X ℚ 1} {A : H1 S →ₗ[ℤ] ℚ}
    (hA : ∀ γ : C(Circle, S), θ (ofPath (circleLoop (f.comp γ))) = Q (circleClass ℚ γ) A)
    {g : Fin d → C(Circle, S)} {j : Fin d → ℤ} {u : singularChain X 2}
    (hu : singularChainBoundary X 2 u = ∑ k, j k • loopChain (f.comp (g k))) :
    Finsupp.linearCombination ℤ (singularCoboundary ℚ X ℚ 1 θ) u =
      Q (∑ k, (j k : ℚ) • circleClass ℚ (g k)) A := by
  rw [linearCombination_singularCoboundary_eq (R := ℚ), hu, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, ← hA, loopChain_eq_single,
    Finsupp.linearCombination_single, one_smul, zsmul_eq_mul, smul_eq_mul]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X} {h : Space ι ≃ₜ X}

/-- A class with the intersection number zero with the boundary of every chain of a set, for which
the circles of a system bound there, is a combination of these circles. -/
theorem mem_systemSpan_of_forall_chain [CompactSpace S] {g : Fin d → Circle → S}
    (hg : IsAttachingFamily g z) {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)}
    (hQ : IsIntersectionForm ℚ Q) (hn : Q.Nondegenerate) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
    (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d) {A : H1 S →ₗ[ℤ] ℚ}
    (hA : ∀ j : Fin d → ℤ, Q (∑ k, (j k : ℚ) • circleClass ℚ (circleMap (hg.1 k))) A = 0) :
    A ∈ systemSpan ℚ hg := by
  rw [← hQ.orthogonal_systemSpan hn hdim hg]
  intro n hn
  refine Submodule.span_induction (p := fun n _ => Q n A = 0) ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨k, rfl⟩
    simpa [Pi.single_apply, ite_smul] using hA (Pi.single k 1)
  · simp
  · intro x y _ _ hx hy
    rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  · intro r x _ hx
    rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- **The relation of a relative class.**  A relative class of the four-manifold has classes `A` and
`B` in the spans of the first two systems of circles, with `A - B` in the span of the third one.
They give the square of the class and its values on the chains of the wall. -/
theorem exists_relation (hT : IsPointedTriple a b c z) (hX : IsTripleManifold a b c o h)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q) (halt : Q.IsAlt)
    (hn : Q.Nondegenerate) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
    (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d)
    (φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    ∃ A ∈ systemSpan ℚ hT.2.1, ∃ B ∈ systemSpan ℚ hT.2.2.1, A - B ∈ systemSpan ℚ hT.2.2.2.1 ∧
      (∃ y, Manifold.IsFundamentalCycle o y ∧ cupValue φ.1 y = Q B A) ∧
      ∀ (jc : Fin d → ℤ), ∀ u ∈ singularChainsIn X (wall h) 2,
        singularChainBoundary X 2 u =
          ∑ k, jc k • loopChain ((edge h).comp (circleMap (hT.2.2.2.1.1 k))) →
        Finsupp.linearCombination ℤ φ.1 u =
          Q (∑ k, (jc k : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 k))) B := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  have : CompactSpace (Manifold3.handlebody d) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody d)
  have : CompactSpace (Space ι) := compactSpace_space ι
  have : CompactSpace X := h.compactSpace
  have : Nonempty X := ⟨edge h z⟩
  have hTv := hX.mem_boundary_iff_shadow
  obtain ⟨hι, -, oS, hoS, ho⟩ := hX
  have hinj : ∀ i, Injective (ι i) := fun i => (hι i).isEmbedding.injective
  -- the wall
  obtain ⟨ρ, G, hρ⟩ := TopManifold.exists_isCollarSqueeze (n := 3)
    (TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      Manifold3.exists_handlebody_halfSpaceChart d x)
  have hYι : ∀ i, TopManifold.boundary 3 (Manifold3.handlebody d) = range (ι i) := fun i => by
    rw [Manifold3.boundary_handlebody]
    exact Set.ext fun u => ((hι i).mem_range_iff u).symm
  have hY' : ∀ i, TopManifold.boundary 3 (Manifold3.handlebody d) ⊆ range (ι i) := fun i =>
    (hYι i).subset
  obtain ⟨W, H, hW⟩ := exists_isWall (h := h) hinj hρ fun i p => (hYι i).symm ▸ mem_range_self p
  obtain ⟨y, y₁, y₂, s, e, v, hy, hv, hv0, hy12, hy₁, hy₂, hs, he, hse, hΦ⟩ :=
    hW.exists_seam (oS := oS) hρ hinj hY' (fun x => (hTv x).trans mem_vertices_iff_exists.symm) ho
  let T : Set X := (𝓡∂ 4).boundary X
  set V₁ : Set X := {x | W x < 1 / 4} with hV₁
  set V₂ : Set X := {x | 0 < W x} with hV₂
  -- the primitives
  obtain ⟨α, hα⟩ := exists_primitive hinj (hW.push_zero hρ) (V := V₁) (T := T) (j := 1)
    (fun x hx => hW.push_mem_part hρ hY' (Or.inl (by simp)) (Or.inr hx) (Or.inl (by simp)))
    (fun x hx => (hTv x).2 ⟨1, hx⟩) φ
  obtain ⟨β, hβ⟩ := exists_primitive hinj (hW.push_zero hρ) (V := V₂) (T := T) (j := 0)
    (fun x hx => hW.push_mem_part hρ hY' (Or.inr hx) (Or.inl (by simp)) (Or.inl (by simp)))
    (fun x hx => (hTv x).2 ⟨0, hx⟩) φ
  have hφT : IsVanishingOn φ.1 T := mem_relativeCochains_iff_forall.1 φ.2.1
  have hcl : ∀ {θ : singularCochain X ℚ 1} {V : Set X},
      IsVanishingOn (φ.1 - singularCoboundary ℚ X ℚ 1 θ) V →
        IsVanishingOn (singularCoboundary ℚ X ℚ 1 θ) (T ∩ V) := fun {θ V} hθ => by
    rw [← sub_sub_cancel φ.1 (singularCoboundary ℚ X ℚ 1 θ)]
    exact (hφT.mono inter_subset_left).sub (hθ.mono inter_subset_right)
  have hval : ∀ {θ : singularCochain X ℚ 1} {V : Set X} {u : singularChain X 2},
      IsVanishingOn (φ.1 - singularCoboundary ℚ X ℚ 1 θ) V → u ∈ singularChainsIn X V 2 →
        Finsupp.linearCombination ℤ φ.1 u =
          Finsupp.linearCombination ℤ (singularCoboundary ℚ X ℚ 1 θ) u := fun {θ V u} hθ hu => by
    rw [← sub_eq_zero, ← linearCombination_sub_cochain]
    exact hθ.linearCombination_eq_zero hu
  have heT : ∀ p, edge h p ∈ T := fun p => (hTv _).2 ⟨2, shadow_base h _⟩
  have heW : ∀ p, W (edge h p) = 1 / 8 := fun p => (hW.wall_base _).trans (by
    show 2 * (coord 0 (vertex 2) - coord 1 (vertex 2)) + 1 / 8 = _
    rw [coord_vertex, coord_vertex, if_neg (by decide), if_neg (by decide)]
    norm_num)
  have he₁ : ∀ p, edge h p ∈ T ∩ V₁ := fun p => ⟨heT p, by
    show W (edge h p) < 1 / 4
    rw [heW]
    norm_num⟩
  have he₂ : ∀ p, edge h p ∈ T ∩ V₂ := fun p => ⟨heT p, by
    show 0 < W (edge h p)
    rw [heW]
    norm_num⟩
  obtain ⟨A, hA⟩ := exists_dual_class hT.1 hn (edge h) he₁ (hcl hα)
  obtain ⟨B, hB⟩ := exists_dual_class hT.1 hn (edge h) he₂ (hcl hβ)
  -- the sets in which the circles bound
  have hw₁ : range (wing h (i := 0) (by decide)) ⊆ T ∩ V₁ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨(hTv _).2 ⟨2, shadow_handle h 0 _⟩, ?_⟩
    show W _ < 1 / 4
    rw [hW.wall_wing]
    have h1 := hρ.nonneg u
    simp
    linarith
  have hw₂ : range (wing h (i := 1) (by decide)) ⊆ T ∩ V₂ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨(hTv _).2 ⟨2, shadow_handle h 1 _⟩, ?_⟩
    show 0 < W _
    rw [hW.wall_wing]
    have h1 := hρ.nonneg u
    simp
    linarith
  have hw₀ : wall h ⊆ V₁ ∩ V₂ := by
    have hm : ∀ {x}, W x = 1 / 8 → x ∈ V₁ ∩ V₂ := fun {x} hx => by
      constructor
      · show W x < 1 / 4
        rw [hx]
        norm_num
      · show 0 < W x
        rw [hx]
        norm_num
    rintro _ (⟨q, rfl⟩ | ⟨u, rfl⟩)
    · refine hm ((hW.wall_base _).trans ?_)
      rw [coord_median]
      ring
    · refine hm ((hW.wall_handle_two _).trans ?_)
      show 2 * (coord 0 (median 1) - coord 1 (median 1)) + 1 / 8 = 1 / 8
      rw [coord_median]
      ring
  have hAa : A ∈ systemSpan ℚ hT.2.1 :=
    mem_systemSpan_of_forall_chain hT.2.1 hQ hn hdim fun j => by
      obtain ⟨u, hu, hud⟩ := exists_chain_slice (h := h)
        (vertexSide (i := 0) (j := 2) (by decide)) (g := fun k => circleMap (hT.2.1.1 k)) (hι 0) j
      have hu' := singularChainsIn_mono hw₁ 2 hu
      rw [← linearCombination_eq_of_dual_class hA hud,
        ← hval hα (singularChainsIn_mono inter_subset_right 2 hu')]
      exact hφT.linearCombination_eq_zero (singularChainsIn_mono inter_subset_left 2 hu')
  have hBb : B ∈ systemSpan ℚ hT.2.2.1 :=
    mem_systemSpan_of_forall_chain hT.2.2.1 hQ hn hdim fun j => by
      obtain ⟨u, hu, hud⟩ := exists_chain_slice (h := h)
        (vertexSide (i := 1) (j := 2) (by decide)) (g := fun k => circleMap (hT.2.2.1.1 k)) (hι 1) j
      have hu' := singularChainsIn_mono hw₂ 2 hu
      rw [← linearCombination_eq_of_dual_class hB hud,
        ← hval hβ (singularChainsIn_mono inter_subset_right 2 hu')]
      exact hφT.linearCombination_eq_zero (singularChainsIn_mono inter_subset_left 2 hu')
  have hC : A - B ∈ systemSpan ℚ hT.2.2.2.1 :=
    mem_systemSpan_of_forall_chain hT.2.2.2.1 hQ hn hdim fun j => by
      obtain ⟨u, hu, hud⟩ := exists_chain_wall (h := h)
        (g := fun k => circleMap (hT.2.2.2.1.1 k)) (hι 2) j
      have hu' := singularChainsIn_mono hw₀ 2 hu
      rw [map_sub, sub_eq_zero, ← linearCombination_eq_of_dual_class hA hud,
        ← linearCombination_eq_of_dual_class hB hud,
        ← hval hα (singularChainsIn_mono inter_subset_left 2 hu'),
        ← hval hβ (singularChainsIn_mono inter_subset_right 2 hu')]
  refine ⟨A, hAa, B, hBb, hC, ⟨y, hy, ?_⟩, fun jc u hu hud =>
    (hval hβ (singularChainsIn_mono (hw₀.trans inter_subset_right) 2 hu)).trans
      (linearCombination_eq_of_dual_class hB hud)⟩
  -- the square
  refine Rat.cast_injective (α := ℝ) ((cast_cupValue φ.1 y).trans ?_)
  have hreal : ∀ {θ : singularCochain X ℚ 1} {V : Set X},
      IsVanishingOn (φ.1 - singularCoboundary ℚ X ℚ 1 θ) V →
        IsVanishingOn (realCochain φ.1 - singularCoboundary ℝ X ℝ 1 (realCochain θ)) V :=
    fun {θ V} hθ τ hτ => by
      have h1 : φ.1 τ - singularCoboundary ℚ X ℚ 1 θ τ = 0 := hθ τ hτ
      rw [← realCochain_singularCoboundary, Pi.sub_apply]
      show ((φ.1 τ : ℚ) : ℝ) - ((singularCoboundary ℚ X ℚ 1 θ τ : ℚ) : ℝ) = 0
      rw [← Rat.cast_sub, h1, Rat.cast_zero]
  have key := cupForm_self_eq_neg hy.2.1 hy12 hy₁ hy₂ hs he hse
    (φ := ⟨realCochain φ.1, realCochain_mem_relativeCocycles φ.2⟩) (hreal hα) (hreal hβ)
  have hclR : ∀ {θ : singularCochain X ℚ 1} {V : Set X},
      IsVanishingOn (φ.1 - singularCoboundary ℚ X ℚ 1 θ) V → V₁ ∩ V₂ ⊆ V →
        realCochain θ ∈ closedCochains (T ∩ V₁ ∩ V₂) := fun {θ V} hθ hV => by
    show IsVanishingOn (singularCoboundary ℝ X ℝ 1 (realCochain θ)) _
    rw [← realCochain_singularCoboundary]
    exact fun τ hτ => (congrArg Rat.cast (hcl hθ τ fun t => ⟨(hτ t).1.1, hV ⟨(hτ t).1.2,
      (hτ t).2⟩⟩)).trans Rat.cast_zero
  have hself : ∀ {V : Set X} (hV : ∀ p, edge h p ∈ V),
      BordismPresentation.SignatureLayer.IsCarriedBy V (edge h)
        ⟨fun p => (⟨edge h p, hV p⟩ : V), by fun_prop⟩ := fun hV =>
    ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun x => x.2, rfl⟩, ContinuousMap.id _, fun _ _ => rfl⟩
  have hcup := linearCombination_cup_eq_cupOn (S := T) (hself he₁)
    (hself (V := V₁ ∩ V₂) fun p => ⟨(he₁ p).2, (he₂ p).2⟩) hv0 hΦ
    ⟨_, Submodule.sub_mem _ (hclR hα inter_subset_left) (hclR hβ inter_subset_right)⟩
    ⟨_, hclR hα inter_subset_left⟩
  refine key.trans ((congrArg Neg.neg (hcup.trans (cupOn_eq_of_periods hQ hdim hT.2.2.2.1 hT.2.1 hoS
    hv hv0 hC hAa (fun γ => ?_) fun γ => ?_))).trans ?_)
  · rw [map_sub, ← hA, ← hB, Rat.cast_sub]
    rfl
  · rw [← hA]
    rfl
  · rw [map_sub, LinearMap.sub_apply, halt A]
    simp

end FloerAnalysis.TripleManifold

end
