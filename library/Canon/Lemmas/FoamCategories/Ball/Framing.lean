/-
Framings of links of linked balls and of cobordisms between them.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.FurtherNotions.BoundaryTangent

/-!
# Framed cobordisms of linked balls

A framing of a cobordism has one vector at each point of the surface.  Those on the outer sphere are
the framing of the outer link, and those on the inner sphere are the framing of the inner link,
carried in.  Equivalences and isotopies relative to both spheres keep the framings of the links, in
a composite the two framings of the middle link agree, and a cylinder has one framing at both ends.

## Main results

* `FoamCat.BallCobordism.bijOn_framing`: one vector at each point.
* `FoamCat.BallCobordism.linearIndependent_framing`: it is nowhere tangent to the surface.
* `FoamCat.BallCobordism.outer_eq`, `FoamCat.BallCobordism.inner_eq`: the framings of the two links.
* `FoamCat.BallCobordism.Equivalent.framings_eq`, `FoamCat.BallCobordism.IsComposite.framings_eq`,
  `FurtherNotions.LinkedBalls.IsCylinder.inner_eq_outer`: how the relations treat them.
* `FoamCat.BallCobordism.isFraming_image`: diffeomorphisms of the outer ball carry framings along.
* `FoamCat.BallCobordism.unframe`: a morphism without its framings; the relations are kept.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function

noncomputable section

namespace FoamCat

/-- A framing of a link has one vector at each point of the link. -/
theorem BallLink.IsFraming.bijOn {X : BallLink} {N : Set (TangentBundle (𝓡∂ 4) X.space)}
    (h : X.IsFraming N) : BijOn Bundle.TotalSpace.proj N X.link.carrier := by
  obtain ⟨⟨K, hK, rfl⟩, -⟩ := h
  obtain ⟨n, L, ν, -, hp, hν, -, ht, hf⟩ := K.exists_parametrization'
  have hc : X.link.carrier = {x | ∃ i t, x = L i t} := by
    rw [← hK, Lasagna.OrientedFramedLink.carrier, ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  rw [hf, hc]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, t, rfl⟩
    exact ⟨i, t, hν i t⟩
  · rintro _ ⟨i, t, rfl⟩ _ ⟨j, s, rfl⟩ e
    rw [hν, hν] at e
    obtain ⟨rfl, k, hk⟩ := L.injective e
    rw [show t = s + k * (2 * Real.pi) by linarith]
    exact (hp i).int_mul k s
  · rintro _ ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, hν i t⟩

section Relations

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]

/-- Two maps that agree on the boundary have the same values on the vectors tangent to it. -/
theorem tangentMap_eq_of_eqOn_boundary {F G : M → N} (hF : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ F)
    (hG : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ G) (h : EqOn F G ((𝓡∂ 4).boundary M))
    {v : TangentBundle (𝓡∂ 4) M} (hv : v.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) v.1)
    (hb : v.1 ∈ (𝓡∂ 4).boundary M) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) F v = tangentMap (𝓡∂ 4) (𝓡∂ 4) G v := by
  obtain ⟨x, v⟩ := v
  have key : ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) x,
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) F x w : EuclideanSpace ℝ (Fin 4)) =
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) G x w : EuclideanSpace ℝ (Fin 4)) := fun w hw => by
    refine Submodule.span_induction ?_ ?_ (fun a b _ _ h1 h2 => ?_) (fun c a _ h1 => ?_) hw
    · rintro _ ⟨ε, hε, p, hp, hpb, rfl, rfl⟩
      have h0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
      have hpd := (hp.contMDiffAt h0).mdifferentiableAt (by simp)
      have e : F ∘ p =ᶠ[𝓝 0] G ∘ p := by
        filter_upwards [h0] with t ht using h (hpb t ht)
      have h1 := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) (hF.mdifferentiableAt (by simp)) hpd) (1 : ℝ)
      have h2 := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) (hG.mdifferentiableAt (by simp)) hpd) (1 : ℝ)
      exact h1.symm.trans ((DFunLike.congr_fun e.mfderiv_eq (1 : ℝ)).trans h2)
    · exact (map_zero _).trans (map_zero _).symm
    · exact (map_add _ a b).trans ((congrArg₂ (· + ·) h1 h2).trans (map_add _ a b).symm)
    · exact (map_smul _ c a).trans ((congrArg (c • ·) h1).trans (map_smul _ c a).symm)
  exact Bundle.TotalSpace.ext (h hb) (heq_of_eq (key v hv))

/-- A map that carries the boundary to the unit sphere carries the vectors tangent to the boundary
to vectors perpendicular to the radius. -/
theorem inner_eq_zero_of_mem_boundaryTangentSpace {κ : M → EuclideanSpace ℝ (Fin 4)}
    (hκ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ κ) (hb : ∀ x ∈ (𝓡∂ 4).boundary M, ‖κ x‖ = 1)
    {v : TangentBundle (𝓡∂ 4) M} (hv : v.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) v.1) :
    ⟪κ v.1, ((tangentMap (𝓡∂ 4) (𝓡 4) κ v).2 : EuclideanSpace ℝ (Fin 4))⟫ = 0 := by
  obtain ⟨x, v⟩ := v
  let D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡∂ 4) (𝓡 4) κ x).toLinearMap
  have hle : Manifold.boundaryTangentSpace (𝓡∂ 4) x ≤
      LinearMap.ker ((innerₗ (EuclideanSpace ℝ (Fin 4)) (κ x)).comp D) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ε, hε, p, hp, hpb, rfl, rfl⟩
    have h0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
    have hpd := (hp.contMDiffAt h0).mdifferentiableAt (by simp)
    have hd := (mdifferentiableAt_iff_differentiableAt.1
      ((hκ.mdifferentiableAt (by simp)).comp (0 : ℝ) hpd)).hasDerivAt
    have h1 := (hd.inner ℝ hd).congr_of_eventuallyEq (f₁ := fun _ => 1) <| by
      filter_upwards [h0] with t ht
      rw [real_inner_self_eq_norm_sq, Function.comp_apply, hb _ (hpb t ht), one_pow]
    have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    rw [real_inner_comm, ← two_mul, mul_eq_zero, or_iff_right two_ne_zero, real_inner_comm,
      ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
      mfderiv_comp (0 : ℝ) (hκ.mdifferentiableAt (by simp)) hpd] at h2
    exact h2
  exact hle hv

end Relations

namespace BallCobordism

variable {X Y Z : BallLink}

/-- A framing has one vector at each point of the surface. -/
theorem bijOn_framing (f : BallCobordism X Y true) :
    BijOn Bundle.TotalSpace.proj f.framing f.surface.carrier := by
  obtain ⟨S, hS, -, hN⟩ := f.isFraming'.2.2.1
  obtain ⟨T, _, _, _, _, _, -, ι, ν, -, hι, -, -, hν, -, hc, -, -, hn⟩ := S.exists_parametrization'
  rw [← hS, ← hN, hc, hn]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, (hν s).symm⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ e
    rw [hν, hν] at e
    rw [hι e]
  · rintro _ ⟨s, rfl⟩
    exact ⟨ν s, ⟨s, rfl⟩, hν s⟩

variable {framed : Bool}

/-- The vectors of a framing stand at points of the surface. -/
theorem proj_mem_carrier (f : BallCobordism X Y framed) {v : TangentBundle (𝓡∂ 4) Y.space}
    (hv : v ∈ f.framing) : v.proj ∈ f.surface.carrier := by
  cases framed with
  | false => exact absurd hv (f.isFraming'.2.2 ▸ notMem_empty v)
  | true => exact f.bijOn_framing.mapsTo hv

/-- The surface meets the outer sphere in the link only. -/
theorem mem_link_of_mem_boundary (f : BallCobordism X Y framed) {y : Y.space}
    (hy : y ∈ (𝓡∂ 4).boundary Y.space) (hS : y ∈ f.surface.carrier) : y ∈ Y.link.carrier := by
  obtain ⟨ε, c, h0, -, hinj, -, h1, -, -, h4, -⟩ := f.collar_outer'
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := h1.ge hy
  obtain rfl : t = 0 := ht
  obtain ⟨q, ⟨hq, i, s, hs⟩, he⟩ := h4.le ⟨hS, mem_image_of_mem c ⟨mem_univ _, le_rfl, h0⟩⟩
  rw [hinj hq ⟨mem_univ _, le_rfl, h0⟩ he] at hs
  exact mem_iUnion.2 ⟨i, s, hs.symm⟩

/-- The surface meets the inner ball in the image of the link only. -/
theorem mem_link_of_embedding_mem (f : BallCobordism X Y framed) {x : X.space}
    (hS : f.embedding x ∈ f.surface.carrier) : x ∈ X.link.carrier := by
  have hx : x ∈ (𝓡∂ 4).boundary X.space :=
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_left fun h =>
      f.surface_subset' hS (mem_image_of_mem _ h)
  obtain ⟨ε, c, h0, -, hinj, -, h1, -, -, h4, -⟩ := f.collar_inner'
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, he'⟩ := h1.ge (mem_image_of_mem f.embedding hx)
  obtain rfl : t = 0 := ht
  obtain ⟨q, ⟨hq, i, s, hs⟩, he⟩ :=
    h4.le ⟨he'.symm ▸ hS, mem_image_of_mem c ⟨mem_univ _, le_rfl, h0⟩⟩
  rw [hinj hq ⟨mem_univ _, le_rfl, h0⟩ he] at hs
  exact mem_iUnion.2 ⟨i, s, f.injective_embedding' (hs.symm.trans he')⟩

/-- The embedding is injective on tangent vectors. -/
theorem injective_tangentMap_embedding (f : BallCobordism X Y framed) :
    Injective (tangentMap (𝓡∂ 4) (𝓡∂ 4) f.embedding) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := f.injective_embedding' (congrArg Bundle.TotalSpace.proj h)
  obtain ⟨A, hA, -⟩ := f.preserves_embedding' x
  have h' := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  exact congrArg (Bundle.TotalSpace.mk x) (A.injective ((hA v).trans (h'.trans (hA w).symm)))

/-- The framing of the outer link consists of the vectors of the framing of the surface on the outer
sphere. -/
theorem outer_eq (f : BallCobordism X Y framed) :
    f.outer = {v ∈ f.framing | v.proj ∈ (𝓡∂ 4).boundary Y.space} := by
  cases framed with
  | false => rw [f.isFraming'.2.1, f.isFraming'.2.2, sep_empty]
  | true =>
    have hb := f.isFraming'.2.1.bijOn
    ext v
    constructor
    · exact fun hv => ⟨f.isFraming'.2.2.2 (Or.inr hv), Y.link_subset_boundary' (hb.mapsTo hv)⟩
    · rintro ⟨hv, hvb⟩
      obtain ⟨w, hw, e⟩ :=
        hb.surjOn (f.mem_link_of_mem_boundary hvb (f.bijOn_framing.mapsTo hv))
      exact f.bijOn_framing.injOn hv (f.isFraming'.2.2.2 (Or.inr hw)) e.symm ▸ hw

/-- The framing of the inner link consists of the vectors that the embedding carries to the framing
of the surface. -/
theorem inner_eq (f : BallCobordism X Y framed) :
    f.inner = tangentMap (𝓡∂ 4) (𝓡∂ 4) f.embedding ⁻¹' f.framing := by
  cases framed with
  | false => rw [f.isFraming'.1, f.isFraming'.2.2, preimage_empty]
  | true =>
    ext v
    constructor
    · exact fun hv => f.isFraming'.2.2.2 (Or.inl (mem_image_of_mem _ hv))
    · intro hv
      obtain ⟨w, hw, e⟩ := f.isFraming'.1.bijOn.surjOn
        (f.mem_link_of_embedding_mem (f.bijOn_framing.mapsTo hv))
      refine f.injective_tangentMap_embedding (f.bijOn_framing.injOn hv
        (f.isFraming'.2.2.2 (Or.inl (mem_image_of_mem _ hw))) ?_) ▸ hw
      exact congrArg f.embedding e.symm

/-- Two sets of vectors over the same points, one at each, are equal if one contains the other. -/
theorem eq_of_subset_of_bijOn {A B : Set (TangentBundle (𝓡∂ 4) X.space)} {C : Set X.space}
    (h : A ⊆ B) (hA : BijOn Bundle.TotalSpace.proj A C) (hB : BijOn Bundle.TotalSpace.proj B C) :
    A = B :=
  h.antisymm fun v hv => by
    obtain ⟨w, hw, e⟩ := hA.surjOn (hB.mapsTo hv)
    exact hB.injOn hv (h hw) e.symm ▸ hw

/-- The vectors of the framing of the outer link are tangent to the sphere. -/
theorem mem_boundaryTangentSpace_of_mem_outer (f : BallCobordism X Y framed)
    {v : TangentBundle (𝓡∂ 4) Y.space} (hv : v ∈ f.outer) :
    v.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) v.1 ∧ v.1 ∈ (𝓡∂ 4).boundary Y.space := by
  cases framed with
  | false => exact absurd hv (f.isFraming'.2.1 ▸ notMem_empty v)
  | true =>
    exact ⟨f.isFraming'.2.1.2 v hv, Y.link_subset_boundary' (f.isFraming'.2.1.bijOn.mapsTo hv)⟩

/-- The vectors of the framing of the inner link are tangent to the sphere. -/
theorem mem_boundaryTangentSpace_of_mem_inner (f : BallCobordism X Y framed)
    {v : TangentBundle (𝓡∂ 4) X.space} (hv : v ∈ f.inner) :
    v.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) v.1 ∧ v.1 ∈ (𝓡∂ 4).boundary X.space := by
  cases framed with
  | false => exact absurd hv (f.isFraming'.1 ▸ notMem_empty v)
  | true => exact ⟨f.isFraming'.1.2 v hv, X.link_subset_boundary' (f.isFraming'.1.bijOn.mapsTo hv)⟩

/-- A map of the outer ball that fixes its sphere and carries the framing of one morphism to that of
another, and the inner sphere point by point, keeps the framings of the links. -/
theorem framings_eq {f g : BallCobordism X Y framed} {ψ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hψ : ∀ y ∈ (𝓡∂ 4).boundary Y.space, ψ y = y)
    (he : ∀ x ∈ (𝓡∂ 4).boundary X.space, ψ (f.embedding x) = g.embedding x)
    (h : tangentMap (𝓡∂ 4) (𝓡∂ 4) ψ '' f.framing = g.framing) :
    f.inner = g.inner ∧ f.outer = g.outer := by
  cases framed
  · exact ⟨f.isFraming'.1.trans g.isFraming'.1.symm, f.isFraming'.2.1.trans g.isFraming'.2.1.symm⟩
  constructor
  · refine eq_of_subset_of_bijOn (fun v hv => ?_) f.isFraming'.1.bijOn g.isFraming'.1.bijOn
    obtain ⟨h1, h2⟩ := f.mem_boundaryTangentSpace_of_mem_inner hv
    have e := tangentMap_eq_of_eqOn_boundary (ψ.contMDiff.comp f.contMDiff_embedding')
      g.contMDiff_embedding' he h1 h2
    rw [tangentMap_comp (ψ.mdifferentiable (by simp))
      (f.contMDiff_embedding'.mdifferentiable (by simp))] at e
    rw [inner_eq, mem_preimage] at hv ⊢
    exact h ▸ ⟨_, hv, e⟩
  · refine eq_of_subset_of_bijOn (fun v hv => ?_) f.isFraming'.2.1.bijOn g.isFraming'.2.1.bijOn
    obtain ⟨h1, h2⟩ := f.mem_boundaryTangentSpace_of_mem_outer hv
    have e := tangentMap_eq_of_eqOn_boundary ψ.contMDiff contMDiff_id hψ h1 h2
    rw [tangentMap_id] at e
    rw [outer_eq] at hv ⊢
    exact ⟨h ▸ ⟨v, hv.1, e⟩, h2⟩

/-- Equivalent morphisms have the same framings of the links. -/
theorem Equivalent.framings_eq {f g : BallCobordism X Y framed} {rel : Bool}
    (h : f.Equivalent g rel) : f.inner = g.inner ∧ f.outer = g.outer := by
  obtain ⟨ψ, hψ, -, he, -, -, hn⟩ := h
  exact BallCobordism.framings_eq (fun y hy => hψ.2.2 1 y hy) he hn

/-- In a composite the two framings of the middle link agree, and the framings of the other two
links are those of the composite. -/
theorem IsComposite.framings_eq {f : BallCobordism X Y framed} {g : BallCobordism Y Z framed}
    {h : BallCobordism X Z framed} (hc : h.IsComposite f g) :
    h.inner = f.inner ∧ f.outer = g.inner ∧ h.outer = g.outer := by
  cases framed
  · exact ⟨h.isFraming'.1.trans f.isFraming'.1.symm, f.isFraming'.2.1.trans g.isFraming'.1.symm,
      h.isFraming'.2.1.trans g.isFraming'.2.1.symm⟩
  obtain ⟨U, V, φ, χ, -, hU, hφ, -, hV, hχ, he, -, -, hn⟩ := hc
  have hgφ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => g.embedding (φ 1 y) :=
    g.contMDiff_embedding'.comp (φ 1).contMDiff
  refine ⟨?_, ?_, ?_⟩
  · refine (eq_of_subset_of_bijOn (fun v hv => ?_) f.isFraming'.1.bijOn h.isFraming'.1.bijOn).symm
    rw [inner_eq, mem_preimage] at hv ⊢
    have e : (fun y => g.embedding (φ 1 y)) ∘ f.embedding = h.embedding := funext fun x =>
      (congrArg g.embedding (hφ.2.2 1 _ (Or.inl (hU (mem_range_self x))))).trans (he x).symm
    rw [hn, ← e, tangentMap_comp (hgφ.mdifferentiable (by simp))
      (f.contMDiff_embedding'.mdifferentiable (by simp))]
    exact Or.inr (mem_image_of_mem _ hv)
  · refine eq_of_subset_of_bijOn (fun v hv => ?_) f.isFraming'.2.1.bijOn g.isFraming'.1.bijOn
    obtain ⟨w, hw, hwv⟩ := g.isFraming'.1.bijOn.surjOn (f.isFraming'.2.1.bijOn.mapsTo hv)
    obtain ⟨h1, h2⟩ := f.mem_boundaryTangentSpace_of_mem_outer hv
    obtain ⟨h3, h4⟩ := g.mem_boundaryTangentSpace_of_mem_inner hw
    have e1 := tangentMap_eq_of_eqOn_boundary hgφ g.contMDiff_embedding'
      (fun y hy => congrArg g.embedding (hφ.2.2 1 y (Or.inr hy))) h1 h2
    have e2 := tangentMap_eq_of_eqOn_boundary ((χ 1).contMDiff.comp g.contMDiff_embedding')
      g.contMDiff_embedding' (fun y hy => hχ.2.2 1 _ (Or.inr (mem_image_of_mem _ hy))) h3 h4
    rw [tangentMap_comp ((χ 1).mdifferentiable (by simp))
      (g.contMDiff_embedding'.mdifferentiable (by simp))] at e2
    have m1 : tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding v ∈ h.framing :=
      hn ▸ Or.inr ⟨v, (f.outer_eq ▸ hv).1, e1⟩
    have m2 : tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding w ∈ h.framing :=
      hn ▸ Or.inl ⟨_, g.inner_eq.le hw, e2⟩
    exact g.injective_tangentMap_embedding (h.bijOn_framing.injOn m1 m2
      (congrArg g.embedding hwv.symm)) ▸ hw
  · refine (eq_of_subset_of_bijOn (fun v hv => ?_) g.isFraming'.2.1.bijOn
      h.isFraming'.2.1.bijOn).symm
    obtain ⟨h1, h2⟩ := g.mem_boundaryTangentSpace_of_mem_outer hv
    have e := tangentMap_eq_of_eqOn_boundary (χ 1).contMDiff contMDiff_id
      (fun y hy => hχ.2.2 1 y (Or.inl (hV hy))) h1 h2
    rw [tangentMap_id] at e
    rw [outer_eq] at hv ⊢
    exact ⟨hn ▸ Or.inl ⟨v, hv.1, e⟩, h2⟩

/-- The vectors tangent to the boundary come from any parametrisation of it by a 3-manifold. -/
theorem exists_mfderiv_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {j : M → X.space}
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hb : ∀ q, j q ∈ (𝓡∂ 4).boundary X.space) {p : M}
    (hi : Injective (mfderiv (𝓡 3) (𝓡∂ 4) j p)) {v : TangentSpace (𝓡∂ 4) (j p)}
    (hv : v ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) (j p)) :
    ∃ w, mfderiv (𝓡 3) (𝓡∂ 4) j p w = v := by
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 3) (𝓡∂ 4) j p).toLinearMap
  let B : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Manifold.boundaryTangentSpace (𝓡∂ 4) (j p)
  have hle : LinearMap.range D ≤ B := by
    rintro _ ⟨w, rfl⟩
    exact FurtherNotions.BoundaryTangent.mfderiv_mem_of_boundaryless Filter.univ_mem hj.contMDiffOn
      (fun q _ => hb q) w
  have h3 : Module.finrank ℝ (LinearMap.range D) = 3 :=
    (LinearMap.finrank_range_of_inj hi).trans finrank_euclideanSpace_fin
  have h4 : Module.finrank ℝ B < 4 := by
    refine (Submodule.finrank_lt fun h => ?_).trans_eq finrank_euclideanSpace_fin
    have h1 := (Manifold.mem_boundaryTangentSpace_iff (hb p)
      (EuclideanSpace.single 0 (1 : ℝ))).1 (h.ge trivial)
    simp at h1
  exact (Submodule.eq_of_le_of_finrank_le hle (Nat.le_of_lt_succ (h3.symm ▸ h4))).ge hv

/-- A cylinder has one framing at both ends. -/
theorem _root_.FurtherNotions.LinkedBalls.IsCylinder.inner_eq_outer {c : BallCobordism X X framed}
    (h : FurtherNotions.LinkedBalls.IsCylinder c) : c.inner = c.outer := by
  cases framed
  · exact c.isFraming'.1.trans c.isFraming'.2.1.symm
  obtain ⟨Θ, h1, -, -, -, h5, h6, -, h8⟩ := h
  refine (eq_of_subset_of_bijOn (fun v hv => ?_) c.isFraming'.2.1.bijOn
    c.isFraming'.1.bijOn).symm
  obtain ⟨ht, hb⟩ := c.mem_boundaryTangentSpace_of_mem_outer hv
  have hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p => Θ (p, 1) :=
    h1.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun p => ⟨mem_univ _, by norm_num⟩
  obtain ⟨x, v⟩ := v
  obtain ⟨p, rfl⟩ := h5.2.2.1.ge hb
  obtain ⟨w, rfl⟩ := exists_mfderiv_eq hj (fun q => h5.2.2.1.le (mem_range_self q))
    (h5.2.2.2.1 p) ht
  have h0 := h8 ⟨p, w⟩ hv 0 ⟨le_rfl, zero_le_one⟩
  rw [show (fun p => Θ (p, 0)) = c.embedding ∘ fun p => Θ (p, 1) from funext h6,
    tangentMap_comp (c.contMDiff_embedding'.mdifferentiable (by simp))
      (hj.mdifferentiable (by simp))] at h0
  rw [inner_eq]
  exact h0

/-- The framing is nowhere tangent to the surface. -/
theorem linearIndependent_framing (f : BallCobordism X Y true) {y : Y.space}
    {u v w : TangentSpace (𝓡∂ 4) y}
    (huv : ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈
      f.surface.frames) (hw : (⟨y, w⟩ : TangentBundle (𝓡∂ 4) Y.space) ∈ f.framing) :
    LinearIndependent ℝ ![u, v, w] := by
  obtain ⟨S, -, hF, hN⟩ := f.isFraming'.2.2.1
  obtain ⟨T, _, _, _, _, _, oT, ι, ν, -, hι, hιd, -, hν, hνt, -, -, hf, hn⟩ :=
    S.exists_parametrization'
  rw [← hF, hf] at huv
  rw [← hN, hn] at hw
  obtain ⟨s, b, -, hb⟩ := huv
  obtain ⟨m, hm⟩ := hw
  obtain rfl : y = ι s := congrArg (fun p : TangentBundle (𝓡∂ 4) Y.space ×
    TangentBundle (𝓡∂ 4) Y.space => p.1.proj) hb
  simp only [Prod.mk.injEq, Bundle.TotalSpace.mk_inj] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain rfl : m = s := hι ((hν m).symm.trans (congrArg Bundle.TotalSpace.proj hm))
  have hw : ∀ z : TangentSpace (𝓡∂ 2) m, w ≠ mfderiv (𝓡∂ 2) (𝓡∂ 4) ι m z := fun z e =>
    hνt m z (hm.trans (congrArg (Bundle.TotalSpace.mk (ι m)) e))
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have hz : mfderiv (𝓡∂ 2) (𝓡∂ 4) ι m (g 0 • b 0 + g 1 • b 1) + g 2 • w = 0 := by
    rw [map_add, map_smul, map_smul]
    exact hg
  have h2 : g 2 = 0 := by
    by_contra h2
    refine hw (-(g 2)⁻¹ • (g 0 • b 0 + g 1 • b 1)) ?_
    rw [map_smul, eq_neg_of_add_eq_zero_left hz, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ h2]
  rw [h2, zero_smul, add_zero] at hz
  have h01 := (Fintype.linearIndependent_iff.1 b.linearIndependent) ![g 0, g 1]
    (by simpa using hιd m (hz.trans (map_zero _).symm))
  intro k
  fin_cases k
  exacts [h01 0, h01 1, h2]

/-- A diffeomorphism of the outer ball that fixes its sphere and carries the inner sphere to another
one, point by point, carries the framing of a cobordism to one with the same ends. -/
theorem isFraming_image (f : BallCobordism X Y framed) {e : X.space → Y.space}
    (hes : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e) (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (ho : ∀ y ∈ (𝓡∂ 4).boundary Y.space, T y = y)
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f.embedding x) = e x) :
    match (generalizing := false) framed with
    | true => X.IsFraming f.inner ∧ Y.IsFraming f.outer ∧
      (∃ S : Lasagna.Surface (𝓡∂ 4) Y.space, S.carrier = T '' f.surface.carrier ∧
        S.frames = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) ''
          f.surface.frames ∧ S.normal = tangentMap (𝓡∂ 4) (𝓡∂ 4) T '' f.framing) ∧
      tangentMap (𝓡∂ 4) (𝓡∂ 4) e '' f.inner ∪ f.outer ⊆
        tangentMap (𝓡∂ 4) (𝓡∂ 4) T '' f.framing
    | false => f.inner = ∅ ∧ f.outer = ∅ ∧ tangentMap (𝓡∂ 4) (𝓡∂ 4) T '' f.framing = ∅ := by
  cases framed with
  | false => exact ⟨f.isFraming'.1, f.isFraming'.2.1, by rw [f.isFraming'.2.2, image_empty]⟩
  | true =>
    obtain ⟨h1, h2, ⟨S, hc, hf, hn⟩, h3⟩ := f.isFraming'
    refine ⟨h1, h2, ⟨S.push T, congrArg (T '' ·) hc, congrArg (Prod.map _ _ '' ·) hf,
      congrArg (tangentMap (𝓡∂ 4) (𝓡∂ 4) T '' ·) hn⟩, ?_⟩
    rintro _ (⟨v, hv, rfl⟩ | hv)
    · obtain ⟨ht, hvb⟩ := f.mem_boundaryTangentSpace_of_mem_inner hv
      refine ⟨_, h3 (Or.inl (mem_image_of_mem _ hv)), ?_⟩
      rw [← tangentMap_eq_of_eqOn_boundary (T.contMDiff.comp f.contMDiff_embedding')
        hes hb ht hvb, tangentMap_comp (T.mdifferentiable (by simp))
          (f.contMDiff_embedding'.mdifferentiable (by simp))]
      rfl
    · obtain ⟨ht, hvb⟩ := f.mem_boundaryTangentSpace_of_mem_outer hv
      have e := tangentMap_eq_of_eqOn_boundary T.contMDiff contMDiff_id ho ht hvb
      rw [tangentMap_id] at e
      exact ⟨_, h3 (Or.inr hv), e⟩

/-- The morphism without its framings. -/
def unframe (f : BallCobordism X Y framed) : BallCobordism X Y :=
  { f with
    inner := ∅
    outer := ∅
    framing := ∅
    isFraming' := ⟨rfl, rfl, rfl⟩ }

/-- Composites stay composites without their framings. -/
theorem IsComposite.unframe {f : BallCobordism X Y framed} {g : BallCobordism Y Z framed}
    {h : BallCobordism X Z framed} (hc : h.IsComposite f g) :
    h.unframe.IsComposite f.unframe g.unframe := by
  obtain ⟨U, V, φ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hc
  exact ⟨U, V, φ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9, by simp [BallCobordism.unframe]⟩

/-- Equivalent morphisms stay equivalent without their framings. -/
theorem Equivalent.unframe {f g : BallCobordism X Y framed} {rel : Bool} (h : f.Equivalent g rel) :
    f.unframe.Equivalent g.unframe rel := by
  obtain ⟨ψ, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨ψ, h1, h2, h3, h4, h5, by simp [BallCobordism.unframe]⟩

/-- Cylinders stay cylinders without their framings. -/
theorem _root_.FurtherNotions.LinkedBalls.IsCylinder.unframe {c : BallCobordism X X framed}
    (h : FurtherNotions.LinkedBalls.IsCylinder c) : FurtherNotions.LinkedBalls.IsCylinder c.unframe := by
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨Θ, h1, h2, h3, h4, h5, h6, h7, by simp [BallCobordism.unframe]⟩

end BallCobordism

end FoamCat

end
