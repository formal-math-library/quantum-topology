import Canon.Bridge.Proofs.Virtual.SurfaceLinkModel
import Canon.Lemmas.Knot.Isotopy

/-!
# Links in thickened surfaces

A link in a thickened closed oriented surface is a `Canon.LinkInThickenedSurface`, with a surface
charted over the plane, heights in `(0, 1)` and curves of period one, or a `Virtual.SurfaceLink`,
with a surface over any model of dimension two, heights in `[0, 1]` strictly inside and curves of
period `2π`. The links of the first kind are exactly those of the second kind whose surface is
charted over the plane, and every link of the second kind is carried to such a one by an orientation
preserving diffeomorphism of the surfaces.

## Main results

* `Published.Links.SurfaceLink.equiv`: the bijection with the links over surfaces charted over the
  plane.
* `Published.Links.SurfaceLink.exists_isProductIsomorphic`: every `Virtual.SurfaceLink` is
  isomorphic to one that comes from a `Canon.LinkInThickenedSurface`.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Published.Links.SurfaceLink

/-- A link whose number of components is known in two forms. -/
private theorem exists_link_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n m : ℕ} (h : n = m) (K : Knot.Link I M n) :
    ∃ K' : Knot.Link I M m, ∀ i t, K' (Fin.cast h i) t = K i t := by
  subst h
  exact ⟨K, fun _ _ => rfl⟩

variable (L : Canon.LinkInThickenedSurface)

/-- The curves of a link, with period `2π` and heights in the closed interval, form a link of the
thickened surface. -/
theorem exists_link : ∃ K : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (L.surface.carrier × unitInterval)
    L.link.numComponents, ∀ i t, K i t = ((L.link.curve i (t / (2 * π))).1,
      ⟨(L.link.curve i (t / (2 * π))).2, Ioo_subset_Icc_self (L.link.curve i _).2.2⟩) := by
  obtain ⟨P, e, -, h, hc⟩ := Virtual.SurfaceLink.exists_models L
  obtain ⟨K, hK⟩ := exists_link_cast h
    (P.link.mapDiffeo (e.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)))
  refine ⟨K, fun i t => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ j, Fin.cast h j = i := ⟨Fin.cast h.symm i, rfl⟩
  obtain ⟨h1, h2⟩ := hc i (t / (2 * π))
  rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at h1 h2
  rw [hK]
  exact Prod.ext h1.symm (Subtype.ext h2.symm)

/-- The link in the thickened surface `S × [0, 1]`, with curves of period `2π`. -/
def link : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (L.surface.carrier × unitInterval)
    L.link.numComponents :=
  (exists_link L).choose

/-- The link passes through the same points, `2π` times as slowly. -/
theorem link_apply (i : Fin L.link.numComponents) (t : ℝ) :
    link L i t = ((L.link.curve i (t / (2 * π))).1,
      ⟨(L.link.curve i (t / (2 * π))).2, Ioo_subset_Icc_self (L.link.curve i _).2.2⟩) :=
  (exists_link L).choose_spec i t

/-- The official link of a `Canon.LinkInThickenedSurface`: the same surface with the same charts and
orientation, and the same link. -/
def toSurfaceLink : Virtual.SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := L.surface.carrier
  orientation := Manifold.Orientation.ofOther L.surface.orientation
  n := L.link.numComponents
  link := link L
  mem_interior i t := by
    rw [link_apply]
    exact (L.link.curve i _).2.2
  meets x := by
    obtain ⟨i, t, hit⟩ := L.meets_component x.1
    refine ⟨i, 2 * π * t, (isPreconnected_connectedComponent.prod
      isPreconnected_univ).subset_connectedComponent (x := x)
      ⟨mem_connectedComponent, mem_univ _⟩ ⟨?_, mem_univ _⟩⟩
    rw [link_apply, mul_div_cancel_left₀ _ (by positivity : (2 * π) ≠ 0)]
    exact hit

/-- The model with corners of a manifold, together with its vector space and its model space. -/
abbrev AnyModel : Type 1 :=
  Σ' (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (H : Type)
    (_ : TopologicalSpace H), ModelWithCorners ℝ E H

/-- The surface of the link is charted over the plane. -/
def IsOverPlane (P : Virtual.SurfaceLink) : Prop :=
  (⟨P.E, P.normedAddCommGroup, P.normedSpace, P.H, P.topologicalSpaceH, P.model⟩ : AnyModel) =
    ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, EuclideanSpace ℝ (Fin 2),
      inferInstance, 𝓡 2⟩

/-- The official form of a link over a surface charted over the plane determines the link. -/
theorem toSurfaceLink_injective : Function.Injective toSurfaceLink := by
  intro L M h
  have hL := link_apply L
  have hM := link_apply M
  obtain @⟨@⟨S, i₁, i₂, i₃, i₄, i₅, o⟩, ⟨n, γ, hγ⟩, hm⟩ := L
  obtain @⟨@⟨S', j₁, j₂, j₃, j₄, j₅, o'⟩, ⟨n', γ', hγ'⟩, hm'⟩ := M
  simp only [toSurfaceLink, Virtual.SurfaceLink.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨rfl, h₁, h₂, ho, rfl, h⟩ := h
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := Manifold.Orientation.otherEquiv.symm.injective (eq_of_heq ho)
  have hγγ' : γ = γ' := by
    funext i t
    have e := (hL i (2 * π * t)).symm.trans
      ((congrArg (fun K => K i (2 * π * t)) (eq_of_heq h)).trans (hM i (2 * π * t)))
    simp only [mul_div_cancel_left₀ t (by positivity : (2 * π) ≠ 0)] at e
    exact Prod.ext (congrArg Prod.fst e :)
      (Subtype.ext (congrArg (fun p => (p.2 : ℝ)) e :))
  subst hγγ'
  rfl

/-- A link over a surface charted over the plane is the official form of a
`Canon.LinkInThickenedSurface`. -/
theorem exists_toSurfaceLink_eq {P : Virtual.SurfaceLink} (h : IsOverPlane P) :
    ∃ L, toSurfaceLink L = P := by
  obtain @⟨E, iE, iE', H, iH, I, hE, S, iS, iS', iS'', i2, ic, ib, o, n, K, hK, hm⟩ := P
  unfold IsOverPlane at h
  dsimp only at h
  cases h
  let P : Virtual.SurfaceLink := ⟨EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2), 𝓡 2, hE, S,
    o, n, K, hK, hm⟩
  let T : Canon.ClosedOrientedManifold 2 := ⟨S, o.toOther⟩
  let e : P.S ≃ₘ^∞⟮P.model, 𝓡 2⟯ T.carrier := Diffeomorph.refl (𝓡 2) S ∞
  let L : Canon.LinkInThickenedSurface :=
    { surface := T
      link := ⟨n, _, P.isSurfaceLinkFamily_read e K hK⟩
      meets_component := fun x => by
        obtain ⟨i, t, hit⟩ := hm (x, 0)
        refine ⟨i, t / (2 * π), ?_⟩
        have h1 := (isPreconnected_connectedComponent.image _
          continuous_fst.continuousOn).subset_connectedComponent
          (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hit)
        show (K i (2 * π * (t / (2 * π)))).1 ∈ _
        rwa [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] }
  refine ⟨L, ?_⟩
  have hlink : link L = K := Knot.Link.ext fun i t => by
    rw [link_apply]
    refine Prod.ext ?_ (Subtype.ext ((Virtual.coe_openHeight (hK i _)).trans ?_))
    · show (K i (2 * π * (t / (2 * π)))).1 = _
      rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
    · rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  unfold toSurfaceLink
  congr 1

/-- The surface of the official form is charted over the plane. -/
theorem isOverPlane_toSurfaceLink : IsOverPlane (toSurfaceLink L) :=
  rfl

/-- **The links `Canon.LinkInThickenedSurface` are the links `Virtual.SurfaceLink` over surfaces
charted over the plane.** The bijection `toSurfaceLink` keeps the surface, its charts and its
orientation and the number of the components, and by `link_apply` it keeps the points of the link,
with parameters `2π` times as long. -/
def equiv : Canon.LinkInThickenedSurface ≃ {P : Virtual.SurfaceLink // IsOverPlane P} :=
  Equiv.ofBijective (fun L => ⟨toSurfaceLink L, isOverPlane_toSurfaceLink L⟩)
    ⟨fun _ _ h => toSurfaceLink_injective (congrArg Subtype.val h),
      fun P => (exists_toSurfaceLink_eq P.2).imp fun _ h => Subtype.ext h⟩

/-- The bijection is `toSurfaceLink`. -/
@[simp]
theorem coe_equiv : (equiv L : Virtual.SurfaceLink) = toSurfaceLink L :=
  rfl

/-- **Every `Virtual.SurfaceLink`, over any model, is isomorphic to one over the plane**: an
orientation preserving diffeomorphism of the surfaces, times the identity of the interval, carries
it to the official form of a `Canon.LinkInThickenedSurface`, labels and parameters included. -/
theorem exists_isProductIsomorphic (P : Virtual.SurfaceLink) :
    ∃ L, P.IsProductIsomorphic (toSurfaceLink L) := by
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  refine ⟨L, hL.isProductIsomorphic ⟨Diffeomorph.refl _ _ _,
    Manifold.Orientation.preserves_diffeomorph_refl _, rfl, fun i t => ?_⟩⟩
  have h := link_apply L i (2 * π * t)
  rw [mul_div_cancel_left₀ t (by positivity : (2 * π) ≠ 0)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg (fun p => (p.2 : ℝ)) h).symm⟩

end Published.Links.SurfaceLink

end
