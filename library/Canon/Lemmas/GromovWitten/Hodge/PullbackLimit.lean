/-
Limits of pull-backs of regular differentials.
-/
import Canon.Lemmas.GromovWitten.Hodge.Limit
import Canon.Lemmas.GromovWitten.Hodge.Pullback

/-!
# Limits of pull-backs of regular differentials

Let stable curves `D' a` converge to `C'` by maps `h' a`, and stable curves `D a` to `C` by maps
`h a` which are restrictions of `h' a` along open embeddings `i : C → C'` and `d a : D a → D' a`.
When regular differentials on `D' a` tend to one on `C'`, their pull-backs to `D a` tend to the
pull-back to `C`.

## Main results

* `RiemannSurface.tendsToForm_of_isPullbackAt`.
-/

open Filter Set Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

section Coordinate

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] {i : Y → X}

/-- A coordinate of `Y` as one of `X`, by an open embedding of `Y` in `X`. -/
def imageCoordinate (he : IsOpenEmbedding i) (φ : OpenPartialHomeomorph Y ℂ) :
    OpenPartialHomeomorph X ℂ :=
  (he.toOpenPartialHomeomorph i).symm.trans φ

variable (he : IsOpenEmbedding i) (φ : OpenPartialHomeomorph Y ℂ)

/-- It has the values of the coordinate. -/
theorem imageCoordinate_apply (y : Y) : imageCoordinate he φ (i y) = φ y :=
  congrArg φ ((he.toOpenPartialHomeomorph i).left_inv (mem_univ y))

/-- It is defined at the images of the points where the coordinate is. -/
theorem apply_mem_source_imageCoordinate {y : Y} :
    i y ∈ (imageCoordinate he φ).source ↔ y ∈ φ.source := by
  have h : (he.toOpenPartialHomeomorph i).symm (i y) = y :=
    (he.toOpenPartialHomeomorph i).left_inv (mem_univ y)
  rw [imageCoordinate, OpenPartialHomeomorph.trans_source]
  refine ⟨fun hy => h ▸ hy.2, fun hy => ⟨?_, by rwa [mem_preimage, h]⟩⟩
  exact (he.toOpenPartialHomeomorph i).map_source (mem_univ y)

/-- It has the same range as the coordinate. -/
theorem target_imageCoordinate : (imageCoordinate he φ).target = φ.target := by
  rw [imageCoordinate, OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.2 fun _ _ => mem_univ _

/-- It is holomorphic when the embedding and the coordinate are. -/
theorem imageCoordinate_mem [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [RiemannSurface X]
    [RiemannSurface Y] (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) :
    imageCoordinate he φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
  trans_mem_maximalAtlas (mdifferentiableOn_symm_of_holomorphic
    (π := he.toOpenPartialHomeomorph i) hi.mdifferentiableOn) hφ

end Coordinate

/-- **Following coordinates along open embeddings** that commute with the maps. -/
theorem _root_.StableMappingClass.Moduli.IsCoordinateLimit.image {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X] [TopologicalSpace X'] [ChartedSpace ℂ X']
    [RiemannSurface X'] {α : Type*} {Y Y' : α → Type*} [∀ a, TopologicalSpace (Y a)]
    [∀ a, ChartedSpace ℂ (Y a)] [∀ a, RiemannSurface (Y a)] [∀ a, Nonempty (Y a)]
    [∀ a, TopologicalSpace (Y' a)] [∀ a, ChartedSpace ℂ (Y' a)] [∀ a, RiemannSurface (Y' a)]
    {l : Filter α} {h : ∀ a, X → Y a} {h' : ∀ a, X' → Y' a} {i : X → X'} {d : ∀ a, Y a → Y' a}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i)
    (hd : ∀ a, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (d a)) (hde : ∀ a, IsOpenEmbedding (d a))
    (hdi : ∀ a x, h' a (i x) = d a (h a x)) {z : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ} (hz : IsCoordinateLimit l h z c r φ) :
    IsCoordinateLimit l h' (imageCoordinate he z) c r fun a => imageCoordinate (hde a) (φ a) where
  mem_atlas := imageCoordinate_mem he z hi hz.mem_atlas
  pos := hz.pos
  subset_target := (target_imageCoordinate he z).symm ▸ hz.subset_target
  eventually_chart := hz.eventually_chart.mono fun a ⟨h1, h2, h3, h4⟩ => by
    refine ⟨imageCoordinate_mem (hde a) (φ a) (hd a) h1, fun w hw => ?_,
      (target_imageCoordinate (hde a) (φ a)).symm ▸ h3, ?_⟩
    · change h' a (i (z.symm w)) ∈ _
      rw [hdi]
      exact (apply_mem_source_imageCoordinate (hde a) (φ a)).2 (h2 hw)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := h4 (mem_image_of_mem _ hw)
      exact ⟨_, ⟨v, hv, rfl⟩, (hdi a (z.symm v)).trans (congrArg (d a) hvw)⟩
  tendsto := hz.tendsto.congr (Eventually.of_forall fun a w _ => by
    exact ((congrArg _ (hdi a (z.symm w))).trans (imageCoordinate_apply (hde a) (φ a) _)).symm)

variable {g g' n n' : ℕ} {C : StableNodalCurve g n} {C' : StableNodalCurve g' n'} {α : Type*}
  {D : α → StableNodalCurve g n} {D' : α → StableNodalCurve g' n'} {l : Filter α}
  {h : ∀ a, C.carrier → (D a).carrier} {h' : ∀ a, C'.carrier → (D' a).carrier} {B : Set C.carrier}
  {B' : Set C'.carrier}

/-- **Pull-backs of converging differentials converge**, for open embeddings which commute with the
maps by which the curves converge. -/
theorem tendsToForm_of_isPullbackAt (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hB' : B'.Finite) {i : C.carrier → C'.carrier} {d : ∀ a, (D a).carrier → (D' a).carrier}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i)
    (hd : ∀ a, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (d a)) (hde : ∀ a, IsOpenEmbedding (d a))
    (hdi : ∀ a x, h' a (i x) = d a (h a x)) {θ : ∀ a, regularOneForms (D' a).node}
    {θ₀ : regularOneForms C'.node} {η : ∀ a, regularOneForms (D a).node}
    {η₀ : regularOneForms C.node} (hθ : TendsToForm l h' B'
      (fun a => (θ a : atlas ℂ (D' a).carrier → ℂ → ℂ)) θ₀)
    (hη : ∀ x, i x ∉ B' → ∀ᶠ a in l, IsPullbackAt (d a) (η a : atlas ℂ (D a).carrier → ℂ → ℂ)
      (θ a : atlas ℂ (D' a).carrier → ℂ → ℂ) (h a x))
    (hη₀ : ∀ x, i x ∉ B' → IsPullbackAt i (η₀ : atlas ℂ C.carrier → ℂ → ℂ)
      (θ₀ : atlas ℂ C'.carrier → ℂ → ℂ) x) :
    TendsToForm l h B (fun a => (η a : atlas ℂ (D a).carrier → ℂ → ℂ)) η₀ := by
  have := C.compactSpace
  have := nonempty_carrier C
  have := fun a => nonempty_carrier (D a)
  have hfin : (B ∪ i ⁻¹' B').Finite := H.finite_special.union (hB'.preimage he.injective.injOn)
  obtain ⟨p, hp, hpU, hreg⟩ := exists_regularValues_bijective (node := C.node)
    hfin.isClosed.isOpen_compl fun w => by
      obtain ⟨v, hv, hvU⟩ := exists_mem_connectedComponent_notMem hfin w
      exact ⟨v, hvU, hv⟩
  obtain ⟨P⟩ := H.nonempty_poleCoordinates hp fun j hj => (hpU j).1 (Or.inl hj)
  refine tendsToForm_of_tendsto P H isPoleFamily_comp hp hreg.1 fun j => ?_
  have hij : i (p j) ∉ B' := fun hj => (hpU j).1 (Or.inr hj)
  have hz := (P.isLimit j).image hi he hd hde hdi
  rw [← imageCoordinate_apply he] at hz
  have h1 := hθ _ hij _ _ _ ((apply_mem_source_imageCoordinate he _).2 (P.mem_source j)) hz
    (fun a => d a (h a (p j))) fun V hV => Eventually.of_forall fun a =>
      ⟨i (p j), mem_of_mem_nhds hV, hdi a _⟩
  rw [(hη₀ _ hij).coefficient_eq hi (P.isLimit j).mem_atlas
    (imageCoordinate_mem he _ hi (P.isLimit j).mem_atlas) (P.mem_source j)
    ((apply_mem_source_imageCoordinate he _).2 (P.mem_source j))
    (.of_forall fun y => imageCoordinate_apply he _ y)]
  refine h1.congr' ?_
  filter_upwards [hη _ hij, (P.isLimit j).eventually_chart] with a ha hc
  have hs : h a (p j) ∈ (P.coord j a).source := by
    simpa only [(P.chart j).left_inv (P.mem_source j)] using
      hc.2.1 (mem_ball_self (P.isLimit j).pos)
  exact (ha.coefficient_eq (hd a) hc.1 (imageCoordinate_mem (hde a) _ (hd a) hc.1) hs
    ((apply_mem_source_imageCoordinate (hde a) _).2 hs)
    (.of_forall fun y => imageCoordinate_apply (hde a) _ y)).symm

end RiemannSurface
