/-
The value of a ribbon graph of space satisfies the skein relations.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CubeMotion
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Reparam
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.SpaceVal
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.Lemmas.RibbonDiagram.UprightFigure

/-!
# The skein relations of space and the value

The value of ribbon graphs of space is an invariant on all of space: loose moves keep it and
every skein relation in a cube is satisfied by it.

## Main definitions

* `LatticeConjectures.Skein.spacePoint`: a coloured point of space as a point of a figure.

## Main results

* `LatticeConjectures.Skein.sum_spaceVal_eq_zero_of_diagrams`: relations of cubes with deformed
  drawings.
* `LatticeConjectures.Skein.sum_spaceVal_eq_zero`: the skein relations.
* `LatticeConjectures.Skein.isRegionInvariant_spaceVal`: the value is an invariant on space.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C]

/-- A coloured point of space with its vectors, as a point of a figure of the manifold space. -/
def spacePoint (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C :=
  ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩

omit [Category.{v} C] in
/-- Nothing is lost. -/
theorem spacePoint_injective : Function.Injective (spacePoint (C := C)) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain ⟨rfl, rfl, rfl⟩ := by simpa only [heq_eq_eq, Prod.mk.injEq] using h
  rfl

/-- The points of an image figure in space. -/
theorem image_fst_space (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C) :
    (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) f F).1 = spacePoint '' (F.map f).1 := by
  simp only [Figure.image, Figure.map, image_image, mfderiv_eq_fderiv]
  rfl

/-- The points of the image of a figure under the identity. -/
theorem image_id_fst_space (F : Figure C) :
    (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id F).1 = spacePoint '' F.1 := by
  rw [image_fst_space]
  simp only [Figure.map, fderiv_id, ContinuousLinearMap.id_apply, id_eq, image_id']

/-! ### Figures inside and outside a cube -/

/-- A cube carried by a motion into the open cube is a cube of the square. -/
theorem isSurfaceCube_moved {Φ β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦi : Function.Injective Φ)
    (hpos : ∀ x, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1)))
    (hcube : range Φ ⊆ openCube) (hβ : ContDiff ℝ ∞ β) (hβinj : InjOn β (Icc 0 1))
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ β x (1, 0, 0)) (fderiv ℝ β x (0, 1, 0)) (fderiv ℝ β x (0, 0, 1))) :
    IsSurfaceCube openSquareOpens fun x => surfacePt (Φ (β x)) :=
  isSurfaceCube_surfacePt (γ := fun x => Φ (β x)) (hΦ.comp hβ)
    (fun x hx y hy e => hβinj hx hy (hΦi e)) (fun x _ => hcube (mem_range_self _)) fun x hx =>
      Pushdown.det3_fderiv_comp_pos (hΦ.differentiable (by simp)) (hβ.differentiable (by simp)) x
        (hdet x hx) (hpos _)

/-- **The inside of a moved figure is the moved inside.** When the points and squares of `F` that
meet the cube `β '' [0, 1]³` are those of `G` carried by `β`, the moved figure has the moved `G`
in the moved cube. -/
theorem inside_toSurface_map {Φ β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    (hΦi : Function.Injective Φ) (hβ : Differentiable ℝ β) {F G : Figure C}
    (hG : ∀ w ∈ G.2, (range w.1 ∩ Icc 0 1).Nonempty)
    (hp : {z | z ∈ F.1 ∧ z.1 ∈ β '' Icc 0 1} = (G.map β).1)
    (hsub : (G.map β).2 ⊆ F.2)
    (hmeet : ∀ w ∈ F.2, (range w.1 ∩ β '' Icc 0 1).Nonempty → w ∈ (G.map β).2) :
    (F.map Φ).toSurface.inside ((fun x => surfacePt (Φ (β x))) '' Icc 0 1) =
      G.push fun x => surfacePt (Φ (β x)) := by
  set ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun x => surfacePt (Φ (β x)) with hε
  have hεK : ∀ x, surfacePt (Φ x) ∈ ε '' Icc 0 1 → x ∈ β '' Icc 0 1 := fun x ⟨y, hy, e⟩ =>
    ⟨y, hy, hΦi (surfacePt_injective e)⟩
  have hεd : ∀ x v, spaceDeriv ε x v = fderiv ℝ Φ (β x) (fderiv ℝ β x v) := fun x v => by
    simp only [hε, surfacePt]
    rw [spaceDeriv_plane (f := fun x => Φ (β x)) ((hΦ.comp hβ) x),
      fderiv_fun_comp x (hΦ _) (hβ x)]
    rfl
  refine Prod.ext (Set.ext fun w => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hw⟩
      have hzG : z ∈ (G.map β).1 := hp ▸ ⟨hz, hεK _ hw⟩
      obtain ⟨y, hy, rfl⟩ := hzG
      exact ⟨y, hy, by simp only [hεd]; rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hz, hzK⟩ : (β y.1, fderiv ℝ β y.1 y.2.1, fderiv ℝ β y.1 y.2.2.1, y.2.2.2) ∈
          {z | z ∈ F.1 ∧ z.1 ∈ β '' Icc 0 1} := hp.symm ▸ mem_image_of_mem _ hy
      obtain ⟨x, hx, he⟩ := hzK
      exact ⟨⟨_, mem_image_of_mem _ hz, by simp only [hεd]; rfl⟩, x, hx,
        congrArg (fun a => surfacePt (Φ a)) he⟩
  · constructor
    · rintro ⟨⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩, _, ⟨q, rfl⟩, hq⟩
      obtain ⟨g, hg, rfl⟩ := hmeet w₀ hw₀ ⟨_, mem_range_self q, hεK _ hq⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hG g hg
      exact ⟨⟨_, mem_image_of_mem _ (hsub (mem_image_of_mem _ hg)), rfl⟩, _, mem_range_self q,
        mem_image_of_mem _ hq⟩

/-- **Figures that agree off a set agree off its image after a motion.** -/
theorem outside_toSurface_map {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {K' : Set ((ℝ × ℝ) × ℝ)} (hK : ∀ x, surfacePt (Φ x) ∈ K' ↔ x ∈ K) {F F' : Figure C}
    (hp : ∀ z, z.1 ∉ K → (z ∈ F.1 ↔ z ∈ F'.1))
    (hq : ∀ w, Disjoint (range w.1) K → (w ∈ F.2 ↔ w ∈ F'.2)) :
    (F.map Φ).toSurface.outside K' = (F'.map Φ).toSurface.outside K' := by
  refine Prod.ext (Set.ext fun w => ?_) (Set.ext fun w => ?_)
  · constructor <;> rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hw⟩
    · exact ⟨⟨_, mem_image_of_mem _ ((hp z fun h => hw ((hK _).2 h)).1 hz), rfl⟩, hw⟩
    · exact ⟨⟨_, mem_image_of_mem _ ((hp z fun h => hw ((hK _).2 h)).2 hz), rfl⟩, hw⟩
  · constructor <;> rintro ⟨⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩, hd⟩
    · refine ⟨⟨_, mem_image_of_mem _ ((hq w₀ (disjoint_left.2 ?_)).1 hw₀), rfl⟩, hd⟩
      rintro _ ⟨q, rfl⟩ h
      exact disjoint_left.1 hd (mem_range_self q) ((hK _).2 h)
    · refine ⟨⟨_, mem_image_of_mem _ ((hq w₀ (disjoint_left.2 ?_)).2 hw₀), rfl⟩, hd⟩
      rintro _ ⟨q, rfl⟩ h
      exact disjoint_left.1 hd (mem_range_self q) ((hK _).2 h)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The points of loose data in a cube are the carried points of the drawing there. -/
theorem shapeFigure_fst_inter_of_part {A B : Boundary C} {S : Shape C} {E : Diagram A B}
    {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hin : ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) (β '' Icc 0 1) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) β E.figure) :
    {z | z ∈ (shapeFigure S).1 ∧ z.1 ∈ β '' Icc 0 1} = (E.figure.map β).1 := by
  have h1 := congrArg Prod.fst hin
  simp only [ManifoldFigure.part] at h1
  rw [image_id_fst_space, image_fst_space] at h1
  refine image_injective.2 spacePoint_injective ?_
  rw [← h1]
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzK⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hz, hzK⟩
  · rintro ⟨⟨z, hz, rfl⟩, hzK⟩
    exact mem_image_of_mem _ ⟨hz, hzK⟩

/-- The points of loose data off a set depend only on the part of the figure there. -/
theorem mem_shapeFigure_of_part_eq {S S' : Shape C} {K : Set (ℝ × ℝ × ℝ)}
    (h : ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) K =
      ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S')) K)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1)
    (hzK : z.1 ∈ K) : z ∈ (shapeFigure S').1 := by
  have h1 : spacePoint z ∈
      (ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S')) K).1 := by
    rw [← h]
    refine ⟨?_, hzK⟩
    rw [image_id_fst_space]
    exact mem_image_of_mem _ hz
  have h2 := h1.1
  rw [image_id_fst_space] at h2
  exact spacePoint_injective.mem_set_image.1 h2

/-- A square in a part of the figure of loose data is one of its coupons. -/
theorem exists_coupon_of_mem_part {S : Shape C} {K : Set (ℝ × ℝ × ℝ)}
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) K).2) :
    ∃ e, w.2 = Arrow.mk (S.colouring.coupon e) ∧
      IsSameCoupon (unitSquare.domRestrict (S.plaque e)) w.1 := by
  obtain ⟨_, ⟨e, rfl⟩, he, hs⟩ := hw.1
  exact ⟨e, he, hs⟩

/-- **The squares chosen once for all the graphs.** Loose data that a cube cuts in a drawing and
that agree with other loose data off it have squares that are, up to parametrisation, the
carried squares of the drawing and the squares of the other data off the cube. -/
theorem exists_squares_of_part {A B : Boundary C} {S S₀ : Shape C} (hS₀ : S₀.IsLoose)
    {E : Diagram A B} {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hβinj : InjOn β (Icc 0 1))
    (hin : ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) (β '' Icc 0 1) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) β E.figure)
    (hout : ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S))
        (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S₀)) (β '' Icc 0 1)ᶜ) :
    ∃ Q : Fin S.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ e, IsSameCoupon (unitSquare.domRestrict (S.plaque e)) (unitSquare.domRestrict (Q e))) ∧
      (∀ e, (∃ d, Arrow.mk (E.colouring.coupon d) = Arrow.mk (S.colouring.coupon e) ∧
          Q e = fun q => β (E.plaque d q)) ∨
        ∃ e₀, (∀ q ∈ unitSquare, S₀.plaque e₀ q ∉ β '' Icc 0 1) ∧
          Arrow.mk (S₀.colouring.coupon e₀) = Arrow.mk (S.colouring.coupon e) ∧
          Q e = S₀.plaque e₀) ∧
      (∀ d, ∃ e, Q e = (fun q => β (E.plaque d q)) ∧
        Arrow.mk (E.colouring.coupon d) = Arrow.mk (S.colouring.coupon e)) ∧
      ∀ e₀, (∀ q ∈ unitSquare, S₀.plaque e₀ q ∉ β '' Icc 0 1) →
        ∃ e, Q e = S₀.plaque e₀ ∧
          Arrow.mk (S₀.colouring.coupon e₀) = Arrow.mk (S.colouring.coupon e) := by
  set K := β '' Icc (0 : ℝ × ℝ × ℝ) 1
  have hEK : ∀ d, ∀ q ∈ unitSquare, β (E.plaque d q) ∈ K := fun d q hq =>
    mem_image_of_mem β (openCube_subset_Icc (E.plaque_mem_openCube d q hq))
  have q₀ : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
  have hQ : ∀ e : Fin S.graph.coupons, ∃ Q : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsSameCoupon (unitSquare.domRestrict (S.plaque e)) (unitSquare.domRestrict Q) ∧
      ((∃ d, Arrow.mk (E.colouring.coupon d) = Arrow.mk (S.colouring.coupon e) ∧
          Q = fun q => β (E.plaque d q)) ∨
        ∃ e₀, (∀ q ∈ unitSquare, S₀.plaque e₀ q ∉ K) ∧
          Arrow.mk (S₀.colouring.coupon e₀) = Arrow.mk (S.colouring.coupon e) ∧
          Q = S₀.plaque e₀) := fun e => by
    have hw : (unitSquare.domRestrict (S.plaque e), Arrow.mk (S.colouring.coupon e)) ∈
        (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)).2 :=
      ⟨_, ⟨e, rfl⟩, rfl, IsSameCoupon.refl _⟩
    by_cases hm : ∃ q ∈ unitSquare, S.plaque e q ∈ K
    · obtain ⟨q, hq, hqK⟩ := hm
      have hw' : (unitSquare.domRestrict (S.plaque e), Arrow.mk (S.colouring.coupon e)) ∈
          (ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) K).2 :=
        ⟨hw, _, ⟨⟨q, hq⟩, rfl⟩, hqK⟩
      rw [hin] at hw'
      obtain ⟨_, ⟨d, rfl⟩, hd, hs⟩ := hw'
      exact ⟨fun q => β (E.plaque d q), hs.symm, .inl ⟨d, hd.symm, rfl⟩⟩
    · push Not at hm
      have hw' : (unitSquare.domRestrict (S.plaque e), Arrow.mk (S.colouring.coupon e)) ∈
          (ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) Kᶜ).2 :=
        ⟨hw, _, mem_range_self q₀, hm _ q₀.2⟩
      rw [hout] at hw'
      obtain ⟨e₀, he₀, hs⟩ := exists_coupon_of_mem_part hw'
      refine ⟨_, hs.symm, .inr ⟨e₀, fun q hq hqK => ?_, he₀.symm, rfl⟩⟩
      obtain ⟨q', hq'⟩ : S₀.plaque e₀ q ∈ range (unitSquare.domRestrict (S.plaque e)) :=
        hs.range_eq.symm ▸ mem_range_self (⟨q, hq⟩ : unitSquare)
      exact hm _ q'.2 (by rwa [← hq', Set.domRestrict_apply] at hqK)
  choose Q hQs hQc using hQ
  refine ⟨Q, hQs, hQc, fun d => ?_, fun e₀ he₀ => ?_⟩
  · have hm : (unitSquare.domRestrict (fun q => β (E.plaque d q)),
        Arrow.mk (E.colouring.coupon d)) ∈
        (ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) K).2 := by
      rw [hin]
      exact ⟨_, ⟨d, rfl⟩, rfl, IsSameCoupon.refl _⟩
    obtain ⟨e, hcol, hs⟩ := exists_coupon_of_mem_part hm
    refine ⟨e, ?_, hcol⟩
    obtain ⟨q', hq'⟩ : Q e q₀ ∈ range (unitSquare.domRestrict fun q => β (E.plaque d q)) :=
      ((hQs e).symm.trans hs).range_eq.symm ▸ mem_range_self q₀
    rcases hQc e with ⟨d', -, hd'⟩ | ⟨e₀, he₀, -, hd'⟩
    · rw [hd'] at hq'
      obtain ⟨rfl, -⟩ := E.plaque_injective d d' q' q₀ q'.2 q₀.2
        (hβinj (openCube_subset_Icc (E.plaque_mem_openCube d q' q'.2))
          (openCube_subset_Icc (E.plaque_mem_openCube d' q₀ q₀.2)) hq')
      exact hd'
    · rw [hd'] at hq'
      refine absurd ?_ (he₀ q₀ q₀.2)
      rw [← hq']
      exact hEK d q' q'.2
  · have hm : (unitSquare.domRestrict (S₀.plaque e₀), Arrow.mk (S₀.colouring.coupon e₀)) ∈
        (ManifoldFigure.part (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) Kᶜ).2 := by
      rw [hout]
      exact ⟨⟨_, ⟨e₀, rfl⟩, rfl, IsSameCoupon.refl _⟩, _, mem_range_self q₀, he₀ _ q₀.2⟩
    obtain ⟨e, hcol, hs⟩ := exists_coupon_of_mem_part hm
    refine ⟨e, ?_, hcol⟩
    obtain ⟨q', hq'⟩ : Q e q₀ ∈ range (unitSquare.domRestrict (S₀.plaque e₀)) :=
      ((hQs e).symm.trans hs).range_eq.symm ▸ mem_range_self q₀
    rcases hQc e with ⟨d', -, hd'⟩ | ⟨e₁, -, -, hd'⟩
    · rw [hd'] at hq'
      refine absurd ?_ (he₀ q' q'.2)
      rw [← Set.domRestrict_apply (f := S₀.plaque e₀), hq']
      exact hEK d' q₀ q₀.2
    · rw [hd'] at hq'
      obtain ⟨rfl, -⟩ := hS₀.plaque_injective e₀ e₁ q' q'.2 q₀ q₀.2 hq'
      exact hd'

/-- The squares of a drawing carried by an oriented cube are smooth immersions. -/
theorem contDiff_immersion_carried {A B : Boundary C} (E : Diagram A B)
    {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hβ : ContDiff ℝ ∞ β)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ β x (1, 0, 0)) (fderiv ℝ β x (0, 1, 0)) (fderiv ℝ β x (0, 0, 1)))
    (d : Fin E.graph.coupons) :
    ContDiff ℝ ∞ (fun q => β (E.plaque d q)) ∧
      ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (fun q => β (E.plaque d q)) q) := by
  refine ⟨hβ.comp (E.plaque_contDiff d), fun q hq => ?_⟩
  rw [fderiv_fun_comp q (hβ.differentiable (by simp) _)
    ((E.plaque_contDiff d).differentiable (by simp) q)]
  exact (injective_of_det3_pos _ (hdet _
    (openCube_subset_Icc (E.plaque_mem_openCube d q hq)))).comp (E.plaque_immersion d q hq)

variable [BraidedCategory C] {k : Type*} [CommRing k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value satisfies the relations of cubes with diagrams deformable into drawn ones.**
Graphs that agree outside an oriented cube and are drawn in it by diagrams deformable into the
drawings of expressions `D i` satisfy the relation of the values of the `D i`. -/
theorem sum_spaceVal_eq_zero_of_diagrams (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (T : Fin n → InManifold C spaceManifoldOrientation) {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hcubeβ : IsOrientedCube spaceManifoldOrientation β)
    {A B : FreeMonoidalCategory (C × Bool)} (D : Fin n → RibbonDiagramB C A B)
    (E : Fin n → Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B))
    (hdef : ∀ i, ∃ E', (E i).IsDeformableTo E' ∧ E'.figure = (D i).figure)
    (hout : ∀ i j, ManifoldFigure.part (T i).figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part (T j).figure (β '' Icc 0 1)ᶜ)
    (hin : ∀ i, ManifoldFigure.part (T i).figure (β '' Icc 0 1) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) β (E i).figure)
    (hsum : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • spaceVal hθ (T i) = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨hβm, hpres, hβinj⟩ := hcubeβ
  have hβ := hβm.contDiff
  have hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ β x (1, 0, 0)) (fderiv ℝ β x (0, 1, 0)) (fderiv ℝ β x (0, 0, 1)) :=
    fun x _ => det3_fderiv_pos_of_preservesAt_space (hpres x)
  choose S hS hT using fun i => exists_shape_space (T i)
  choose E' hE' hfigE using hdef
  simp only [hT] at hin hout
  choose Q hQs hQc hsq_in hsq_out using fun i =>
    exists_squares_of_part (hS i₀) hβinj (hin i) (hout i i₀)
  have hQ' : ∀ i e, ContDiff ℝ ∞ (Q i e) ∧
      ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (Q i e) q) := fun i e => by
    rcases hQc i e with ⟨d, -, hd⟩ | ⟨e₀, -, -, hd⟩ <;> rw [hd]
    · exact contDiff_immersion_carried (E i) hβ hdet d
    · exact ⟨(hS i₀).plaque_contDiff e₀, (hS i₀).plaque_immersion e₀⟩
  have hS' := fun i => isLoose_reparam (hS i) (fun e => (hQ' i e).1) (fun e => (hQ' i e).2) (hQs i)
  classical
  let num := Fintype.equivFin
    {e₀ : Fin (S i₀).graph.coupons // ∀ q ∈ unitSquare, (S i₀).plaque e₀ q ∉ β '' Icc 0 1}
  obtain ⟨Θ, hΘ, hcube, hupP, hupE⟩ := exists_pictureMotion hβ hβinj hdet E
    (P := fun j => (S i₀).plaque (num.symm j).1) (fun j => (hS i₀).plaque_contDiff _)
    (fun j => (hS i₀).plaque_immersion _)
    (fun j j' q hq q' hq' e => by
      obtain ⟨h1, h2⟩ := (hS i₀).plaque_injective _ _ q hq q' hq' e
      exact ⟨num.symm.injective (Subtype.ext h1), h2⟩)
    fun j q hq => (num.symm j).2 q hq
  set Φ := endMap Θ
  have hΦs : ContDiff ℝ ∞ Φ := hΘ.contDiff_slice 1
  have hΦi : Function.Injective Φ := hΘ.injective 1
  have hup : ∀ i e, IsUpright fun q => Φ (Q i e q) := fun i e => by
    rcases hQc i e with ⟨d, -, hd⟩ | ⟨e₀, he₀, -, hd⟩ <;> rw [hd]
    · exact hupE i d
    · simpa using hupP (num ⟨e₀, he₀⟩)
  set D' : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty := fun i =>
    ((hS' i).move hΦs hΦi (hΘ.det_pos 1)).toDiagram (hup i)
      (fun r s _ => hcube (mem_range_self _)) fun e q _ => hcube (mem_range_self _) with hD'
  have hval : ∀ i, spaceVal hθ (T i) =
      (D' i).presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty := fun i =>
    spaceVal_eq_of_motion hθ (hS' i) ((hT i).trans (image_shapeFigure_reparam id (hQs i)).symm)
      hΘ rfl
  simp only [hval]
  have hfig : ∀ i, (D' i).toSurface.figure =
      ((shapeFigure (reparam (S i) (Q i))).map Φ).toSurface := fun i => by
    rw [Diagram.figure_toSurface, ← shapeFigure_shape]
    exact congrArg _ (shapeFigure_move (S := reparam (S i) (Q i)) Φ
      (fun r => ((hS i).strand_contDiff r).differentiable (by simp))
      fun r s _ => hΦs.differentiable (by simp) _)
  refine Diagram.sum_presentedVal_eq_zero_of_isCubeRelation hθ Boundary.isCentred_empty
    Boundary.isCentred_empty c D' ⟨hθ, fun x => surfacePt (Φ (β x)), A, B, D, ?_,
      fun i => ⟨E i, E' i, hE' i, hfigE i, ?_⟩, fun i j => ?_, hsum⟩
  · exact isSurfaceCube_moved hΦs hΦi (hΘ.det_pos 1) hcube hβ hβinj hdet
  · rw [hfig]
    refine inside_toSurface_map (hΦs.differentiable (by simp)) hΦi (hβ.differentiable (by simp))
      ?_ (shapeFigure_fst_inter_of_part (S := S i) (hin i) :) ?_ ?_
    · rintro _ ⟨d, rfl⟩
      exact ⟨_, mem_range_self ⟨(0, 0), by simp [unitSquare]⟩,
        openCube_subset_Icc ((E i).plaque_mem_openCube d _ (by simp [unitSquare]))⟩
    · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      obtain ⟨e, he, hcol⟩ := hsq_in i d
      exact ⟨e, Prod.ext (congrArg unitSquare.domRestrict he) hcol.symm⟩
    · rintro _ ⟨e, rfl⟩ ⟨_, ⟨q, rfl⟩, hq⟩
      rcases hQc i e with ⟨d, hcol, hd⟩ | ⟨e₀, he₀, -, hd⟩
      · exact ⟨_, ⟨d, rfl⟩, Prod.ext (congrArg unitSquare.domRestrict hd).symm hcol⟩
      · exact absurd (congrFun hd q ▸ hq) (he₀ q q.2)
  · rw [hfig, hfig]
    refine outside_toSurface_map (K := β '' Icc 0 1) (fun x => ?_)
      (fun z hz => ⟨fun h => mem_shapeFigure_of_part_eq (hout i j) h hz,
        fun h => mem_shapeFigure_of_part_eq (hout j i) h hz⟩) fun w hw => ?_
    · exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, hΦi (surfacePt_injective e)⟩,
        fun ⟨y, hy, e⟩ => ⟨y, hy, congrArg (fun a => surfacePt (Φ a)) e⟩⟩
    · suffices key : ∀ i j, w ∈ (shapeFigure (reparam (S i) (Q i))).2 →
          w ∈ (shapeFigure (reparam (S j) (Q j))).2 from ⟨key i j, key j i⟩
      rintro i j ⟨e, rfl⟩
      rcases hQc i e with ⟨d, -, hd⟩ | ⟨e₀, he₀, hcol, hd⟩
      · refine absurd ?_ (disjoint_left.1 hw (mem_range_self ⟨(0, 0), by simp [unitSquare]⟩))
        change Q i e (0, 0) ∈ β '' Icc 0 1
        rw [hd]
        exact mem_image_of_mem β
          (openCube_subset_Icc ((E i).plaque_mem_openCube d _ (by simp [unitSquare])))
      · obtain ⟨e', he', hcol'⟩ := hsq_out j e₀ he₀
        exact ⟨e', Prod.ext (congrArg unitSquare.domRestrict (he'.trans hd.symm))
          (hcol'.symm.trans hcol)⟩

/-- **The value satisfies the skein relations of space.** -/
theorem sum_spaceVal_eq_zero (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (T : Fin n → InManifold C spaceManifoldOrientation) {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {A B : FreeMonoidalCategory (C × Bool)} (D : Fin n → RibbonDiagramB C A B)
    (h : RibbonSkein.IsRelationInstance θ spaceManifoldOrientation c T β D) :
    ∑ i, c i • spaceVal hθ (T i) = 0 := by
  obtain ⟨-, hβ, hout, hin, hsum⟩ := h
  choose E hE using fun i => RibbonDiagramB.isDrawn (D i)
  exact sum_spaceVal_eq_zero_of_diagrams hθ c T hβ D E (fun i => ⟨E i, .refl _, hE i⟩) hout
    (fun i => (hin i).trans (by rw [hE i])) hsum

/-- **The value is an invariant of ribbon graphs of space.** -/
theorem isRegionInvariant_spaceVal (hθ : TensorCat.IsRibbon θ) (U : Set (ℝ × ℝ × ℝ)) :
    IsRegionInvariant k θ U (spaceVal (C := C) hθ) :=
  ⟨fun _ _ h => spaceVal_eq_of_isLooseMove hθ h,
    fun _ c T _ _ _ D h _ _ => sum_spaceVal_eq_zero hθ c T D h⟩

end LatticeConjectures.Skein
