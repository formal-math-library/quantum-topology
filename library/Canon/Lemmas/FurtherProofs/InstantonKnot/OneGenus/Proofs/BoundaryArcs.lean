/-
Arcs between the two boundary circles of a surface.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.ArcExchange
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# Arcs between the boundary circles of a surface

In a compact connected orientable surface with two boundary circles any two arcs between the same
points of the two circles are carried onto one another by a homeomorphism that fixes the boundary.

## Main results

* `InstantonKnot.exists_homeomorph_image_arc`: the homeomorphism.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The plane as the complex line. -/
private def toLine : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- Complex conjugation in the plane. -/
private def reflect : E2 ≃L[ℝ] E2 :=
  ((toLine.toLinearEquiv.trans Complex.conjAe.toLinearEquiv).trans
    toLine.symm.toLinearEquiv).toContinuousLinearEquiv

private theorem toLine_reflect (x : E2) : toLine (reflect x) = conj (toLine x) :=
  toLine.apply_symm_apply _

private theorem det_reflect : LinearMap.det reflect.toLinearEquiv.toLinearMap = -1 := by
  refine Eq.trans ?_ Complex.det_conjAe
  exact LinearMap.det_conj Complex.conjAe.toLinearEquiv.toLinearMap toLine.symm.toLinearEquiv

/-- No homeomorphism of a connected oriented surface is the identity near one point and a reflection
near another point. -/
theorem not_eventually_eq_conj {S : Type*} [TopologicalSpace S] [ConnectedSpace S]
    [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)
    {E₀ E₁ : ℂ → S} (h₀ : IsOpenEmbedding E₀) (h₁ : IsOpenEmbedding E₁) (H : S ≃ₜ S)
    (hH : ∀ᶠ z in 𝓝 0, H (E₀ z) = E₀ z) : ¬ ∀ᶠ z in 𝓝 0, H (E₁ z) = E₁ (conj z) := by
  intro hH'
  have hl : Tendsto toLine (𝓝 0) (𝓝 0) := by simpa using toLine.continuous.tendsto 0
  have hsign : ∀ {E : ℂ → S}, IsOpenEmbedding E → ∃ s, o.HasLocalSign (E ∘ toLine) 0 s := fun hE =>
    Manifold.Orientation.exists_hasLocalSign le_rfl o isOpen_univ
      (hE.continuous.comp toLine.continuous).continuousOn
      (hE.injective.comp toLine.injective).injOn (mem_univ _)
  obtain ⟨s, hs⟩ := hsign h₀
  obtain ⟨t, ht⟩ := hsign h₁
  have hs' : ∀ {o' : Manifold.Orientation (𝓡 2) S}, o.HomeomorphPreserves o' H →
      o'.HasLocalSign (E₀ ∘ toLine) 0 s := fun ho =>
    (hs.comp_homeomorphPreserves (h₀.continuous.comp toLine.continuous).continuousAt
      BoundarylessManifold.isInteriorPoint ho).congr (hl hH)
  have ht' : ∀ {o' : Manifold.Orientation (𝓡 2) S}, o.HomeomorphPreserves o' H →
      o'.HasLocalSign (E₁ ∘ toLine) 0 (-t) := fun ho => by
    have h1 : H ∘ E₁ ∘ toLine =ᶠ[𝓝 0] (E₁ ∘ toLine) ∘ reflect :=
      (hl.eventually hH').mono fun x hx => by
        simpa only [Function.comp_apply, toLine_reflect] using hx
    have h2 := (ht.comp_homeomorphPreserves (h₁.continuous.comp toLine.continuous).continuousAt
      BoundarylessManifold.isInteriorPoint ho).congr h1
    have h3 := Manifold.Orientation.HasLocalSign.comp_linear_add reflect 0 (y := 0) (d := -1)
      (.inr ⟨rfl, by rw [det_reflect]; norm_num⟩) (by simpa using h2)
    simpa [Function.comp_def, toLine_reflect] using h3
  rcases o.homeomorphPreserves_or_neg o H with ho | ho
  · have := FurtherTheory.hasLocalSign_unique ht (ht' ho)
    rcases ht.eq_one_or_neg_one with rfl | rfl <;> norm_num at this
  · have := FurtherTheory.hasLocalSign_unique hs.neg (hs' ho)
    rcases hs.eq_one_or_neg_one with rfl | rfl <;> norm_num at this

variable {T : Type*} [TopologicalSpace T] {g n : ℕ} {edge : Fin n → C(Circle, T)} {i k : Fin n}
  {a a' : C(unitInterval, T)} {z w : Circle}

/-- The surface is what is left of a closed surface after removing discs whose boundary circles are
the given ones. -/
private theorem exists_discs (hT : Surface.IsOfType T g n 0) (he : ∀ i, IsEmbedding (edge i))
    (hd : Pairwise fun i j => Disjoint (range (edge i)) (range (edge j)))
    (hb : TopManifold.boundary 2 T = ⋃ i, range (edge i)) :
    ∃ (E : Fin n → ℂ → Surface.standard g) (F : T ≃ₜ ↥(⋃ j, E j '' ball 0 1)ᶜ),
      (∀ j, IsOpenEmbedding (E j)) ∧
      (Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) ∧
      ∀ j z, (F (edge j z) : Surface.standard g) = E j z := by
  have hT' := hT
  obtain ⟨D, -, hD, hDd, -⟩ := hT'
  obtain ⟨F, ε, hF⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles (k := n) (m := 0)
    hT (fun i => (he i).continuous) (fun i => (he i).injective) (fun i z => by
      have : edge i z ∈ TopManifold.boundary 2 T := hb ▸ mem_iUnion.2 ⟨i, z, rfl⟩
      rwa [hT.topManifold_boundary_eq_setOf_not_isPlanarAt] at this) hd ⟨.refl _⟩ hD hDd
  have hplane : ∀ u : Circle, Surface.circlePlane u = toLine.symm u := fun u => by
    ext l
    fin_cases l <;> simp [Surface.circlePlane, toLine, Complex.orthonormalBasisOneI_repr_apply]
  obtain ⟨κ, hκn, hκ⟩ : ∃ κ : Fin n → ℂ ≃ₜ ℂ, (∀ j v, ‖κ j v‖ = ‖v‖) ∧
      ∀ j (u : Circle), κ j u = (u ^ ((ε j : ℤˣ) : ℤ) : Circle) := by
    have : ∀ j, ∃ κ : ℂ ≃ₜ ℂ, (∀ v, ‖κ v‖ = ‖v‖) ∧
        ∀ u : Circle, κ u = (u ^ ((ε j : ℤˣ) : ℤ) : Circle) := fun j => by
      rcases Int.units_eq_one_or (ε j) with h | h <;> rw [h]
      · exact ⟨.refl ℂ, fun _ => rfl, fun u => by simp⟩
      · exact ⟨Complex.conjCLE.toHomeomorph, fun v => Complex.norm_conj v, fun u => by
          rw [Units.val_neg, Units.val_one, zpow_neg_one, Circle.coe_inv_eq_conj]
          rfl⟩
    choose κ h using this
    exact ⟨κ, fun j => (h j).1, fun j => (h j).2⟩
  let m : Fin n → ℂ ≃ₜ E2 := fun j => (κ j).trans toLine.symm.toHomeomorph
  have hm : ∀ j v, ‖m j v‖ = ‖v‖ := fun j v => (toLine.symm.norm_map _).trans (hκn j v)
  have hball : ∀ j, m j '' ball 0 1 = ball 0 1 ∧ m j '' closedBall 0 1 = closedBall 0 1 := by
    intro j
    constructor <;> ext x <;> obtain ⟨v, rfl⟩ := (m j).surjective x <;>
      simp [(m j).injective.mem_set_image, hm]
  refine ⟨fun j => D j ∘ m j, F.trans (.setCongr ?_), fun j => (hD j).comp (m j).isOpenEmbedding,
    fun i j hij => ?_, fun j z => ?_⟩
  · exact congrArg compl (iUnion_congr fun j => by rw [image_comp, (hball j).1])
  · simpa only [image_comp, (hball _).2] using hDd hij
  · refine (hF j z).trans ?_
    rw [hplane, ← hκ]
    rfl

/-- **Arcs between the boundary circles of a surface are exchanged** by homeomorphisms that fix the
boundary. -/
theorem exists_homeomorph_image_arc (hT : Surface.IsOfType T g n 0) (he : ∀ i, IsEmbedding (edge i))
    (hd : Pairwise fun i j => Disjoint (range (edge i)) (range (edge j)))
    (hb : TopManifold.boundary 2 T = ⋃ i, range (edge i)) (hik : i ≠ k) (hall : ∀ l, l = i ∨ l = k)
    (ha : IsEmbedding a) (hab : ∀ s, a s ∈ TopManifold.boundary 2 T → s = 0 ∨ s = 1)
    (ha' : IsEmbedding a') (hab' : ∀ s, a' s ∈ TopManifold.boundary 2 T → s = 0 ∨ s = 1)
    (h0 : a 0 = edge i z) (h1 : a 1 = edge k w) (h0' : a' 0 = edge i z) (h1' : a' 1 = edge k w) :
    ∃ h : T ≃ₜ T, (∀ l u, h (edge l u) = edge l u) ∧ h '' range a = range a' := by
  obtain ⟨E, F, hE, hEd, hF⟩ := exists_discs hT he hd hb
  let m : Circle → ℂ ≃ₜ ℂ := fun u => Homeomorph.mulLeft₀ (u : ℂ) u.coe_ne_zero
  have hm : ∀ u, m u '' closedBall 0 1 = closedBall 0 1 := fun u => by
    ext x
    obtain ⟨v, rfl⟩ := (m u).surjective x
    simp [m, Circle.norm_coe]
  have hm1 : ∀ u, m u 1 = u := fun u => mul_one _
  have hdisc : ∀ j u, (E j ∘ m u) '' closedBall 0 1 = E j '' closedBall 0 1 := fun j u => by
    rw [image_comp, hm]
  -- a point of the surface in a closed disc is on the boundary circle
  have hedge : ∀ j x, (F x : Surface.standard g) ∈ E j '' closedBall 0 1 → x ∈ range (edge j) := by
    rintro j x ⟨v, hv, hvx⟩
    have hv1 : ‖v‖ = 1 := (mem_closedBall_zero_iff.1 hv).antisymm (not_lt.1 fun h =>
      (F x).2 (mem_iUnion.2 ⟨j, v, mem_ball_zero_iff.2 h, hvx⟩))
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv1⟩, F.injective (Subtype.ext ((hF _ _).trans hvx))⟩
  have hjoin : ∀ {b : C(unitInterval, T)}, IsEmbedding b →
      (∀ s, b s ∈ TopManifold.boundary 2 T → s = 0 ∨ s = 1) → b 0 = edge i z → b 1 = edge k w →
      JoinsDiscs (E i ∘ m z) (E k ∘ m w)
        fun t => (F (b (projIcc 0 1 zero_le_one t)) : Surface.standard g) := by
    intro b hb1 hb2 hb3 hb4
    have hc : Continuous fun t => (F (b (projIcc 0 1 zero_le_one t)) : Surface.standard g) :=
      continuous_subtype_val.comp (F.continuous.comp (b.continuous.comp continuous_projIcc))
    refine ⟨hc.continuousOn, fun s hs t ht hst => ?_, ?_, ?_, fun t ht hmem => ?_,
      fun t ht hmem => ?_⟩
    · have := hb1.injective (F.injective (Subtype.ext hst))
      rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
      exact congrArg Subtype.val this
    · rw [projIcc_left]
      refine (congrArg (fun x => (F x : Surface.standard g)) hb3).trans ?_
      rw [hF, Function.comp_apply, hm1]
    · rw [projIcc_right]
      refine (congrArg (fun x => (F x : Surface.standard g)) hb4).trans ?_
      rw [hF, Function.comp_apply, hm1]
    · rw [hdisc] at hmem
      have h2 := hedge i _ hmem
      rcases hb2 _ (hb ▸ mem_iUnion.2 ⟨i, h2⟩) with h3 | h3
      · rw [projIcc_of_mem _ (Ioc_subset_Icc_self ht)] at h3
        exact ht.1.ne' (congrArg Subtype.val h3)
      · rw [h3, hb4] at h2
        exact disjoint_left.1 (hd hik) h2 ⟨w, rfl⟩
    · rw [hdisc] at hmem
      have h2 := hedge k _ hmem
      rcases hb2 _ (hb ▸ mem_iUnion.2 ⟨k, h2⟩) with h3 | h3
      · rw [h3, hb3] at h2
        exact disjoint_left.1 (hd hik) ⟨z, rfl⟩ h2
      · rw [projIcc_of_mem _ (Ico_subset_Icc_self ht)] at h3
        exact ht.2.ne (congrArg Subtype.val h3)
  have : ConnectedSpace (Surface.standard g) :=
    isConnected_iff_connectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g).isConnected
  obtain ⟨H, hH, hHa⟩ := exists_homeomorph_exchange
    (fun x => ⟨(chartAt E2 x).transHomeomorph toLine.toHomeomorph, mem_chart_source E2 x⟩)
    ((hE i).comp (m z).isOpenEmbedding) ((hE k).comp (m w).isOpenEmbedding)
    (by rw [hdisc, hdisc]; exact hEd hik)
    (not_eventually_eq_conj (Surface.standardOrientation g)
      ((hE i).comp (m z).isOpenEmbedding) ((hE k).comp (m w).isOpenEmbedding))
    (hjoin ha hab h0 h1) (hjoin ha' hab' h0' h1')
  rw [hdisc, hdisc] at hH
  have hHd : ∀ j, ∀ x ∈ E j '' closedBall 0 1, H x = x := fun j x hx => by
    rcases hall j with rfl | rfl
    exacts [hH x (.inl hx), hH x (.inr hx)]
  have hHc : ∀ x, x ∈ (⋃ j, E j '' ball 0 1)ᶜ ↔ H x ∈ (⋃ j, E j '' ball 0 1)ᶜ := fun x => by
    have key : ∀ y ∈ ⋃ j, E j '' ball 0 1, H y = y := fun y hy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact hHd j y (image_mono ball_subset_closedBall hj)
    refine not_congr ⟨fun h => (key x h).symm ▸ h, fun h => ?_⟩
    rwa [H.injective (key _ h)] at h
  let h := F.trans ((H.subtype hHc).trans F.symm)
  have hFh : ∀ x, (F (h x) : Surface.standard g) = H (F x) := fun x =>
    congrArg Subtype.val (F.apply_symm_apply _)
  refine ⟨h, fun l u => F.injective (Subtype.ext ?_), ?_⟩
  · rw [hFh, hF]
    exact hHd l _ ⟨u, by simp [Circle.norm_coe], rfl⟩
  · refine (Subtype.val_injective.comp F.injective).image_injective ?_
    have hr : ∀ b : C(unitInterval, T), (Subtype.val ∘ F) '' range b =
        (fun t => (F (b (projIcc 0 1 zero_le_one t)) : Surface.standard g)) '' Icc 0 1 := by
      intro b
      ext y
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, s.2, by simp only [projIcc_val, Function.comp_apply]⟩
      · rintro ⟨t, -, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [hr, ← hHa, ← hr, image_image, image_image]
    exact image_congr fun x _ => hFh x

end FurtherProofs.InstantonKnot
