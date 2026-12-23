/-
The disjoint union of two gluings of polarised manifolds.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion

/-!
# Two gluings side by side

If `P` is glued from `P₁` and `P₂`, and `Q` from `Q₁` and `Q₂`, then the disjoint union of `P` and
`Q` is glued from the disjoint unions of the first and of the second pieces, along both seams.

## Main definition

* `FurtherNotions.GluedState.gluingUnion`: the union of two gluings.
-/

open scoped Manifold ContDiff
open Set Manifold Function Topology
open BVBFV QuantisationTheory.BVBFV.DisjointUnion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

variable {n : ℕ} {P₁ P₂ P Q₁ Q₂ Q : PolarisedManifold n}
  (G : BoundaryGluing P₁ P₂ P) (H : BoundaryGluing Q₁ Q₂ Q)

/-- The folding maps of two gluings side by side. -/
def unionFold : (P₁.M ⊕ Q₁.M) ⊕ (P₂.M ⊕ Q₂.M) → P.M ⊕ Q.M :=
  Sum.elim (Sum.map (G.fold ∘ Sum.inl) (H.fold ∘ Sum.inl))
    (Sum.map (G.fold ∘ Sum.inr) (H.fold ∘ Sum.inr))

/-- The maps of the boundaries of two gluings side by side. -/
def unionOuter : P.N ⊕ Q.N → (P₁.N ⊕ Q₁.N) ⊕ (P₂.N ⊕ Q₂.N) :=
  Sum.elim (Sum.map Sum.inl Sum.inl ∘ G.outer) (Sum.map Sum.inr Sum.inr ∘ H.outer)

/-- The folding map of two gluings side by side is smooth. -/
theorem contMDiff_unionFold :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (unionFold G H) := by
  have hG := G.isCutAlong.2.2.2.2.2.1.1
  have hH := H.isCutAlong.2.2.2.2.2.1.1
  exact ((hG.comp ContMDiff.inl).sumMap (hH.comp ContMDiff.inl)).sumElim
    ((hG.comp ContMDiff.inr).sumMap (hH.comp ContMDiff.inr))

/-- The differentials of a map of disjoint unions are those of its two parts. -/
theorem mfderiv_sumMap_of_forall {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {X Y Z W : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H Y] [TopologicalSpace Z]
    [ChartedSpace H' Z] [TopologicalSpace W] [ChartedSpace H' W] {f : X → Z} {g : Y → W}
    (p : (E →L[ℝ] E') → Prop) (hf : ∀ x, p (mfderiv I J f x)) (hg : ∀ x, p (mfderiv I J g x))
    (x : X ⊕ Y) : p (mfderiv I J (Sum.map f g) x) := by
  rcases x with x | x
  · exact (mfderiv_comp_inl (I := I) (I₂ := J) (Sum.map f g) x).symm.trans
      (mfderiv_inl_comp (I := J) (I₂ := I) f x) ▸ hf x
  · exact (mfderiv_comp_inr (I := I) (I₂ := J) (Sum.map f g) x).symm.trans
      (mfderiv_inr_comp (I := J) (I₂ := I) g x) ▸ hg x

/-- The union of two glued manifolds is cut along the union of their seams. -/
theorem isCutAlong_unionFold :
    IsCutAlong (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (𝓡 n) (Sum.map G.seam H.seam) (unionFold G H)
      (Sum.inl ∘ Sum.map P₁.incl Q₁.incl ∘ Sum.map G.seam₁ H.seam₁)
      (Sum.inr ∘ Sum.map P₂.incl Q₂.incl ∘ Sum.map G.seam₂ H.seam₂) := by
  obtain ⟨-, ⟨e₁, e₂, e₃, e₄⟩, ⟨-, j₂, j₃⟩, ⟨-, k₂, k₃⟩, -, ⟨f₁, f₂, f₃, f₄⟩,
    ⟨c₁, c₂, c₃, c₄⟩, hb⟩ := G.isCutAlong
  obtain ⟨-, ⟨e₁', e₂', e₃', e₄'⟩, ⟨-, j₂', j₃'⟩, ⟨-, k₂', k₃'⟩, -, ⟨f₁', f₂', f₃', f₄'⟩,
    ⟨c₁', c₂', c₃', c₄'⟩, hb'⟩ := H.isCutAlong
  have hp := ContMDiff.inl (M' := P₂.M ⊕ Q₂.M) |>.comp
    ((P₁.smooth_incl.comp G.seam₁_spec.1).sumMap (Q₁.smooth_incl.comp H.seam₁_spec.1))
  have hm := ContMDiff.inr (M := P₁.M ⊕ Q₁.M) |>.comp
    ((P₂.smooth_incl.comp G.seam₂_spec.1).sumMap (Q₂.smooth_incl.comp H.seam₂_spec.1))
  rw [Sum.map_comp_map, Sum.map_comp_map]
  refine ⟨by simp, ⟨e₁.sumMap e₁', ?_, ?_, ?_⟩, ⟨hp, ?_, ?_⟩, ⟨hm, ?_, ?_⟩, ?_,
    ⟨contMDiff_unionFold G H, (contMDiff_unionFold G H).continuous.isProperMap, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ((e₁.sumMap e₁').continuous.isClosedEmbedding
      (e₂.injective.sumMap e₂'.injective)).isEmbedding
  · exact mfderiv_sumMap_of_forall (fun T => Injective T) e₃ e₃'
  · rw [ModelWithCorners.interior_disjointUnion]
    rintro _ ⟨y | y, rfl⟩
    · exact Or.inl ⟨_, e₄ ⟨y, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, e₄' ⟨y, rfl⟩, rfl⟩
  · exact (hp.continuous.isClosedEmbedding (Sum.inl_injective.comp
      ((j₂.injective.of_comp).sumMap j₂'.injective.of_comp))).isEmbedding
  · intro y
    rw [mfderiv_inl_comp]
    refine mfderiv_sumMap_of_forall (I := 𝓡 n) (J := 𝓡∂ (n + 1)) (fun T => Injective T)
      (fun y => ?_) (fun y => ?_) y
    · exact mfderiv_inl_comp (I := 𝓡∂ (n + 1)) (I₂ := 𝓡 n) (M := P₁.M) (M' := P₂.M) _ y ▸ j₃ y
    · exact mfderiv_inl_comp (I := 𝓡∂ (n + 1)) (I₂ := 𝓡 n) (M := Q₁.M) (M' := Q₂.M) _ y ▸ j₃' y
  · exact (hm.continuous.isClosedEmbedding (Sum.inr_injective.comp
      ((k₂.injective.of_comp).sumMap k₂'.injective.of_comp))).isEmbedding
  · intro y
    rw [mfderiv_inr_comp]
    refine mfderiv_sumMap_of_forall (I := 𝓡 n) (J := 𝓡∂ (n + 1)) (fun T => Injective T)
      (fun y => ?_) (fun y => ?_) y
    · exact mfderiv_inr_comp (I := 𝓡∂ (n + 1)) (I₂ := 𝓡 n) (M := P₁.M) (M' := P₂.M) _ y ▸ k₃ y
    · exact mfderiv_inr_comp (I := 𝓡∂ (n + 1)) (I₂ := 𝓡 n) (M := Q₁.M) (M' := Q₂.M) _ y ▸ k₃' y
  · exact disjoint_left.2 fun _ ⟨_, h⟩ ⟨_, h'⟩ => Sum.inl_ne_inr (h.trans h'.symm)
  · rintro (x | x)
    · obtain ⟨y | y, rfl⟩ := f₃ x
      exacts [⟨Sum.inl (Sum.inl y), rfl⟩, ⟨Sum.inr (Sum.inl y), rfl⟩]
    · obtain ⟨y | y, rfl⟩ := f₃' x
      exacts [⟨Sum.inl (Sum.inr y), rfl⟩, ⟨Sum.inr (Sum.inr y), rfl⟩]
  · rintro (x | x)
    · rw [← mfderiv_comp_inl]
      exact mfderiv_sumMap_of_forall (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (fun T => Bijective T)
        (fun x => (mfderiv_comp_inl (I := 𝓡∂ (n + 1)) (I₂ := 𝓡∂ (n + 1)) G.fold x).symm ▸
          f₄ (Sum.inl x))
        (fun x => (mfderiv_comp_inl (I := 𝓡∂ (n + 1)) (I₂ := 𝓡∂ (n + 1)) H.fold x).symm ▸
          f₄' (Sum.inl x)) x
    · rw [← mfderiv_comp_inr]
      exact mfderiv_sumMap_of_forall (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (fun T => Bijective T)
        (fun x => (mfderiv_comp_inr (I := 𝓡∂ (n + 1)) (I₂ := 𝓡∂ (n + 1)) G.fold x).symm ▸
          f₄ (Sum.inr x))
        (fun x => (mfderiv_comp_inr (I := 𝓡∂ (n + 1)) (I₂ := 𝓡∂ (n + 1)) H.fold x).symm ▸
          f₄' (Sum.inr x)) x
  · funext y
    rcases y with y | y
    exacts [congrArg Sum.inl (congrFun c₁ y), congrArg Sum.inr (congrFun c₁' y)]
  · funext y
    rcases y with y | y
    exacts [congrArg Sum.inl (congrFun c₂ y), congrArg Sum.inr (congrFun c₂' y)]
  · ext ((x | x) | (x | x))
    · simpa [unionFold] using Set.ext_iff.1 c₃ (Sum.inl x)
    · simpa [unionFold] using Set.ext_iff.1 c₃' (Sum.inl x)
    · simpa [unionFold] using Set.ext_iff.1 c₃ (Sum.inr x)
    · simpa [unionFold] using Set.ext_iff.1 c₃' (Sum.inr x)
  · rintro ((x | x) | (x | x)) hx ((y | y) | (y | y)) hy e
    all_goals simp only [unionFold, mem_compl_iff, mem_preimage, mem_range, Sum.exists, Sum.map_inl,
      Sum.map_inr, Sum.elim_inl, Sum.elim_inr, comp_apply, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, exists_false, or_false, false_or] at hx hy e ⊢
    all_goals first
      | simpa using c₄ hx hy e
      | simpa using c₄' hx hy e
  · ext ((x | x) | (x | x))
    · simpa [unionFold, ModelWithCorners.boundary_disjointUnion] using Set.ext_iff.1 hb (Sum.inl x)
    · simpa [unionFold, ModelWithCorners.boundary_disjointUnion] using Set.ext_iff.1 hb' (Sum.inl x)
    · simpa [unionFold, ModelWithCorners.boundary_disjointUnion] using Set.ext_iff.1 hb (Sum.inr x)
    · simpa [unionFold, ModelWithCorners.boundary_disjointUnion] using Set.ext_iff.1 hb' (Sum.inr x)

/-- Open and closed images side by side are open and closed. -/
theorem isClopen_range_sumMap {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Z → X} {g : W → Y} (hf : IsClopen (range f)) (hg : IsClopen (range g)) :
    IsClopen (range (Sum.map f g)) := by
  rw [show range (Sum.map f g) = Sum.inl '' range f ∪ Sum.inr '' range g from ?_]
  · exact ⟨(IsClosedEmbedding.inl.isClosedMap _ hf.1).union
        (IsClosedEmbedding.inr.isClosedMap _ hg.1),
      (isOpenMap_inl _ hf.2).union (isOpenMap_inr _ hg.2)⟩
  · ext (x | x) <;> simp

/-- The maps of the boundaries cover what is off the two seams. -/
theorem range_unionOuter : range (unionOuter G H) =
    Sum.inl '' (range (Sum.map G.seam₁ H.seam₁))ᶜ ∪
      Sum.inr '' (range (Sum.map G.seam₂ H.seam₂))ᶜ := by
  rw [unionOuter, Sum.elim_range, range_comp, range_comp, G.outer_spec.2.2.1, H.outer_spec.2.2.1]
  ext ((y | y) | (y | y)) <;> simp

/-- The maps of the boundaries keep the polarisation. -/
theorem preimage_unionOuter : Sum.inl '' P.aPart ∪ Sum.inr '' Q.aPart =
    unionOuter G H ⁻¹' (Sum.inl '' (Sum.inl '' P₁.aPart ∪ Sum.inr '' Q₁.aPart) ∪
      Sum.inr '' (Sum.inl '' P₂.aPart ∪ Sum.inr '' Q₂.aPart)) := by
  rw [G.outer_spec.2.2.2.2, H.outer_spec.2.2.2.2]
  ext (y | y)
  · rcases h : G.outer y with z | z <;> simp [unionOuter, h]
  · rcases h : H.outer y with z | z <;> simp [unionOuter, h]

/-- **The disjoint union of two gluings**, along the union of the two seams. -/
def gluingUnion :
    BoundaryGluing (P₁.disjointUnion Q₁) (P₂.disjointUnion Q₂) (P.disjointUnion Q) where
  S := G.S ⊕ H.S
  seamOrientation := G.seamOrientation.sum H.seamOrientation
  seam₁ := Sum.map G.seam₁ H.seam₁
  seam₁_spec := by
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := G.seam₁_spec
    obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := H.seam₁_spec
    refine ⟨s₁.sumMap t₁, ((s₁.sumMap t₁).continuous.isClosedEmbedding
      (s₂.injective.sumMap t₂.injective)).isEmbedding, s₃.sumMap t₃,
      isClopen_range_sumMap s₄ t₄, ?_⟩
    rintro _ ⟨y | y, rfl⟩ (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    · exact s₅ ⟨y, rfl⟩ (Sum.inl.inj h ▸ hz)
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact t₅ ⟨y, rfl⟩ (Sum.inr.inj h ▸ hz)
  seam₂ := Sum.map G.seam₂ H.seam₂
  seam₂_spec := by
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := G.seam₂_spec
    obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := H.seam₂_spec
    refine ⟨s₁.sumMap t₁, ((s₁.sumMap t₁).continuous.isClosedEmbedding
      (s₂.injective.sumMap t₂.injective)).isEmbedding, ?_, isClopen_range_sumMap s₄ t₄, ?_⟩
    · show Manifold.Orientation.Preserves _ (-(P₂.boundaryOrientation.sum Q₂.boundaryOrientation)) _
      rw [Manifold.Orientation.neg_sum]
      exact Manifold.Orientation.Preserves.sumMap s₃ t₃
    · rintro _ ⟨y | y, rfl⟩
      exacts [Or.inl ⟨_, s₅ ⟨y, rfl⟩, rfl⟩, Or.inr ⟨_, t₅ ⟨y, rfl⟩, rfl⟩]
  seam := Sum.map G.seam H.seam
  fold := unionFold G H
  isCutAlong := isCutAlong_unionFold G H
  preserves_fold := by
    have hG := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 G.preserves_fold
    have hH := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 H.preserves_fold
    exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨hG.1.sumMap hH.1, hG.2.sumMap hH.2⟩
  outer := unionOuter G H
  outer_spec := by
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := G.outer_spec
    obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := H.outer_spec
    refine ⟨((ContMDiff.inl.sumMap ContMDiff.inl).comp s₁).sumElim
      ((ContMDiff.inr.sumMap ContMDiff.inr).comp t₁), ?_, ?_, ?_, ?_⟩
    · refine (((Sum.inl_injective.sumMap Sum.inl_injective).comp s₂).sumElim
        ((Sum.inr_injective.sumMap Sum.inr_injective).comp t₂)) fun a b => ?_
      rcases ha : G.outer a with u | u <;> rcases hb : H.outer b with v | v <;> simp [ha, hb]
    · exact range_unionOuter G H
    · rintro (z | z)
      · refine (congrArg Sum.inl (s₄ z)).trans ?_
        rcases h : G.outer z with u | u <;>
          simp [unionOuter, unionFold, PolarisedManifold.disjointUnion, h]
      · refine (congrArg Sum.inr (t₄ z)).trans ?_
        rcases h : H.outer z with u | u <;>
          simp [unionOuter, unionFold, PolarisedManifold.disjointUnion, h]
    · exact preimage_unionOuter G H

end FurtherNotions.GluedState
