/-
Collared spheres in the three-sphere and their two sides.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Balls
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Schoenflies
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# Spheres in the three-sphere

A collared sphere of the three-sphere has exactly two sides, each connected, and two spheres are
carried to each other by an isotopy which carries given sides to given ones, if these are told
apart by one point.

## Main definitions and results

* `HandleCalculus.Calculus.AreSides S A B`: two open sets are the sides of `S`.
* `HandleCalculus.Calculus.exists_puncture`: the complement of a point is a copy of space.
* `HandleCalculus.Calculus.exists_isIsotopicToIdIn_sides`: spheres with their sides.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `A` and `B` are open, disjoint and fill the complement of `S`. -/
structure AreSides {Y : Type*} [TopologicalSpace Y] (S A B : Set Y) : Prop where
  /-- The first side is open. -/
  isOpen_left : IsOpen A
  /-- The second side is open. -/
  isOpen_right : IsOpen B
  /-- The sides are disjoint. -/
  disjoint : Disjoint A B
  /-- They fill the complement. -/
  union_eq : A ∪ B = Sᶜ

/-- Sides exchange their places. -/
theorem AreSides.symm {Y : Type*} [TopologicalSpace Y] {S A B : Set Y} (h : AreSides S A B) :
    AreSides S B A :=
  ⟨h.isOpen_right, h.isOpen_left, h.disjoint.symm, union_comm B A ▸ h.union_eq⟩

/-- A homeomorphism carries sides to sides. -/
theorem AreSides.image {Y : Type*} [TopologicalSpace Y] {S A B : Set Y} (h : AreSides S A B)
    (f : Y ≃ₜ Y) : AreSides (f '' S) (f '' A) (f '' B) :=
  ⟨f.isOpenMap _ h.isOpen_left, f.isOpenMap _ h.isOpen_right,
    disjoint_image_of_injective f.injective h.disjoint, by
      rw [← image_union, h.union_eq, image_compl_eq f.bijective]⟩

/-- A round sphere of an embedded copy of space has the ball and the rest as its sides. -/
theorem areSides_of_ball {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : E3 → Y}
    (hι : IsOpenEmbedding ι) (r : ℝ) :
    AreSides (ι '' sphere 0 r) (ι '' ball 0 r) (ι '' closedBall 0 r)ᶜ := by
  refine ⟨hι.isOpenMap _ isOpen_ball,
    ((isCompact_closedBall (0 : E3) r).image hι.continuous).isClosed.isOpen_compl,
    disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy), ?_⟩
  ext y
  constructor
  · rintro (⟨u, hu, rfl⟩ | hy) ⟨w, hw, hwy⟩
    · rw [hι.injective hwy, mem_sphere_zero_iff_norm] at hw
      rw [mem_ball_zero_iff, hw] at hu
      exact lt_irrefl _ hu
    · exact hy ⟨w, sphere_subset_closedBall hw, hwy⟩
  · intro hy
    by_cases hy' : y ∈ ι '' closedBall 0 r
    · obtain ⟨u, hu, rfl⟩ := hy'
      exact .inl ⟨u, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).lt_of_ne
        fun h' => hy ⟨u, mem_sphere_zero_iff_norm.2 h', rfl⟩), rfl⟩
    · exact .inr hy'

/-- The three-sphere less a point is a copy of space. -/
theorem exists_puncture (p : SphereThree) : ∃ ι : E3 → SphereThree,
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ Injective ι ∧ range ι = {p}ᶜ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set e := stereographic' 3 p
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ SphereThree :=
    IsManifold.subset_maximalAtlas ⟨p, rfl⟩
  have ht : e.target = univ := stereographic'_target p
  let Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 SphereThree ∞ :=
    { toPartialEquiv := e.toPartialEquiv.symm
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }
  have hu : ∀ u, u ∈ e.target := fun u => ht ▸ mem_univ u
  refine ⟨e.symm, fun u => ⟨Ψ, hu u, fun _ _ => rfl⟩, fun a b hab => e.symm.injOn (hu a) (hu b) hab,
    ?_⟩
  rw [← image_univ, ← ht]
  exact e.symm.image_source_eq_target.trans (stereographic'_source p)

variable {c c' : S2 × ℝ → SphereThree} {p : SphereThree} {A B A' B' : Set SphereThree}

/-- A sphere off a point is round in the copy of space about it, with the point outside. -/
theorem exists_round (hc : IsSphereChart c) (hp : p ∉ core c) {ι : E3 → SphereThree}
    (hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (hιi : Injective ι) (hιr : range ι = {p}ᶜ) :
    ∃ H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, Canon.IsIsotopicToIdIn (𝓡 3) univ H ∧
      H '' (ι '' sphere 0 1) = core c ∧
      IsPreconnected (H '' (ι '' ball 0 1)) ∧ IsPreconnected (H '' (ι '' closedBall 0 1)ᶜ) ∧
      (H '' (ι '' ball 0 1)).Nonempty ∧ p ∈ H '' (ι '' closedBall 0 1)ᶜ ∧
      AreSides (core c) (H '' (ι '' ball 0 1)) (H '' (ι '' closedBall 0 1)ᶜ) := by
  obtain ⟨h, hh, himg⟩ := hc.exists_isIsotopicToIdIn_round hι hιi hιr hp
  have hfix : h p = p := hh.apply_of_notMem fun h' => h' rfl
  obtain ⟨H, rfl⟩ := hh.exists_diffeomorph
  have hio : IsOpenEmbedding ι :=
    .of_continuous_injective_isOpenMap hι.contMDiff.continuous hιi hι.isLocalHomeomorph.isOpenMap
  have hcl : IsClosed (ι '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : E3) 1).image hio.continuous).isClosed
  have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have hout : IsPreconnected (ι '' closedBall 0 1)ᶜ := by
    rw [compl_eq_univ_sdiff]
    exact KneserMilnor.isPreconnected_diff_image_closedBall hio isPreconnected_univ one_pos
      one_lt_two (subset_univ _)
  have hsides : AreSides (ι '' sphere 0 1) (ι '' ball 0 1) (ι '' closedBall 0 1)ᶜ :=
    areSides_of_ball hio 1
  exact ⟨H, hh.mono (subset_univ _), himg,
    ((convex_ball _ _).isPreconnected.image _ hio.continuous.continuousOn).image _
      H.continuous.continuousOn, hout.image _ H.continuous.continuousOn,
    ⟨H (ι 0), mem_image_of_mem _ (mem_image_of_mem _ (mem_ball_self one_pos))⟩,
    ⟨p, fun ⟨w, _, hw⟩ => hιr.subset (mem_range_self w) hw, hfix⟩,
    himg ▸ hsides.image H.toHomeomorph⟩

/-- A non-empty side not holding the point, and the other, are the sides of the round picture. -/
theorem AreSides.eq_of_isPreconnected {Y : Type*} [TopologicalSpace Y] {S A B A₀ B₀ : Set Y} {p : Y}
    (h : AreSides S A B) (h₀ : AreSides S A₀ B₀) (hA₀ : IsPreconnected A₀) (hB₀ : IsPreconnected B₀)
    (hA : A.Nonempty) (hp : p ∈ B) (hp₀ : p ∈ B₀) : A = A₀ ∧ B = B₀ := by
  have hB₀B : B₀ ⊆ B := hB₀.subset_right_of_subset_union h.isOpen_left h.isOpen_right h.disjoint
    (h.union_eq ▸ h₀.union_eq ▸ subset_union_right) ⟨p, hp₀, hp⟩
  have hA₀A : A₀ ⊆ A := by
    obtain ⟨a, ha⟩ := hA
    have ha' : a ∈ A₀ := by
      rcases (h₀.union_eq.symm ▸ h.union_eq ▸ Or.inl ha : a ∈ A₀ ∪ B₀) with h' | h'
      exacts [h', absurd (hB₀B h') (disjoint_left.1 h.disjoint ha)]
    exact hA₀.subset_left_of_subset_union h.isOpen_left h.isOpen_right h.disjoint
      (h.union_eq ▸ h₀.union_eq ▸ subset_union_left) ⟨a, ha', ha⟩
  refine ⟨Subset.antisymm (fun x hx => ?_) hA₀A, Subset.antisymm (fun x hx => ?_) hB₀B⟩
  · rcases (h₀.union_eq.symm ▸ h.union_eq ▸ Or.inl hx : x ∈ A₀ ∪ B₀) with h' | h'
    exacts [h', absurd (hB₀B h') (disjoint_left.1 h.disjoint hx)]
  · rcases (h₀.union_eq.symm ▸ h.union_eq ▸ Or.inr hx : x ∈ A₀ ∪ B₀) with h' | h'
    exacts [absurd hx (disjoint_left.1 h.disjoint (hA₀A h')), h']

/-- **Spheres with sides.** A sphere with two sides is carried to another one by an isotopy which
carries the sides to given ones, if one point is in both second sides. -/
theorem exists_isIsotopicToIdIn_sides (hc : IsSphereChart c) (hc' : IsSphereChart c')
    (h : AreSides (core c) A B) (h' : AreSides (core c') A' B') (hA : A.Nonempty)
    (hA' : A'.Nonempty) (hp : p ∈ B) (hp' : p ∈ B') :
    IsPreconnected A' ∧ IsPreconnected B' ∧
      ∃ f : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, Canon.IsIsotopicToIdIn (𝓡 3) univ f ∧
        f '' core c = core c' ∧ f '' A = A' ∧ f '' B = B' := by
  obtain ⟨ι, hι, hιi, hιr⟩ := exists_puncture p
  obtain ⟨H, hH, himg, hAc, hBc, -, hpH, hs⟩ :=
    exists_round hc (h.union_eq.subset (Or.inr hp)) hι hιi hιr
  obtain ⟨H', hH', himg', hAc', hBc', -, hpH', hs'⟩ :=
    exists_round hc' (h'.union_eq.subset (Or.inr hp')) hι hιi hιr
  obtain ⟨rfl, rfl⟩ := h.eq_of_isPreconnected hs hAc hBc hA hp hpH
  obtain ⟨rfl, rfl⟩ := h'.eq_of_isPreconnected hs' hAc' hBc' hA' hp' hpH'
  obtain ⟨g, hg, hgl, -⟩ := hH.exists_inverse
  obtain ⟨f, hf⟩ := (hH'.comp hg).exists_diffeomorph
  have key : ∀ X : Set SphereThree, f '' (H '' X) = H' '' X := fun X => by
    rw [hf, image_image]
    exact image_congr fun y _ => congrArg H' (hgl y)
  exact ⟨hAc', hBc', f, hf.symm ▸ hH'.comp hg, by rw [← himg, key, himg'], key _, key _⟩

end HandleCalculus.Calculus

end
