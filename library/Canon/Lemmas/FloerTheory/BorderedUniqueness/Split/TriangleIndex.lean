/-
The index of a triangle of a piece with straight triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.HeegaardFloer.Conjugation.Curves

/-!
# The index of a triangle with thin triangles

The index of a triangle depends on the families only near the triangle, may be read after a
partial biholomorphism, and is kept by adding a straight triangle.  By induction on the number of
thin triangles a triangle of the piece with thin triangles has the index of the triangle.

## Main results

* `FloerTheory.BorderedUniqueness.hasTriangleIndex_glueTriangle`: the index.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.isTriangleIndex_glueTriangle_iff`: for classes.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A tangent vector of a set is one of its intersection with a neighbourhood of the point. -/
theorem isTangentVector_inter_open {A O : Set S} {p : S} {τ : ℂ} (hτ : IsTangentVector A p τ)
    (hO : IsOpen O) (hp : p ∈ O) : IsTangentVector (A ∩ O) p τ := by
  classical
  obtain ⟨γ, h0, hA, hc, hd⟩ := hτ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ O := hc.eventually_mem (hO.mem_nhds (h0.symm ▸ hp))
  have heq : (fun t => if γ t ∈ O then γ t else γ 0) =ᶠ[𝓝 0] γ :=
    hev.mono fun t ht => if_pos ht
  refine ⟨fun t => if γ t ∈ O then γ t else γ 0, by simp [h0], fun t => ?_,
    hc.congr_of_eventuallyEq heq, hd.congr_of_eventuallyEq (heq.fun_comp _)⟩
  show (if γ t ∈ O then γ t else γ 0) ∈ A ∩ O
  split_ifs with ht
  exacts [⟨hA t, ht⟩, ⟨hA 0, h0.symm ▸ hp⟩]

variable [RiemannSurface S] [Nonempty S] {a b c a' b' c' : Fin d → Set S}
  {x y v : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {μ : ℤ}

/-- The index is kept by larger sets. -/
theorem hasTriangleIndex_mono (ha : ∀ k, a k ⊆ a' k) (hb : ∀ k, b k ⊆ b' k)
    (hc : ∀ k, c k ⊆ c' k) (h : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk a' b' c' x y v u μ := by
  have hB : ∀ {a a' : Fin d → Set S} {Φ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ}
      {ϑ : ℝ → ℝ}, (∀ k, a k ⊆ a' k) →
        IsBoundaryAngle SymmetricProductSpace.mk a u Φ t₀ t₁ ϑ →
        IsBoundaryAngle SymmetricProductSpace.mk a' u Φ t₀ t₁ ϑ := by
    rintro a a' Φ t₀ t₁ ϑ hs ⟨hϑ, P, τ, D, hD⟩
    exact ⟨hϑ, P, τ, D, fun t ht => ⟨(hD t ht).1,
      fun k => ⟨hs k ((hD t ht).2.1 k).1, Conjugation.isTangentVector_mono (hs k)
        ((hD t ht).2.1 k).2⟩, (hD t ht).2.2⟩⟩
  have hC : ∀ {a b a' b' : Fin d → Set S} {x : SymmetricProductSpace S d} {Θ : ℝ},
      (∀ k, a k ⊆ a' k) → (∀ k, b k ⊆ b' k) → IsCornerAngle SymmetricProductSpace.mk a b x Θ →
        IsCornerAngle SymmetricProductSpace.mk a' b' x Θ := by
    rintro a b a' b' x Θ hs hs' ⟨p, ta, tb, hp, hk, hΘ⟩
    exact ⟨p, ta, tb, hp, fun k => ⟨hs k (hk k).1,
      Conjugation.isTangentVector_mono (hs k) (hk k).2.1,
      (hk k).2.2.1, Conjugation.isTangentVector_mono (iUnion_mono hs') (hk k).2.2.2.1,
      (hk k).2.2.2.2⟩, hΘ⟩
  obtain ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
  exact ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, hB ha h1, hB hc h2, hB hb h3, hC ha hb h4, hC hb hc h5,
    hC ha hc h6, hμ⟩

/-- The index is read in an open set that holds the triangle. -/
theorem hasTriangleIndex_inter {O : Set S} (hO : IsOpen O)
    (hu : ∀ z, ∀ p ∈ points (u z), p ∈ O) (hx : ∀ p ∈ points x, p ∈ O)
    (hy : ∀ p ∈ points y, p ∈ O) (hv : ∀ p ∈ points v, p ∈ O)
    (h : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk (fun k => a k ∩ O) (fun k => b k ∩ O)
      (fun k => c k ∩ O) x y v u μ := by
  have hB : ∀ {a : Fin d → Set S} {Φ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ}
      {ϑ : ℝ → ℝ}, IsBoundaryAngle SymmetricProductSpace.mk a u Φ t₀ t₁ ϑ →
        IsBoundaryAngle SymmetricProductSpace.mk (fun k => a k ∩ O) u Φ t₀ t₁ ϑ := by
    rintro a Φ t₀ t₁ ϑ ⟨hϑ, P, τ, D, hD⟩
    refine ⟨hϑ, P, τ, D, fun t ht => ⟨(hD t ht).1, fun k => ?_, (hD t ht).2.2⟩⟩
    have hmem : P t k ∈ O := by
      have h1 := (hD t ht).1
      rw [show diskExtension u (Complex.exp (t * Complex.I)) = u ⟨_, mem_closedBall_zero_iff.2
        (Complex.norm_exp_ofReal_mul_I t).le⟩ from dif_pos _] at h1
      exact hu _ _ (h1 ▸ mem_points_mk.2 ⟨k, rfl⟩)
    exact ⟨⟨((hD t ht).2.1 k).1, hmem⟩, isTangentVector_inter_open ((hD t ht).2.1 k).2 hO hmem⟩
  have hC : ∀ {a b : Fin d → Set S} {x : SymmetricProductSpace S d} {Θ : ℝ},
      (∀ p ∈ points x, p ∈ O) → IsCornerAngle SymmetricProductSpace.mk a b x Θ →
        IsCornerAngle SymmetricProductSpace.mk (fun k => a k ∩ O) (fun k => b k ∩ O) x Θ := by
    rintro a b x Θ hxO ⟨p, ta, tb, hp, hk, hΘ⟩
    have hm : ∀ k, p k ∈ O := fun k => hxO _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩)
    refine ⟨p, ta, tb, hp, fun k => ⟨⟨(hk k).1, hm k⟩,
      isTangentVector_inter_open (hk k).2.1 hO (hm k), (hk k).2.2.1, ?_, (hk k).2.2.2.2⟩, hΘ⟩
    rw [← iUnion_inter]
    exact isTangentVector_inter_open (hk k).2.2.2.1 hO (hm k)
  obtain ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
  exact ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, hB h1, hB h2, hB h3, hC hx h4, hC hy h5,
    hC hv h6, hμ⟩

/-- The index is kept by renumbering each family. -/
theorem hasTriangleIndex_comp_perm₃ (σa σb σc : Equiv.Perm (Fin d))
    (h : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk (a ∘ σa) (b ∘ σb) (c ∘ σc) x y v u μ := by
  have hC : ∀ {a b : Fin d → Set S} {x : SymmetricProductSpace S d} {Θ : ℝ}
      (σ τ : Equiv.Perm (Fin d)), IsCornerAngle SymmetricProductSpace.mk a b x Θ →
        IsCornerAngle SymmetricProductSpace.mk (a ∘ σ) (b ∘ τ) x Θ := fun {a b x Θ} σ τ h => by
    obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := isCornerAngle_comp_perm σ h
    refine ⟨p, ta, tb, hp, fun k => ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1, ?_, (hk k).2.2.2.2⟩, hΘ⟩
    rw [show ⋃ j, (b ∘ τ) j = ⋃ j, (b ∘ σ) j from
      (τ.surjective.iUnion_comp b).trans (σ.surjective.iUnion_comp b).symm]
    exact (hk k).2.2.2.1
  obtain ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
  exact ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, isBoundaryAngle_comp_perm σa h1,
    isBoundaryAngle_comp_perm σc h2, isBoundaryAngle_comp_perm σb h3, hC σa σb h4, hC σb σc h5,
    hC σa σc h6, hμ⟩

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {e : OpenPartialHomeomorph S S'} (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
  (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) (ha : ∀ k, a k ⊆ e.source)
  (hb : ∀ k, b k ⊆ e.source) (hc : ∀ k, c k ⊆ e.source)
  (hu : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) (hx : ∀ p ∈ points x, p ∈ e.source)
  (hy : ∀ p ∈ points y, p ∈ e.source) (hv : ∀ p ∈ points v, p ∈ e.source)
  (h : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ)

include he hes ha hb hc hu hx hy hv h

/-- **Straight triangles keep the index.**  A triangle of the piece with disjoint straight
triangles in `U` has its index, for every family that contains the images and the circles. -/
theorem hasTriangleIndex_glueTriangle {m : ℕ} {U : Set S'} (hU : IsOpen U)
    (hd : Disjoint e.target U) {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
    {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
    (hα : ∀ k, ∀ g ∈ ({α k, β k, γ k} : Set (Circle → S')),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun θ : ℝ => g (Circle.exp θ)) ∧
        ∀ s, velocity g s ≠ 0)
    (hmem : ∀ k z, Ψ k z ∈ U) (hdisj : Pairwise (Function.onFun Disjoint fun k => range (Ψ k)))
    (hhol : ∀ k, IsWhitneyTriangle (range (α k)) (range (β k)) (range (γ k)) (xL k) (yL k) (vL k)
      (Ψ k))
    (hstr : ∀ k, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S',
      Stab.IsStraightTriangle (Ψ k) χ (α k) (β k) (γ k))
    (A B C : Fin (d + m) → Set S')
    (hA : ∀ i, Fin.append (fun k => e '' a k) (fun k => range (α k)) i ⊆ A i)
    (hB : ∀ i, Fin.append (fun k => e '' b k) (fun k => range (β k)) i ⊆ B i)
    (hC : ∀ i, Fin.append (fun k => e '' c k) (fun k => range (γ k)) i ⊆ C i) :
    HasTriangleIndex SymmetricProductSpace.mk A B C
      (gluePair e (x, SymmetricProductSpace.mk xL)) (gluePair e (y, SymmetricProductSpace.mk yL))
      (gluePair e (v, SymmetricProductSpace.mk vL)) (glueTriangle e Ψ u) μ := by
  induction m generalizing U with
  | zero =>
    have hval : ∀ s : SymmetricProductSpace S d, ∀ r : SymmetricProductSpace S' 0,
        gluePair e (s, r) = Stab.mapPoints d e s := fun s r => by
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective r
      refine SymmetricProductSpace.ext ?_
      rw [points_gluePair, points_mk q]
      simp only [List.ofFn_zero, Multiset.coe_nil, add_zero]
      rfl
    obtain ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
    have hv' : ∀ z, glueTriangle e Ψ u z = Stab.mapPoints d e (u z) := fun z =>
      (glueTriangle_apply hu z).trans (hval _ _)
    have key := hasTriangleIndex_mono (a' := A) (b' := B) (c' := C)
      (fun k => (Fin.append_left (fun k => e '' a k) (fun k => range (α k)) k).symm.subset.trans
        (hA (Fin.castAdd 0 k)))
      (fun k => (Fin.append_left (fun k => e '' b k) (fun k => range (β k)) k).symm.subset.trans
        (hB (Fin.castAdd 0 k)))
      (fun k => (Fin.append_left (fun k => e '' c k) (fun k => range (γ k)) k).symm.subset.trans
        (hC (Fin.castAdd 0 k)))
      (⟨_, ϑa, ϑb, ϑc, Θx, Θy, Θv,
        OneHandle.isTrivialization_mapped he hes hu hv' hΦ,
        OneHandle.isBoundaryAngle_mapped he hes hv' ha (fun k => mapsTo_image e (a k)) h1,
        OneHandle.isBoundaryAngle_mapped he hes hv' hc (fun k => mapsTo_image e (c k)) h2,
        OneHandle.isBoundaryAngle_mapped he hes hv' hb (fun k => mapsTo_image e (b k)) h3,
        OneHandle.isCornerAngle_mapped he hes ha (fun k => mapsTo_image e (a k))
          (fun k => mapsTo_image e (b k)) h4,
        OneHandle.isCornerAngle_mapped he hes hb (fun k => mapsTo_image e (b k))
          (fun k => mapsTo_image e (c k)) h5,
        OneHandle.isCornerAngle_mapped he hes ha (fun k => mapsTo_image e (a k))
          (fun k => mapsTo_image e (c k)) h6, hμ⟩ :
        HasTriangleIndex SymmetricProductSpace.mk (fun k => e '' a k) (fun k => e '' b k)
          (fun k => e '' c k) (Stab.mapPoints d e x) (Stab.mapPoints d e y)
          (Stab.mapPoints d e v) (glueTriangle e Ψ u) μ)
    simpa only [hval] using key
  | succ m ih =>
    -- separate the first triangle from the others
    obtain ⟨W, W', hW, hW', hΨW, hΨW', hWW'⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_range (Ψ 0).continuous)
      (isCompact_iUnion fun k : Fin m => isCompact_range (Ψ k.succ).continuous)
      (disjoint_iUnion_right.2 fun k => hdisj (Fin.succ_ne_zero k).symm)
    have hd' : Disjoint e.target (U ∩ W') := hd.mono_right inter_subset_left
    have hmem' : ∀ (k : Fin m) z, Ψ k.succ z ∈ U ∩ W' := fun k z =>
      ⟨hmem _ z, hΨW' (mem_iUnion.2 ⟨k, mem_range_self z⟩)⟩
    set p : Fin (d + (m + 1)) := Fin.natAdd d 0 with hp
    set σ : Equiv.Perm (Fin (d + (m + 1))) :=
      (finSuccEquiv' p).trans (finSuccEquiv (d + m)).symm with hσ
    have hσp : σ p = 0 := by simp [hσ]
    have hσs : ∀ j : Fin (d + m), σ (p.succAbove j) = j.succ := fun j => by simp [hσ]
    have hleft : ∀ k : Fin d, p.succAbove (Fin.castAdd m k) = Fin.castAdd (m + 1) k := fun k =>
      Fin.succAbove_of_castSucc_lt _ _ (by simp [hp, Fin.lt_def, k.isLt]) |>.trans (Fin.ext rfl)
    have hright : ∀ k : Fin m, p.succAbove (Fin.natAdd d k) = Fin.natAdd d k.succ := fun k =>
      Fin.succAbove_of_le_castSucc _ _ (by simp [hp, Fin.le_def]) |>.trans
        (Fin.ext (by simp; omega))
    -- the others
    have hF : ∀ {f : Fin (d + (m + 1)) → Set S'} {g : Fin d → Set S'} {g' : Fin (m + 1) → Set S'},
        (∀ i, Fin.append g g' i ⊆ f i) →
        ∀ j, Fin.append g (fun k : Fin m => g' k.succ) j ⊆ f (p.succAbove j) := by
      intro f g g' hf j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa [hleft] using hf (Fin.castAdd (m + 1) k)
      · simpa [hright] using hf (Fin.natAdd d k.succ)
    have hprev := ih (U := U ∩ W') (hU.inter hW') hd' (α := fun k => α k.succ)
      (β := fun k => β k.succ) (γ := fun k => γ k.succ) (xL := fun k => xL k.succ)
      (yL := fun k => yL k.succ) (vL := fun k => vL k.succ) (Ψ := fun k => Ψ k.succ)
      (fun k => hα _) hmem' (fun i j hij => hdisj fun h => hij (Fin.succ_injective _ h))
      (fun k => hhol _) (fun k => hstr _) (fun j => A (p.succAbove j))
      (fun j => B (p.succAbove j)) (fun j => C (p.succAbove j)) 
      (hF hA) (hF hB) (hF hC)
    -- the ambient open set of the others
    set T := e.target ∪ U ∩ W'
    have hT : IsOpen T := e.open_target.union (hU.inter hW')
    set u' := glueTriangle e (fun k : Fin m => Ψ k.succ) u with hu'
    have hblock : ∀ z, (u z, thinPart (fun k : Fin m => Ψ k.succ) z) ∈ blockPairs e (U ∩ W') :=
      fun z => ⟨hu z, points_thinPart_subset hmem' z⟩
    have huT : ∀ z, ∀ r ∈ points (u' z), r ∈ T := fun z r hr => by
      rw [hu', glueTriangle_apply hu] at hr
      exact mem_union_of_mem_points_gluePair (hblock z) hr
    have hvert : ∀ (s : SymmetricProductSpace S d) (q : Fin m → S'),
        (∀ r ∈ points s, r ∈ e.source) →
        (∀ k, q k ∈ U ∩ W') → ∀ r ∈ points (gluePair e (s, SymmetricProductSpace.mk q)), r ∈ T :=
      fun s q hs hq r hr => mem_union_of_mem_points_gluePair (U := U ∩ W')
        ⟨hs, fun r' hr' => by obtain ⟨k, rfl⟩ := mem_points_mk.1 hr'; exact hq k⟩ hr
    have hzv : ∀ k : Fin m, xL k.succ ∈ U ∩ W' ∧ yL k.succ ∈ U ∩ W' ∧ vL k.succ ∈ U ∩ W' :=
      fun k => ⟨(hhol k.succ).1 ⟨-Complex.I, by simp⟩ rfl ▸ hmem' k _,
        (hhol k.succ).2.1 ⟨-1, by simp⟩ rfl ▸ hmem' k _,
        (hhol k.succ).2.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hmem' k _⟩
    have hres := hasTriangleIndex_inter hT huT (hvert _ _ hx fun k => (hzv k).1)
      (hvert _ _ hy fun k => (hzv k).2.1) (hvert _ _ hv fun k => (hzv k).2.2) hprev
    -- the first
    obtain ⟨χ, hχ, hs₀⟩ := hstr 0
    obtain ⟨hα₁, hβ₁, hγ₁⟩ := And.intro (hα 0 (α 0) (by simp))
      (And.intro (hα 0 (β 0) (by simp)) (hα 0 (γ 0) (by simp)))
    have hT₀ : Disjoint (OpenPartialHomeomorph.ofSet T hT).target (U ∩ W) := by
      show Disjoint T (U ∩ W)
      exact disjoint_union_left.2 ⟨hd.mono_right inter_subset_left,
        (hWW'.symm).mono inter_subset_right inter_subset_right⟩
    have hstep := Stab.hasTriangleIndex_glueMaps (e := OpenPartialHomeomorph.ofSet T hT)
      (W := U ∩ W) contMDiffOn_id contMDiffOn_id hχ huT
      (fun z => ⟨hmem 0 z, hΨW (mem_range_self z)⟩) hs₀.mem_source (hU.inter hW) hT₀
      (fun _ => inter_subset_right) (fun _ => inter_subset_right) (fun _ => inter_subset_right)
      hα₁.1 hβ₁.1 hγ₁.1 hα₁.2 hβ₁.2 hγ₁.2 (hhol 0) hs₀ hres
    have hperm := Stab.hasTriangleIndex_comp_perm σ hstep
    have hsub : ∀ {f : Fin (d + (m + 1)) → Set S'} {g : Fin d → Set S'}
        {g' : Fin (m + 1) → Set S'}, (∀ i, Fin.append g g' i ⊆ f i) →
        ∀ i, ((Fin.cons (g' 0) fun j => OpenPartialHomeomorph.ofSet T hT ''
          (f (p.succAbove j) ∩ T) : Fin (d + m + 1) → Set S') ∘ σ) i ⊆ f i := by
      intro f g g' hf i
      simp only [Function.comp_apply]
      rcases p.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · rw [hσp, Fin.cons_zero]
        simpa [hp] using hf (Fin.natAdd d 0)
      · rw [hσs, Fin.cons_succ]
        rintro _ ⟨r, hr, rfl⟩
        exact hr.1
    have hfin := hasTriangleIndex_mono (hsub hA) (hsub hB) (hsub hC) hperm
    have hglue : ∀ (s : SymmetricProductSpace S d) (q : Fin (m + 1) → S'),
        Stab.gluePoint (OpenPartialHomeomorph.ofSet T hT)
          (gluePair e (s, SymmetricProductSpace.mk fun k : Fin m => q k.succ), q 0) =
            gluePair e (s, SymmetricProductSpace.mk q) := fun s q => by
      refine (congrArg (fun z => FloerAnalysis.appendPoint (z, q 0))
        (SymmetricProductSpace.map_id' _)).trans ?_
      rw [← gluePair_appendPoint, appendPoint_mk]
      exact congrArg (fun t => gluePair e (s, SymmetricProductSpace.mk t)) (Fin.cons_self_tail q)
    have hmaps : Stab.glueMaps (OpenPartialHomeomorph.ofSet T hT) (Ψ 0) u' =
        glueTriangle e Ψ u := ContinuousMap.ext fun z => by
      rw [Stab.glueMaps_apply huT, glueTriangle_apply hu, glueTriangle_apply hu]
      exact hglue (u z) fun k => Ψ k z
    rw [hglue, hglue, hglue, hmaps] at hfin
    exact hfin

omit he hes ha hb hc hu hx hy hv h

/-- **The classes of a triangle and of the glued one have the same indices.** -/
theorem IsTriangleBlock.isTriangleIndex_glueTriangle_iff {m : ℕ} {U : Set S'}
    {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
    {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
    {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
    {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
    {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
    (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J)
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
      (gluePair e (x, SymmetricProductSpace.mk xL)) (gluePair e (y, SymmetricProductSpace.mk yL))
      (gluePair e (v, SymmetricProductSpace.mk vL)) (glueTriangle e Ψ u)) (μ : ℤ) :
    IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) (Quot.mk _ ⟨_, hu'⟩ :
        TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
          (gluePair e (x, SymmetricProductSpace.mk xL))
          (gluePair e (y, SymmetricProductSpace.mk yL))
          (gluePair e (v, SymmetricProductSpace.mk vL))) μ ↔
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) (Quot.mk _ ⟨u, hu⟩ :
        TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := h.familiesR
  obtain ⟨hA, hB, hC, hAB, hBC, hAC⟩ := h.families
  obtain ⟨ν, hν, -⟩ := Polygon.exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u hu)
  have hsx : ∀ p ∈ points x, p ∈ e.source := hu.1 ⟨-Complex.I, by simp⟩ rfl ▸ hs _
  have hsy : ∀ p ∈ points y, p ∈ e.source := hu.2.1 ⟨-1, by simp⟩ rfl ▸ hs _
  have hsv : ∀ p ∈ points v, p ∈ e.source := hu.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hs _
  obtain ⟨Za, ⟨πa, ha₁, ha₂⟩, -, -, -⟩ := h.exists_lower
  obtain ⟨Zb, ⟨πb, hb₁, hb₂⟩, -, -, -⟩ := h.exists_middle
  obtain ⟨Zc, ⟨πc, hc₁, hc₂⟩, -, -, -⟩ := h.exists_upper
  have hν₁ := hasTriangleIndex_glueTriangle h.contMDiffOn h.contMDiffOn_symm
    (fun _ => inter_subset_right) (fun _ => inter_subset_right) (fun _ => inter_subset_right) hs hsx
    hsy hsv (hasTriangleIndex_inter e.open_source hs hsx hsy hsv hν) h.isOpen h.disjointU
    (α := α) (β := β) (γ := γ) (xL := xL) (yL := yL) (vL := vL) (Ψ := Ψ)
    (fun i g hg => ⟨(h.thin.smooth i g hg).of_le (by simp), by
      obtain ⟨h1, h2, h3⟩ := h.thin.isCurveFamily
      rcases hg with rfl | rfl | rfl
      exacts [h1.velocity_ne_zero i, h2.velocity_ne_zero i, h3.velocity_ne_zero i]⟩)
    h.thin.mem h.thin.disjoint h.thin.triangle h.thin.exists_straight _ _ _
    (fun _ => Subset.rfl) (fun _ => Subset.rfl) (fun _ => Subset.rfl)
  have hsub : ∀ {g : Fin d → Set S} {g' : Fin m → Set S'} {f : Fin (d + m) → Set S'}
      {π : Equiv.Perm (Fin (d + m))}, (∀ i, e '' (g i ∩ e.source) ⊆ f (π (Fin.castAdd m i))) →
      (∀ i, g' i ⊆ f (π (Fin.natAdd d i))) →
      ∀ i, (Fin.append (fun i => e '' (g i ∩ e.source)) g' ∘ π.symm) i ⊆ f i := by
    intro g g' f π h₁ h₂ i
    obtain ⟨i, rfl⟩ := π.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [h₁, h₂]
  have hν' := hasTriangleIndex_mono (hsub ha₁ ha₂) (hsub hb₁ hb₂) (hsub hc₁ hc₂)
    (hasTriangleIndex_comp_perm₃ πa.symm πb.symm πc.symm hν₁)
  have hold := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x y v)
  have hnew := Polygon.existsUnique_isTriangleIndex hA hB hC hAB hBC hAC
    (Quot.mk _ ⟨_, hu'⟩ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B))
      (torus (range ∘ C)) (gluePair e (x, SymmetricProductSpace.mk xL))
      (gluePair e (y, SymmetricProductSpace.mk yL)) (gluePair e (v, SymmetricProductSpace.mk vL)))
  constructor
  · intro hμ
    rw [hnew.unique hμ ⟨_, hu', rfl, hν'⟩]
    exact ⟨u, hu, rfl, hν⟩
  · intro hμ
    rw [hold.unique hμ ⟨u, hu, rfl, hν⟩]
    exact ⟨_, hu', rfl, hν'⟩

end FloerTheory.BorderedUniqueness

end
