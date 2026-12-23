/-
Moving a closed surface of the space into a position in which it may be cut.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Levels
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SpaceLevels

/-!
# Position of a closed surface

A diffeomorphism of the space `ℂ × ℝ` moves a closed surface into Morse position: there are finitely
many exceptional points, with two pieces above, at different heights.  Between these heights there
are levels near which, after a further diffeomorphism that preserves the heights, the surface is a
product with finitely many circles.

## Main results

* `FurtherNotions.AnnularCobordism.exists_position`: the position.
-/

open Set TopologicalSpace Function Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- The space `ℂ × ℝ` as the three-space, the height first. -/
def spaceEquiv : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => Knot.levelPoint q.2 q.1
      invFun := fun p => (Knot.planeCoord p, p 0)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by simp
      right_inv := fun p => Knot.levelPoint_planeCoord p }

/-- A diffeomorphism is a window. -/
theorem isWindow_diffeomorph (Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : IsWindow univ Θ where
  contDiff := contMDiff_iff_contDiff.1 Θ.contMDiff
  injective := Θ.injective
  bijective_fderiv := bijective_fderiv_diffeomorph Θ
  range_subset := subset_univ _

/-- Different elements of a finite set of real numbers have a distance. -/
theorem exists_gap (F : Finset ℝ) : ∃ δ > 0, ∀ u ∈ F, ∀ v ∈ F, u < v → u + δ < v := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F ha ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨r, hr, hra⟩ := Metric.mem_nhds_iff.1
      (F.finite_toSet.isClosed.isOpen_compl.mem_nhds (show a ∈ (F : Set ℝ)ᶜ from ha))
    have h1 : ∀ u ∈ F, r ≤ |u - a| := fun u hu => not_lt.1 fun h2 => hra (Metric.mem_ball.2 h2) hu
    refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun u hu v hv huv => ?_⟩
    have h3 := min_le_left δ (r / 2)
    have h4 := min_le_right δ (r / 2)
    rcases Finset.mem_insert.1 hu with rfl | hu' <;> rcases Finset.mem_insert.1 hv with rfl | hv'
    · exact absurd huv (lt_irrefl _)
    · have := h1 v hv'
      rw [abs_of_pos (sub_pos.2 huv)] at this
      linarith
    · have := h1 u hu'
      rw [abs_of_neg (sub_neg.2 huv)] at this
      linarith
    · linarith [h u hu' v hv' huv]

/-- **Position of a closed surface.**  After a diffeomorphism of the space the height on a closed
surface is tame, there are levels between its exceptional points, and near these levels it is a
product with circles, off a given finite set. -/
theorem exists_position {T P : Set (ℂ × ℝ)} (hT : IsHypersurface T) (hc : IsCompact T)
    (hP : P.Finite) :
    ∃ (g : ℂ × ℝ → ℂ × ℝ) (A : Finset ℝ) (η δ : ℝ) (E : Set (ℂ × ℝ)) (𝒞 : ℝ → Set (Set ℂ)),
      IsWindow univ g ∧ Surjective g ∧ IsTame A η E (g ⁻¹' T) ∧ IsSeparating A η E ∧ 0 < δ ∧
      2 * δ ≤ η ∧ ∀ a ∈ A, (𝒞 a).Finite ∧ (𝒞 a).PairwiseDisjoint id ∧
        (∀ K ∈ 𝒞 a, IsSmoothCircle K) ∧
        ∀ x s, |s| < δ → (g (x, a + s) ∈ T ↔ x ∈ ⋃₀ 𝒞 a) ∧ g (x, a + s) ∉ P := by
  classical
  -- the surface in the three-space, in Morse position
  have hS : IsHypersurface (spaceEquiv.symm ⁻¹' T) :=
    hT.preimage spaceEquiv.symm.contDiff fun x => by
      rw [ContinuousLinearEquiv.fderiv]
      exact spaceEquiv.symm.surjective
  have hSc : IsCompact (spaceEquiv.symm ⁻¹' T) :=
    spaceEquiv.symm.toHomeomorph.isCompact_preimage.2 hc
  obtain ⟨Ψ, C, hM⟩ := hS.isSmoothSurface.exists_morsePosition hSc
  set S := Ψ '' (spaceEquiv.symm ⁻¹' T) with hSdef
  have hS₁ : IsHypersurface S := by
    rw [hSdef, show Ψ '' (spaceEquiv.symm ⁻¹' T) = Ψ.symm ⁻¹' (spaceEquiv.symm ⁻¹' T) from
      Ψ.toEquiv.image_eq_preimage_symm _]
    exact hS.preimage (contMDiff_iff_contDiff.1 Ψ.symm.contMDiff) fun x =>
      (bijective_fderiv_diffeomorph Ψ.symm x).2
  have hS₁c : IsCompact S := hSc.image Ψ.continuous
  -- the levels
  set F : Finset ℝ := C.image (fun p => p 0) ∪
    (hP.toFinset.image fun q => Ψ (spaceEquiv q) 0)
  obtain ⟨ρ, hρ, hF⟩ := exists_gap F
  set A : Finset ℝ := C.image fun p => p 0 + ρ / 2
  have hAF : ∀ a ∈ A, ∀ v ∈ F, ρ / 2 ≤ |v - a| := fun a ha v hv => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    have hpF : p 0 ∈ F := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    rcases lt_trichotomy v (p 0) with h | h | h
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
    · have := hF _ hpF v hv h
      rw [abs_of_pos (by linarith)]
      linarith
  have hAA : ∀ a ∈ A, ∀ a' ∈ A, a < a' → a + ρ < a' := fun a ha a' ha' h => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 ha'
    have := hF _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)) _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp')) (by linarith : p 0 < p' 0)
    linarith
  have hreg : ∀ p ∈ S, p 0 ∈ A → Manifold3.IsHeightRegular S p := fun p hp hpA =>
    hM.regular p hp fun hpC => by
      have := hAF _ hpA (p 0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpC))
      rw [sub_self, abs_zero] at this
      linarith
  obtain ⟨ε, hε, Φ, hΦ0, -, hΦA⟩ := exists_diffeomorph_levels hS₁ hS₁c A (half_pos hρ)
    (fun a ha a' ha' hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_neg (by linarith)]
        linarith [hAA a ha a' ha' h]
      · rw [abs_of_pos (by linarith)]
        linarith [hAA a' ha' a ha h]) hreg
  -- the diffeomorphism, and the surface at its start
  set Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := spaceEquiv.toDiffeomorph.trans
    (Φ.symm.trans (Ψ.symm.trans spaceEquiv.symm.toDiffeomorph))
  set j : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    spaceEquiv.toHomeomorph.trans Φ.symm.toHomeomorph
  have hjΘ : ∀ q, Ψ (spaceEquiv (Θ q)) = j q := fun q => by
    show Ψ (spaceEquiv (spaceEquiv.symm (Ψ.symm (Φ.symm (spaceEquiv q))))) = Φ.symm (spaceEquiv q)
    rw [spaceEquiv.apply_symm_apply, Ψ.apply_symm_apply]
  have hj0 : ∀ q, j q 0 = q.2 := fun q => by
    have h1 := hΦ0 (j q)
    rw [show Φ (j q) = spaceEquiv q from Φ.apply_symm_apply _] at h1
    exact h1.symm
  have hjT : ∀ q, Θ q ∈ T ↔ j q ∈ S := fun q => by
    have h1 : Ψ (spaceEquiv (Θ q)) ∈ S ↔ spaceEquiv (Θ q) ∈ spaceEquiv.symm ⁻¹' T :=
      Ψ.injective.mem_set_image
    rw [← hjΘ, h1, mem_preimage, spaceEquiv.symm_apply_apply]
  have hTj : Θ ⁻¹' T = j ⁻¹' S := Set.ext hjT
  -- the pieces
  have hpiece : ∀ {m q}, HasPieces m (fun p : EuclideanSpace ℝ (Fin 3) => p 0) S (j q) →
      HasPieces m Prod.snd (Θ ⁻¹' T) q := fun {m q} h => by
    have h1 := (hasPieces_comp_iff j.isInducing (x := q) (Eventually.of_forall fun y _ =>
      j.surjective y)).2 h
    rw [hTj]
    exact h1.of_lt_iff fun y => by simp [hj0]
  have hsub : ∀ {m} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S),
      HasPieces m (fun w : S => (w : EuclideanSpace ℝ (Fin 3)) 0) univ ⟨p, hp⟩ →
        HasPieces m (fun p : EuclideanSpace ℝ (Fin 3) => p 0) S p := fun {m p} hp h =>
    (hasPieces_comp_iff (x := (⟨p, hp⟩ : S)) IsInducing.subtypeVal (Eventually.of_forall
      fun y hy => ⟨⟨y, hy⟩, rfl⟩)).1 (by rwa [Subtype.coe_preimage_self])
  have htame : IsTame A (ρ / 2) (j ⁻¹' C) (Θ ⁻¹' T) := by
    refine ⟨hTj ▸ j.isCompact_preimage.2 hS₁c, ∅, finite_empty, by simp, fun q hq _ => ?_⟩
    have hqS : j q ∈ S := (hjT q).1 hq
    by_cases hqC : j q ∈ C
    · exact Or.inl ⟨hqC, hpiece (hsub hqS (hasTwoPieces_iff.1 (hM.twoPieces _ hqS hqC)))⟩
    · obtain ⟨-, Q, U, hQ, ⟨y, hy, hyq⟩, -⟩ := hS₁.isSmoothSurface.exists_graphParam hqS
      obtain ⟨h1, -, h2⟩ := Manifold3.IsHeightRegular.hasOnePiece (x := ⟨j q, hqS⟩)
        (hM.regular _ hqS hqC) hQ hy hyq
      refine Or.inr ⟨hpiece (hsub hqS (hasOnePiece_iff.1 h1)), ?_⟩
      rw [mem_closure_iff_frequently, nhds_subtype_eq_comap, frequently_comap] at h2
      rw [j.isInducing.nhds_eq_comap, frequently_comap]
      refine h2.mono fun p ⟨w, hw, hlt⟩ => ⟨j.symm p, j.apply_symm_apply p, ?_, ?_⟩
      · rw [mem_preimage, hjT, j.apply_symm_apply, ← hw]
        exact w.2
      · rw [← hj0, ← hj0, j.apply_symm_apply, ← hw]
        exact hlt
  -- the circles
  have hcurve : ∀ a ∈ A, ∃ 𝒞 : Set (Set ℂ), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧
      (∀ K ∈ 𝒞, IsSmoothCircle K) ∧ ⋃₀ 𝒞 = Knot.levelPoint a ⁻¹' S := fun a ha => by
    have hc' : IsCompact (Knot.levelPoint a ⁻¹' S) := by
      refine (hS₁c.image (f := fun p => (spaceEquiv.symm p).1) (by fun_prop)).of_isClosed_subset
        (hS₁c.isClosed.preimage (Knot.continuous_levelPoint a)) fun z hz => ⟨_, hz, ?_⟩
      exact Knot.planeCoord_levelPoint a z
    obtain ⟨𝒞, h1, h2, h3, h4⟩ := PlaneCurve.exists_circles hc' fun z hz =>
      (hreg _ hz (by simpa using ha)).isCurveAt hS₁.isSmoothSurface hz
    exact ⟨𝒞, h1, h3, h4, h2⟩
  choose! 𝒞 h𝒞 using hcurve
  have hρε := min_le_left ε (ρ / 4)
  have hρ4 := min_le_right ε (ρ / 4)
  refine ⟨Θ, A, ρ / 2, min ε (ρ / 4), j ⁻¹' C, 𝒞, isWindow_diffeomorph Θ, Θ.surjective, htame,
    ⟨fun x hx y hy hxy => ?_, fun x hx a ha h => ?_, fun a ha a' ha' h => ?_⟩,
    lt_min hε (by linarith), by linarith, fun a ha => ⟨(h𝒞 a ha).1, (h𝒞 a ha).2.1,
      (h𝒞 a ha).2.2.1, fun x s hs => ⟨?_, fun h => ?_⟩⟩⟩
  · have h0 : x.2 ≠ y.2 := fun h => hxy (j.injective (hM.injOn hx hy (by simpa [hj0] using h)))
    have hF' : ∀ z, j z ∈ C → z.2 ∈ F ∧ z.2 + ρ / 2 ∈ A := fun z hz => by
      rw [← hj0]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz),
        Finset.mem_image_of_mem (fun p => p 0 + ρ / 2) hz⟩
    rcases lt_or_gt_of_ne h0 with h | h
    · have := hF _ (hF' x hx).1 _ (hF' y hy).1 h
      exact ⟨_, (hF' x hx).2, Or.inl ⟨by linarith, by linarith⟩⟩
    · have := hF _ (hF' y hy).1 _ (hF' x hx).1 h
      exact ⟨_, (hF' y hy).2, Or.inr ⟨by linarith, by linarith⟩⟩
  · have h1 := hAF a ha (j x 0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    rw [hj0, abs_of_neg (by linarith [h.2])] at h1
    linarith [h.1]
  · linarith [hAA a ha a' ha' h]
  · have h1 := hΦA a ha (spaceEquiv (x, a + s)) (by
      show |a + s - a| < ε
      rw [add_sub_cancel_left]
      exact hs.trans_le hρε)
    have h2 : spaceEquiv (x, a + s) ∈ Φ '' S ↔ j (x, a + s) ∈ S := by
      rw [show Φ '' S = Φ.symm ⁻¹' S from Φ.toEquiv.image_eq_preimage_symm S]
      rfl
    rw [hjT, ← h2, h1, (h𝒞 a ha).2.2.2]
    rfl
  · have h1 := hAF a ha (Ψ (spaceEquiv (Θ (x, a + s))) 0) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (hP.mem_toFinset.2 h)))
    rw [hjΘ, hj0, add_sub_cancel_left] at h1
    linarith

end FurtherNotions.AnnularCobordism
