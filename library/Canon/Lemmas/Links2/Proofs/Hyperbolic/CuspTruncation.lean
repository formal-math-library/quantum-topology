/-
Horoball truncations of cusped hyperbolic manifolds and the official truncations.
-/
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Links2.Proofs.Hyperbolic.HoroballSystems
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Ends

/-!
# Truncations of cusped hyperbolic manifolds

The official `Hyperbolic.CompleteStructure.truncation` deletes from a complete hyperbolic
3-manifold the open horoball neighbourhoods of its cusps. The proofs describe the result by a map
into the orbit space of hyperbolic 3-space by a uniformizing group, whose image is the complement
of the horoballs, together with parametrisations of the bounding tori.

## Main results

* `Published2.Links.CuspTruncation.isHoroballTruncationBy_iff`: for the group of a complete
  hyperbolic structure, a truncation of the proofs is an embedding onto the official truncation at
  a system of horoballs, with tori parametrised linearly.
* `Published2.Links.CuspTruncation.isCuspTruncation_iff`: the compact cores of the proofs are the
  spaces homeomorphic to the official truncation of an orientable structure.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Published2.Links.CuspTruncation

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ} {j : M → X} {e : Fin k → Canon.Torus → M}

/-- The translations in the cusps of a truncation belong to the group of the structure. -/
theorem exists_shift
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b (S.otherHomeomorph ∘ j) e)
    (i : Fin k) (m n : ℤ) :
    ∃ γ : S.Γ, otherGroupEquiv S.Γ γ = H.translation i m n ∧
      ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (m * a i + n * b i) p := by
  obtain ⟨γ, hγ⟩ := (otherGroupEquiv S.Γ).surjective (H.translation i m n)
  refine ⟨γ, hγ, fun p => UpperHalfSpace.toOther.injective ?_⟩
  rw [← otherGroupEquiv_smul, hγ, H.translation_smul, UpperHalfSpace.toOther_smul, inv_smul_smul,
    UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_shift]

/-- The closed horoballs of a truncation of the proofs are an official horoball system, for the
basis of the cusps that consists of the translations by the given vectors. -/
theorem exists_isHoroballSystem
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b (S.otherHomeomorph ∘ j) e) :
    ∃ B : S.CuspBasis k,
      (B.IsHoroballSystem fun i => g i * dilationMatrix (h i) (H.height_pos i)) ∧
      (∀ i p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (a i) p) ∧
      ∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (b i) p := by
  choose l hl₁ hl using fun i => exists_shift H i 1 0
  choose m hm₁ hm using fun i => exists_shift H i 0 1
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add] at hl hm
  have hli : ∀ i, LinearIndependent ℝ ![b i / h i, a i / h i] := fun i =>
    linearIndependent_pair_div (LinearIndependent.pair_symm_iff.1 (H.linearIndependent i))
      (H.height_pos i).ne'
  have hm' := fun i => apply_mul_dilationMatrix_smul (hm i) (h i) (H.height_pos i)
  have hl' := fun i => apply_mul_dilationMatrix_smul (hl i) (h i) (H.height_pos i)
  have hsep : ∀ i j, ∀ γ ∈ S.Γ,
      (γ '' closedHoroball (g i * dilationMatrix (h i) (H.height_pos i)) ∩
        closedHoroball (g j * dilationMatrix (h j) (H.height_pos j))).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
    intro i j γ hγ hne
    simp only [closedHoroball_mul_dilationMatrix] at hne
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, he⟩ := hne
    obtain ⟨rfl, u, v, huv⟩ := H.eq_of_mem_closed (i := i) (k := j)
      (γ := otherGroupEquiv S.Γ ⟨γ, hγ⟩) (p := UpperHalfSpace.toOther (g i • p)) (by
        rw [Canon.closedHoroball, mem_ofPred_eq, UpperHalfSpace.toOther_smul, inv_smul_smul]
        exact hp) (by
        rw [Canon.closedHoroball, mem_ofPred_eq, otherGroupEquiv_smul, ← he,
          UpperHalfSpace.toOther_smul, inv_smul_smul]
        exact hq)
    obtain ⟨δ, hδ, hδ'⟩ := exists_shift H i u v
    obtain rfl : δ = ⟨γ, hγ⟩ := (otherGroupEquiv S.Γ).injective (hδ.trans huv.symm)
    refine ⟨rfl, (mem_closure_pair_iff_exists_zpow_mul_zpow (hm i) (hl i)).2
      ⟨v, u, IsometryEquiv.ext fun p => ?_⟩⟩
    rw [← smul_inv_smul (g i) p, zpow_mul_zpow_apply_smul (hm i) (hl i), add_comm]
    exact (hδ' _).symm
  obtain ⟨K, hK, hcov⟩ := H.exists_isCompact_forall_exists_smul_mem
  have hcov' : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ UpperHalfSpace.toOther ⁻¹' K ∪
      ⋃ i, horoball (g i * dilationMatrix (h i) (H.height_pos i)) := fun p => by
    by_cases hp : ∀ i (γ : otherGroup S.Γ), γ • UpperHalfSpace.toOther p ∉ Canon.horoball g h i
    · obtain ⟨γ, hγ⟩ := hcov _ (H.proj_mem_range_iff.2 hp)
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ
      exact ⟨γ, γ.2, .inl (by rwa [otherGroupEquiv_smul] at hγ)⟩
    · push Not at hp
      obtain ⟨i, γ, hγ⟩ := hp
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ
      rw [otherGroupEquiv_smul, Canon.horoball, image_toOther_setOf_lt_t,
        UpperHalfSpace.toOther.injective.mem_set_image, ← horoball_mul_dilationMatrix _ _
          (H.height_pos i)] at hγ
      exact ⟨γ, γ.2, .inr (mem_iUnion.2 ⟨i, hγ⟩)⟩
  have hK' : IsCompact (UpperHalfSpace.toOther ⁻¹' K) :=
    UpperHalfSpace.toOther.toHomeomorph.isCompact_preimage.2 hK
  have hsub : ∀ g : SL(2, ℂ), horoball g ⊆ closedHoroball g := fun g =>
    image_mono fun p (hp : 1 < p.t) => hp.le
  exact ⟨⟨m, l, _, _, _, hli, hm', hl', fun i j γ hγ hne => hsep i j γ hγ
    (hne.mono (inter_subset_inter (image_mono (hsub _)) (hsub _))), _, hK', hcov'⟩,
    ⟨fun i => ⟨_, _, hli i, hm' i, hl' i⟩, hsep, _, hK', hcov'⟩, hl, hm⟩

/-- The complement of the open horoballs in the orbit space is the official truncation. -/
theorem preimage_otherHomeomorph {B : S.CuspBasis k} {hh : ∀ i, 0 < h i}
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix (h i) (hh i)) :
    S.otherHomeomorph ⁻¹'
        (⋃ i, Quotient.mk (MulAction.orbitRel (otherGroup S.Γ) Canon.UpperHalfSpace3) ''
          ((fun p => g i • p) '' {p : Canon.UpperHalfSpace3 | h i < p.height}))ᶜ =
      S.truncation hg := by
  rw [preimage_compl, preimage_iUnion]
  refine congrArg compl (iUnion_congr fun i => ?_)
  rw [CompleteStructure.horoballNeighbourhood, horoball_mul_dilationMatrix,
    image_toOther_setOf_lt_t, ← S.otherHomeomorph.preimage_image (S.proj '' _)]
  simp only [image_image, CompleteStructure.otherHomeomorph_proj]

/-- **The truncations of the proofs are the official ones.** Let `S` be a complete hyperbolic
structure on `X` and `j : M → X` a map. In the sense of the proofs `j` is the truncation of the
orbit space at the horoballs of heights `h i` in the coordinates `g i`, with tori `e i`
parametrised by the lattices of `a i` and `b i`, exactly when

* the closed horoballs of these heights are an official horoball system for a basis of the cusps
  whose longitudes and meridians are the translations by `a i` and by `b i`;
* `j` is an embedding onto the official truncation at this system;
* `j ∘ e i` winds the torus linearly along the `i`-th horosphere.

Every uniformizing group is the group of a complete hyperbolic structure, by
`Published2.Links.Uniformizing.isUniformizingGroup_iff`. -/
theorem isHoroballTruncationBy_iff :
    Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b (S.otherHomeomorph ∘ j) e ↔
      ∃ (hh : ∀ i, 0 < h i) (B : S.CuspBasis k)
        (hg : B.IsHoroballSystem fun i => g i * dilationMatrix (h i) (hh i)),
        (∀ i p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift (a i) p) ∧
        (∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift (b i) p) ∧
        IsEmbedding j ∧ range j = S.truncation hg ∧
        ∀ i (s t : ℝ), j (e i (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t))) =
          S.proj (g i • UpperHalfSpace.mk (s * a i + t * b i) (h i) (hh i)) := by
  constructor
  · intro H
    obtain ⟨B, hg, hl, hm⟩ := exists_isHoroballSystem H
    refine ⟨H.height_pos, B, hg, hl, hm,
      (S.otherHomeomorph.isEmbedding.of_comp_iff).1 H.isEmbedding, ?_, fun i s t => ?_⟩
    · rw [← preimage_otherHomeomorph hg, ← H.range_eq, range_comp,
        S.otherHomeomorph.preimage_image]
    · refine S.otherHomeomorph.injective ?_
      rw [CompleteStructure.otherHomeomorph_proj, UpperHalfSpace.toOther_smul]
      exact H.apply_torus i s t _ rfl rfl
  · rintro ⟨hh, B, hg, hl, hm, hj, hr, he⟩
    obtain ⟨c, hc, hc1, α, β, hC⟩ := HoroballSystem.isHoroballSystem_iff.1 hg
    obtain ⟨M₀, e₀, H₀, -, -, hM₀⟩ :=
      hC.exists_isHoroballTruncationBy (fun _ => c⁻¹) fun _ => (one_lt_inv₀ hc).2 hc1
    -- the vectors of the lattices in the two coordinates
    have hα : ∀ i, α i = b i / h i / c := fun i => HoroballSystem.eq_of_apply_smul_eq
      (hC.shift_meridian i) (apply_mul_dilationMatrix_smul
        (apply_mul_dilationMatrix_smul (hm i) (h i) (hh i)) c hc)
    have hβ : ∀ i, β i = a i / h i / c := fun i => HoroballSystem.eq_of_apply_smul_eq
      (hC.shift_longitude i) (apply_mul_dilationMatrix_smul
        (apply_mul_dilationMatrix_smul (hl i) (h i) (hh i)) c hc)
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hh' : ∀ i, (h i : ℂ) ≠ 0 := fun i => by exact_mod_cast (hh i).ne'
    -- the tori are the same
    have he₀ : ∀ i z, S.otherHomeomorph (j (e i z)) = (e₀ i z).1 := fun i z => by
      obtain ⟨⟨s, t⟩, rfl⟩ :=
        Canon.UpperHalfSpace3.Gaussian.isOpenQuotientMap_torusExp.surjective z
      refine (congrArg S.otherHomeomorph (he i s t)).trans ?_
      refine Eq.trans ?_ (H₀.apply_torus i s t (UpperHalfSpace.toOther
        (UpperHalfSpace.mk (s * β i + t * α i) c⁻¹ (inv_pos.2 hc))) rfl rfl).symm
      rw [CompleteStructure.otherHomeomorph_proj, ← UpperHalfSpace.toOther_smul, mul_smul,
        mul_smul]
      refine congrArg (fun p => Quotient.mk _ (UpperHalfSpace.toOther (g i • p)))
        (UpperHalfSpace.ext ?_ ?_)
      · rw [dilationMatrix_smul_z, dilationMatrix_smul_z, hα, hβ]
        show (s * a i + t * b i : ℂ) = h i * (c * (s * (a i / h i / c) + t * (b i / h i / c)))
        have := hh' i
        field_simp
      · rw [dilationMatrix_smul_t, dilationMatrix_smul_t]
        show h i = h i * (c * c⁻¹)
        rw [mul_inv_cancel₀ hc.ne', mul_one]
    have hcomp : IsCompact (range j) := by
      have : S.truncation hg = S.otherHomeomorph ⁻¹' M₀ := by
        rw [hM₀]
        refine congrArg compl (iUnion_congr fun i => ?_)
        rw [CompleteStructure.horoballNeighbourhood, CompleteStructure.deepCusp,
          ← horoball_mul_dilationMatrix _ _ (inv_pos.2 hc), mul_assoc,
          HoroballSystem.dilationMatrix_mul]
        simp only [mul_inv_cancel₀ hc.ne', HoroballSystem.dilationMatrix_one, mul_one]
      rw [hr, this, S.otherHomeomorph.isCompact_preimage]
      exact isCompact_iff_compactSpace.2 H₀.compactSpace
    have hφ := S.otherHomeomorph.isEmbedding.comp hj
    refine ⟨S.isUniformizingGroup_orbitSpace, ⟨hj.isCompact_iff.2 (by rwa [image_univ])⟩, hφ, hh,
      fun i => ?_, fun i l δ hne => ?_, ?_, ?_, fun i s t p hp hp' => ?_⟩
    · have := linearIndependent_pair_div (hC.linearIndependent i) (a := (h i * c)⁻¹)
        (inv_ne_zero (mul_pos (hh i) hc).ne')
      rw [hα, hβ] at this
      have hi := hh' i
      refine LinearIndependent.pair_symm_iff.1 ?_
      have h1 : ∀ w : ℂ, w / h i / c / ((h i * c)⁻¹ : ℝ) = w := fun w => by
        push_cast
        field_simp
      rwa [h1, h1] at this
    · obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      simp only [image_toOther_setOf_lt_t, image_otherGroupEquiv] at hne ⊢
      rw [← image_inter UpperHalfSpace.toOther.injective, image_nonempty] at hne
      have hsub : ∀ i, (fun p : UpperHalfSpace => g i • p) '' {p | h i < p.t} ⊆
          closedHoroball (g i * dilationMatrix (h i) (hh i)) := fun i => by
        rw [closedHoroball_mul_dilationMatrix]
        exact image_mono fun p (hp : h i < p.t) => hp.le
      obtain ⟨rfl, hcl⟩ :=
        hg.2.1 i l γ γ.2 (hne.mono (inter_subset_inter (image_mono (hsub i)) (hsub l)))
      exact ⟨rfl, congrArg _ (image_smul_setOf_t_mem_of_mem_closure (hm i) (hl i) hcl
        (Ioi (h i)))⟩
    · rw [range_comp, hr, ← preimage_otherHomeomorph hg, image_preimage_eq _
        S.otherHomeomorph.surjective]
    · refine (hφ.of_comp_iff).1 ?_
      rw [show (S.otherHomeomorph ∘ j) ∘ (fun x : (_ : Fin k) × Canon.Torus => e x.1 x.2) =
        Subtype.val ∘ fun x : (_ : Fin k) × Canon.Torus => e₀ x.1 x.2 from
          funext fun x => he₀ x.1 x.2]
      exact IsEmbedding.subtypeVal.comp H₀.isEmbedding_torus
    · refine (congrArg S.otherHomeomorph (he i s t)).trans ?_
      rw [CompleteStructure.otherHomeomorph_proj, UpperHalfSpace.toOther_smul]
      exact congrArg (fun p => Quotient.mk _ (g i • p)) (Canon.UpperHalfSpace3.ext hp.symm hp'.symm)

/-- The group of a structure consists of orientation preserving isometries exactly when its
elements are given by matrices. -/
theorem le_orientationPreserving_iff :
    S.Γ ≤ orientationPreserving ↔
      ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ), ∀ p : Canon.UpperHalfSpace3, γ • p = A • p := by
  refine ⟨fun hS γ => (S.exists_toIsometryEquiv_eq_of_le hS γ).imp fun A hA p => ?_,
    fun hS γ hγ => (hS (otherGroupEquiv S.Γ ⟨γ, hγ⟩)).imp fun A hA =>
      IsometryEquiv.ext fun p => UpperHalfSpace.toOther.injective ?_⟩
  · show γ.1 p = A • p
    rw [← hA, Canon.UpperHalfSpace3.toIsometryEquiv_apply]
  · have := hA (UpperHalfSpace.toOther p)
    rw [otherGroupEquiv_smul] at this
    exact (UpperHalfSpace.toOther_smul A p).trans this.symm

/-- **The compact cores of the proofs are the official truncations.** A space `M` with embedded tori
`e i` is the compact core of a cusped hyperbolic 3-manifold in the sense of the proofs exactly when
it is homeomorphic to the official truncation of a complete hyperbolic structure, with an
orientation preserving group, at a system of horoballs, in such a way that each torus winds
linearly along the bounding horosphere in a basis of translations of its cusp. -/
theorem isCuspTruncation_iff :
    Canon.IsCuspTruncation e ↔
      ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X) (B : S.CuspBasis k)
        (g : Fin k → SL(2, ℂ)) (hg : B.IsHoroballSystem g) (a b : Fin k → ℂ)
        (φ : M ≃ₜ S.truncation hg), S.Γ ≤ orientationPreserving ∧
        (∀ i p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift (a i) p) ∧
        (∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift (b i) p) ∧
        ∀ i (s t : ℝ),
          (φ (e i (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)))).1 =
            S.proj (g i • UpperHalfSpace.mk (s * a i + t * b i) 1 one_pos) := by
  constructor
  · rintro ⟨Γ, g, h, a, b, j, H, hΓ⟩
    obtain ⟨X, _, S, rfl⟩ : ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X),
        otherGroup S.Γ = Γ :=
      ⟨_, _, CompleteStructure.exists_otherGroup_eq H.isUniformizingGroup⟩
    obtain ⟨j, rfl⟩ : ∃ j', S.otherHomeomorph ∘ j' = j :=
      ⟨S.otherHomeomorph.symm ∘ j, by ext x; simp⟩
    obtain ⟨hh, B, hg, hl, hm, hj, hr, he⟩ := isHoroballTruncationBy_iff.1 H
    refine ⟨_, _, S, B, _, hg, _, _, hj.toHomeomorph.trans (.setCongr hr),
      le_orientationPreserving_iff.2 hΓ, fun i => apply_mul_dilationMatrix_smul (hl i) _ _,
      fun i => apply_mul_dilationMatrix_smul (hm i) _ _, fun i s t => (he i s t).trans ?_⟩
    have hi : (h i : ℂ) ≠ 0 := by exact_mod_cast (hh i).ne'
    rw [mul_smul]
    refine congrArg (fun p => S.proj (g i • p)) (UpperHalfSpace.ext ?_ ?_)
    · rw [dilationMatrix_smul_z]
      show (s * a i + t * b i : ℂ) = h i * (s * (a i / h i) + t * (b i / h i))
      field_simp
    · rw [dilationMatrix_smul_t]
      exact (mul_one _).symm
  · rintro ⟨X, _, S, B, g, hg, a, b, φ, hS, hl, hm, he⟩
    have hg' : B.IsHoroballSystem fun i => g i * dilationMatrix 1 one_pos := by
      simpa only [HoroballSystem.dilationMatrix_one, mul_one] using hg
    refine ⟨_, g, fun _ => 1, a, b, S.otherHomeomorph ∘ Subtype.val ∘ φ,
      isHoroballTruncationBy_iff.2 ⟨fun _ => one_pos, B, hg', hl, hm,
        IsEmbedding.subtypeVal.comp φ.isEmbedding, ?_, he⟩, le_orientationPreserving_iff.1 hS⟩
    rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe]
    refine congrArg compl (iUnion_congr fun i => congrArg (fun g => S.proj '' horoball g) ?_)
    simp only [HoroballSystem.dilationMatrix_one, mul_one]

end Published2.Links.CuspTruncation

end
