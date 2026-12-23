/-
Vertical composites of bordisms with corners and official vertical gluings.
-/
import Canon.Lemmas.Bordism.TwoGluingSegments
import Canon.Lemmas.Links2.Proofs.CornerBordism.Structure
import Canon.Other.Proofs.TQFT.CornerBordism.Vertical

/-!
# Vertical gluings of bordisms with corners

The proofs glue two bordisms with corners along the datum `Canon.CornerBordism.vgluing`.  The result
is an official vertical gluing of the two, by the inclusions of the two pieces, so that it is
equivalent to every other one.

## Main results

* `Published2.Links.CornerBordism.isVerticalGluing_official_vcomp`: the composite of the proofs is
  an official vertical gluing.
* `Published2.Links.CornerBordism.equiv_official_vcomp`: every official vertical gluing is
  equivalent to it.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Published2.Links.CornerBordism

open Canon.Manifold (absorbCollar absorbCoordInv absorbCoord_inv coe_intervalMk collarProfile_zero
  half_lt_absorbCoordInv halfLineCoord halfLineCoord_mk halfLineMk intervalCollar intervalFlip)
open BordismB.ClosedOrientedManifold (ofOther)
open Published2.Links.Bordism (officialPoint)

variable {m : ℕ}

/-! ### The sides -/

/-- The identification of one cylinder with two covers the seam, at the same height over all points
of all manifolds. -/
theorem cylinderDouble_seam (X : Canon.ClosedOrientedManifold m) (x : X.carrier) (r : ℝ) :
    X.cylinderDouble (x, intervalFlip (intervalCollar (halfLineMk (absorbCoordInv r)))) =
      X.doubleGluing.seam (x, r) := by
  have hr := half_lt_absorbCoordInv r
  refine ((X.doubleGluing.isCylinderGluing_inl rfl).absorbMap_collar
    (x, halfLineMk (absorbCoordInv r))).trans ?_
  rw [absorbCollar]
  simp only [halfLineCoord_mk, max_eq_left (show 0 ≤ absorbCoordInv r by linarith), if_pos hr,
    absorbCoord_inv]

/-- The identification of one cylinder with two covers the first one at the same height over all
points of all manifolds. -/
theorem exists_cylinderDouble_inl (u : Icc (0 : ℝ) 1) : ∃ v : Icc (0 : ℝ) 1,
    ∀ {m : ℕ} (X : Canon.ClosedOrientedManifold m) (x : X.carrier),
      X.cylinderDouble (x, v) = X.doubleGluing.inl (x, u) := by
  by_cases h : ∃ s, intervalFlip (intervalCollar s) = u
  · obtain ⟨s, rfl⟩ := h
    exact ⟨_, fun X x => (cylinderDouble_seam X x (-halfLineCoord s)).trans
      (X.doubleGluing.inl_collar₁ x s).symm⟩
  · exact ⟨u, fun X x => Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => h ⟨p.2, congrArg Prod.snd hp⟩⟩

/-- The identification of one cylinder with two covers the second one at the same height over all
points of all manifolds. -/
theorem exists_cylinderDouble_inr (u : Icc (0 : ℝ) 1) : ∃ v : Icc (0 : ℝ) 1,
    ∀ {m : ℕ} (X : Canon.ClosedOrientedManifold m) (x : X.carrier),
      X.cylinderDouble (x, v) = X.doubleGluing.inr (x, u) := by
  rcases u.2.1.eq_or_lt with h | h
  · obtain rfl : intervalCollar 0 = u := Subtype.ext (by simp [← h, collarProfile_zero])
    exact ⟨_, fun X x => (cylinderDouble_seam X x (halfLineCoord 0)).trans
      (X.doubleGluing.inr_collar₂ x 0).symm⟩
  · have hu : halfLineCoord (halfLineMk (1 - (u : ℝ))) = 1 - u := by
      rw [halfLineCoord_mk, max_eq_left (sub_nonneg.2 u.2.2)]
    have hu' : halfLineCoord (halfLineMk (1 - (u : ℝ))) < 1 := by linarith
    refine ⟨intervalFlip (intervalCollar (halfLineMk (1 - u))), fun X x =>
      ((X.doubleGluing.isCylinderGluing_inl rfl).absorbMap_collar (x, halfLineMk (1 - u))).trans
        (((X.doubleGluing.isCylinderGluing_inl rfl).absorbCollar_of_lt_one
          (p := (x, halfLineMk (1 - u))) hu').trans
          (congrArg (fun v => X.doubleGluing.inr (x, v)) (Subtype.ext ?_)))⟩
    simp [coe_intervalMk hu'.le, hu]

/-! ### Points of the official bordisms with corners -/

section Maps

variable {X Y X' Y' : Canon.ClosedOrientedManifold m} {W W' : Canon.Bordism X Y}
  {V V' : Canon.Bordism X' Y'} {M : Canon.CornerBordism W W'} {N : Canon.CornerBordism V V'}
  {f : M.carrier → N.carrier} {w : M.carrier}

/-- A map of bordisms with corners that is a local diffeomorphism at a point is one between the
official ones. -/
theorem isLocalDiffeomorphAt_officialDiffeomorph
    (hf : IsLocalDiffeomorphAt (Canon.cornerModel m) (Canon.cornerModel m) ∞ f w) :
    IsLocalDiffeomorphAt (officialModel m) (officialModel m) ∞
      (officialDiffeomorph N ∘ f ∘ (officialDiffeomorph M).symm) (officialDiffeomorph M w) :=
  (((officialDiffeomorph M).symm.isLocalDiffeomorph (officialDiffeomorph M w)).comp _ _
    (g := f) hf).comp _ _ ((officialDiffeomorph N).isLocalDiffeomorph _)

/-- A differentiable map of bordisms with corners preserves the official orientations exactly where
it preserves those of the proofs. -/
theorem preservesAt_officialDiffeomorph_iff
    (hf : MDifferentiableAt (Canon.cornerModel m) (Canon.cornerModel m) f w) :
    (official M).orientation.PreservesAt (official N).orientation
        (officialDiffeomorph N ∘ f ∘ (officialDiffeomorph M).symm) (officialDiffeomorph M w) ↔
      Canon.PreservesOrientationAt M.orientation N.orientation f w :=
  (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff (contMDiffOn_cornerHomeomorph m 1 _)
    (contMDiffOn_cornerHomeomorph_symm m 1 _) (h := chartAt_mem_source M.carrier)
    (((officialDiffeomorph N).mdifferentiable (by simp) _).comp w hf)).trans
      ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hf).trans
        (Manifold.Orientation.preservesAt_neg_neg_iff.trans
          (Manifold.Orientation.preservesAt_iff_other _ _ _ _)))

end Maps

/-! ### Vertical gluings -/

variable {X Y : Canon.ClosedOrientedManifold m} {W W' W'' : Canon.Bordism X Y}
  (M : Canon.CornerBordism W W') (N : Canon.CornerBordism W' W'')

/-- The inclusion of the first of two bordisms with corners in their vertical composite, between the
official ones. -/
def officialInl : (official M).carrier → (official (M.vcomp N)).carrier :=
  officialDiffeomorph (M.vcomp N) ∘ (M.vgluing N).inl ∘ (officialDiffeomorph M).symm

/-- The inclusion of the second of two bordisms with corners in their vertical composite, between
the official ones. -/
def officialInr : (official N).carrier → (official (M.vcomp N)).carrier :=
  officialDiffeomorph (M.vcomp N) ∘ (M.vgluing N).inr ∘ (officialDiffeomorph N).symm

/-- A point lies off a face exactly when it does so with the official collar of the face. -/
theorem notMem_image_faceDiffeomorph_iff {V : Canon.Bordism X Y} {c : V.Collar → M.carrier}
    (w : M.carrier) :
    officialDiffeomorph M w ∉ (officialDiffeomorph M ∘ c ∘ faceDiffeomorph V) '' {p | p.1.1 0 = 0} ↔
      w ∉ range fun y => c (y, 0) := by
  rw [image_comp, image_comp, image_faceDiffeomorph]
  refine not_congr ((officialDiffeomorph M).injective.mem_set_image.trans
    ⟨?_, fun ⟨y, hy⟩ => ⟨(y, 0), rfl, hy⟩⟩)
  rintro ⟨⟨y, t⟩, ht, hy⟩
  exact ⟨y, by rw [← hy, show t = 0 from ht]⟩

/-- The two-sided collar of the common face is the seam of the composite. -/
theorem seamBicollar_official_vcomp :
    BordismB.seamBicollar (official M).targetCollar (official N).sourceCollar (officialInl M N)
        (officialInr M N) =
      officialDiffeomorph (M.vcomp N) ∘ (M.vgluing N).seam ∘
        Prod.map (officialPoint W').symm id ∘ Prod.swap := by
  funext q
  show _ = officialDiffeomorph (M.vcomp N) ((M.vgluing N).seam ((officialPoint W').symm q.2, q.1))
  unfold BordismB.seamBicollar Canon.Manifold.CollarGluing.seam
  rw [BordismB.halfLineMk_eq, BordismB.halfLineMk_eq]
  by_cases hq : q.1 ≤ 0
  · rw [if_pos hq, if_pos hq]
    rfl
  · rw [if_neg hq, if_neg hq]
    rfl

/-- The composite of two bordisms with corners is glued from them along the common face, in the
official sense. -/
theorem isSeamGluing_official_vcomp :
    BordismB.IsSeamGluing (officialModel m) (𝓡∂ (m + 1)) (official M).targetCollar
      (official N).sourceCollar (official M).orientation (official N).orientation
      (official (M.vcomp N)).orientation (officialInl M N) (officialInr M N) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun a b => ?_⟩, fun a ha => ?_, fun b hb => ?_, fun y => ?_,
    (official M).isFaceCollar_targetCollar, (official N).isFaceCollar_sourceCollar⟩
  · exact (officialDiffeomorph _).continuous.comp ((M.vgluing N).continuous_inl.comp
      (officialDiffeomorph M).symm.continuous)
  · exact (officialDiffeomorph _).continuous.comp ((M.vgluing N).continuous_inr.comp
      (officialDiffeomorph N).symm.continuous)
  · exact (officialDiffeomorph _).injective.comp ((M.vgluing N).inl_injective.comp
      (officialDiffeomorph M).symm.injective)
  · exact (officialDiffeomorph _).injective.comp ((M.vgluing N).inr_injective.comp
      (officialDiffeomorph N).symm.injective)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x, rfl⟩ := (officialDiffeomorph (M.vcomp N)).surjective x
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := (M.vgluing N).exists_inl_or_inr x
    exacts [.inl ⟨officialDiffeomorph M w, rfl⟩, .inr ⟨officialDiffeomorph N w, rfl⟩]
  · obtain ⟨a, rfl⟩ := (officialDiffeomorph M).surjective a
    obtain ⟨b, rfl⟩ := (officialDiffeomorph N).surjective b
    refine (officialDiffeomorph (M.vcomp N)).injective.eq_iff.trans
      ((M.vgluing N).inl_eq_inr_iff.trans ?_)
    rw [BordismB.halfLineMk_zero]
    refine (officialPoint W').exists_congr fun y => and_congr ?_ ?_
    · exact ⟨fun h => congrArg (officialDiffeomorph M) h,
        fun h => (officialDiffeomorph M).injective h⟩
    · exact ⟨fun h => congrArg (officialDiffeomorph N) h,
        fun h => (officialDiffeomorph N).injective h⟩
  · obtain ⟨a, rfl⟩ := (officialDiffeomorph M).surjective a
    have ha' := (notMem_image_faceDiffeomorph_iff M a).1 ha
    have h := (M.vgluing N).isLocalDiffeomorphAt_inl ha'
    exact ⟨isLocalDiffeomorphAt_officialDiffeomorph (N := M.vcomp N) h,
      (preservesAt_officialDiffeomorph_iff (N := M.vcomp N) (h.mdifferentiableAt (by simp))).2
        ((M.vgluing N).preservesOrientationAt_inl (hc₁ := M.isOrientationPreserving_vgluing₁ N)
          (hc₂ := M.isOrientationReversing_vgluing₂ N) ha')⟩
  · obtain ⟨b, rfl⟩ := (officialDiffeomorph N).surjective b
    have hb' := (notMem_image_faceDiffeomorph_iff N b).1 hb
    have h := (M.vgluing N).isLocalDiffeomorphAt_inr hb'
    exact ⟨isLocalDiffeomorphAt_officialDiffeomorph (N := M.vcomp N) h,
      (preservesAt_officialDiffeomorph_iff (N := M.vcomp N) (h.mdifferentiableAt (by simp))).2
        ((M.vgluing N).preservesOrientationAt_inr (hc₁ := M.isOrientationPreserving_vgluing₁ N)
          (hc₂ := M.isOrientationReversing_vgluing₂ N) hb')⟩
  · rw [seamBicollar_official_vcomp]
    let e := (Diffeomorph.prodComm 𝓘(ℝ) (𝓡∂ (m + 1)) ℝ (Bordism.official W').carrier ∞).trans
      (Manifold.prodCongrDiffeomorph (Bordism.officialDiffeomorph W').symm
        (Diffeomorph.refl 𝓘(ℝ) ℝ ∞))
    exact ((e.isLocalDiffeomorph _).comp _ _ ((M.vgluing N).isLocalDiffeomorph_seam _)).comp _ _
      ((officialDiffeomorph (M.vcomp N)).isLocalDiffeomorph _)

/-- The parameters of the collar of a side, at a point of the cylinder over `X`. -/
theorem sideDiffeomorph_cylinder (X : Canon.ClosedOrientedManifold m) (t : EuclideanHalfSpace 1)
    (u : Icc (0 : ℝ) 1) (x : X.carrier) :
    sideDiffeomorph X (t, (BordismB.cylinderDiffeomorph (ofOther X)).symm (u, x)) =
      ((x, BordismB.intervalReparam u), t) := by
  rw [sideDiffeomorph_apply, Diffeomorph.apply_symm_apply]

/-- **Vertical gluing.**  The composite of two bordisms with corners of the proofs, glued along the
datum `Canon.CornerBordism.vgluing`, is an official vertical gluing of the two, by the inclusions of
the two pieces. -/
theorem isVerticalGluing_official_vcomp :
    (official M).IsVerticalGluing (official N) (official (M.vcomp N)) (officialInl M N)
      (officialInr M N) := by
  choose k₁ hk₁ using exists_cylinderDouble_inl
  choose k₂ hk₂ using exists_cylinderDouble_inr
  let D := Canon.CornerBordism.inFace M N
  let D' := Canon.CornerBordism.outFace M N
  refine ⟨isSeamGluing_official_vcomp M N, ⟨1, one_pos, fun p _ => rfl⟩,
    ⟨1, one_pos, fun p _ => rfl⟩,
    fun u => BordismB.intervalReparam.symm (k₁ (BordismB.intervalReparam u)),
    fun u => BordismB.intervalReparam.symm (k₂ (BordismB.intervalReparam u)),
    min (D.width / 8) (D'.width / 8),
    lt_min (div_pos D.width_pos (by norm_num)) (div_pos D'.width_pos (by norm_num)),
    fun t u x ht => ⟨congrArg (officialDiffeomorph (M.vcomp N)) ?_,
      congrArg (officialDiffeomorph (M.vcomp N)) ?_⟩,
    fun t u y ht => ⟨congrArg (officialDiffeomorph (M.vcomp N)) ?_,
      congrArg (officialDiffeomorph (M.vcomp N)) ?_⟩⟩
  · show (M.vgluing N).inl (M.inSide (sideDiffeomorph X _)) =
      D.collar (Prod.map X.cylinderDouble id (sideDiffeomorph X _))
    rw [sideDiffeomorph_cylinder, sideDiffeomorph_cylinder, Diffeomorph.apply_symm_apply,
      Prod.map_apply, hk₁]
    exact (D.collar_inl_of_le (ht.le.trans (min_le_left _ _))).symm
  · show (M.vgluing N).inr (N.inSide (sideDiffeomorph X _)) =
      D.collar (Prod.map X.cylinderDouble id (sideDiffeomorph X _))
    rw [sideDiffeomorph_cylinder, sideDiffeomorph_cylinder, Diffeomorph.apply_symm_apply,
      Prod.map_apply, hk₂]
    exact (D.collar_inr_of_le (ht.le.trans (min_le_left _ _))).symm
  · show (M.vgluing N).inl (M.outSide (sideDiffeomorph Y _)) =
      D'.collar (Prod.map Y.cylinderDouble id (sideDiffeomorph Y _))
    rw [sideDiffeomorph_cylinder, sideDiffeomorph_cylinder, Diffeomorph.apply_symm_apply,
      Prod.map_apply, hk₁]
    exact (D'.collar_inl_of_le (ht.le.trans (min_le_right _ _))).symm
  · show (M.vgluing N).inr (N.outSide (sideDiffeomorph Y _)) =
      D'.collar (Prod.map Y.cylinderDouble id (sideDiffeomorph Y _))
    rw [sideDiffeomorph_cylinder, sideDiffeomorph_cylinder, Diffeomorph.apply_symm_apply,
      Prod.map_apply, hk₂]
    exact (D'.collar_inr_of_le (ht.le.trans (min_le_right _ _))).symm

variable {M N} in
/-- Every official vertical gluing of two bordisms with corners is equivalent to the composite of
the proofs. -/
theorem equiv_official_vcomp
    {T : BordismB.TwoBordism (Bordism.official W) (Bordism.official W'')}
    {j₁ : (official M).carrier → T.carrier} {j₂ : (official N).carrier → T.carrier}
    (h : (official M).IsVerticalGluing (official N) T j₁ j₂) : T.Equiv (official (M.vcomp N)) :=
  h.equiv (isVerticalGluing_official_vcomp M N)

end Published2.Links.CornerBordism

end
