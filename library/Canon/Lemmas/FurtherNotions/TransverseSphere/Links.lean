/-
Transverse links of the three-sphere are the transverse links of Euclidean space.
-/
import Canon.Lemmas.Knot.FamilyThrough
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Lasagna.Pole.Rotation
import Canon.Lemmas.FurtherNotions.TransverseSphere.Contactomorphism

/-!
# Transverse links of the three-sphere

The contactomorphism of `ℝ³` onto the three-sphere without a point carries transverse links to
transverse links.  A transverse link of the sphere, or a transverse isotopy, can be moved off the
point by a small unitary rotation, so the transverse links of the three-sphere with its standard
contact structure are, up to transverse isotopy, those of `ℝ³` with `ker (dz + x dy - y dx)`:
`FurtherNotions.TransverseSphere.exists_transverse_correspondence`.
-/

open scoped Manifold ContDiff
open Metric Knot Lasagna

noncomputable section

namespace FurtherNotions.TransverseSphere

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The maps `spaceMap u` are smooth together with the parameter. -/
theorem contDiff_spaceMap :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => spaceMap p.1 p.2 := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  have hh : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => height p.1 p.2 :=
    (hc 2).mul ((contDiff_const.sub contDiff_fst).add ((contDiff_const.mul contDiff_fst).div
      ((contDiff_const.add ((hc 0).pow 2)).add ((hc 1).pow 2)) fun p => by positivity))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc 0).sub ((contDiff_fst.mul hh).mul (hc 1))
  · exact (hc 1).add ((contDiff_fst.mul hh).mul (hc 0))
  · exact hh

/-- The inverse of `spaceMap u` is smooth. -/
theorem contDiff_spaceInv {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (spaceInv u) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have hd : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 1 + (u * p 2) ^ 2 :=
    contDiff_const.add ((contDiff_const.mul (hc 2)).pow 2)
  have hd0 : ∀ p : EuclideanSpace ℝ (Fin 3), 1 + (u * p 2) ^ 2 ≠ 0 := fun p => by positivity
  have he : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      1 + (p 0 ^ 2 + p 1 ^ 2) / (1 + (u * p 2) ^ 2) :=
    contDiff_const.add ((((hc 0).pow 2).add ((hc 1).pow 2)).div hd hd0)
  have he0 : ∀ p : EuclideanSpace ℝ (Fin 3),
      0 < 1 + (p 0 ^ 2 + p 1 ^ 2) / (1 + (u * p 2) ^ 2) := fun p => by positivity
  have hg0 : ∀ p : EuclideanSpace ℝ (Fin 3),
      1 - u + 2 * u / (1 + (p 0 ^ 2 + p 1 ^ 2) / (1 + (u * p 2) ^ 2)) ≠ 0 := fun p =>
    (factor_pos hu (he0 p)).ne'
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((hc 0).add ((contDiff_const.mul (hc 2)).mul (hc 1))).div hd hd0
  · exact ((hc 1).sub ((contDiff_const.mul (hc 2)).mul (hc 0))).div hd hd0
  · exact (hc 2).div (contDiff_const.add (contDiff_const.div he fun p => (he0 p).ne')) hg0

/-- The map of space that carries its standard contact structure to that of the sphere seen by
stereographic projection, as a diffeomorphism. -/
def spaceDiffeo : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := spaceMap 1
  invFun := spaceInv 1
  left_inv := spaceInv_spaceMap ⟨zero_le_one, le_rfl⟩
  right_inv := spaceMap_spaceInv_one
  contMDiff_toFun := (contDiff_spaceMap.comp
    (contDiff_const.prodMk contDiff_id (f := fun _ => (1 : ℝ)))).contMDiff
  contMDiff_invFun := (contDiff_spaceInv ⟨zero_le_one, le_rfl⟩).contMDiff

variable {n : ℕ}

/-- A link of the three-sphere is transverse to the standard contact structure, with the
orientation that the contact form gives it: the form is positive on all velocities. -/
def IsTransverse (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∀ i t, 0 < sphereForm (K i t) (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t)

/-- The link of the three-sphere that corresponds to a link of space. -/
def toContact (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  (L.mapDiffeo spaceDiffeo).toSphere

/-- The points of the corresponding link. -/
theorem toContact_apply (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    toContact L i t = stereoInv (spaceMap 1 (L i t)) := rfl

/-- Different links of space give different links of the sphere. -/
theorem toContact_injective : Function.Injective (toContact (n := n)) := fun _ _ h =>
  Link.ext fun i t => spaceDiffeo.injective (stereoInv_injective
    (congrArg (fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n => K i t) h))

/-- The correspondence respects the labels of the components. -/
theorem toContact_reindex (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (σ : Equiv.Perm (Fin n)) :
    toContact (L.reindex σ) = (toContact L).reindex σ := rfl

/-- Smooth families of links of space give smooth families of links of the sphere. -/
theorem isSmoothFamily_toContact {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : Link.IsSmoothFamily F) : Link.IsSmoothFamily fun u => toContact (F u) :=
  fun i => contMDiff_stereoInv.comp (spaceDiffeo.contMDiff.comp (hF i))

/-- The corresponding link misses the pole. -/
theorem toContact_ne_pole (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    toContact L i t ≠ spherePole := stereoInv_ne_spherePole _

/-- The correspondence respects transversality. -/
theorem isTransverse_toContact_iff (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsTransverse (toContact L) ↔ L.IsTransverse := by
  refine forall₂_congr fun i t => ?_
  have h := sphereForm_deriv ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  simp only [toContact_apply]
  rw [h]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- The corresponding links are isotopic in the sphere. -/
theorem isotopicB_toContact (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (toContact L).IsotopicB L.toSphere := by
  have h0 : ∀ x, spaceMap 0 x = x := fun x => by
    ext i
    fin_cases i <;> simp [spaceMap, height]
  refine Link.IsotopicB.map (Link.IsotopicB.symm
    (Link.isotopic_of_curveFamily L (L.mapDiffeo spaceDiffeo) (fun u i t => spaceMap u (L i t))
      (fun i => ?_) (fun u _ i t => by simp only [L.periodic i t]) (fun u hu i t h => ?_)
      (fun u hu i j s t h => L.injective ?_) (fun i t => h0 _) fun i t => rfl)) _ _ _ _
  · exact contDiff_spaceMap.comp (contDiff_fst.prodMk ((L.contDiff i).comp contDiff_snd))
  · have h1 : DifferentiableAt ℝ (fun s => spaceMap u (L i s)) t :=
      ((contDiff_spaceMap.comp (contDiff_const.prodMk (L.contDiff i)
        (f := fun _ => u))).differentiable (by simp)) t
    have h2 := ((contDiff_spaceInv hu).differentiable (by simp)
      (spaceMap u (L i t))).hasFDerivAt.comp_hasDerivAt t h1.hasDerivAt
    rw [h, map_zero] at h2
    refine L.deriv_ne_zero i t ?_
    rw [← h2.deriv]
    congr 1
    funext s
    exact (spaceInv_spaceMap hu _).symm
  · rw [← spaceInv_spaceMap hu (L i s), h, spaceInv_spaceMap hu]

/-- The rotations that carry a point to the pole preserve the contact form. -/
theorem sphereForm_turn (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x v : EuclideanSpace ℝ (Fin 4)) :
    sphereForm (Pole.turn p x) (Pole.turn p v) = sphereForm x v := by
  have h := norm_sq_eq_sum_four (p : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere] at h
  simp [sphereForm, Pole.mulConj]
  linear_combination (-(x 0 * v 1 - x 1 * v 0 + (x 2 * v 3 - x 3 * v 2))) * h

/-- Rotating a transverse link by such a rotation gives a transverse link. -/
theorem IsTransverse.rotate {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsTransverse K) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTransverse (K.rotate (Pole.turn p)) := fun i t => by
  have h1 := ((Pole.turn p).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ]
    EuclideanSpace ℝ (Fin 4)).hasFDerivAt.comp_hasDerivAt t
      ((K.contDiff_coe_sphere i).differentiable (by simp) t).hasDerivAt
  have h2 : deriv (fun s => (K.rotate (Pole.turn p) i s : EuclideanSpace ℝ (Fin 4))) t =
      Pole.turn p (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t) := h1.deriv
  rw [h2, Link.coe_rotate_apply, sphereForm_turn]
  exact h i t

/-- A smooth family of links of the sphere that miss the pole comes from space. -/
theorem exists_toContact_eq {F : ℝ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hF : Link.IsSmoothFamily F) (hmiss : ∀ u i t, F u i t ≠ spherePole) :
    ∃ G : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      Link.IsSmoothFamily G ∧ ∀ u, toContact (G u) = F u := by
  have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
      stereoInv (stereoProj x) = x := fun _ => stereoInv_stereoProj_of_ne_spherePole
  obtain ⟨K, hK, hKF⟩ := Link.exists_isSmoothFamily_comp contMDiffOn_stereoProj_coe
    (fun x hx y hy h => by rw [← hισ x hx, ← hισ y hy, h])
    (Link.injective_mfderiv_of_rightInverse contMDiff_stereoInv contMDiffOn_stereoProj_coe hισ)
    hF hmiss
  refine ⟨fun u => (K u).mapDiffeo spaceDiffeo.symm, hK.map _ _ _ _, fun u => ?_⟩
  refine Link.ext fun i t => ?_
  rw [toContact_apply, ← hισ _ (hmiss u i t), ← hKF]
  exact congrArg stereoInv (spaceDiffeo.apply_symm_apply _)

/-- A path of rotations that preserve the contact form, from the identity to one that carries `p`
to the pole; along the path the points carried to the pole stay near the pole. -/
theorem exists_turn_path {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (hp1 : dist p spherePole < 1) :
    ∃ q : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q 0 = Pole.pole ∧ (q 1 : _) = p ∧
      (ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 4) => Pole.turn (q x.1) x.2) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (q s) spherePole ≤ dist p spherePole := by
  have hpN : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)),
      norm_smul] at hp1
    simp at hp1
  obtain ⟨R, hR0, hR1, -, hRs, hR⟩ :=
    InnerProductGeometry.exists_rotation_path (norm_eq_of_mem_sphere spherePole) hp hpN
  refine ⟨fun s => ⟨(R s).symm spherePole, by simp⟩, ?_, ?_, ?_, fun s hs => ?_⟩
  · refine Subtype.ext ?_
    simp only [hR0]
    rfl
  · exact (LinearIsometryEquiv.symm_apply_eq _).2 hR1.symm
  · exact Pole.contDiff_mulConj.comp ((hRs.comp (contDiff_fst.prodMk contDiff_const)).prodMk
      contDiff_snd)
  · rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hR s hs

open Link in
/-- Transverse links of space that correspond to links joined through transverse links of the
sphere are joined through transverse links of space. -/
theorem joinedThrough_of_toContact {A B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : JoinedThrough IsTransverse (toContact A) (toContact B)) :
    JoinedThrough Link.IsTransverse A B := by
  obtain ⟨G, hG, hG0, hG1, hGt⟩ := h
  obtain ⟨δ₀, hδ₀, hA⟩ := exists_pos_le_dist_of_forall_ne (toContact A) (toContact_ne_pole A)
  obtain ⟨δ₁, hδ₁, hB⟩ := exists_pos_le_dist_of_forall_ne (toContact B) (toContact_ne_pole B)
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ)
    (G := fun i (q : ℝ × ℝ) => (G q.1 i q.2 : EuclideanSpace ℝ (Fin 4)))
    (fun i => (hG.contDiff_coe_sphere i).of_le (by simp)) (by simp)
    (norm_eq_of_mem_sphere spherePole) (lt_min one_pos (lt_min hδ₀ hδ₁))
  obtain ⟨q, hq0, hq1, hqs, hq⟩ := exists_turn_path hp1 (hpN.trans_le (min_le_left _ _))
  have hturn : ∀ (s : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Pole.turn (q s) x = spherePole → x = q s := fun s x hx =>
    Subtype.ext ((Pole.turn (q s)).injective (hx.trans (Pole.turn_self (q s)).symm))
  have leg : ∀ (κ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (δ : ℝ), κ.IsTransverse →
      dist p spherePole < δ → (∀ i t, δ ≤ dist (toContact κ i t) spherePole) →
      ∃ κ₁, JoinedThrough Link.IsTransverse κ κ₁ ∧
        toContact κ₁ = (toContact κ).rotate (Pole.turn (q 1)) := by
    intro κ δ hκ hpδ hδ
    have h0 : IsSmoothFamily fun u => (toContact κ).rotate (Pole.turn (q u)) :=
      (isSmoothFamily_const (toContact κ)).rotate (R := fun u => Pole.turn (q u)) hqs
    have hf := h0.comp (φ := Real.smoothTransition) Real.smoothTransition.contDiff
    obtain ⟨K, hK, hKf⟩ := exists_toContact_eq hf fun u i t h => by
      have h1 := hturn _ _ (congrArg Subtype.val h)
      have h2 := hq _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
      rw [← h1] at h2
      exact (hδ i t).not_gt (h2.trans_lt hpδ)
    refine ⟨K 1, ⟨K, hK, toContact_injective ?_, rfl, fun u => ?_⟩, ?_⟩
    · rw [hKf, Real.smoothTransition.zero, hq0, Pole.turn_pole, rotate_refl]
    · rw [← isTransverse_toContact_iff, hKf]
      exact ((isTransverse_toContact_iff κ).2 hκ).rotate _
    · rw [hKf, Real.smoothTransition.one]
  obtain ⟨A₁, hA₁, hA₁'⟩ := leg A δ₀ ((isTransverse_toContact_iff A).1 (hG0 ▸ hGt 0))
    (hpN.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hA
  obtain ⟨B₁, hB₁, hB₁'⟩ := leg B δ₁ ((isTransverse_toContact_iff B).1 (hG1 ▸ hGt 1))
    (hpN.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hB
  obtain ⟨K, hK, hKG⟩ := exists_toContact_eq (F := fun u => (G u).rotate (Pole.turn (q 1)))
    (hG.rotate (R := fun _ => Pole.turn (q 1)) ((Pole.turn (q 1)).contDiff.comp contDiff_snd))
    fun u i t h => hp i ⟨(u, t), (congrArg Subtype.val (hturn _ _ (congrArg Subtype.val h))).trans
      hq1⟩
  refine (hA₁.trans ⟨K, hK, toContact_injective ?_, toContact_injective ?_, fun u => ?_⟩).trans
    hB₁.symm
  · rw [hKG, hG0, hA₁']
  · rw [hKG, hG1, hB₁']
  · rw [← isTransverse_toContact_iff, hKG]
    exact (hGt u).rotate _

/-- Two links of the three-sphere are transversely isotopic: after a renumbering of the components,
a smooth family of transverse links leads from the first to the second. -/
def TransverselyIsotopic (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Link.JoinedThrough IsTransverse (K.reindex σ) K'

open Link in
/-- Every transverse link of the sphere comes from space up to transverse isotopy. -/
theorem exists_transverselyIsotopic_toContact
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : IsTransverse K) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsTransverse ∧
      TransverselyIsotopic K (toContact L) := by
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun i t => (K i t : EuclideanSpace ℝ (Fin 4)))
    (fun i => (K.contDiff_coe_sphere i).of_le (by simp)) (by simp)
    (norm_eq_of_mem_sphere spherePole) one_pos
  obtain ⟨q, hq0, hq1, hqs, -⟩ := exists_turn_path hp1 hpN
  have hturn : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Pole.turn (q 1) x = spherePole → x = q 1 := fun x hx =>
    Subtype.ext ((Pole.turn (q 1)).injective (hx.trans (Pole.turn_self (q 1)).symm))
  obtain ⟨L, -, hL⟩ := exists_toContact_eq
    (isSmoothFamily_const (K.rotate (Pole.turn (q 1)))) fun _ i t h =>
      hp i ⟨t, (congrArg Subtype.val (hturn _ (congrArg Subtype.val h))).trans hq1⟩
  refine ⟨L 0, ?_, 1, fun u => K.rotate (Pole.turn (q u)),
    (isSmoothFamily_const K).rotate (R := fun u => Pole.turn (q u)) hqs, ?_, (hL 0).symm,
    fun u => h.rotate _⟩
  · rw [← isTransverse_toContact_iff, hL]
    exact h.rotate _
  · simp only [hq0, Pole.turn_pole, rotate_refl]
    rfl

/-- **Transverse links of the three-sphere.**  The transverse links of the three-sphere with its
standard contact structure are, up to transverse isotopy, those of `ℝ³` with
`ker (dz + x dy - y dx)`: a link `L` of `ℝ³` gives a link `T L` of the sphere, isotopic to `L`;
it is transverse exactly when `L` is; `T L` and `T L'` are transversely isotopic exactly when `L`
and `L'` are; and every transverse link of the sphere is transversely isotopic to such a `T L`. -/
theorem exists_transverse_correspondence (n : ℕ) :
    ∃ T : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n →
        Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      (∀ L, (T L).IsotopicB L.toSphere ∧ (IsTransverse (T L) ↔ L.IsTransverse)) ∧
      (∀ L L', TransverselyIsotopic (T L) (T L') ↔ L.TransverselyIsotopic L') ∧
      ∀ K, IsTransverse K → ∃ L, L.IsTransverse ∧ TransverselyIsotopic K (T L) := by
  refine ⟨toContact, fun L => ⟨isotopicB_toContact L, isTransverse_toContact_iff L⟩,
    fun L L' => ⟨?_, ?_⟩, fun K => exists_transverselyIsotopic_toContact⟩
  · rintro ⟨σ, h⟩
    rw [← toContact_reindex] at h
    obtain ⟨F, hF, h0, h1, hP⟩ := joinedThrough_of_toContact h
    exact ⟨σ, F, hF, h0, h1, hP⟩
  · rintro ⟨σ, F, hF, h0, h1, hP⟩
    exact ⟨σ, fun u => toContact (F u), isSmoothFamily_toContact hF,
      by simp only [h0, toContact_reindex], by simp only [h1],
      fun u => (isTransverse_toContact_iff _).2 (hP u)⟩

end FurtherNotions.TransverseSphere
