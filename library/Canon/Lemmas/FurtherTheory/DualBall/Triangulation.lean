import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.FurtherTheory.DualBall.Cone
import Canon.Lemmas.FurtherTheory.TuraevViro.EndCycle
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarTriangulation

/-!
# A triangulation of the closed ball

The closed ball, as a bordism from the empty surface to the sphere, is triangulated by the cone over
the boundary of a tetrahedron.  The apex `1` lies inside, and the outer vertices `0, 2, 3, 4` are
those of the triangulated sphere.

## Main definitions

* `FurtherTheory.DualBall.triangulation`: the triangulation.

## Main results

* `FurtherTheory.DualBall.sign_eq`: the signs of the tetrahedra.
-/

open Set Filter Topology AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.DualBall

open Manifold (simplexPoint)

variable (B : CGP.UnitBall.Model)

theorem ι_σ_place {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) :
    B.ι (B.σ (place κ)) = place κ := by
  have hp : place κ ∈ range B.ι :=
    B.isSpaceModel.2.2.1.symm.subset (length_le_one_iff.1 (length_place hκ).1)
  obtain ⟨w, h⟩ := hp
  rw [← h, B.σ_ι w]

/-- The cone is homeomorphic to the ball. -/
def homeomorph : cone.stdRealization ≃ₜ B.W.carrier :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun κ : cone.stdRealization => B.σ (place κ)) (by
      refine ⟨fun κ κ' h => Subtype.ext (injOn_place κ.2 κ'.2 ?_), fun w => ?_⟩
      · rw [← ι_σ_place B κ.2, ← ι_σ_place B κ'.2]
        exact congrArg B.ι h
      · obtain ⟨κ, hκ, h⟩ := exists_place_eq (p := B.ι w) (length_le_one_iff.2
          (B.isSpaceModel.2.2.1.subset (mem_range_self w)))
        exact ⟨⟨κ, hκ⟩, (congrArg B.σ h).trans (B.σ_ι w)⟩))
    ((B.isSpaceModel.1.continuous.isClosedEmbedding
      B.isSpaceModel.2.1).isEmbedding.continuous_iff.2 (continuous_iff_continuousAt.2 fun κ =>
        ((contDiffAt_place κ.2).continuousAt.comp continuousAt_subtype_val).congr
          (.of_forall fun κ => (ι_σ_place B κ.2).symm)))

/-- Near the sphere the places are those of the collar over the triangulated sphere. -/
theorem σ_place_eq {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) (h : κ 1 < 21 / 100) :
    B.σ (place κ) = B.W.outCollar
      (Manifold.halfLineMk (κ 1 / 2), Manifold.sphereTriangulationMap 2 (outer κ)) := by
  have h0 := (exists_eq_join hκ).1.1
  have hu : (Manifold.halfLineMk (κ 1 / 2)).1 0 = κ 1 / 2 :=
    Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have hl := direction_ne_zero hκ (by linarith)
  rw [length_direction] at hl
  have hx (k : Fin 3) : (Manifold.sphereTriangulationMap 2 (outer κ)).1 k =
      ‖simplexPoint 2 (outer κ)‖⁻¹ * simplexPoint 2 (outer κ) k :=
    congrArg (· k) (Manifold.coe_sphereTriangulationMap (norm_ne_zero_iff.1 hl))
  refine (congrArg B.σ (Eq.trans ?_ (B.ι_outCollar _ (by rw [hu]; linarith) _).symm)).trans
    (B.σ_ι _)
  rw [hu, place, factor, blend_eq_zero h.le, length_direction, direction_eq]
  have (k : Fin 3) : ((1 - 0) * (1 - κ 1 / 2) / ‖simplexPoint 2 (outer κ)‖ +
      0 / (100 * (5 * κ 1 - 1))) * simplexPoint 2 (outer κ) k =
      (1 - κ 1 / 2) * (Manifold.sphereTriangulationMap 2 (outer κ)).1 k := by
    rw [hx]
    ring
  exact Prod.ext (this 0) (Prod.ext (this 1) (this 2))

/-- The triangulation is of class `C^∞` on each closed simplex. -/
theorem contMDiffOn_σ_place {s : Finset (Fin 5)} (hs : s ∈ cone.faces) :
    ContMDiffOn 𝓘(ℝ, Fin 5 → ℝ) (𝓡∂ (2 + 1)) ∞ (fun κ => B.σ (place κ)) (closedFace s) := by
  intro κ hκ
  have hsub : closedFace s ⊆ cone.stdRealization := closedFace_subset_realization _ hs
  rcases (exists_eq_join (hsub hκ)).1.1.eq_or_lt with h | h
  · have hl := direction_ne_zero (hsub hκ) (by linarith)
    rw [length_direction] at hl
    have hm (w : Fin 5 → ℝ) (hw : w ∈ closedFace s) :
        Manifold.halfLineCoord (Manifold.halfLineMk (w 1 / 2)) = w 1 / 2 :=
      Manifold.halfLineCoord_mk_of_nonneg (div_nonneg (hw.1.1 1) zero_le_two)
    have h1 : ContMDiffWithinAt 𝓘(ℝ, Fin 5 → ℝ) (𝓡∂ 1) ∞
        (fun κ : Fin 5 → ℝ => Manifold.halfLineMk (κ 1 / 2)) (closedFace s) κ := by
      rw [Manifold.contMDiffWithinAt_iff_halfLineCoord_comp]
      refine ContMDiffWithinAt.congr (f := fun κ : Fin 5 → ℝ => κ 1 / 2) ?_ hm (hm κ hκ)
      exact ContDiffAt.contMDiffAt (by fun_prop) |>.contMDiffWithinAt
    have h2 : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) (𝓡 2) ∞
        (fun κ => Manifold.sphereTriangulationMap 2 (outer κ)) κ :=
      (Manifold.contMDiffOn_sphereTriangulationMap.contMDiffAt
        ((isOpen_ne.preimage (simplexPoint 2).continuous).mem_nhds (norm_ne_zero_iff.1 hl))).comp κ
          outer.contMDiff.contMDiffAt
    refine ((B.W.isLocalDiffeomorph_outCollar.contMDiff _).comp_contMDiffWithinAt κ
      (h1.prodMk h2.contMDiffWithinAt)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((continuous_apply (1 : Fin 5)).continuousAt.eventually_lt_const
          (show κ 1 < 21 / 100 by linarith))] with w hw h
      exact σ_place_eq B (hsub hw) h
    · exact σ_place_eq B (hsub hκ) (by linarith)
  · have ho : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact ((B.contMDiffOn_σ.contMDiffAt (ho.mem_nhds
      (length_lt_one_iff.1 ((length_place (hsub hκ)).2 h)))).comp κ
        (contDiffAt_place (hsub hκ)).contMDiffAt).contMDiffWithinAt

/-- The triangulation of the ball by the cone. -/
abbrev ball : TriangulationB B.W.carrier := TriangulationB.ofHomeomorph cone (homeomorph B)

theorem isOfClass_ball : (ball B).IsOfClass (𝓡∂ (2 + 1)) 1 := by
  refine ⟨le_rfl, fun s hs => ⟨fun κ => B.σ (place κ), fun _ _ => rfl,
    (contMDiffOn_σ_place B hs).of_le (by simp),
    fun κ hκ L hL v hv hv0 h => eq_zero_of_fderiv_place hs hκ hv hv0 ?_⟩⟩
  have hsub : closedFace s ⊆ cone.stdRealization := closedFace_subset_realization _ hs
  have hι := ((B.isSpaceModel.1 (B.σ (place κ))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hι.comp_hasMFDerivWithinAt κ hL)).congr
    (fun w hw => (ι_σ_place B (hsub hw)).symm) (ι_σ_place B (hsub hκ)).symm
  rw [hasFDerivWithinAt_closedFace_unique
    ((contDiffAt_place (hsub hκ)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    hd hκ hv hv0]
  exact (congrArg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.σ (place κ))) h).trans (map_zero _)

theorem exists_sign : ∃ ε : (ball B).Simplex (2 + 1) → ℤˣ,
    Manifold.IsFundamentalCycle B.W.orientation ((ball B).signedChain ε) :=
  (isOfClass_ball B).exists_signedChain_isFundamentalCycle B.W.orientation
    finrank_euclideanSpace_fin

open DefectTQFT BordismB in
/-- The ball, triangulated as a bordism from the empty surface to the triangulated sphere. -/
def triangulation : BordismTriangulation B.W
    (EmptyModel.triangulation (ClosedOrientedManifold.empty 2)) SphereModel.surface where
  toTriangulation := ball B
  isOfClass := isOfClass_ball B
  sign := (exists_sign B).choose
  isFundamentalCycle := (exists_sign B).choose_spec
  inVertex v := v.elim0
  outVertex := (1 : Fin 5).succAbove
  strictMono_inVertex v := v.elim0
  strictMono_outVertex := Fin.strictMono_succAbove 1
  inVertex_mem _ hs := hs.elim
  outVertex_mem s hs := by
    obtain ⟨h1, h2⟩ := mem_faces_simplexBoundary.1 hs
    obtain ⟨k, hk⟩ := not_forall.1 fun h => h2 (Finset.eq_univ_iff_forall.2 h)
    refine ⟨h1.image _, fun h => hk ?_⟩
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 (h (Finset.mem_erase.2
      ⟨Fin.succAbove_ne 1 k, Finset.mem_univ _⟩))
    exact Fin.succAbove_right_injective e ▸ hj
  inVertex_apply y := isEmptyElim ((EmptyModel.triangulation
    (ClosedOrientedManifold.empty 2)).toTriangulation.toHomeomorph y)
  outVertex_apply y y' t ht h := by
    have hy : outer y'.1 = y.1 := funext h
    have h1 : y'.1 1 = 0 := by
      have e := (Fin.sum_univ_succAbove y'.1 1).symm.trans (mem_cone_iff.1 y'.2).1.2
      have e' : ∑ k, y'.1 ((1 : Fin 5).succAbove k) = 1 := (Finset.sum_congr rfl fun k _ =>
        h k).trans (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1.2
      linarith
    refine (σ_place_eq B y'.2 (by rw [h1]; norm_num)).trans (congrArg _ (Prod.ext ?_ ?_))
    · rw [h1, zero_div, ← Manifold.halfLineMk_coord t]
      exact congrArg Manifold.halfLineMk ht.symm
    · exact (congrArg _ hy).trans (Manifold.sphereTriangulationMap_eq y)

/-- **The signs of the tetrahedra.**  The tetrahedron without the vertex `j` has the sign
`(-1) ^ j`. -/
theorem sign_eq {s : (triangulation B).toTriangulation.Simplex 3} {j : Fin 5}
    (hs : s.1 = Finset.univ.erase j) : (triangulation B).sign s = (-1) ^ (j : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, (1 : Fin 5).succAbove k = j := Fin.exists_succAbove_eq fun h =>
    s.2.1.2 (hs ▸ h ▸ subset_rfl)
  have hv (i) : s.vertex i = ((1 : Fin 5).succAbove k).succAbove i := by
    obtain ⟨s, h1, h2⟩ := s
    subst hs
    exact orderEmbOfFin_erase_univ (n := 3) _ h2 i
  obtain ⟨i₀, hi₀⟩ : ∃ i, ((1 : Fin 5).succAbove k).succAbove i = 1 :=
    Fin.exists_succAbove_eq (Fin.succAbove_ne 1 k).symm
  -- the outer triangle without the vertex `k` has the sign `(-1) ^ k` and bounds `s` alone
  have h := incidence_out (triangulation B) (TriangulationB.simplexBoundaryB.facet k)
  have h' : incidence (triangulation B).sign ((isSubtriangulation_out (triangulation B)).simplex
      (TriangulationB.simplexBoundaryB.facet k)) =
        (-1) ^ (i₀ : ℕ) * (((triangulation B).sign s : ℤˣ) : ℤ) := by
    refine (Finset.sum_eq_single s (fun s' _ hne => Finset.sum_eq_zero fun i _ => if_neg fun e =>
      hne (Subtype.ext ?_)) (by simp)).trans ((Finset.sum_eq_single i₀ (fun i _ hne =>
        if_neg fun e => ?_) (by simp)).trans (if_pos ?_))
    · obtain ⟨j, hj⟩ := exists_eq_erase_of_card (n := 3) s'.2.2
      obtain ⟨k', rfl⟩ : ∃ k, (1 : Fin 5).succAbove k = j := Fin.exists_succAbove_eq fun h =>
        s'.2.1.2 (hj ▸ h ▸ subset_rfl)
      rw [hj, hs]
      by_contra hne
      have : (1 : Fin 5).succAbove k' ∈ s'.1 := Finset.mem_of_mem_erase (e.symm.subset
        (Finset.mem_image_of_mem _ (Finset.mem_erase.2
          ⟨fun h => hne (h ▸ rfl), Finset.mem_univ _⟩)))
      exact absurd (hj ▸ this) (Finset.notMem_erase _ _)
    · have h1 : (1 : Fin 5) ∈ s.1 := hs ▸ Finset.mem_erase.2
        ⟨(Fin.succAbove_ne 1 k).symm, Finset.mem_univ _⟩
      obtain ⟨k', -, h⟩ := Finset.mem_image.1 (e.subset (Finset.mem_erase.2 ⟨fun h => hne
        (Fin.succAbove_right_injective ((hv i).symm.trans (h.symm.trans hi₀.symm))), h1⟩))
      exact Fin.succAbove_ne 1 k' h
    · rw [hv, hi₀, hs]
      exact (by decide : ∀ k, (Finset.univ.erase ((1 : Fin 5).succAbove k)).erase 1 =
        (Finset.univ.erase k).image (1 : Fin 5).succAbove) k
  have h2 : (-1) ^ (i₀ : ℕ) * (triangulation B).sign s = (-1) ^ (k : ℕ) := Units.ext (by
    simpa using h'.symm.trans (h.trans (congrArg _
      (TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 2) k))))
  rw [(by decide : ∀ k i, ((1 : Fin 5).succAbove k).succAbove i = 1 →
    ((1 : Fin 5).succAbove k : ℕ) = i + k) k i₀ hi₀, pow_add, ← h2, ← mul_assoc,
    Int.units_mul_self, one_mul]

end FurtherTheory.DualBall

end
