/-
The lifts of the tetrahedra of an ideal triangulation have one orientation.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Comparison

/-!
# The orientation of the lifts

The tetrahedra of an ideal triangulation of a hyperbolic manifold lift to hyperbolic space.  If the
gluing respects their orientations, then either all lifts preserve the orientation or all reverse
it: the subdivided lifts form a cycle, and its class is the same at all points of the manifold.

## Main results

* `FurtherNotions.UnorderedGluing.IsLifted.carries_or_carries_neg`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations
  FiniteTypeFoundations.LocalDegree CuspChains SingularSubdivision Finsupp Hyperbolic
  Hyperbolic.CompleteStructure DecoratedSimplex
  TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open scoped MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}

/-- One lift preserves the orientation or reverses it. -/
theorem IsLifted.carries_tet_or (hL : IsLifted hI S str q) (t : T.Tet) :
    (∀ u ∈ openSimplex, Carries stdClass stdClass (liftCoord (str t)) u) ∨
      ∀ u ∈ openSimplex, Carries stdClass (-stdClass) (liftCoord (str t)) u := by
  have hc : ContinuousOn (liftCoord (str t)) openSimplex := by
    refine continuousOn_iff_continuous_domRestrict.2 ((continuous_coordinates.comp
      ((hL.continuous t).comp (continuous_toOpen.comp
        ((simplexRetract.continuous.comp continuous_subtype_val).subtype_mk
          fun w => simplexRetract_ne_one w.2)))).congr fun w => ?_)
    exact (liftCoord_apply _ w.2).symm
  have hi : InjOn (liftCoord (str t)) openSimplex := fun w hw w' hw' h => by
    rw [liftCoord_apply _ hw, liftCoord_apply _ hw'] at h
    have h1 := congrArg S.proj (coordinates_injective h)
    rw [hL.proj, hL.proj] at h1
    obtain ⟨-, h2⟩ := eq_of_interiorPoint_eq hI
      (fun a => toOpen_pos _ (simplexRetract_pos' hw a).ne') h1
    by_contra hne
    exact mapsTo_simplexRetract hw' hne (toOpen_injective _ _ h2)
  refine LocalDegree.carries_or_carries_neg (isFamilyOn_stdClass.mono isOpen_openSimplex
    (subset_univ _)) isFamilyOn_stdClass convex_openSimplex.isPreconnected
    (.of_continuous_injective_isOpenMap hc.domRestrict hi.injective fun W hW => ?_)
    (mapsTo_univ _ _)
  have hW' : Subtype.val '' W ⊆ openSimplex := Subtype.coe_image_subset _ _
  rw [domRestrict_eq, image_comp]
  exact Brouwer.isOpen_image_of_injOn (isOpen_openSimplex.isOpenMap_subtype_val W hW)
    (hc.mono hW') (hi.mono hW')

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b} {p : T.Tet → Fin 4 → S.Cusp}
  {L : letI := cuspAction hΓ; T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)}

/-- The class of the subdivided lifts, from the orientation of one lift. -/
private theorem relativeClass_flag_of_tet (hC : IsCompleted hΓ h str p L)
    (hL : IsLifted hI S str q) {t : T.Tet} {κ : ClassFamily 3 E3}
    (hdeg : ∀ u ∈ openSimplex, Carries stdClass κ (liftCoord (str t)) u) {c d : ℤ}
    (hc : ∀ u ∈ openSimplex, simplexClass u = c • stdClass u)
    {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : ∀ p : Hyperbolic.UpperHalfSpace,
      Carries κ (d • ν) (AdmissibleData.projCoord S) p.coordinates)
    (hfam : IsFamilyOn ν
      (range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)))
    (hz : letI := cuspAction hΓ; sbdry (CuspCompactification S.Γ) 2 (push (h.hatProj hΓ) 3
      (∑ j : T.Tet × Equiv.Perm (Fin 4), single ((L j.1).comp (flagCell j.2))
        (Equiv.Perm.sign j.2 : ℤ))) = 0) (x : Hyperbolic.UpperHalfSpace) :
    letI := cuspAction hΓ
    relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)}ᶜ : Set _)
        (push (h.hatProj hΓ) 3 (∑ j : T.Tet × Equiv.Perm (Fin 4),
          single ((L j.1).comp (flagCell j.2)) (Equiv.Perm.sign j.2 : ℤ))) =
      (c * d) • ν (CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) := by
  let _ := cuspAction hΓ
  obtain ⟨u, hu, -⟩ := exists_mem_openSimplex (x := stdSimplex.barycenter) fun k => by
    show (0 : ℝ) < (Fintype.card (Fin 4) : ℝ)⁻¹
    simp
  have hfu := flagMap_mem hu
  set y := h.hatProj hΓ (L t (flagCell 1 (simplexRetract u)))
  have honly : ∀ (j : T.Tet × Equiv.Perm (Fin 4)) z, h.hatProj hΓ (L j.1 (flagCell j.2 z)) = y →
      j = (t, 1) ∧ z = simplexRetract u := fun j z e => by
    obtain ⟨h1, h2⟩ := hC.eq_of_hatProj_eq hL (fun a => by
      rw [← simplexRetract_flagMap]
      exact (simplexRetract_pos' hfu a).ne') e
    obtain ⟨h3, h4⟩ := eq_of_flagCell_eq (simplexRetract_pos' hu) h2
    exact ⟨Prod.ext h1 h3, h4⟩
  have hval : ∀ w ∈ openSimplex, h.hatProj hΓ (L t (flagCell 1 (simplexRetract w))) =
      AdmissibleData.projCoord S (liftCoord (str t) (flagMap w)) := fun w hw => by
    rw [liftCoord_apply _ (flagMap_mem hw), AdmissibleData.projCoord_apply,
      ← simplexRetract_flagMap, hC.of_ne t _ (simplexRetract_ne_one (flagMap_mem hw))]
    rfl
  have hcar : Carries stdClass (d • ν)
      (((h.hatProj hΓ).comp ((L t).comp (flagCell 1))).comp simplexRetract) u := by
    refine (((carries_flagMap hu).comp (hdeg _ hfu)).comp (g := AdmissibleData.projCoord S)
      (κ := d • ν) ?_).congr ?_
    · rw [Function.comp_apply, liftCoord_apply _ hfu]
      exact hν _
    · filter_upwards [isOpen_openSimplex.mem_nhds hu] with w hw
      exact (hval w hw).symm
  have hcl : relativeClass ({y}ᶜ : Set _) (push (h.hatProj hΓ) 3
      (∑ j : T.Tet × Equiv.Perm (Fin 4), single ((L j.1).comp (flagCell j.2))
        (Equiv.Perm.sign j.2 : ℤ))) = (c * d) • ν y := by
    simp only [map_sum, push_single]
    rw [relativeClass_sum_eq (j₀ := (t, 1)) fun j z e => ⟨(honly j z e).1, fun i => by
      rw [(honly j z e).2]
      exact (simplexRetract_pos' hu i).ne'⟩]
    refine (relativeClass_single_of_carries ((h.hatProj hΓ).comp ((L t).comp (flagCell 1))) hu
      (fun z e => (honly (t, 1) z e).2) (hc u hu) hcar).trans ?_
    show c • d • ν y = _
    rw [mul_smul]
  have hy := hval u hu
  rw [liftCoord_apply _ hfu, AdmissibleData.projCoord_apply] at hy
  exact h.relativeClass_eq_smul_of_eq hΓ hz hfam (c * d) ⟨_, hy.symm⟩ ⟨x, rfl⟩ hcl

/-- **The lifts of the tetrahedra have one orientation**: all preserve it or all reverse it. -/
theorem IsLifted.carries_or_carries_neg (hT : T.IsOrientedIdeal) (hL : IsLifted hT.1 S str q)
    (hq : ∀ t, Function.Injective (q t)) (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    (∀ t, ∀ u ∈ openSimplex, Carries stdClass stdClass (liftCoord (str t)) u) ∨
      ∀ t, ∀ u ∈ openSimplex, Carries stdClass (-stdClass) (liftCoord (str t)) u := by
  let _ := cuspAction hΓ
  by_contra hne
  obtain ⟨h1, h2⟩ := not_or.1 hne
  obtain ⟨t₁, h1⟩ := not_forall.1 h1
  obtain ⟨t₂, h2⟩ := not_forall.1 h2
  replace h1 := (hL.carries_tet_or t₁).resolve_left h1
  replace h2 := (hL.carries_tet_or t₂).resolve_right h2
  -- the subdivided lifts form a cycle
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨p, L, hp, hC⟩ := hL.exists_isCompleted hΓ h
  obtain ⟨u, hu, huv, hne⟩ := exists_generic_vectors hΓ h hv hvp
    {e | ∃ t, ∃ s s' : Finset (Fin 4), (s.Nonempty ∧ s'.Nonempty ∧ s ≠ s') ∧
      (L t (centre s), L t (centre s')) = e}
    ((finite_range fun x : T.Tet × Finset (Fin 4) × Finset (Fin 4) =>
      (L x.1 (centre x.2.1), L x.1 (centre x.2.2))).subset
        fun e ⟨t, s, s', _, he⟩ => ⟨(t, s, s'), he⟩)
    (by
      rintro _ ⟨t, s, s', ⟨hs, hs', hss⟩, rfl⟩ e
      exact hss (centre_injOn hs hs' (hC.injective hL hp hq t e)))
  have hz := (hC.isDecoratedCycle_flag hT hL hp hu huv fun t s s' hs hs' hss =>
    hne (L t (centre s), L t (centre s')) ⟨t, s, s', ⟨hs, hs', hss⟩, rfl⟩).sbdry_eq_zero
  -- its class has both signs
  obtain ⟨c, hc1, hc⟩ := exists_simplexClass
  obtain ⟨ν, hν, hfam⟩ := AdmissibleData.exists_pointClass (S := S) hΓ
  obtain ⟨x⟩ : Nonempty Hyperbolic.UpperHalfSpace := inferInstance
  have e1 := relativeClass_flag_of_tet hC hL h1 hc (d := -1) (ν := ν) (fun p => by
    rw [neg_one_zsmul]
    exact (hν p).neg) hfam hz x
  have e2 := relativeClass_flag_of_tet hC hL h2 hc (d := 1) (ν := ν) (fun p => by
    rw [one_zsmul]
    exact hν p) hfam hz x
  have := h.t2Space_cuspCompactification hΓ
  refine hfam.ne_neg ⟨x, rfl⟩ ?_
  rcases hc1 with rfl | rfl
  · simpa using e2.symm.trans e1
  · simpa using e1.symm.trans e2

end FurtherNotions.UnorderedGluing

end
