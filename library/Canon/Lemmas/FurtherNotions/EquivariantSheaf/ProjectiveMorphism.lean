/-
The scheme of a projective variety is finite over a projective space.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteOverProjectiveSpace
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Structure

/-!
# The scheme of a projective variety is finite over a projective space

The ratios of the coordinates on the charts of a projective variety define a finite morphism from
the scheme that is glued from the charts to a projective space, under which the charts are the
preimages of the standard charts.

## Main definitions and results

* `FurtherNotions.EquivariantSheaf.memberFunction`: functions on the members of a cover.
* `FurtherNotions.EquivariantSheaf.isFinite_toProjectiveSpace`: coordinates define a finite morphism if
  the functions on their charts are finite over the ratios.
* `FurtherNotions.EquivariantSheaf.exists_isFinite`: the scheme of a projective variety is finite over a
  projective space.
* `FurtherNotions.EquivariantSheaf.exists_isClosedImmersion`: it is a closed subscheme of one.
-/

open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace
open FurtherTheory.EquivariantSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace FurtherNotions.EquivariantSheaf

section Members

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X]

/-- The function on a member of the cover with the given value in the ring of the diagram. -/
def memberFunction (U : P) : X.ring U ≃+* Γ(coverScheme X, member X U) :=
  (asIso (sectionsHom X U)).commRingCatIsoToRingEquiv.symm

variable {X}

theorem sectionsHom_memberFunction {U : P} (f : X.ring U) :
    sectionsHom X U (memberFunction X U f) = f :=
  (asIso (sectionsHom X U)).commRingCatIsoToRingEquiv.apply_symm_apply f

/-- Functions on members restrict as in the diagram. -/
theorem map_memberFunction {U V : P} (h : U ≤ V) (f : X.ring U) :
    (coverScheme X).presheaf.map (homOfLE (member_anti X h)).op (memberFunction X U f) =
      memberFunction X V (X.res h f) := by
  refine (memberFunction X V).symm.injective ?_
  rw [RingEquiv.symm_apply_apply]
  refine (ConcreteCategory.congr_hom (map_sectionsHom X h) (memberFunction X U f)).trans ?_
  exact congrArg (X.res h) (sectionsHom_memberFunction f)

/-- A smaller member that is cut out by a function is the locus where it is not zero. -/
theorem basicOpen_memberFunction {U V : P} (h : U ≤ V) (f : X.ring U)
    (hf : letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away f (X.ring V)) :
    (coverScheme X).basicOpen (memberFunction X U f) = member X V := by
  let _ := (X.res h).toRingHom.toAlgebra
  have h1 : memberHom X U ⁻¹ᵁ (coverScheme X).basicOpen (memberFunction X U f) =
      PrimeSpectrum.basicOpen f := by
    have h2 := Scheme.basicOpen_appLE (memberHom X U) ⊤ (member X U) (top_le_preimage_member X U)
      (memberFunction X U f)
    rw [top_inf_eq] at h2
    rw [← h2]
    have h3 : (memberHom X U).appLE (member X U) ⊤ (top_le_preimage_member X U)
        (memberFunction X U f) = (Scheme.ΓSpecIso (.of (X.ring U))).inv f := by
      refine (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of (X.ring U))).hom).1 ?_
      refine (sectionsHom_memberFunction f).trans ?_
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (X.ring U))).inv_hom_id f).symm
    rw [h3]
    exact basicOpen_eq_of_affine _
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨p, rfl⟩ := (coverScheme X).basicOpen_le _ hx
    have h2 : p ∈ PrimeSpectrum.basicOpen f := h1.le hx
    obtain ⟨q, hq⟩ := (PrimeSpectrum.localization_away_comap_range (X.ring V) f).ge h2
    refine ⟨q, ?_⟩
    rw [← specMap_memberHom X h]
    exact congrArg (memberHom X U) hq
  · rintro _ ⟨q, rfl⟩
    rw [← specMap_memberHom X h]
    refine h1.ge ?_
    exact (PrimeSpectrum.localization_away_comap_range (X.ring V) f).le ⟨q, rfl⟩

/-- Constants are constants. -/
theorem memberFunction_algebraMap {U : P} (a : ℂ) :
    memberFunction X U (algebraMap ℂ (X.ring U) a) = baseHom (toSpecComplex X) (member X U) a := by
  refine (memberFunction X U).symm.injective ?_
  rw [RingEquiv.symm_apply_apply]
  refine Eq.trans ?_ (congrArg (Scheme.ΓSpecIso (.of (X.ring U))).hom (baseHom_comp
    (memberHom X U) (toSpecComplex X) (top_le_preimage_member X U) a)).symm
  rw [memberHom_toSpecComplex]
  refine (ConcreteCategory.congr_hom (?_ : CommRingCat.ofHom (algebraMap ℂ (X.ring U)) =
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (X.ring U)))).appLE ⊤ ⊤ le_top) ≫ (Scheme.ΓSpecIso (.of (X.ring U))).hom) a)
  rw [Category.assoc, Iso.eq_inv_comp, ← Scheme.ΓSpecIso_naturality]
  exact congrArg (· ≫ _) (Scheme.Hom.app_eq_appLE _)

end Members

section Coordinates

/-- A map to a ring is finite if its image contains a subring over which the ring is finite. -/
theorem finite_of_mem_range {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S)
    (ε : T ≃+* S) (C : Subring T) [hC : Module.Finite C T] (h : ∀ c ∈ C, ε c ∈ φ.range) :
    φ.Finite := by
  let _ := φ.toAlgebra
  obtain ⟨t, ht⟩ := hC.fg_top
  classical
  refine ⟨t.image ε, top_unique fun x _ => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective x
  have hx : x ∈ Submodule.span C (t : Set T) := ht ▸ trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem ε hx)
  | zero => exact (map_zero ε).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add ε x y).symm ▸ add_mem (hx trivial) (hy trivial)
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := h a a.2
    have h1 : ε (a • x) = b • ε x := (map_mul ε a.1 x).trans (congrArg (· * ε x) hb.symm)
    exact h1 ▸ Submodule.smul_mem _ b (hx trivial)

universe u

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {n : ℕ} {s : Y ⟶ Spec (.of A)}

set_option backward.isDefEq.respectTransparency.types false in
/-- **Coordinates define a finite morphism to a projective space** if the functions on the affine
chart of each coordinate are finite over all rings whose image contains the constants and the
ratios. -/
theorem isFinite_toProjectiveSpace (D : ProjectiveCoordinates s n)
    (hpivot : Function.Surjective D.pivot) (haff : ∀ i, IsAffineOpen (D.chart i))
    (hfin : ∀ i {R : Type u} [CommRing R] (φ : R →+* Γ(Y, D.chart i)),
      (∀ a, baseHom s (D.chart i) a ∈ φ.range) → (∀ l, D.ratio i l ∈ φ.range) → φ.Finite) :
    IsFinite D.toProjectiveSpace := by
  let f := D.toProjectiveSpace
  have hU : ⨆ i, Proj.basicOpen (grading n A) (X (D.pivot i)) =
      (⊤ : (projectiveSpaceRing n A).Opens) :=
    (hpivot.iSup_comp fun j => Proj.basicOpen (grading n A) (X j)).trans
      (projectiveSpaceChartData n A).iSup_chart
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _ hU).2 fun i => ?_
  let V : (projectiveSpaceRing n A).Opens := Proj.basicOpen (grading n A) (X (D.pivot i))
  have : IsAffine V := Proj.isAffineOpen_basicOpen (grading n A) _ (coordinate_mem n A _) one_pos
  have : IsAffine (f ⁻¹ᵁ V).toScheme := by
    have h := haff i
    rw [← D.preimage_basicOpen i] at h
    exact h
  have hs : (f.app V).hom.Finite := by
    have h : (f.appLE V (D.chart i) (D.preimage_basicOpen i).ge).hom.Finite := by
      refine hfin i _ (fun a => ⟨baseHom (projectiveSpaceToBase n A) _ a, ?_⟩) fun l =>
        ⟨coordinateRatio n A (D.pivot i) l, D.appLE_coordinateRatio i l⟩
      rw [baseHom_comp, D.toProjectiveSpace_toBase]
    have he : f.app V = f.appLE V (D.chart i) (D.preimage_basicOpen i).ge ≫
        Y.presheaf.map (eqToHom (D.preimage_basicOpen i)).op := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE]
    rw [he, CommRingCat.hom_comp]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Y.presheaf.map (eqToHom (D.preimage_basicOpen i)).op)).2) h
  have hall : ∀ W : (projectiveSpaceRing n A).Opens, W = V → ∀ (W' : Y.Opens) (e : f ⁻¹ᵁ W = W'),
      (f.app W ≫ Y.presheaf.map (eqToHom e.symm).op).hom.Finite := by
    rintro W rfl W' rfl
    have he : f.app V ≫ Y.presheaf.map (eqToHom rfl).op = f.app V := by simp
    rw [he]
    exact hs
  refine (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).2 ⟨this, ?_⟩
  rw [morphismRestrict_appTop]
  exact hall _ ((Scheme.Hom.image_top_eq_opensRange V.ι).trans V.opensRange_ι) _
    (image_morphismRestrict_preimage f V ⊤).symm

end Coordinates

section Projective

variable {ι : Type} (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
  [hX : IsSmoothProjective X]

include hX in
/-- There are finitely many charts. -/
theorem finite_charts : Finite ι :=
  have := hX.finite
  Finite.of_injective (fun i : ι => chart i) fun _ _ h =>
    Finset.singleton_injective (congrArg Subtype.val h)

/-- The charts cover. -/
theorem iSup_member_chart : ⨆ i, member X (chart i) = ⊤ := by
  refine top_unique ((iSup_member X).ge.trans (iSup_le fun S => ?_))
  obtain ⟨i, hi⟩ := S.2
  exact (member_anti X (Finset.singleton_subset_iff.2 hi)).trans
    (le_iSup (fun i => member X (chart i)) i)

/-- Two charts meet in the member with both indices. -/
theorem isLUB_chart [DecidableEq ι] (i j : ι) :
    IsLUB {chart i, chart j}
      (⟨{i, j}, Finset.insert_nonempty i {j}⟩ : {s : Finset ι // s.Nonempty}) := by
  refine ⟨?_, fun T hT => Finset.insert_subset
    (hT (Set.mem_insert _ _) (Finset.mem_singleton_self i)) (hT (Set.mem_insert_of_mem _ rfl))⟩
  rintro _ (rfl | rfl)
  · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self i {j})
  · exact Finset.subset_insert i {j}

/-- **A projective variety is finite over a projective space**, and its charts are the preimages of
the standard charts. -/
theorem exists_isFinite {n : ℕ} (e : ι ≃ Fin (n + 1)) :
    ∃ f : coverScheme X ⟶ projectiveSpaceRing n ℂ, IsFinite f ∧
      f ≫ projectiveSpaceToBase n ℂ = toSpecComplex X ∧
      ∀ i, f ⁻¹ᵁ Proj.basicOpen (grading n ℂ) (MvPolynomial.X (e i)) = member X (chart i) := by
  classical
  obtain ⟨r, r_self, r_mul, r_away, r_finite⟩ := hX.exists_ratio
  have hl (i j : ι) : chart i ≤ (⟨{i, j}, Finset.insert_nonempty i {j}⟩ :
      {s : Finset ι // s.Nonempty}) := (isLUB_chart i j).1 (Set.mem_insert _ _)
  have hr (i j : ι) : chart j ≤ (⟨{i, j}, Finset.insert_nonempty i {j}⟩ :
      {s : Finset ι // s.Nonempty}) := (isLUB_chart i j).1 (Set.mem_insert_of_mem _ rfl)
  have hprod (i j : ι) : ∏ k ∈ ({i, j} : Finset ι), r i k = r i j := by
    by_cases hij : i = j
    · subst hij
      simp [r_self]
    · rw [Finset.prod_pair hij, r_self, one_mul]
  have := finite_charts X
  let D : ProjectiveCoordinates (toSpecComplex X) n :=
    { index := ι
      pivot := e
      chart := fun i => member X (chart i)
      iSup_chart := iSup_member_chart X
      ratio := fun i l => memberFunction X (chart i) (r i (e.symm l))
      ratio_pivot := fun i => by rw [e.symm_apply_apply, r_self, map_one]
      basicOpen_ratio := fun i j => by
        rw [e.symm_apply_apply, member_inf_member X (isLUB_chart i j)]
        exact basicOpen_memberFunction (hl i j) (r i j) (hprod i j ▸ r_away i _ (hl i j))
      ratio_mul := fun i j l => by
        have key : ∀ (W : (coverScheme X).Opens) (hi : W ≤ member X (chart i))
            (hj : W ≤ member X (chart j)), W = member X ⟨{i, j}, Finset.insert_nonempty i {j}⟩ →
            (coverScheme X).presheaf.map (homOfLE hi).op
                (memberFunction X (chart i) (r i (e.symm (e j)))) *
              (coverScheme X).presheaf.map (homOfLE hj).op
                (memberFunction X (chart j) (r j (e.symm l))) =
              (coverScheme X).presheaf.map (homOfLE hi).op
                (memberFunction X (chart i) (r i (e.symm l))) := by
          rintro W hi hj rfl
          refine (congrArg₂ (· * ·) (map_memberFunction (hl i j) _)
            (map_memberFunction (hr i j) _)).trans ?_
          rw [← map_mul, e.symm_apply_apply, r_mul]
          exact (map_memberFunction (hl i j) _).symm
        exact key _ inf_le_left inf_le_right (member_inf_member X (isLUB_chart i j)) }
  refine ⟨D.toProjectiveSpace, isFinite_toProjectiveSpace D e.surjective
    (fun i => isAffineOpen_member X _) fun i R _ φ h1 h2 => ?_, D.toProjectiveSpace_toBase,
    fun i => D.preimage_basicOpen i⟩
  refine finite_of_mem_range φ (memberFunction X (chart i))
    (Algebra.adjoin ℂ (Set.range (r i))).toSubring (hC := r_finite i) fun c hc => ?_
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have h3 := h2 (e j)
    rwa [show D.ratio i (e j) = memberFunction X (chart i) (r i j) from
      congrArg (fun l => memberFunction X (chart i) (r i l)) (e.symm_apply_apply j)] at h3
  | algebraMap a => exact (memberFunction_algebraMap (X := X) (U := chart i) a) ▸ h1 a
  | add x y _ _ hx hy => exact (map_add (memberFunction X (chart i)) x y) ▸ add_mem hx hy
  | mul x y _ _ hx hy => exact (map_mul (memberFunction X (chart i)) x y) ▸ mul_mem hx hy

include hX in
/-- The charts can be numbered from zero. -/
theorem exists_numbering : ∃ n, Nonempty (ι ≃ Fin (n + 1)) := by
  have := finite_charts X
  obtain ⟨i, -⟩ := hX.nonempty.some.2
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  cases n with
  | zero => exact (e i).elim0
  | succ n => exact ⟨n, ⟨e⟩⟩

/-- The scheme of a projective variety is proper. -/
instance : IsProper (toSpecComplex X) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_numbering X
  obtain ⟨f, _, hf, -⟩ := exists_isFinite X e
  rw [← hf]
  infer_instance

/-- The scheme of a projective variety is a closed subscheme of a projective space. -/
theorem exists_isClosedImmersion : ∃ (n : ℕ) (f : coverScheme X ⟶ projectiveSpaceRing n ℂ),
    IsClosedImmersion f ∧ f ≫ projectiveSpaceToBase n ℂ = toSpecComplex X := by
  obtain ⟨n, ⟨e⟩⟩ := exists_numbering X
  obtain ⟨f, _, hf, -⟩ := exists_isFinite X e
  exact exists_isClosedImmersion_of_isFinite _ f hf

end Projective

end FurtherNotions.EquivariantSheaf
