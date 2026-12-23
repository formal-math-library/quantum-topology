import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.CofinalOpposite
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Mapping spaces of coCartesian sections

For a coCartesian fibration `q`, the mapping space between two coCartesian sections is the space of
sections of the left fibration of arrows between their values, naturally in restriction of the base
of the sections.  So restriction of coCartesian sections along `j` is fully faithful as soon as
restriction along `j` is a homotopy equivalence on the sections of every left fibration.

## Main results

* `InfinityCat.sectionsAt.exists_mapSpaceIso`: the mapping spaces.
* `InfinityCat.sectionsAt.mapSpaceMap_comp_hom`: naturality in restriction.
* `InfinityCat.sectionsAt.mapSpaceMap_comp_precomp`: naturality in a further restriction.
* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_fibreMap_coCartesianSectionsRestrict`,
  `InfinityCat.isFullyFaithful_fibreMap_coCartesianSectionsRestrict`: full faithfulness.
* `InfinityCat.IsRightCofinal.isFullyFaithful_fibreMap_coCartesianSectionsRestrict`: the case of
  a right cofinal map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

noncomputable section

namespace InfinityCat

variable {K L B E T M Z : SSet.{u}} {q : E ⟶ B}

/-- The interval taken inside the variable of the sections. -/
abbrev intervalInward (K Z : SSet.{u}) : Δ[1] ⊗ (K ⊗ Z) ⟶ K ⊗ (Δ[1] ⊗ Z) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- The interval taken out of the variable of the sections. -/
abbrev intervalOutward (K Z : SSet.{u}) : K ⊗ (Δ[1] ⊗ Z) ⟶ Δ[1] ⊗ (K ⊗ Z) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- Taking the interval in and out is the identity. -/
theorem intervalInward_intervalOutward (K Z : SSet.{u}) :
    intervalInward K Z ≫ intervalOutward K Z = 𝟙 _ := rfl

/-- Taking the interval out and in is the identity. -/
theorem intervalOutward_intervalInward (K Z : SSet.{u}) :
    intervalOutward K Z ≫ intervalInward K Z = 𝟙 _ := rfl

/-- The cylinder of the action of a map on mapping spaces is the cylinder followed by the map. -/
theorem homSpaceCylinder_mapSpaceMap {C D : SSet.{u}} (F : C ⟶ D) (x y : C _⦋0⦌) :
    homSpaceCylinder (mapSpaceMap F x y) = homSpaceCylinder (𝟙 (C.mapSpace x y)) ≫ F := by
  unfold homSpaceCylinder
  rw [← MonoidalClosed.uncurry_natural_right]
  exact congrArg MonoidalClosed.uncurry (pullback.lift_fst _ _ _)

namespace sectionArrows

variable {j : K ⟶ L} {A A' : L ⟶ E}

/-- Maps into the sections of the arrows over `j` are determined by their cylinders. -/
theorem mapOver_hom_ext {f f' : Z ⟶ mapOver j (proj q A A')}
    (h : arrow (K ◁ f ≫ mapOver.ev j _) = arrow (K ◁ f' ≫ mapOver.ev j _)) : f = f' := by
  refine mapOver.hom_ext _ _ (sectionArrows.hom_ext ?_ h)
  simp only [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]

end sectionArrows

namespace sectionsAt

variable {G : K ⊗ T ⟶ B} {t : T _⦋0⦌} {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}

/-- A family constant at a section is its value. -/
theorem whiskerLeft_const_eq_value (c : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    K ◁ (SSet.const c : M ⟶ _) ≫ family q G t = fst _ _ ≫ value q G t c := by
  have h : K ◁ (SSet.const c : M ⟶ _) = fst K M ≫ lift (𝟙 K) (SSet.const c) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  rw [h, Category.assoc]

/-- **Mapping spaces of coCartesian sections are spaces of sections of arrows**: a map to the
mapping space corresponds to the map to the sections of arrows with the same family. -/
theorem exists_mapSpaceIso (j : K ⟶ L) (A A' : L ⟶ E) (ha : value q G t a = j ≫ A)
    (hb : value q G t b = j ≫ A') :
    ∃ φ : (sectionsAt q G t : SSet.{u}).mapSpace a b ≅ mapOver j (sectionArrows.proj q A A'),
      ∀ {Z : SSet.{u}} (k : Z ⟶ (sectionsAt q G t : SSet.{u}).mapSpace a b),
        sectionArrows.arrow (K ◁ (k ≫ φ.hom) ≫ mapOver.ev j _) =
          intervalInward K Z ≫ K ◁ homSpaceCylinder k ≫ family q G t := by
  let F := (sectionsAt q G t : SSet.{u})
  let S := mapOver j (sectionArrows.proj q A A')
  have hbase : base G t = j ≫ A ≫ q := by rw [← value_comp a, ha, Category.assoc]
  have hin : ∀ (i : Fin 2) (Z : SSet.{u}),
      endIncl i (K ⊗ Z) ≫ intervalInward K Z = K ◁ endIncl i Z := fun i Z => rfl
  have hout : ∀ (i : Fin 2),
      K ◁ endIncl i S ≫ intervalOutward K S = endIncl i (K ⊗ S) := fun i => rfl
  have hc₀ : endIncl 0 (F.mapSpace a b) ≫ homSpaceCylinder (𝟙 (F.mapSpace a b)) = SSet.const a :=
    lift_const_zero_homSpaceCylinder _
  have hc₁ : endIncl 1 (F.mapSpace a b) ≫ homSpaceCylinder (𝟙 (F.mapSpace a b)) = SSet.const b :=
    lift_const_one_homSpaceCylinder _
  obtain ⟨m, hm, hmA⟩ := sectionArrows.exists_lift (q := q) (a := A) (b := A') (fst K _ ≫ j)
    (intervalInward K (F.mapSpace a b) ≫ K ◁ homSpaceCylinder (𝟙 (F.mapSpace a b)) ≫ family q G t)
    (by rw [← Category.assoc, hin, ← MonoidalCategory.whiskerLeft_comp_assoc,
      hc₀, whiskerLeft_const_eq_value, ha, Category.assoc])
    (by rw [← Category.assoc, hin, ← MonoidalCategory.whiskerLeft_comp_assoc,
      hc₁, whiskerLeft_const_eq_value, hb, Category.assoc])
    (by rw [Category.assoc, Category.assoc, family_comp, whiskerLeft_fst_assoc, hbase,
      lift_fst_assoc, Category.assoc, Category.assoc])
  let fwd : F.mapSpace a b ⟶ S := mapOver.curry j _ m hm
  let d : Δ[1] ⊗ (K ⊗ S) ⟶ E := sectionArrows.arrow (mapOver.ev j (sectionArrows.proj q A A'))
  have hd₀ : endIncl 0 (K ⊗ S) ≫ d = fst K S ≫ value q G t a := by
    rw [sectionArrows.endIncl_zero_arrow, reassoc_of% mapOver.ev_comp, ha]
  have hd₁ : endIncl 1 (K ⊗ S) ≫ d = fst K S ≫ value q G t b := by
    rw [sectionArrows.endIncl_one_arrow, reassoc_of% mapOver.ev_comp, hb]
  obtain ⟨h, hh⟩ := exists_lift (q := q) (G := G) (t := t) (intervalOutward K S ≫ d)
    (by rw [Category.assoc, sectionArrows.arrow_comp_proj, reassoc_of% mapOver.ev_comp, hbase,
      ← Category.assoc (intervalOutward K S), lift_snd, lift_fst_assoc])
    (fun y e => by
      obtain ⟨i, z, rfl⟩ : ∃ (i : Fin 2) (z : S _⦋0⦌),
          y = ((stdSimplex.obj₀Equiv.symm i, z) : (Δ[1] ⊗ S : SSet.{u}) _⦋0⦌) :=
        ⟨stdSimplex.obj₀Equiv y.1, y.2,
          Prod.ext (stdSimplex.obj₀Equiv.symm_apply_apply _).symm rfl⟩
      have hy : lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv.symm i, z) :
          (Δ[1] ⊗ S : SSet.{u}) _⦋0⦌)) ≫ intervalOutward K S =
          lift (𝟙 K) (SSet.const z) ≫ endIncl i (K ⊗ S) := rfl
      rw [← Category.assoc, hy, Category.assoc]
      match i with
      | 0 => rw [hd₀, lift_fst_assoc, Category.id_comp]; exact isCoCartesianEdge_value a e
      | 1 => rw [hd₁, lift_fst_assoc, Category.id_comp]; exact isCoCartesianEdge_value b e)
  have hh₀ : endIncl 0 S ≫ h = SSet.const a := hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, whiskerLeft_const_eq_value,
      ← Category.assoc, hout, hd₀])
  have hh₁ : endIncl 1 S ≫ h = SSet.const b := hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, whiskerLeft_const_eq_value,
      ← Category.assoc, hout, hd₁])
  obtain ⟨back, hback⟩ := exists_homSpaceCylinder_eq h hh₀ hh₁
  have hfwd : ∀ {Z : SSet.{u}} (k : Z ⟶ F.mapSpace a b),
      sectionArrows.arrow (K ◁ (k ≫ fwd) ≫ mapOver.ev j _) =
        intervalInward K Z ≫ K ◁ homSpaceCylinder k ≫ family q G t := fun {Z} k => by
    have hk : Δ[1] ◁ k ≫ homSpaceCylinder (𝟙 (F.mapSpace a b)) = homSpaceCylinder k :=
      (homSpaceCylinder_comp k _).symm.trans (congrArg homSpaceCylinder (Category.comp_id k))
    have h₁ : Δ[1] ◁ (K ◁ k) ≫ intervalInward K _ = intervalInward K Z ≫ K ◁ (Δ[1] ◁ k) := rfl
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      sectionArrows.arrow_comp, hmA, reassoc_of% h₁,
      ← MonoidalCategory.whiskerLeft_comp_assoc K (Δ[1] ◁ k), hk]
  refine ⟨⟨fwd, back, homSpaceCylinder_injective (hom_ext ?_),
    sectionArrows.mapOver_hom_ext ?_⟩, hfwd⟩
  · have h₁ : K ◁ (Δ[1] ◁ fwd) ≫ intervalOutward K S =
        intervalOutward K _ ≫ Δ[1] ◁ (K ◁ fwd) := rfl
    have h₂ := hfwd (𝟙 (F.mapSpace a b))
    rw [Category.id_comp] at h₂
    have h₃ : homSpaceCylinder (fwd ≫ back) = Δ[1] ◁ fwd ≫ h :=
      (homSpaceCylinder_comp fwd back).trans (congrArg (_ ≫ ·) hback)
    refine (congrArg (fun r => K ◁ r ≫ family q G t) h₃).trans ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh,
      reassoc_of% h₁, ← sectionArrows.arrow_comp, h₂, ← Category.assoc,
      intervalOutward_intervalInward, Category.id_comp]
  · rw [hfwd back, hback, hh, ← Category.assoc, intervalInward_intervalOutward, Category.id_comp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {G' : L ⊗ T ⟶ B} {a b : (sectionsAt q G' t : SSet.{u}) _⦋0⦌}

/-- The value of a restricted section is the restricted value. -/
theorem value_app_of_whiskerLeft_family {j : K ⟶ L}
    {R : (sectionsAt q G' t : SSet.{u}) ⟶ (sectionsAt q G t : SSet.{u})}
    (hR : K ◁ R ≫ family q G t = j ▷ _ ≫ family q G' t)
    (c : (sectionsAt q G' t : SSet.{u}) _⦋0⦌) :
    value q G t (R.app _ c) = j ≫ value q G' t c := by
  have h₁ : lift (𝟙 K) (SSet.const (R.app _ c)) =
      lift (𝟙 K) (SSet.const c) ≫ K ◁ R := by rw [lift_whiskerLeft, const_comp]
  have h₂ : lift (𝟙 K) (SSet.const c) ≫ j ▷ (sectionsAt q G' t : SSet.{u}) =
      j ≫ lift (𝟙 L) (SSet.const c) := rfl
  rw [value, h₁, Category.assoc, hR, reassoc_of% h₂]

/-- The identifications of mapping spaces of sections with sections of arrows carry the action of
restriction to restriction of sections. -/
theorem mapSpaceMap_comp_hom {j : K ⟶ L}
    {R : (sectionsAt q G' t : SSet.{u}) ⟶ (sectionsAt q G t : SSet.{u})}
    (hR : K ◁ R ≫ family q G t = j ▷ _ ≫ family q G' t)
    (φ : (sectionsAt q G' t : SSet.{u}).mapSpace a b ≅
      mapOver (𝟙 L) (sectionArrows.proj q (value q G' t a) (value q G' t b)))
    (hφ : sectionArrows.arrow (L ◁ φ.hom ≫ mapOver.ev (𝟙 L) _) =
      intervalInward L ((sectionsAt q G' t : SSet.{u}).mapSpace a b) ≫
        L ◁ homSpaceCylinder (𝟙 ((sectionsAt q G' t : SSet.{u}).mapSpace a b)) ≫ family q G' t)
    (ψ : (sectionsAt q G t : SSet.{u}).mapSpace (R.app _ a) (R.app _ b) ≅
      mapOver j (sectionArrows.proj q (value q G' t a) (value q G' t b)))
    (hψ : sectionArrows.arrow (K ◁ (mapSpaceMap R a b ≫ ψ.hom) ≫ mapOver.ev j _) =
      intervalInward K _ ≫ K ◁ homSpaceCylinder (mapSpaceMap R a b) ≫ family q G t) :
    mapSpaceMap R a b ≫ ψ.hom = φ.hom ≫ mapOver.restrict j _ := by
  refine sectionArrows.mapOver_hom_ext ?_
  have h₁ : Δ[1] ◁ (j ▷ (sectionsAt q G' t : SSet.{u}).mapSpace a b) ≫ intervalInward L _ =
      intervalInward K _ ≫ j ▷ _ := rfl
  rw [hψ, MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_restrict_ev,
    whisker_exchange_assoc, sectionArrows.arrow_comp, hφ, reassoc_of% h₁,
    ← whisker_exchange_assoc, ← hR, homSpaceCylinder_mapSpaceMap,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The identifications of mapping spaces with sections of arrows over `j` and `i ≫ j` carry the
action of restriction along `i` to restriction of sections. -/
theorem mapSpaceMap_comp_precomp {K' : SSet.{u}} {G' : K' ⊗ T ⟶ B}
    {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} {A A' : L ⟶ E}
    {i : K' ⟶ K} {j : K ⟶ L} {j' : K' ⟶ L} (hj : i ≫ j = j')
    {R : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}
    (hR : K' ◁ R ≫ family q G' t = i ▷ _ ≫ family q G t)
    (φ : (sectionsAt q G t : SSet.{u}).mapSpace a b ≅ mapOver j (sectionArrows.proj q A A'))
    (hφ : sectionArrows.arrow (K ◁ φ.hom ≫ mapOver.ev j _) =
      intervalInward K ((sectionsAt q G t : SSet.{u}).mapSpace a b) ≫
        K ◁ homSpaceCylinder (𝟙 ((sectionsAt q G t : SSet.{u}).mapSpace a b)) ≫ family q G t)
    (ψ : (sectionsAt q G' t : SSet.{u}).mapSpace (R.app _ a) (R.app _ b) ≅
      mapOver j' (sectionArrows.proj q A A'))
    (hψ : sectionArrows.arrow (K' ◁ (mapSpaceMap R a b ≫ ψ.hom) ≫ mapOver.ev j' _) =
      intervalInward K' _ ≫ K' ◁ homSpaceCylinder (mapSpaceMap R a b) ≫ family q G' t) :
    mapSpaceMap R a b ≫ ψ.hom = φ.hom ≫ mapOver.precomp i hj _ := by
  refine sectionArrows.mapOver_hom_ext ?_
  have h₁ : Δ[1] ◁ (i ▷ (sectionsAt q G t : SSet.{u}).mapSpace a b) ≫ intervalInward K _ =
      intervalInward K' _ ≫ i ▷ _ := rfl
  rw [hψ, MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, sectionArrows.arrow_comp, hφ, reassoc_of% h₁,
    ← whisker_exchange_assoc, ← hR, homSpaceCylinder_mapSpaceMap,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end sectionsAt

/-- The family of restricted sections at a vertex is the restricted family. -/
theorem whiskerLeft_fibreMap_restrict_family (q : E ⟶ B) (g : L ⊗ T ⟶ B) (j : K ⟶ L)
    (t : T _⦋0⦌) :
    K ◁ fibreMap (coCartesianSectionsRestrict q g j) (coCartesianSectionsRestrict_proj q g j) t ≫
        sectionsAt.family q (j ▷ T ≫ g) t = j ▷ _ ≫ sectionsAt.family q g t := by
  rw [sectionsAt.family, sectionsAt.family, ← MonoidalCategory.whiskerLeft_comp_assoc, fibreMap,
    Subcomplex.lift_ι, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]
  refine congrArg (_ ◁ _ ≫ ·) ?_
  refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_
  have h := uncurry_comp_coCartesianSectionsRestrict (q := q) (g := g) j (𝟙 _)
  simpa only [Category.id_comp, sectionFamily] using h

/-- Restriction of coCartesian sections is a homotopy equivalence on the mapping space from `a`
to `b` as soon as it is one on the sections of the arrows between their values. -/
theorem isHomotopyEquivalence_mapSpaceMap_fibreMap_coCartesianSectionsRestrict {j : K ⟶ L}
    (g : L ⊗ T ⟶ B) (t : T _⦋0⦌) (a b : (sectionsAt q g t : SSet.{u}) _⦋0⦌)
    (hj : IsHomotopyEquivalence (mapOver.restrict j
      (sectionArrows.proj q (sectionsAt.value q g t a) (sectionsAt.value q g t b)))) :
    IsHomotopyEquivalence (mapSpaceMap (fibreMap (coCartesianSectionsRestrict q g j)
      (coCartesianSectionsRestrict_proj q g j) t) a b) := by
  have hR := whiskerLeft_fibreMap_restrict_family q g j t
  obtain ⟨φ, hφ⟩ := sectionsAt.exists_mapSpaceIso (a := a) (b := b) (𝟙 L) _ _
    (Category.id_comp (sectionsAt.value q g t a)).symm
    (Category.id_comp (sectionsAt.value q g t b)).symm
  obtain ⟨ψ, hψ⟩ := sectionsAt.exists_mapSpaceIso j _ _
    (sectionsAt.value_app_of_whiskerLeft_family hR a)
    (sectionsAt.value_app_of_whiskerLeft_family hR b)
  have h := sectionsAt.mapSpaceMap_comp_hom hR φ
    (by simpa only [Category.id_comp] using hφ (𝟙 _)) ψ (hψ _)
  exact hj.of_arrow_iso φ.symm ψ.symm (by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, φ.inv_hom_id_assoc])

/-- **Restriction of coCartesian sections is fully faithful** as soon as restriction is a homotopy
equivalence on the sections of every left fibration. -/
theorem isFullyFaithful_fibreMap_coCartesianSectionsRestrict (hq : IsCoCartesianFibration q)
    {j : K ⟶ L}
    (hj : ∀ {X : SSet.{u}} (p : X ⟶ L), SSet.leftFibrations p →
      IsHomotopyEquivalence (mapOver.restrict j p))
    (g : L ⊗ T ⟶ B) (t : T _⦋0⦌) :
    IsFullyFaithful (fibreMap (coCartesianSectionsRestrict q g j)
      (coCartesianSectionsRestrict_proj q g j) t) := by
  have : InnerFibration (coCartesianSectionsProj q g) := innerFibration_familiesProj hq.1
  have : InnerFibration (coCartesianSectionsProj q (j ▷ T ≫ g)) := innerFibration_familiesProj hq.1
  exact isFullyFaithful_iff.2 fun a b =>
    isHomotopyEquivalence_mapSpaceMap_fibreMap_coCartesianSectionsRestrict g t a b <|
      hj _ (sectionArrows.leftFibrations_proj hq
      ((sectionsAt.value_comp a).trans (sectionsAt.value_comp b).symm)
      (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b))

/-- Restriction of coCartesian sections along a right cofinal map is fully faithful. -/
theorem IsRightCofinal.isFullyFaithful_fibreMap_coCartesianSectionsRestrict
    (hq : IsCoCartesianFibration q) {j : K ⟶ L} (hj : IsRightCofinal j) (g : L ⊗ T ⟶ B)
    (t : T _⦋0⦌) :
    IsFullyFaithful (fibreMap (coCartesianSectionsRestrict q g j)
      (coCartesianSectionsRestrict_proj q g j) t) :=
  InfinityCat.isFullyFaithful_fibreMap_coCartesianSectionsRestrict hq
    (fun _ hp => hj.isHomotopyEquivalence_restrict hp) g t

end InfinityCat
