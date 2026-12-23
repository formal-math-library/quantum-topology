import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.Extension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Plane
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Sum
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Wall.SumCollapse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.Removal

/-!
# The classes of degree two of a blow-up

A blow-up collapses onto the bordism and onto the plane.  Pulling back along the two collapses
identifies its classes of degree two with the classes of the bordism and the multiples of the
class dual to the line.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.leftMap`, `rightMap`: the two parts
  of a blow-up.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair`: the two collapses.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.exists_isCollapsePair`: they exist.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair.exists_eq_add_smul`:
  the classes.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair.eq_zero_of_add_smul_eq_zero`:
  uniqueness. -/

open scoped Manifold ContDiff Topology

open Set Function Metric Topology AlgebraicTopology BordismB FurtherProofs.DInvariant.BordismB
  Kirby Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
@[reducible] private def S2 : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable {A B : BordismB.ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- The bordism less the blown-up point in the blow-up. -/
def leftMap (h : IsBlowUp W W' i j₁ j₂) : C(↥({i 0}ᶜ : Set W.carrier), W'.carrier) :=
  ⟨fun x => j₁ x, (HandleCalculus.Wall.isNeck_of_sumData h).emb₁.continuous⟩

/-- The plane less `[0 : 0 : 1]` in the blow-up. -/
def rightMap (h : IsBlowUp W W' i j₁ j₂) : C(↥({origin}ᶜ : Set ProjectivePlane), W'.carrier) :=
  ⟨fun y => planeMap j₂ y, (HandleCalculus.Wall.isNeck_of_sumData h).emb₂.continuous.comp
    ((toPlane.symm.continuous.comp continuous_subtype_val).subtype_mk fun y =>
      toPlane_symm_ne y.2)⟩

/-- The maps `c₁` and `c₂` collapse a blow-up onto the bordism and onto the plane: they invert
the two parts outside balls of radius two and send the other part into the ball. -/
structure IsCollapsePair (h : IsBlowUp W W' i j₁ j₂) (c₁ : C(W'.carrier, W.carrier))
    (c₂ : C(W'.carrier, ProjectivePlane)) : Prop where
  mapsTo_ball : ∀ y, y ≠ origin → c₁ (planeMap j₂ y) ∈ range i
  mapsTo_affine : ∀ x, x ≠ i 0 → c₂ (j₁ x) ∈ affine 2
  left_inv : ∀ x, x ∉ i '' closedBall 0 2 → c₁ (j₁ x) = x
  right_inv : ∀ y, y ∉ chartInv 2 '' closedBall 0 2 → c₂ (planeMap j₂ y) = y
  unique : ∀ z, c₁ z ∉ i '' closedBall 0 2 → z = j₁ (c₁ z)
  unique_right : ∀ z, c₂ z ∉ chartInv 2 '' closedBall 0 2 → z = planeMap j₂ (c₂ z)
  homotopic : (c₁.comp (leftMap h)).Homotopic (subsetInclusion {i 0}ᶜ)
  homotopic_right : (c₂.comp (rightMap h)).Homotopic (subsetInclusion {origin}ᶜ)

/-- **The collapses exist.** -/
theorem exists_isCollapsePair (h : IsBlowUp W W' i j₁ j₂) :
    ∃ c₁ c₂, IsCollapsePair h c₁ c₂ := by
  have hn := HandleCalculus.Wall.isNeck_of_sumData h
  obtain ⟨c₁, F, hF1, hF0, hr, -, hl, hu⟩ := hn.exists_collapse
  obtain ⟨c, G, hG1, hG0, hr', -, hl', hu'⟩ := hn.symm.exists_collapse
  let c₂ : C(W'.carrier, ProjectivePlane) := (ContinuousMap.mk _ toPlane.continuous).comp c
  have hball : ∀ {y : ProjectivePlane} {r : ℝ}, y ∉ chartInv 2 '' closedBall 0 r →
      toPlane.symm y ∉ planeBall '' closedBall 0 r := fun hy ⟨v, hv, e⟩ =>
    hy ⟨v, hv, toPlane.symm.injective e⟩
  refine ⟨c₁, c₂, fun y hy => hr _ (toPlane_symm_ne hy), fun x hx => ?_, hl, fun y hy => ?_, hu,
    fun z hz => ?_, ⟨⟨F, fun x => ?_, fun x => hF1 x⟩⟩, ⟨⟨?_, fun y => ?_, fun y => ?_⟩⟩⟩
  · obtain ⟨v, hv⟩ := hr' x hx
    show toPlane (c (j₁ x)) ∈ affine 2
    rw [← hv]
    simp only [planeBall, comp_apply, Diffeomorph.apply_symm_apply]
    exact chartInv_mem_affine 2 v
  · show toPlane (c (planeMap j₂ y)) = y
    rw [show planeMap j₂ y = j₂ (toPlane.symm y) from rfl, hl' _ (hball hy),
      Diffeomorph.apply_symm_apply]
  · have hz' : c z ∉ planeBall '' closedBall 0 2 := fun ⟨v, hv, e⟩ => hz ⟨v, hv, by
      show chartInv 2 v = toPlane (c z)
      rw [← e]
      simp [planeBall]⟩
    show z = j₂ (toPlane.symm (toPlane (c z)))
    rw [Diffeomorph.symm_apply_apply, ← hu' z hz']
  · exact hF0 x
  · exact ⟨fun p => toPlane (G (p.1, ⟨toPlane.symm p.2.1, toPlane_symm_ne p.2.2⟩)),
      toPlane.continuous.comp (G.continuous.comp (continuous_fst.prodMk
        ((toPlane.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
          _)))⟩
  · exact congrArg toPlane (hG0 ⟨_, toPlane_symm_ne y.2⟩)
  · show toPlane (G (1, _)) = (y : ProjectivePlane)
    rw [hG1]
    exact Diffeomorph.apply_symm_apply _ _

/-- A class of the plane less `[0 : 0 : 1]` is zero when its restriction to the line is. -/
theorem injective_map_infinityLine (R : Type) [CommRing R] :
    Injective (singularCohomologyB.map R R 2 infinityLine) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have e := singularCohomologyB.map_apply_eq_of_homotopic (R := R) 2
    homotopic_infinityLine_sphereProj c
  rw [← singularCohomologyB.map_map, hc, map_zero] at e
  exact (LinearMap.congr_fun (singularCohomologyB.map_id R R 2) c).symm.trans e.symm

namespace IsCollapsePair

variable {h : IsBlowUp W W' i j₁ j₂} {c₁ : C(W'.carrier, W.carrier)}
  {c₂ : C(W'.carrier, ProjectivePlane)} {R : Type} [CommRing R]

/-- On the bordism less the point the first collapse is the inclusion. -/
theorem map_left (hc : IsCollapsePair h c₁ c₂) (y : singularCohomologyB R W.carrier R 2) :
    singularCohomologyB.map R R 2 (leftMap h) (singularCohomologyB.map R R 2 c₁ y) =
      singularCohomologyB.map R R 2 (subsetInclusion {i 0}ᶜ) y := by
  rw [singularCohomologyB.map_map]
  exact singularCohomologyB.map_apply_eq_of_homotopic (R := R) 2 hc.homotopic y

/-- On the plane less the point the second collapse is the inclusion. -/
theorem map_right (hc : IsCollapsePair h c₁ c₂)
    (y : singularCohomologyB R ProjectivePlane R 2) :
    singularCohomologyB.map R R 2 (rightMap h) (singularCohomologyB.map R R 2 c₂ y) =
      singularCohomologyB.map R R 2 (subsetInclusion {origin}ᶜ) y := by
  rw [singularCohomologyB.map_map]
  exact singularCohomologyB.map_apply_eq_of_homotopic (R := R) 2 hc.homotopic_right y

/-- On the bordism less the point the second collapse is zero. -/
theorem map_left_collapse (hc : IsCollapsePair h c₁ c₂)
    (y : singularCohomologyB R ProjectivePlane R 2) :
    singularCohomologyB.map R R 2 (leftMap h) (singularCohomologyB.map R R 2 c₂ y) = 0 := by
  have : ContractibleSpace (affine 2) := ((chart 2).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ R4)).contractibleSpace
  have := subsingleton_singularCohomology_of_contractibleSpace R (affine 2) R (n := 2) two_ne_zero
  let f : C(↥({i 0}ᶜ : Set W.carrier), affine 2) :=
    ⟨fun x => ⟨c₂ (j₁ x), hc.mapsTo_affine x x.2⟩,
      (c₂.comp (leftMap h)).continuous.subtype_mk _⟩
  rw [singularCohomologyB.map_map,
    show c₂.comp (leftMap h) = (subsetInclusion (affine 2)).comp f from rfl,
    ← singularCohomologyB.map_map,
    Subsingleton.elim (singularCohomologyB.map R R 2 (subsetInclusion (affine 2)) y) 0, map_zero]

/-- On the plane less the point the first collapse is zero. -/
theorem map_right_collapse (hc : IsCollapsePair h c₁ c₂)
    (y : singularCohomologyB R W.carrier R 2) :
    singularCohomologyB.map R R 2 (rightMap h) (singularCohomologyB.map R R 2 c₁ y) = 0 := by
  have : ContractibleSpace (range i) :=
    (HandleCalculus.Wall.isNeck_of_sumData h).left.isEmbedding.toHomeomorph.symm.contractibleSpace
  have := subsingleton_singularCohomology_of_contractibleSpace R (range i) R (n := 2) two_ne_zero
  let f : C(↥({origin}ᶜ : Set ProjectivePlane), range i) :=
    ⟨fun x => ⟨c₁ (planeMap j₂ x), hc.mapsTo_ball x x.2⟩,
      (c₁.comp (rightMap h)).continuous.subtype_mk _⟩
  rw [singularCohomologyB.map_map,
    show c₁.comp (rightMap h) = (subsetInclusion (range i)).comp f from rfl,
    ← singularCohomologyB.map_map,
    Subsingleton.elim (singularCohomologyB.map R R 2 (subsetInclusion (range i)) y) 0, map_zero]

end IsCollapsePair

variable {R : Type} [CommRing R]

/-- A class of a blow-up is zero when it is zero on both parts. -/
theorem eq_zero_of_map_eq_zero (h : IsBlowUp W W' i j₁ j₂)
    (x : singularCohomologyB R W'.carrier R 2)
    (hl : singularCohomologyB.map R R 2 (leftMap h) x = 0)
    (hr : singularCohomologyB.map R R 2 (rightMap h) x = 0) : x = 0 := by
  have hn := HandleCalculus.Wall.isNeck_of_sumData h
  have hel : IsOpenEmbedding (leftMap h) := hn.emb₁
  have her : IsOpenEmbedding (rightMap h) := hn.emb₂.comp
    (IsOpenEmbedding.of_comp
      (fun y : ↥({origin}ᶜ : Set ProjectivePlane) =>
        (⟨toPlane.symm y, toPlane_symm_ne y.2⟩ : ↥({planeBall 0}ᶜ : Set reversedPlane.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (toPlane.symm.toHomeomorph.isOpenEmbedding.comp
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal))
  have hrestr : ∀ {X : Type} [TopologicalSpace X] (f : C(X, W'.carrier)) (hf : IsOpenEmbedding f),
      singularCohomologyB.map R R 2 f x = 0 →
        singularCohomologyB.map R R 2 (subsetInclusion (range f)) x = 0 := fun f hf he => by
    let e := hf.isEmbedding.toHomeomorph
    rw [show subsetInclusion (range f) = f.comp (e.symm : C(range f, _)) from
      ContinuousMap.ext fun p => (congrArg Subtype.val (e.apply_symm_apply p)).symm,
      ← singularCohomologyB.map_map, he, map_zero]
  have hne : ∀ v : R4, v ≠ 0 → i v ≠ i 0 := fun v hv e => hv (h.left_inj e)
  let g : C(↥({0}ᶜ : Set R4), ↥(range (leftMap h) ∩ range (rightMap h))) :=
    ⟨fun v => ⟨leftMap h ⟨i v, hne v v.2⟩, ⟨_, rfl⟩,
      ⟨⟨chartInv 2 (EuclideanGeometry.inversion 0 1 (v : R4)), fun e => v.2
        ((EuclideanGeometry.inversion_eq_center one_ne_zero).1
          (LeftInverse.injective (chartFun_chartInv 2) e))⟩, (h.glue v v.2).symm⟩⟩,
      ((leftMap h).continuous.comp ((hn.left.continuous.comp
        continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have hg : IsEmbedding g := .of_comp g.continuous continuous_subtype_val
    (hel.isEmbedding.comp (.of_comp
      ((hn.left.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
      (hn.left.isEmbedding.comp IsEmbedding.subtypeVal)))
  have hgs : Surjective g := by
    rintro ⟨_, ⟨x₁, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨v, hv, hxv, -⟩ := h.exists_of_eq x₁.2 (toPlane_symm_ne y.2) hy.symm
    exact ⟨⟨v, hv⟩, Subtype.ext (congrArg (leftMap h) (Subtype.ext hxv.symm))⟩
  have := subsingleton_cohomology_one_puncturedSpace R
  have : Subsingleton (singularCohomologyB R ↥(range (leftMap h) ∩ range (rightMap h)) R 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv R R 1
      (hg.toHomeomorphOfSurjective hgs).toHomotopyEquiv).toEquiv.subsingleton
  refine singularCohomologyB.eq_zero_of_openCover hel.isOpen_range her.isOpen_range ?_
    (fun _ => ⟨0, 0, Subsingleton.elim _ _⟩) x (hrestr _ hel hl) (hrestr _ her hr)
  refine eq_univ_of_forall fun p => ?_
  rcases h.cover.ge (mem_univ p) with ⟨x₁, hx₁, e⟩ | ⟨y, hy, e⟩
  · exact Or.inl ⟨⟨x₁, hx₁⟩, e⟩
  · refine Or.inr ⟨⟨toPlane y, fun e' => hy ?_⟩, ?_⟩
    · rw [mem_singleton_iff, planeBall_zero, ← show toPlane y = origin from e',
        Diffeomorph.symm_apply_apply]
    · show j₂ (toPlane.symm (toPlane y)) = p
      rw [Diffeomorph.symm_apply_apply, e]

namespace IsCollapsePair

variable {h : IsBlowUp W W' i j₁ j₂} {c₁ : C(W'.carrier, W.carrier)}
  {c₂ : C(W'.carrier, ProjectivePlane)}

/-- **The classes of a blow-up**: every class is the sum of a class of the bordism and of a
multiple of a class `α` of the plane whose restriction to the line generates. -/
theorem exists_eq_add_smul (hc : IsCollapsePair h c₁ c₂) (hi : W.IsBall i)
    {α : singularCohomologyB R ProjectivePlane R 2}
    (hα : ∀ b : singularCohomologyB R S2 R 2,
      ∃ k : R, b = k • singularCohomologyB.map R R 2 infLine α)
    (x : singularCohomologyB R W'.carrier R 2) :
    ∃ (y : singularCohomologyB R W.carrier R 2) (k : R),
      x = singularCohomologyB.map R R 2 c₁ y + k • singularCohomologyB.map R R 2 c₂ α := by
  classical
  have hsurj := FloerAnalysis.surjective_restrict_compl_finset (R := R) ({i 0} : Finset W.carrier)
    fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hi.isInteriorPoint 0
  rw [Finset.coe_singleton] at hsurj
  obtain ⟨y, hy⟩ := hsurj (singularCohomologyB.map R R 2 (leftMap h) x)
  obtain ⟨k, hk⟩ := hα (singularCohomologyB.map R R 2 infinityLine
    (singularCohomologyB.map R R 2 (rightMap h) x))
  refine ⟨y, k, sub_eq_zero.1 (eq_zero_of_map_eq_zero h _ ?_ ?_)⟩
  · rw [map_sub, map_add, map_smul, hc.map_left, hc.map_left_collapse, smul_zero, add_zero, hy,
      sub_self]
  · refine injective_map_infinityLine R ?_
    rw [map_sub, map_add, map_smul, hc.map_right_collapse, hc.map_right, zero_add, map_sub,
      map_smul, hk, singularCohomologyB.map_map 2 (subsetInclusion _) infinityLine, map_zero]
    exact sub_self _

/-- The class of the bordism and the multiple are unique. -/
theorem eq_zero_of_add_smul_eq_zero (hc : IsCollapsePair h c₁ c₂)
    {α : singularCohomologyB R ProjectivePlane R 2}
    {y : singularCohomologyB R W.carrier R 2} {k : R}
    (hyk : singularCohomologyB.map R R 2 c₁ y + k • singularCohomologyB.map R R 2 c₂ α = 0) :
    y = 0 ∧ k • singularCohomologyB.map R R 2 infLine α = 0 := by
  have hl := congrArg (singularCohomologyB.map R R 2 (leftMap h)) hyk
  have hr := congrArg (singularCohomologyB.map R R 2 (rightMap h)) hyk
  rw [map_add, map_smul, hc.map_left, hc.map_left_collapse, smul_zero, add_zero, map_zero] at hl
  rw [map_add, map_smul, hc.map_right_collapse, hc.map_right, zero_add, map_zero] at hr
  refine ⟨FloerAnalysis.injective_restrict_compl_finite (R := R) (finite_singleton (i 0))
    (hl.trans (map_zero _).symm), ?_⟩
  have := congrArg (singularCohomologyB.map R R 2 infinityLine) hr
  rw [map_smul, singularCohomologyB.map_map, map_zero] at this
  exact this

end IsCollapsePair

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
