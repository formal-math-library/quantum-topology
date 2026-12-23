import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# The de Rham prestack of a cut-out sub-prestack

Let `G : Z ⟶ W` be fully faithful into points over reduced algebras and let its images over
reduced algebras be, up to morphisms, a cut-out locus `S`.  Then `Z_dR` is equivalent at every
animated algebra to the part of `W_dR` over `S`.

## Main definitions

* `LanglandsTheory.Kashiwara.locusPoints S`: the points all whose reduced points under them lie in
  `S`, which form a sub-prestack.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.isPointwiseEquivalence_toLocus`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {Z W : ClassicalPrestack k}

/-- The points all whose images over reduced algebras lie in a set. -/
def locusPoints (S : Set W.obj) : ObjectProperty W.obj := fun a =>
  ∀ c, (a ⟶ c) → IsReduced (W.p.obj c) → c ∈ S

/-- They pass to targets of morphisms. -/
theorem locusPoints_of_hom {S : Set W.obj} {a b : W.obj} (φ : a ⟶ b) (h : locusPoints S a) :
    locusPoints S b := fun c ψ hc => h c (φ ≫ ψ) hc

namespace CutOut

variable {S O : Set W.obj} (h : CutOut W S O)

include h in
/-- On points over reduced algebras the sub-prestack is the locus. -/
theorem locusPoints_iff {a : W.obj} (ha : IsReduced (W.p.obj a)) : locusPoints S a ↔ a ∈ S :=
  ⟨fun h' => h' a (𝟙 a) ha, fun h' _ φ hc => h.mem_of_hom φ ha hc h'⟩

variable (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory)

/-- A point and its image over a change of algebra. -/
theorem exists_hom_map_lift {z : Z.obj} {c : W.obj} (ψ : G.obj z ⟶ c) :
    ∃ (z' : Z.obj) (χ : z ⟶ z') (θ : G.obj z' ⟶ c),
      W.p.IsHomLift (𝟙 (W.p.obj c)) θ ∧ G.map χ ≫ θ = ψ := by
  let f : Z.p.obj z ⟶ W.p.obj c := eqToHom (G.w_obj z).symm ≫ W.p.map ψ
  obtain ⟨z', χ, hχ⟩ := Z.exists_lift z f
  have hz' : Z.p.obj z' = W.p.obj c := IsHomLift.codomain_eq Z.p f χ
  have hχ' : Z.p.map χ = f ≫ eqToHom hz'.symm := by
    simpa using IsHomLift.fac' Z.p f χ
  have hG' := Functor.congr_hom G.w χ
  simp only [Functor.comp_map] at hG'
  let w : W.p.obj (G.obj z') ⟶ W.p.obj c := eqToHom ((G.w_obj z').trans hz')
  obtain ⟨θ, ⟨hθ, hθ'⟩, -⟩ := W.existsUnique_factor (G.map χ) ψ w (by
    simp [w, hG', hχ', f])
  exact ⟨z', χ, θ, IsHomLift.of_fac' W.p (𝟙 _) θ ((G.w_obj z').trans hz') rfl
    (by simp [hθ, w]), hθ'⟩

variable (hS : ∀ z, IsReduced (Z.p.obj z) → G.obj z ∈ S)

include h hS in
/-- The images of all points lie in the sub-prestack. -/
theorem locusPoints_obj (z : Z.obj) : locusPoints S (G.obj z) := fun c ψ hc => by
  obtain ⟨z', -, θ, hθ, -⟩ := exists_hom_map_lift G ψ
  have hb : W.p.obj (G.obj z') = W.p.obj c := IsHomLift.domain_eq W.p (𝟙 (W.p.obj c)) θ
  have hz : IsReduced (Z.p.obj z') := (G.w_obj z').symm.trans hb |>.symm ▸ hc
  exact h.mem_of_hom θ (hb.symm ▸ hc) hc (hS z' hz)

/-- The morphism to the sub-prestack. -/
abbrev toLocusPoints : Z.toBasedCategory ⥤ᵇ
    (restrictPoints W (locusPoints S) locusPoints_of_hom).toBasedCategory :=
  restrictPointsLift G (h.locusPoints_obj G hS)

variable (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))

include hff hcov in
/-- The morphism to the sub-prestack is an equivalence of points over reduced algebras. -/
theorem isEquivalence_inducedFunctor_toLocusPoints (R : CommAlgCat.{u} k) [IsReduced R] :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (h.toLocusPoints G hS) R)).IsEquivalence := by
  let P : ObjectProperty W.obj := locusPoints S
  let L := h.toLocusPoints G hS
  have hbij : ∀ (z z' : Z.p.Fiber R), Function.Bijective
      (G.map : (z.1 ⟶ z'.1) → (G.obj z.1 ⟶ G.obj z'.1)) := fun z z' =>
    hff _ _ (z'.2.symm ▸ inferInstance)
  refine { faithful := ⟨fun {z z'} f g hfg => ?_⟩, full := ⟨fun {z z'} φ => ?_⟩
           essSurj := ⟨fun b => ?_⟩ }
  · exact Functor.Fiber.hom_ext ((hbij z z').1 (congrArg (fun w => w.1.hom) hfg))
  · obtain ⟨χ, hχ⟩ := (hbij z z').2 φ.1.hom
    have hφ : (restrictPoints W P locusPoints_of_hom).p.IsHomLift (𝟙 R) φ.1 := φ.2
    have hL : L.map χ = φ.1 := P.hom_ext hχ
    have : Z.p.IsHomLift (𝟙 R) χ := by
      rw [← L.isHomLift_iff, hL]
      exact hφ
    exact ⟨⟨χ, this⟩, Functor.Fiber.hom_ext hL⟩
  · have hb : W.p.obj b.1.obj = R := b.2
    have hred : IsReduced (W.p.obj b.1.obj) := hb.symm ▸ inferInstance
    obtain ⟨z, ⟨ψ⟩⟩ := hcov b.1.obj ((h.locusPoints_iff hred).1 b.1.property) hred
    obtain ⟨z', -, θ, hθ, -⟩ := exists_hom_map_lift G ψ
    have hz' : Z.p.obj z' = R :=
      ((G.w_obj z').symm.trans (IsHomLift.domain_eq W.p (𝟙 (W.p.obj b.1.obj)) θ)).trans hb
    have hlift' : (restrictPoints W P locusPoints_of_hom).p.IsHomLift (𝟙 R)
        (P.homMk θ : L.obj z' ⟶ b.1) :=
      IsHomLift.of_fac' (restrictPoints W P locusPoints_of_hom).p (𝟙 R) _
        ((G.w_obj z').trans hz') hb (by
          show W.p.map θ = _
          rw [IsHomLift.fac' W.p (𝟙 (W.p.obj b.1.obj)) θ, Category.id_comp, Category.id_comp,
            eqToHom_trans]
          exact (eqToHom_trans _ _).symm)
    have := (restrictPoints W P locusPoints_of_hom).isStronglyCocartesian_of_isHomLift (𝟙 R)
      (P.homMk θ : L.obj z' ⟶ b.1)
    let θ' : L.obj z' ⟶ b.1 := P.homMk θ
    have hiso : IsIso θ' :=
      Functor.IsStronglyCocartesian.isIso_of_base_isIso
        (restrictPoints W P locusPoints_of_hom).p (𝟙 R) _
    have hinv := @IsHomLift.lift_id_inv_isIso _ _ _ _
      (restrictPoints W P locusPoints_of_hom).p R _ _ θ' hiso hlift'
    exact ⟨⟨z', hz'⟩, ⟨{ hom := ⟨θ', hlift'⟩
                         inv := ⟨@inv _ _ _ _ θ' hiso, hinv⟩
                         hom_inv_id := Functor.Fiber.hom_ext (@IsIso.hom_inv_id _ _ _ _ θ' hiso)
                         inv_hom_id := Functor.Fiber.hom_ext
                           (@IsIso.inv_hom_id _ _ _ _ θ' hiso) }⟩⟩

/-! ### The sub-prestack is the locus -/

/-- The de Rham prestack of the sub-prestack maps to the locus. -/
def restrictToLocus :
    deRham (restrictPoints W (locusPoints S) locusPoints_of_hom) ⟶
      Prestack.subprestack _ h.deRhamSet_closed :=
  ObjectProperty.homMk (Over.homMk
    (Subcomplex.lift (Prestack.Hom.points (deRhamMap (restrictPointsι W (locusPoints S)
      locusPoints_of_hom))) (InfinityCat.range_le_fullSubcomplex _ fun z =>
        (h.locusPoints_iff (isReduced_obj_deRhamPoints _)).1
          ((nerveEquiv ((deRhamPoints _).app _ z)).property)))
    (Prestack.Hom.points_proj (deRhamMap (restrictPointsι W (locusPoints S) locusPoints_of_hom))))

/-- On points it is bijective. -/
theorem isIso_points_restrictToLocus : IsIso (Prestack.Hom.points h.restrictToLocus) := by
  let ι := restrictPointsι W (locusPoints S) locusPoints_of_hom
  have sq := isPullback_deRhamPoints ι
  have : Mono (Prestack.Hom.points (deRhamMap ι)) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1}) sq
      (mono_pointsMap_restrictPointsι (X := W) (P := locusPoints S) (hP := locusPoints_of_hom))
  suffices ∀ n, IsIso ((Prestack.Hom.points h.restrictToLocus).app n) from
    NatIso.isIso_of_isIso_app _
  intro n
  refine (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun x => ?_⟩
  · exact (CategoryTheory.mono_iff_injective _).1
      (inferInstance : Mono ((Prestack.Hom.points (deRhamMap ι)).app n)) (congrArg Subtype.val hxy)
  · obtain ⟨w, hw⟩ : (deRhamPoints W).app n x.1 ∈ (Subcomplex.range (pointsMap ι)).obj n := by
      refine (range_pointsMap_restrictPointsι (X := W) (P := locusPoints S)
        (hP := locusPoints_of_hom)).ge n fun v => ?_
      have hx : nerveEquiv ((deRhamPoints W).app _ ((deRham W).points.map v.op x.1)) ∈ S := x.2 v
      have e : W.points.map v.op ((deRhamPoints W).app n x.1) =
          (deRhamPoints W).app _ ((deRham W).points.map v.op x.1) :=
        (NatTrans.naturality_apply (deRhamPoints W) v.op x.1).symm
      show locusPoints S (nerveEquiv (W.points.map v.op ((deRhamPoints W).app n x.1)))
      rw [e]
      exact (h.locusPoints_iff (isReduced_obj_deRhamPoints _)).2 hx
    obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj n)) w x.1 hw
    exact ⟨z, Subtype.ext hz⟩

/-- The map of `Z_dR` to the locus. -/
def toLocus : deRham Z ⟶ Prestack.subprestack _ h.deRhamSet_closed :=
  deRhamMap (h.toLocusPoints G hS) ≫ h.restrictToLocus

/-- It factors the map of de Rham prestacks. -/
theorem toLocus_comp :
    h.toLocus G hS ≫ Prestack.subprestackMap _ h.deRhamSet_closed = deRhamMap G :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

include hff hcov in
/-- **`Z_dR` is the locus**, at every animated algebra. -/
theorem isPointwiseEquivalence_toLocus :
    Prestack.IsPointwiseEquivalence (h.toLocus G hS) := by
  refine Prestack.IsPointwiseEquivalence.comp
    (isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
      h.isEquivalence_inducedFunctor_toLocusPoints G hS hff hcov R) (fun A => ?_)
  have := h.isIso_points_restrictToLocus
  exact HigherCat.isWeakEquivalence_of_isIso _

end CutOut

end LanglandsTheory.Kashiwara
