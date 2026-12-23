import Canon.Lemmas.LanglandsTheory.Grassmannian.GLTwoPoints
import Canon.Lemmas.LanglandsTheory.Grassmannian.GluedChain
import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc

/-!
# A sheared frame of bundles glued by the first cocharacter of `GL₂`

Trivial bundles of `GL₂` glued off a point of a curve by the first fundamental cocharacter at a
generator `ϖ` of the ideal of the point, with the unit frame sheared by the upper unitriangular
matrix with entry one.  Off the point the frame is not carried to a section of the second bundle
by the cocharacter at a generator followed by a point of the group on the disc: the shear would
have to become `1/ϖ` on the disc.

## Main results

* `LanglandsTheory.GLTwoPoints.shearedFrame_not_move`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsSpectral
  LanglandsTheory.Grassmannian
  HopfAlgebra.GLTwoBorelTorus
open scoped MonObj

namespace LanglandsTheory.GLTwoPoints

/-- The node around the point before the step. -/
abbrev beforeStep : ChainNode oneStep.{0} where
  support := Set.univ
  punctured := ∅
  inputs := ∅
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset := Set.empty_subset _
  mem_of_precedes _ _ _ hb := hb.elim

/-- The node around the point after the step. -/
abbrev afterStep : ChainNode oneStep.{0} where
  support := Set.univ
  punctured := ∅
  inputs := heckeInputs oneStep
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset := subset_rfl
  mem_of_precedes _ _ hab _ := (mem_heckeInputs_of_precedes hab).1

/-- The node off the point after the step. -/
abbrev offStep : ChainNode oneStep.{0} where
  support := Set.univ
  punctured := Set.univ
  inputs := heckeInputs oneStep
  isHecke := rfl
  punctured_subset := subset_rfl
  inputs_subset := subset_rfl
  mem_of_precedes := afterStep.mem_of_precedes

section Sections

variable {k : Type} [CommRing k] {Gr Y Y' : Over (Spec (CommRingCat.of k))} [GrpObj Gr]
  [Flat Gr.hom] [LocallyOfFinitePresentation Gr.hom]

omit [GrpObj Gr] [Flat Gr.hom] [LocallyOfFinitePresentation Gr.hom] in
/-- A section of a trivial bundle is its second coordinate over the identity. -/
theorem eq_lift_snd {s : Y ⟶ Y ⊗ Gr} (hs : s ≫ fst Y Gr = 𝟙 Y) : s = lift (𝟙 Y) (s ≫ snd Y Gr) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [hs]

/-- Sections that a translation carries into one another differ by it. -/
theorem mul_eq_of_translateMap {f : Y' ⟶ Y} {c d : Y' ⟶ Gr} {e : Y ⟶ Gr}
    (h : lift (𝟙 Y') d ≫ (translateMap f c).hom = f ≫ lift (𝟙 Y) e) : c * d = f ≫ e := by
  change lift (𝟙 Y') d ≫ lift (fst Y' Gr ≫ f) ((fst Y' Gr ≫ c) * snd Y' Gr) = _ at h
  have h := congrArg (· ≫ snd Y Gr) h
  simp [MonObj.comp_mul] at h
  exact h

end Sections

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [LocallyOfFinitePresentation (hopfGroup k (G k)).hom]

omit [LocallyOfFinitePresentation (hopfGroup k (G k)).hom] in
/-- The values of the cocharacter are natural. -/
theorem testHom_comp_firstPoint {R R' : CommAlgCat.{0} k} (φ : R ⟶ R') (v : (R : Type)ˣ) :
    testHom φ ≫ firstPoint v = firstPoint (Units.map (φ.hom : (R : Type) →* R') v) :=
  testHom_comp_liftPoint _ φ v

omit [LocallyOfFinitePresentation (hopfGroup k (G k)).hom] in
/-- The generators read on the discs: the restriction is injective, the generator is no unit on
the disc, and the two units off the point are its multiples. -/
theorem exists_multiple (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (ϖ : discRing (pointDisc k x).tuple)
    (hϖ : ∃ w : (PuncturedDiscData.functionsFunctor.obj (offDisc k x) : Type)ˣ,
      w.val = (toPuncturedAt (offDisc k x).tuple (offDisc k x).puncturedLabels).hom ϖ)
    (hgen : ∀ i, pointDiscIdeal (offDisc k x).tuple i = Ideal.span {ϖ})
    (h₁ : afterStep ≤ offStep) {ϖ' : discRing (offDisc k x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj (offDisc k x) : Type)ˣ}
    (hgen' : ∀ i, pointDiscIdeal (offDisc k x).tuple i = Ideal.span {ϖ'})
    (hv : v.val = (toPuncturedAt (offDisc k x).tuple (offDisc k x).puncturedLabels).hom ϖ') :
    ∃ ω ψ : (PuncturedDiscData.functionsFunctor.obj (pointDisc k x) : Type),
      Function.Injective (PuncturedDiscData.functionsFunctor.map (nodeHom k x h₁)).hom ∧
        ¬ IsUnit ω ∧
        (unitAt k x ϖ offStep).val =
          (PuncturedDiscData.functionsFunctor.map (nodeHom k x h₁)).hom ω ∧
        v.val = (PuncturedDiscData.functionsFunctor.map (nodeHom k x h₁)).hom (ω * ψ) := by
  have hone : (pointDisc k x).points.card = 1 := Finset.card_eq_one.2 ⟨x, Finset.ext fun q => by
    rw [Finset.mem_singleton, ChainNode.mem_pointsAt]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨(0 : Fin 1), trivial, h.symm⟩⟩⟩
  have hemp : (pointDisc k x).punctured = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi.elim
  let q : {p // p ∈ (pointDisc k x).points} :=
    ⟨x, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩⟩
  let j := PuncturedDiscData.functionsFunctor.map (nodeHom k x h₁)
  let ω := (toPuncturedAt (pointDisc k x).tuple (pointDisc k x).puncturedLabels).hom
  have hI : graphsFunctionsIdeal (pointDisc k x) = Ideal.span {ω ϖ} := by
    refine (congrArg (Ideal.map ω)
      ((pointDiscIdeal_eq_discKer_of_card hone q).symm.trans (hgen q))).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
  obtain ⟨-, hinj, -, -⟩ := coordinate_properties (f := nodeHom k x h₁) hemp rfl hI
  obtain ⟨π, hπ, -⟩ := exists_retraction_disc hemp hone
  have hnot : ¬ IsUnit (ω ϖ) := fun hu => by
    have h := hu.map π
    have h0 := (hπ (ω ϖ)).2 (hI ▸ Ideal.mem_span_singleton_self _)
    exact not_isUnit_zero (M₀ := k) (Eq.mp (congrArg IsUnit h0) h)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 ((hgen q).symm.trans (hgen' q) ▸
    Ideal.mem_span_singleton_self ϖ' : ϖ' ∈ Ideal.span {ϖ})
  have hj : ∀ r, (toPuncturedAt (offDisc k x).tuple (offDisc k x).puncturedLabels).hom r =
      j.hom (ω r) := fun r => (map_toPuncturedAt_eq (toOff k x) rfl r).symm.trans
    (congrArg (fun φ => φ.hom (ω r))
      (functionsMap_congr (f := toOff k x) (g := nodeHom k x h₁) rfl))
  have hT : (unitAt k x ϖ offStep).val = j.hom (ω ϖ) :=
    (unitAt_val k x ϖ (isUnit_valueAt k x ϖ hϖ subset_rfl)).trans
      ((map_toPuncturedAt_eq (fromPoint k x offStep) rfl ϖ).trans (hj ϖ))
  have hv' : v.val = j.hom (ω ϖ * ω y) :=
    hv.trans ((congrArg _ hy).trans ((hj _).trans (congrArg j.hom (map_mul ω ϖ y))))
  exact ⟨ω ϖ, ω y, hinj, hnot, hT, hv'⟩

/-- **The sheared frame is not moved to a section by the cocharacter and then a point on the
disc.** -/
theorem shearedFrame_not_move (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (ϖ : discRing (pointDisc k x).tuple)
    (hϖ : ∃ w : (PuncturedDiscData.functionsFunctor.obj (offDisc k x) : Type)ˣ,
      w.val = (toPuncturedAt (offDisc k x).tuple (offDisc k x).puncturedLabels).hom ϖ)
    (hgen : ∀ i, pointDiscIdeal (offDisc k x).tuple i = Ideal.span {ϖ})
    (h₀ : beforeStep ≤ offStep) (h₁ : afterStep ≤ offStep)
    {s : testScheme (PuncturedDiscData.functionsFunctor.obj (pointDisc k x)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (pointDisc k x)) ⊗ hopfGroup k (G k)}
    {F E : testScheme (PuncturedDiscData.functionsFunctor.obj (offDisc k x)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (offDisc k x)) ⊗ hopfGroup k (G k)}
    {a : testScheme (PuncturedDiscData.functionsFunctor.obj (pointDisc k x)) ⟶ hopfGroup k (G k)}
    {ϖ' : discRing (offDisc k x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj (offDisc k x) : Type)ˣ}
    (hs : s ≫ fst _ _ = 𝟙 _) (hF : F ≫ fst _ _ = 𝟙 _)
    (hF' : F ≫ (glueMap (fun w => firstPoint w) k x ϖ h₀).hom =
      functionsTestHom X (nodeHom k x h₁) ≫
        lift (lift (𝟙 _) 1) (shearPoint _) ≫ (SchemeTorsor.trivial (hopfGroup k (G k)) _).act)
    (hE : E ≫ fst _ _ = 𝟙 _)
    (hE' : E ≫ (glueMap (fun w => firstPoint w) k x ϖ h₁).hom =
      functionsTestHom X (nodeHom k x h₁) ≫ s)
    (hgen' : ∀ i, pointDiscIdeal (offDisc k x).tuple i = Ideal.span {ϖ'})
    (hv : v.val = (toPuncturedAt (offDisc k x).tuple (offDisc k x).puncturedLabels).hom ϖ') :
    lift (lift F (firstPoint v) ≫ (SchemeTorsor.trivial (hopfGroup k (G k)) _).act)
        (functionsTestHom X (nodeHom k x h₁) ≫ a) ≫
      (SchemeTorsor.trivial (hopfGroup k (G k)) _).act ≠ E := by
  intro e
  let T := valuePointAt (fun w => firstPoint w) k x ϖ offStep
  obtain ⟨ω, ψ, hinj, hnot, hT, hv'⟩ := exists_multiple x ϖ hϖ hgen h₁ hgen' hv
  rw [eq_lift_snd hs] at hE'
  rw [eq_lift_snd hF] at hF' e
  rw [eq_lift_snd hE] at hE' e
  have hF'' := hF'.trans (congrArg (functionsTestHom X (nodeHom k x h₁) ≫ ·)
    (lift_act 1 (shearPoint _)))
  have f₁ : T * (F ≫ snd _ _) = functionsTestHom X (nodeHom k x h₁) ≫ shearPoint _ := by
    have h := mul_eq_of_translateMap hF''
    rw [one_mul, show stepsAt offStep - stepsAt beforeStep = 1 by
      rw [stepsAt, stepsAt, if_pos ⟨rfl, rfl⟩, if_neg fun h => h.elim, sub_zero], zpow_one] at h
    exact h
  have f₂ : E ≫ snd _ _ = functionsTestHom X (nodeHom k x h₁) ≫ (s ≫ snd _ _) := by
    have h := mul_eq_of_translateMap hE'
    rw [show stepsAt offStep - stepsAt afterStep = 0 by
      rw [stepsAt, stepsAt, if_pos ⟨rfl, rfl⟩, sub_self], zpow_zero] at h
    exact (one_mul _).symm.trans h
  have f₃ := congrArg (· ≫ snd _ _)
    (((congrArg (fun z => lift z _ ≫ _) (lift_act _ _)).trans (lift_act _ _)).symm.trans e)
  simp only [lift_snd] at f₃
  refine not_mem_disc _ hinj hnot hT hv' a (s ≫ snd _ _) ?_
  rw [← f₁, ← f₂, ← f₃]
  simp only [mul_assoc]
  rfl

end LanglandsTheory.GLTwoPoints

end
