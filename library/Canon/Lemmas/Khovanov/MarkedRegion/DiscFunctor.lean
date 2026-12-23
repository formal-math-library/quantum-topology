/-
Decorated cobordisms over the disc, without the embedding.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.BijectiveMap
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Functor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordedCurve
import Canon.Lemmas.Khovanov.MarkedRegion.DiscIsotopy

/-!
# Forgetting the embedding over the disc

If the region is the closed unit disc, Wehrli's category of decorated cobordisms over the region is
equivalent to his category of abstract decorated cobordisms.

## Main results

* `Supplements.MarkedRegion.IsDisc.exists_isEquivalence`
-/

open Set Metric CategoryTheory ComparisonTheorems
open ComparisonTheorems.WehrliEmbedded (EmbeddedCobEll ForgetsEmbedding Records RecordsCurve
  exists_forgetsEmbedding_linear injective_exp_angles interior_solidCylinder smoothing)

noncomputable section

namespace Supplements.MarkedRegion

variable {R : MarkedRegion} {O O' O'' : R.Curve}

namespace Hom

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The linear function of morphisms with given values on decorated cobordisms that respect the
relations. -/
def lift (v : DecoratedCobordism O O' → V)
    (hv : ∀ x ∈ relations O O', Finsupp.linearCombination (ZMod 2) v x = 0) :
    Hom O O' →ₗ[ZMod 2] V :=
  Submodule.liftQ _ (Finsupp.linearCombination (ZMod 2) v) (Submodule.span_le.2 hv)

/-- The values on decorated cobordisms. -/
theorem lift_mk (v : DecoratedCobordism O O' → V)
    (hv : ∀ x ∈ relations O O', Finsupp.linearCombination (ZMod 2) v x = 0)
    (S : DecoratedCobordism O O') : lift v hv (mk S) = v S := by
  simp [lift, mk]

end Hom

namespace IsDisc

variable {P : Set ℂ}

/-- The balls in the cylinder over the disc are those in the solid cylinder. -/
theorem isBall_iff (h : R.IsDisc P) {e : ℂ × ℝ → ℂ × ℝ} :
    R.IsBall e ↔ WehrliEmbedded.IsBall e := by
  rw [MarkedRegion.IsBall, WehrliEmbedded.IsBall, h.carrier_eq,
    interior_closedBall _ one_ne_zero, interior_solidCylinder]

/-- The object of the category of curves in the disc that a curve is. -/
def obj (h : R.IsDisc P) (O : R.Curve) : EmbeddedCobEll P :=
  .of O.carrier (h.isSmoothing O)

/-- Decorated cobordisms over the disc as morphisms of the category of curves in the disc. -/
theorem exists_linearMap (h : R.IsDisc P) (O O' : R.Curve) :
    ∃ f : (h.obj O ⟶ h.obj O') →ₗ[ZMod 2] Hom O O',
      ∀ A, f (EmbeddedCobEll.homMk A) = Hom.mk (h.ofEmbedded A) := by
  obtain ⟨f, hf, -⟩ := EmbeddedCobEll.existsUnique_linearMap (O := h.obj O) (O' := h.obj O')
    (fun A => Hom.mk (h.ofEmbedded A))
    (fun A B hAB => Hom.mk_eq_of_isotopic (h.isotopic_ofEmbedded hAB))
    (fun e A he hA => Hom.mk_eq_zero (Or.inr ⟨e, h.isBall_iff.2 he,
      Or.inl ⟨h.ofEmbedded A, hA, rfl⟩⟩))
    (fun e A B p he hA hB hAB => sub_eq_zero.1 (Hom.mk_eq_zero (Or.inr ⟨e, h.isBall_iff.2 he,
      Or.inr (Or.inl ⟨h.ofEmbedded A, h.ofEmbedded B, p, hA, hB, hAB, rfl⟩)⟩)))
    (fun e A B C p q he hp hq hA hB hC hAB hAC => sub_eq_zero.1 (Hom.mk_eq_zero
      (Or.inr ⟨e, h.isBall_iff.2 he, Or.inr (Or.inr ⟨h.ofEmbedded A, h.ofEmbedded B, h.ofEmbedded C,
        p, q, hp, hq, hA, hB, hC, hAB, hAC, rfl⟩)⟩)))
  exact ⟨f, hf⟩

variable {k : ℕ} {p : Fin k → ℂ} {F : EmbeddedCobEll (range p) ⥤ KhovanovB.Wehrli.CobEll k}

/-- The values of a functor that forgets the embedding respect isotopy and the relations over the
disc. -/
theorem linearCombination_eq_zero (h : R.IsDisc (range p)) (hF : ForgetsEmbedding p F)
    [F.Linear (ZMod 2)] (x : DecoratedCobordism O O' →₀ ZMod 2) (hx : x ∈ relations O O') :
    Finsupp.linearCombination (ZMod 2)
      (fun A : DecoratedCobordism O O' => F.map (X := h.obj O) (Y := h.obj O')
        (EmbeddedCobEll.homMk (h.toEmbedded A))) x = 0 := by
  have := hF.1
  rcases hx with ⟨A, B, hAB, rfl⟩ | ⟨e, he, ⟨A, hA, rfl⟩ | ⟨A, B, p, hA, hB, hAB, rfl⟩ |
    ⟨A, B, C, p, q, hp, hq, hA, hB, hC, hAB, hAC, rfl⟩⟩ <;>
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  · obtain ⟨-, γ, hγ, hF⟩ := hF
    obtain ⟨C, hC, hA⟩ := hF (h.obj O) (h.obj O') (h.toEmbedded A)
    obtain ⟨D, hD, hB⟩ := hF (h.obj O) (h.obj O') (h.toEmbedded B)
    exact sub_eq_zero.2 (hA.trans ((congrArg KhovanovB.Wehrli.CobEll.homMk
      ((h.records_of_isotopic hAB hC).unique (hγ _) (hγ _) hD)).trans hB.symm))
  · rw [EmbeddedCobEll.homMk_eq_zero (O₁ := h.obj O) (O₂ := h.obj O') (X := h.toEmbedded A)
      (h.isBall_iff.1 he) hA, F.map_zero]
  · rw [EmbeddedCobEll.homMk_eq_of_sphere (O₁ := h.obj O) (O₂ := h.obj O') (X := h.toEmbedded A)
      (Y := h.toEmbedded B) (h.isBall_iff.1 he) hA hB hAB, sub_self]
  · rw [EmbeddedCobEll.homMk_eq_add (O₁ := h.obj O) (O₂ := h.obj O') (X := h.toEmbedded A)
      (Y := h.toEmbedded B) (Z := h.toEmbedded C) (h.isBall_iff.1 he) hp hq hA hB hC hAB hAC,
      F.map_add, sub_self]

/-- The functor `G` over the disc takes every curve and every decorated cobordism to its record: to
the smoothing with the same arcs and circles and to the dotted cobordism with the same boundary, the
same components, with their genera, and the same number of dots on each of them. -/
def TakesRecords (p : Fin k → ℂ) (G : CobEll R ⥤ KhovanovB.Wehrli.CobEll k)
    (γ : ∀ O, (smoothing (G.obj O)).Loop → Set ℂ) : Prop :=
  (∀ O, RecordsCurve p O.carrier (smoothing (G.obj O)) (γ O)) ∧
    ∀ (O O' : CobEll R) (S : DecoratedCobordism O O'),
      ∃ C, Records p (γ O) (γ O') S.surface S.dots C ∧
        G.map (Hom.mk S) = KhovanovB.Wehrli.CobEll.homMk C

/-- The functor over the disc that has the values of a functor that forgets the embedding. -/
def recordFunctor (h : R.IsDisc (range p)) (hF : ForgetsEmbedding p F) [F.Linear (ZMod 2)] :
    CobEll R ⥤ KhovanovB.Wehrli.CobEll k where
  obj O := F.obj (h.obj O)
  map {O O'} f := Hom.lift _ (h.linearCombination_eq_zero hF (O := O) (O' := O')) f
  map_id O := (Hom.lift_mk _ _ _).trans ((congrArg F.map
    (EmbeddedCobEll.homMk_id (h.obj O))).trans (F.map_id _))
  map_comp {O O' O''} f g := by
    show Hom.lift _ _ (Hom.comp f g) = _
    induction f using Hom.induction with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | mk A =>
      induction g using Hom.induction with
      | zero => simp
      | add g g' hg hg' => simp [hg, hg']
      | mk B =>
        rw [Hom.comp_mk, Hom.lift_mk, Hom.lift_mk, Hom.lift_mk, ← F.map_comp]
        exact congrArg F.map (EmbeddedCobEll.homMk_comp (O₁ := h.obj O) (O₂ := h.obj O')
          (O₃ := h.obj O'') (h.toEmbedded A) (h.toEmbedded B)).symm

/-- The values of the functor over the disc on decorated cobordisms. -/
theorem recordFunctor_map_mk (h : R.IsDisc (range p)) (hF : ForgetsEmbedding p F)
    [F.Linear (ZMod 2)] (S : DecoratedCobordism O O') :
    (h.recordFunctor hF).map (X := O) (Y := O') (Hom.mk S) =
      F.map (X := h.obj O) (Y := h.obj O') (EmbeddedCobEll.homMk (h.toEmbedded S)) :=
  Hom.lift_mk _ (h.linearCombination_eq_zero hF) S

/-- The functor over the disc is a bijection on morphisms if the given one is. -/
theorem bijective_map_recordFunctor (h : R.IsDisc (range p)) (hF : ForgetsEmbedding p F)
    [F.Linear (ZMod 2)] (hb : ∀ O O', Function.Bijective (F.map (X := O) (Y := O')))
    (O O' : CobEll R) : Function.Bijective ((h.recordFunctor hF).map (X := O) (Y := O')) := by
  obtain ⟨f, hf⟩ := h.exists_linearMap O O'
  have := hF.1
  let g := Hom.lift _ (h.linearCombination_eq_zero hF (O := O) (O' := O'))
  have hgf : g ∘ₗ f = F.mapLinearMap (ZMod 2) := EmbeddedCobEll.linearMap_ext fun A =>
    (congrArg g (hf A)).trans (Hom.lift_mk _ _ _)
  have hb : Function.Bijective (g ∘ f) := by
    rw [← LinearMap.coe_comp, hgf]
    exact hb _ _
  refine (Function.Bijective.of_comp_iff g ⟨hb.1.of_comp, fun a => ?_⟩).1 hb
  induction a using Hom.induction with
  | zero => exact ⟨0, map_zero f⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add f a b⟩
  | mk A => exact ⟨_, hf (h.toEmbedded A)⟩

/-- **Over the disc the embedding can be forgotten**: an equivalence from Wehrli's category of
decorated cobordisms over the disc to his category of abstract decorated cobordisms takes every
curve and every decorated cobordism to its record. -/
theorem exists_isEquivalence {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) (hp : p = fun i => Complex.exp (θ i * Complex.I))
    (h : R.IsDisc (range p)) :
    ∃ G : CobEll R ⥤ KhovanovB.Wehrli.CobEll k, G.Additive ∧ G.Linear (ZMod 2) ∧ G.IsEquivalence ∧
      ∃ γ, TakesRecords p G γ := by
  subst hp
  obtain ⟨hp, hinj, hside⟩ := injective_exp_angles hθ hθ'
  obtain ⟨F, hF, hL⟩ := exists_forgetsEmbedding_linear hinj hside
  have hb := h.bijective_map_recordFunctor hF fun O O' => hF.bijective_map_of_injective hinj O O'
  have := hF.essSurj hp hinj hside
  have hfull : (h.recordFunctor hF).Full := ⟨(hb _ _).2⟩
  have hfaithful : (h.recordFunctor hF).Faithful := ⟨fun h => (hb _ _).1 h⟩
  have hsurj : (h.recordFunctor hF).EssSurj := ⟨fun Y =>
    ⟨h.curve (F.objPreimage Y).isSmoothing_curve, ⟨F.objObjPreimageIso Y⟩⟩⟩
  obtain ⟨γ, hγ, hγ'⟩ := id hF.2
  refine ⟨h.recordFunctor hF, ⟨map_add _ _ _⟩, ⟨fun _ _ => map_smul _ _ _⟩, { },
    fun O => γ (h.obj O), fun O => hγ (h.obj O), fun O O' S => ?_⟩
  obtain ⟨C, hC, hS⟩ := hγ' (h.obj O) (h.obj O') (h.toEmbedded S)
  exact ⟨C, hC, (h.recordFunctor_map_mk hF S).trans hS⟩

end IsDisc

end Supplements.MarkedRegion

end
