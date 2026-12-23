/-
Objects that are read in a theory of bends through a diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadComplexes

/-!
# Objects read through a diagram

An object is read through a diagram in a based manifold when it is a subobject of the object of the
pair of handlebodies of the diagram, on every surface of a model of a theory of bends on which the
diagram is read. The same then holds on all based surfaces. A map between two such objects belongs
to a diffeomorphism of the manifold, or to a stabilisation, when it does in the theory of bends.

## Main definitions

* `FurtherProofs.IntegralNaturality.DiagramReading`: an object, read through a diagram;
* `FurtherProofs.IntegralNaturality.DiagramReading.homAll`: the reading on every based surface;
* `FurtherProofs.IntegralNaturality.DiagramReading.IsAlong`: maps of diffeomorphisms;
* `FurtherProofs.IntegralNaturality.DiagramReading.IsStabilisation`: maps of stabilisations.

## Main results

* `FurtherProofs.IntegralNaturality.DiagramReading.IsAlong.comp_homAll`: maps of diffeomorphisms
  on all based surfaces;
* `FurtherProofs.IntegralNaturality.DiagramReading.IsStabilisation.comp_homAll`: stabilisations
  are bends on all based surfaces.
-/

noncomputable section

open CategoryTheory Set Metric Canon FloerAnalysis HeegaardFloer
open FurtherProofs.FloerNaturality FurtherProofs.FloerNaturality.BasedSurface
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.IntegralNaturality

variable {C : Type u} [Category.{v} C] {X : BasedThreeManifold} {s s' : X.SpinClass}
  {M : ModelTheory bodyPairs C} {D D' : AnalyticDiagram X.orientation} {A A' : C}

/-- The object `A` is a subobject of that of the pair of handlebodies of the diagram `D`, on the
surfaces of a model. -/
structure DiagramReading (M : ModelTheory bodyPairs C) (s : X.SpinClass)
    (D : AnalyticDiagram X.orientation) (A : C) where
  /-- The object in that of the pair of the diagram. -/
  hom {g : ℕ} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : BodyPair (M.surface g)}
    (h : IsDiagramPair s D d P) : A ⟶ M.obj P
  mono_hom {g : ℕ} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P : BodyPair (M.surface g)}
    (h : IsDiagramPair s D d P) : Mono (hom h)
  hom_map {g : ℕ} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g} {P P' : BodyPair (M.surface g)}
    (e : Diffeo (M.surface g) (M.surface g)) (h : IsDiagramPair s D d P)
    (hP : BodyPair.move e P = P') (h' : IsDiagramPair s D (d.trans e.toDiffeomorph) P') :
    hom h ≫ (M.map e hP).hom = hom h'

namespace DiagramReading

variable (R : DiagramReading M s D A) (R' : DiagramReading M s' D' A') {F F' : BasedSurface}

/-- Diffeomorphisms between models. -/
theorem hom_mapModels {g g' : ℕ} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {P : BodyPair (M.surface g)} {P' : BodyPair (M.surface g')}
    (e : Diffeo (M.surface g) (M.surface g')) (h : IsDiagramPair s D d P)
    (hP : BodyPair.move e P = P') (h' : IsDiagramPair s D (d.trans e.toDiffeomorph) P') :
    R.hom h ≫ (M.mapModels e hP).hom = R.hom h' := by
  obtain rfl := M.eq_of_diffeo e
  exact R.hom_map e h hP h'

/-- The object in that of the pair of the diagram, on any based surface. -/
def homAll {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F} (h : IsDiagramPair s D d P) :
    A ⟶ M.toBendTheory.obj P :=
  R.hom (h.map (M.chart F))

variable {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {P : BodyPair F}

/-- The object is a subobject. -/
theorem mono_homAll (h : IsDiagramPair s D d P) : Mono (R.homAll h) :=
  R.mono_hom _

/-- Readings on a model, in the reading of the theory. -/
theorem homAll_read {g : ℕ} (e : Diffeo F (M.surface g)) (h : IsDiagramPair s D d P)
    {Q : BodyPair (M.surface g)} (hQ : BodyPair.move e P = Q)
    (h' : IsDiagramPair s D (d.trans e.toDiffeomorph) Q) :
    R.homAll h ≫ (M.read e hQ).hom = R.hom h' := by
  have e' : (d.trans (M.chart F).toDiffeomorph).trans
      ((M.chart F).symm.trans e).toDiffeomorph = d.trans e.toDiffeomorph :=
    Diffeomorph.ext fun x => congrArg e ((M.chart F).toDiffeomorph.symm_apply_apply (d x))
  exact (R.hom_mapModels _ (h.map (M.chart F)) _ (e' ▸ h')).trans (by simp only [e'])

/-- Diffeomorphisms of the surface. -/
theorem homAll_map (e : Diffeo F F') (h : IsDiagramPair s D d P) {P' : BodyPair F'}
    (hP : BodyPair.move e P = P') (h' : IsDiagramPair s D (d.trans e.toDiffeomorph) P') :
    R.homAll h ≫ (M.toBendTheory.map e hP).hom = R.homAll h' :=
  R.homAll_read (e.trans (M.chart F')) h
    ((bodyPairs.move_trans e (M.chart F') P).trans (congrArg (BodyPair.move (M.chart F')) hP))
    (h'.map (M.chart F'))

/-- The map `m` belongs to the self-map `δ` of the manifold: when the diagrams are read on one
surface so that `δ` is the identity there, it is compatible with the readings. -/
def IsAlong (δ : X.carrier → X.carrier) (m : A ⟶ A') : Prop :=
  ∀ ⦃g : ℕ⦄ ⦃d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g⦄
    ⦃d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g⦄ ⦃P : BodyPair (M.surface g)⦄
    (h : IsDiagramPair s D d P) (h' : IsDiagramPair s' D' d' P),
    D'.inclusion ∘ d'.symm = δ ∘ D.inclusion ∘ d.symm → m ≫ R'.hom h' = R.hom h

variable {R R'}

/-- **Maps of diffeomorphisms** on any based surface. -/
theorem IsAlong.comp_homAll {δ : X.carrier → X.carrier} {m : A ⟶ A'} (hm : R.IsAlong R' δ m)
    (h : IsDiagramPair s D d P) (h' : IsDiagramPair s' D' d' P)
    (hd : D'.inclusion ∘ d'.symm = δ ∘ D.inclusion ∘ d.symm) : m ≫ R'.homAll h' = R.homAll h :=
  hm (h.map (M.chart F)) (h'.map (M.chart F)) (congrArg (· ∘ (M.chart F).symm) hd)

variable (R R') in
/-- The map `m` belongs to the stabilisation of the diagram with the datum `K`, placed by `h` in the
new diagram: on the surfaces of a model it is the isomorphism of the bend along the new circles. -/
def IsStabilisation {J : D.StructurePath} (K : StabilisationDatum D J) (ε : Ioo (0 : ℝ) (1 / 4))
    (h : K.ConnectedSum ε ≃ₜ D'.Surface) (m : A ⟶ A') : Prop :=
  ∀ ⦃g : ℕ⦄ ⦃d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g⦄
    ⦃d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface (g + 1)⦄ ⦃P : BodyPair (M.surface g)⦄
    (hd : IsDiagramPair s D d P) (hd' : IsDiagramPair s' D' d'
      (BodyPair.bend (M.cut g) (M.dual g) (BodyPair.move (M.base g) P))),
    (M.cut g).curve.range = d' '' (h '' (K.newPart ε '' range K.lowerCircle)) →
    (M.dual g).curve.range = d' '' (h '' (K.newPart ε '' range K.upperCircle)) →
    (∀ x ∉ K.chart.symm '' closedBall 0 1,
      M.base g (d x) = (M.cut g).cap.toFun (d' (h (K.oldPart ε x)))) →
    m ≫ R'.hom hd' = R.hom hd ≫ (M.bendIso P).hom

/-- **Stabilisations** are bends on any based surfaces. -/
theorem IsStabilisation.comp_homAll {J : D.StructurePath} {K : StabilisationDatum D J}
    {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface} {m : A ⟶ A'}
    (hm : R.IsStabilisation R' K ε h m) {d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
    (hd : IsDiagramPair s D d P) {L : Cut F'} {e : L.Dual} {β : Diffeo F L.base}
    (hd' : IsDiagramPair s' D' d' (BodyPair.bend L e (BodyPair.move β P)))
    (hL : L.curve.range = d' '' (h '' (K.newPart ε '' range K.lowerCircle)))
    (he : e.curve.range = d' '' (h '' (K.newPart ε '' range K.upperCircle)))
    (hβ : ∀ x ∉ K.chart.symm '' closedBall 0 1,
      β (d x) = L.cap.toFun (d' (h (K.oldPart ε x)))) :
    m ≫ R'.homAll hd' =
      R.homAll hd ≫ (M.toBendTheory.map β rfl).hom ≫ (M.toBendTheory.bendIso L e _).hom := by
  obtain ⟨g, f₁, h₁, hc⟩ := M.exists_isChart L e
  have h2 : BodyPair.move f₁ (BodyPair.bend L e (BodyPair.move β P)) = BodyPair.bend (M.cut g)
    (M.dual g) (BodyPair.move (M.base g) (BodyPair.move h₁ (BodyPair.move β P))) :=
    hc.move_bend rfl
  have h3 := h2 ▸ hd'.map f₁
  have h4 : ∀ {A : Set K.Torus}, (d'.trans f₁.toDiffeomorph) '' (h '' (K.newPart ε '' A)) =
      f₁ '' (d' '' (h '' (K.newPart ε '' A))) := image_comp f₁ d' _
  have h5 := hm ((hd.map β).map h₁) h3 (by rw [h4, ← hL, hc.induces.image_curve])
    (by rw [h4, ← he, hc.image_dual]) fun x hx => by
      have h6 : d' (h (K.oldPart ε x)) ∉ L.curve.range := by
        rw [hL]
        rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, e⟩
        exact oldPart_ne_newPart hx (.inl hy) (h.injective (d'.injective e)).symm
      exact (congrArg (h₁.trans (M.base g)) (hβ x hx)).trans (hc.induces.apply_toFun _ h6)
  have h6 := congrArg Iso.hom (hc.bendIso_read (P := BodyPair.move β P) rfl)
  have h7 := R.homAll_map β hd rfl (hd.map β)
  have h8 := R.homAll_read h₁ (hd.map β) rfl ((hd.map β).map h₁)
  have key : ∀ {A B C' D E F : C} {a : A ⟶ B} {m : B ⟶ C'} {r : C' ⟶ D} {b : D ⟶ E} {b' : C' ⟶ F}
      {r' : F ⟶ E}, b' ≫ r' = r ≫ b → ((a ≫ m) ≫ r) ≫ b = (a ≫ m ≫ b') ≫ r' := fun h => by
    simp only [Category.assoc, h]
  refine (cancel_mono (M.read f₁ h2).hom).1 ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (R'.homAll_read f₁ hd' h2 h3)).trans (h5.trans ?_)))
  rw [← h8, ← h7]
  exact key h6

end DiagramReading

end FurtherProofs.IntegralNaturality

end
