/-
The Floer complexes of a based manifold, read on all surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiagramPairs

/-!
# Floer complexes on all surfaces

When the Floer complexes of a based manifold are read in a theory of bends over the models, the
complex of each vertex is also a subobject of the object of its pair of handlebodies on every other
surface on which the diagram is read. There the identifications over one side are identities, based
diffeomorphisms act by their restrictions and stabilisations are bends.

## Main definitions

* `FurtherProofs.FloerNaturality.ComplexReading.homAll`: the complex of a vertex in the object of
  its pair.

## Main results

* `FurtherProofs.FloerNaturality.ComplexReading.iso_homAll`: the identifications over one side;
* `FurtherProofs.FloerNaturality.ComplexReading.carry_homAll`: diffeomorphisms of the manifold;
* `FurtherProofs.FloerNaturality.ComplexReading.stabilisation_homAll`: stabilisations.
-/

noncomputable section

open CategoryTheory Set Metric Canon FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} (R : ComplexReading f s M)
  {F F' : BasedSurface} {n n' : FloerVertex X f s}

/-- Off the disc of the sum the old surface misses the new circles. -/
theorem oldPart_ne_newPart {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {x : D.Surface}
    (hx : x ∉ K.chart.symm '' closedBall 0 1) {y : K.Torus}
    (hy : y ∈ range K.lowerCircle ∪ range K.upperCircle) : K.oldPart ε x ≠ K.newPart ε y := by
  intro e
  have hx' : x ∈ (K.oldPart ε).source := by
    rw [(K.isPlumbing ε).1]
    exact fun h => hx (image_mono (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) h)
  obtain ⟨hxs, -, hlt, -⟩ := ((K.isPlumbing ε).2.2.2.2.2 x hx' y
    (FloerTheory.NaturalityStabilisation.mem_newPart_source hy)).1 e
  exact hx ⟨K.chart x, mem_closedBall_zero_iff.2 hlt.le, K.chart.left_inv hxs⟩

namespace ComplexReading

/-- Diffeomorphisms between models. -/
theorem hom_mapModels {g g' : ℕ} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {P : BodyPair (M.surface g)} {P' : BodyPair (M.surface g')}
    (e : Diffeo (M.surface g) (M.surface g')) (h : IsDiagramPair s n.diagram d P)
    (hP : BodyPair.move e P = P') (h' : IsDiagramPair s n.diagram (d.trans e.toDiffeomorph) P') :
    R.hom h ≫ (M.mapModels e hP).hom = R.hom h' := by
  obtain rfl := M.eq_of_diffeo e
  exact R.hom_map e h hP h'

/-- The complex of a vertex in the object of its pair, on any surface. -/
def homAll {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : IsDiagramPair s n.diagram d P) : vertexComplex n ⟶ M.toBendTheory.obj P :=
  R.hom (h.map (M.chart F))

variable {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}

/-- The complex of a vertex is a subobject. -/
theorem mono_homAll (h : IsDiagramPair s n.diagram d P) : Mono (R.homAll h) :=
  R.mono_hom _

/-- Readings on a model, in the reading of the theory. -/
theorem homAll_read {g : ℕ} (e : Diffeo F (M.surface g)) (h : IsDiagramPair s n.diagram d P)
    {Q : BodyPair (M.surface g)} (hQ : BodyPair.move e P = Q)
    (h' : IsDiagramPair s n.diagram (d.trans e.toDiffeomorph) Q) :
    R.homAll h ≫ (M.read e hQ).hom = R.hom h' := by
  have e' : (d.trans (M.chart F).toDiffeomorph).trans
      ((M.chart F).symm.trans e).toDiffeomorph = d.trans e.toDiffeomorph :=
    Diffeomorph.ext fun x => congrArg e ((M.chart F).toDiffeomorph.symm_apply_apply (d x))
  exact (R.hom_mapModels _ (h.map (M.chart F)) _ (e' ▸ h')).trans (by simp only [e'])

/-- Diffeomorphisms of the surface. -/
theorem homAll_map (e : Diffeo F F') (h : IsDiagramPair s n.diagram d P) {P' : BodyPair F'}
    (hP : BodyPair.move e P = P') (h' : IsDiagramPair s n.diagram (d.trans e.toDiffeomorph) P') :
    R.homAll h ≫ (M.toBendTheory.map e hP).hom = R.homAll h' :=
  R.homAll_read (e.trans (M.chart F')) h
    ((bodyPairs.move_trans e (M.chart F') P).trans (congrArg (BodyPair.move (M.chart F')) hP))
    (h'.map (M.chart F'))

variable (H : HasSurfaceSystem f s)

/-- **The identifications over one side** do not change the readings. -/
theorem iso_homAll (hside : n.side = n'.side) (h : IsDiagramPair s n.diagram d P)
    (h' : IsDiagramPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm) :
    (H.system.iso n n' hside).hom ≫ R.homAll h' = R.homAll h := by
  obtain ⟨m, φ, h₀, hφ, e⟩ := H.isChainSurfaceClass.exists_of_lowerBody_eq n n'
    (lowerBody_eq_of_side_eq hside)
  have e' : m = H.system.iso n n' hside :=
    H.isChainSurfaceClass.eq_iso_system H.eq_of_isSurfaceIso ⟨φ, h₀, hφ, e⟩ hside
  rw [← e', e]
  exact R.surface_hom hφ h₀ (h.map (M.chart F)) (h'.map (M.chart F))
    (congrArg (· ∘ (M.chart F).symm) hd)

/-- **Stabilisations** are bends. -/
theorem stabilisation_homAll {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
    {J' : n'.diagram.StructurePath} {h : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
    (hp : K.IsPlacedBy ε n'.diagram J' h) (hg : n'.diagram.genus = n.diagram.genus + 1)
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
    (hlong : IsLongNeck K ε s J') {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsStabilisationChainMap n n' K ε J' φ) (h₀ : _)
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (hd : IsDiagramPair s n.diagram d P)
    {L : Cut F'} {e : L.Dual} {β : Diffeo F L.base}
    (hd' : IsDiagramPair s n'.diagram d' (BodyPair.bend L e (BodyPair.move β P)))
    (hL : L.curve.range = d' '' (h '' (K.newPart ε '' range K.lowerCircle)))
    (he : e.curve.range = d' '' (h '' (K.newPart ε '' range K.upperCircle)))
    (hβ : ∀ x ∉ K.chart.symm '' closedBall 0 1,
      β (d x) = L.cap.toFun (d' (h (K.oldPart ε x)))) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫ R.homAll hd' =
      R.homAll hd ≫ (M.toBendTheory.map β rfl).hom ≫ (M.toBendTheory.bendIso L e _).hom := by
  obtain ⟨g, f₁, h₁, hc⟩ := M.exists_isChart L e
  have h2 : BodyPair.move f₁ (BodyPair.bend L e (BodyPair.move β P)) = BodyPair.bend (M.cut g)
    (M.dual g) (BodyPair.move (M.base g) (BodyPair.move h₁ (BodyPair.move β P))) :=
    hc.move_bend rfl
  have h3 := h2 ▸ hd'.map f₁
  have h4 : ∀ {A : Set K.Torus}, (d'.trans f₁.toDiffeomorph) '' (h '' (K.newPart ε '' A)) =
      f₁ '' (d' '' (h '' (K.newPart ε '' A))) := image_comp f₁ d' _
  have h5 := R.stabilisation_hom hp hg hs hK hlong hφ h₀ ((hd.map β).map h₁) h3
    (by rw [h4, ← hL, hc.induces.image_curve]) (by rw [h4, ← he, hc.image_dual]) fun x hx => by
      have h6 : d' (h (K.oldPart ε x)) ∉ L.curve.range := by
        rw [hL]
        rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, e⟩
        exact oldPart_ne_newPart hx (.inl hy) (h.injective (d'.injective e)).symm
      exact (congrArg (h₁.trans (M.base g)) (hβ x hx)).trans (hc.induces.apply_toFun _ h6)
  have h6 := congrArg Iso.hom (hc.bendIso_read (P := BodyPair.move β P) rfl)
  have h7 := R.homAll_map β hd rfl (hd.map β)
  have h8 := R.homAll_read h₁ (hd.map β) rfl ((hd.map β).map h₁)
  have key : ∀ {A B C D E F : VariableComplex.{0, 0} (ZMod 2)} {a : A ⟶ B} {m : B ⟶ C} {r : C ⟶ D}
      {b : D ⟶ E} {b' : C ⟶ F} {r' : F ⟶ E}, b' ≫ r' = r ≫ b →
      ((a ≫ m) ≫ r) ≫ b = (a ≫ m ≫ b') ≫ r' := fun h => by simp only [Category.assoc, h]
  refine (cancel_mono (M.read f₁ h2).hom).1 ((Category.assoc _ _ _).trans
    ((congrArg (fun i => VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀
      ≫ i) (R.homAll_read f₁ hd' h2 h3)).trans (h5.trans ?_)))
  rw [← h8, ← h7]
  exact key h6

/-- **Diffeomorphisms of the manifold** act by their restrictions to the surface. -/
theorem carry_homAll {δ : BasedDiffeomorphism X X} (hδ : δ.PushesForward s s)
    (hside : n.side.image δ = n'.side) (h : IsDiagramPair s n.diagram d P)
    (h' : IsDiagramPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = δ ∘ n.diagram.inclusion ∘ d.symm) :
    (H.system.carry hδ hside).hom ≫ R.homAll h' = R.homAll h := by
  have h₁ : IsDiagramPair s (n.push δ hδ).diagram d P := h.carried hδ
  rw [ComplexSystem.carry, Iso.trans_hom, Category.assoc, R.iso_homAll H _ h₁ h' hd]
  exact R.push_hom hδ (h.map (M.chart F)) (h₁.map (M.chart F))

end ComplexReading

end FurtherProofs.FloerNaturality

end
