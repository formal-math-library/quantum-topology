/-
The conjugation involution of a vertex is the flip of its pair of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.Proofs.Involution
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.LensImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.TurnedReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.ConjugateSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.LowerLoops

/-!
# Conjugation involutions are flips

The conjugation involution of a vertex is the isomorphism to the complex of the conjugate vertex,
which lies over the other side, and a composite of steps back to the side. In the reading of the
Floer complexes the first is the isomorphism of a pair of handlebodies to the pair from the other
side, and the second is the composite around a lens. So the involution, which leads from the complex
of one `Spin^c` structure to that of its conjugate, is the flip of the pair. The faces of the double
may be those of a lens in another manifold.

## Main results

* `FurtherProofs.FloerNaturality.HasFaces.homMk_comp`: the involution of a vertex over the side
  of a lens;
* `FurtherProofs.FloerNaturality.HasFaces.homMk_comp_of_isFaced`: that of a vertex of another
  manifold.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open StatementNotions
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {H : HasSurfaceSystem f s}

/-- A naturality map is read with every composite of steps between the sides when the loops of steps
are trivial. -/
theorem homMk_eq_of_isNaturalityMap (hpar : (complexSteps H).IsSimpleOffParallels)
    {n n' : FloerVertex X f s} {Φ : n'.Chains →ₗ[ZMod 2] n.Chains} (hΦ : IsNaturalityMap n' n Φ)
    (h₀ : IsEquivariantChainMap n'.chainU n'.chainDifferential n.chainU n.chainDifferential Φ)
    {V W : BasedSide X} (hW : n'.side = W) (hV : n.side = V)
    {φ : (complexSteps H).obj W ≅ (complexSteps H).obj V}
    (hφ : (complexSteps H).IsCompositeOff (fun _ => True) ∅ φ) :
    VariableComplex.homMk (C := vertexComplex n') (C' := vertexComplex n) Φ h₀ =
      (H.system.iso n' (vertexOver f s W) (hW.trans (side_vertexOver W).symm)).hom ≫ φ.hom ≫
        (H.system.iso n (vertexOver f s V) (hV.trans (side_vertexOver V).symm)).inv := by
  subst hW hV
  obtain ⟨h, c, hc, e⟩ := isStepComposite_of_isNaturalityMap H hΦ
  obtain rfl := (isSimpleOff_of_parallels hpar (H.system.isLocal_steps isChainBendClass)
    (H.system.isNatural_steps isChainBendClass) _ _ n'.side).unique hc hφ
  exact e

variable {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} {Rd : ComplexReading f s M}
  {F F' D : BasedSurface}

/-- The complex of a vertex is read over its side. -/
theorem ComplexReading.iso_homAll_map {n n' : FloerVertex X f s} (hside : n.side = n'.side)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : IsDiagramPair s n.diagram d P) (r : VertexReading n') {θ : Diffeo F r.surface}
    (hθ : ∀ x, r.incl (θ (d x)) = n.diagram.inclusion x) (e : BodyPair.move θ.symm r.pair = P) :
    (H.system.iso n n' hside).hom ≫ Rd.homAll r.isDiagramPair ≫
      (M.toBendTheory.map θ.symm e).hom = Rd.homAll h := by
  have e' : BodyPair.move θ P = r.pair := M.toBendTheory.move_symm_eq (g := θ.symm) e
  have h1 := e' ▸ h.map θ
  have h2 : IsDiagramPair s n.diagram ((d.trans θ.toDiffeomorph).trans θ.symm.toDiffeomorph) P :=
    e ▸ h1.map θ.symm
  have h3 : (d.trans θ.toDiffeomorph).trans θ.symm.toDiffeomorph = d :=
    Diffeomorph.ext fun x => θ.toDiffeomorph.symm_apply_apply (d x)
  have h4 := Rd.iso_homAll H hside h1 r.isDiagramPair (funext fun y => by
    have h5 := hθ (d.symm (θ.symm y))
    rw [d.apply_symm_apply, show θ (θ.symm y) = y from θ.toDiffeomorph.apply_symm_apply y] at h5
    exact h5)
  rw [← Category.assoc, h4, Rd.homAll_map θ.symm h1 e h2]
  simp only [h3]

/-- The pair of a vertex is that of its side. -/
theorem VertexReading.move_symm_eq {n n' : FloerVertex X f s} (hside : n.side = n'.side)
    (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : IsDiagramPair s n.diagram d P) (r : VertexReading n') {θ : Diffeo F r.surface}
    (hθ : ∀ x, r.incl (θ (d x)) = n.diagram.inclusion x) : BodyPair.move θ.symm r.pair = P := by
  have h1 : IsDiagramPair s n'.diagram r.chart (BodyPair.move θ P) :=
    (h.map θ).of_lowerBody_eq (hne n) (lowerBody_eq_of_side_eq hside).symm
      (n'.inclusion_basepoint.trans n.inclusion_basepoint.symm) (funext fun y => by
        have h5 := hθ (d.symm (θ.symm y))
        rw [d.apply_symm_apply, show θ (θ.symm y) = y from θ.toDiffeomorph.apply_symm_apply y] at h5
        exact h5)
  exact bodyPairs.move_symm_eq (g := θ) (h1.unique r.isDiagramPair (hne _))

variable {hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty}
  {r : ∀ V : BasedSide X, VertexReading (vertexOver f s V)}
  {N : SurgeryModel bodySurgeries M} {σ : F' → F} {O : Set F} {u : F → D} {v : F' → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
  {p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point} {U : Body D} {c : ℝ}

/-- Two readings of one surface. -/
theorem VertexReading.exists_diffeo {n n' : FloerVertex X f s} (hside : n.side = n'.side)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : IsDiagramPair s n.diagram d P) (r : VertexReading n') :
    ∃ θ : Diffeo F r.surface, ∀ x, r.incl (θ (d x)) = n.diagram.inclusion x := by
  obtain ⟨θ, hθ⟩ := h.exists_diffeo r.isDiagramPair (δ := BasedDiffeomorphism.id X)
    ((image_id _).trans (lowerBody_eq_of_side_eq hside))
    (n'.inclusion_basepoint.trans n.inclusion_basepoint.symm)
  exact ⟨θ, fun x => (hθ (d x)).trans (congrArg n.diagram.inclusion (d.symm_apply_apply x))⟩

/-- One diagram has one side for all structures. -/
theorem side_eq_of_diagram_eq {s₁ : X.SpinClass} {n : FloerVertex X f s₁} {m : FloerVertex X f s}
    (h : m.diagram = n.diagram) : m.side = n.side :=
  BasedSide.ext (congrArg (fun D : AnalyticDiagram X.orientation => interior D.lowerBody) h)

variable {s₁ : X.SpinClass} (hs : SmoothEulerStructure.conj s₁ = s) {Rd₁ : ComplexReading f s₁ M}
  {n : FloerVertex X f s₁} {m : FloerVertex X f s}
include hs

/-- **The conjugation involution is the flip of the pair.** -/
theorem HasFaces.homMk_comp (hF : HasFaces σ O u v p q p' q' U) (hT : M.toBendTheory.TowersAgree)
    (hT' : M.toBendTheory.Commutes) (hB : M.toBendTheory.BirthsAgree)
    (hpar : (complexSteps H).IsSimpleOffParallels) {V : BasedSide X} (hV : m.side = V)
    {L : (Rd.sideReading H hne r).Lens V} {θ : Diffeo F (r V).surface}
    {θ' : Diffeo F' (r (otherSide V)).surface} {Θ : Diffeo D (r L.side).surface}
    (hL : L.IsFaced c σ O u v p q p' q' U θ θ' Θ) {s₀ : Diffeo F.reverse F'}
    (hs₀ : ∀ x, σ (s₀ x) = x) {d : m.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : IsDiagramPair s m.diagram d P) {d₁ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (h₁ : IsDiagramPair s₁ n.diagram d₁ P) (hP : P.IsTorsion) (hQ : (r L.side).pair.IsTorsion)
    (hPO : Body.IsIn O P.lower) (hPO' : Body.IsIn O P.upper)
    (hθ : ∀ x, (r V).incl (θ (d x)) = m.diagram.inclusion x)
    {d' : (conjugateVertex hs n).diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
    (h' : IsDiagramPair s (conjugateVertex hs n).diagram d' (P.turn.move s₀))
    (hθ' : ∀ x, (r (otherSide V)).incl (θ' (d' x)) = (conjugateVertex hs n).diagram.inclusion x)
    {ϑ : N.toSurgeryTheory.obj P ≅ N.toSurgeryTheory.obj (P.turn.move s₀)}
    (hϑ : (conjugateIso hs n).hom ≫ Rd.homAll h' = Rd₁.homAll h₁ ≫ ϑ.hom)
    {κ : N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P}
    (hκ : IsFlip σ O u v p q p' q' U N ϑ κ) {ι : n.Chains →ₗ[ZMod 2] m.Chains}
    (hι : IsConjugationInvolution n m ι)
    (h₀ : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential ι) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex m) ι h₀ ≫ Rd.homAll h =
      Rd₁.homAll h₁ ≫ κ := by
  have key : ∀ {A A' B B' Y Z : VariableComplex.{0, 0} (ZMod 2)} {a : A ⟶ Z} {b : A ⟶ A'}
      {b' : A' ⟶ B'} {φ : B' ⟶ B} {E : VariableComplex.{0, 0} (ZMod 2)} {i : E ≅ B} {m : B ⟶ Y}
      {m' : Y ⟶ Z} {κ : Z ⟶ Z}, (b ≫ b') ≫ φ ≫ m ≫ m' = a ≫ κ →
        (b ≫ b' ≫ φ ≫ i.inv) ≫ i.hom ≫ m ≫ m' = a ≫ κ := fun h => by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
  have hV' : (conjugateVertex hs n).side = otherSide V := by
    rw [side_conjugateVertex, ← hV, side_eq_of_diagram_eq (congrArg Sigma.fst hι.2.1)]
  have e := (r V).move_symm_eq (hV.trans (side_vertexOver V).symm) hne h hθ
  have e' := (r (otherSide V)).move_symm_eq (hV'.trans (side_vertexOver _).symm) hne h' hθ'
  obtain ⟨φ, hφ, hφκ⟩ := hF.exists_flip (N := N) hL hs₀ hT hT' hB
    (H.system.isNatural_steps isChainBendClass) hP hQ hPO hPO' e e'
  have h1 := Rd.iso_homAll_map (H := H) (hV.trans (side_vertexOver V).symm) h (r V) hθ e
  have h2 := Rd.iso_homAll_map (H := H) (hV'.trans (side_vertexOver _).symm) h' (r (otherSide V))
    hθ' e'
  obtain ⟨Φ, hΦ, hιΦ⟩ := exists_areHomotopic_conjugationEquiv hs hι
  obtain ⟨hΦ₀, -⟩ := isStepComposite_of_isNaturalityMap H hΦ
  have h3 : VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex m) ι h₀ =
      (conjugateIso hs n).hom ≫ VariableComplex.homMk (C := vertexComplex (conjugateVertex hs n))
        (C' := vertexComplex m) Φ hΦ₀ :=
    ((VariableComplex.homMk_eq_iff h₀ _).2 hιΦ).trans (VariableComplex.homMk_comp
      (C := vertexComplex n) (C' := vertexComplex (conjugateVertex hs n)) (C'' := vertexComplex m)
      (isEquivariantChainMap_conjugationEquiv hs n) hΦ₀).symm
  have h4 := homMk_eq_of_isNaturalityMap hpar hΦ hΦ₀ hV' hV hφ
  have h5 := hφκ hκ (a := Rd₁.homAll h₁) (j := (conjugateIso hs n).hom ≫
      (H.system.iso _ (vertexOver f s (otherSide V)) (hV'.trans (side_vertexOver _).symm)).hom) ?_
  · rw [h3, h4, ← h1]
    exact key h5
  · exact hϑ.symm.trans ((congrArg ((conjugateIso hs n).hom ≫ ·) h2).symm.trans
      (Category.assoc _ _ _).symm)

/-- **The conjugation involution is the flip of the pair**, for a double whose faces are those of a
lens in any manifold. -/
theorem HasFaces.homMk_comp_of_isFaced (hF : HasFaces σ O u v p q p' q' U)
    (hT : M.toBendTheory.TowersAgree) (hT' : M.toBendTheory.Commutes)
    (hB : M.toBendTheory.BirthsAgree) (hpar : (complexSteps H).IsSimpleOffParallels)
    (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier) {X₀ : BasedThreeManifold}
    {S₀ : SideFunctor X₀ (VariableComplex.{0, 0} (ZMod 2))} {R₀ : SideReading S₀ M.toBendTheory}
    {V₀ : BasedSide X₀} {L₀ : R₀.Lens V₀} {θ₀ : Diffeo F (R₀.surface V₀)}
    {θ₀' : Diffeo F' (R₀.surface (otherSide V₀))} {Θ₀ : Diffeo D (R₀.surface L₀.side)}
    (hL₀ : L₀.IsFaced c σ O u v p q p' q' U θ₀ θ₀' Θ₀) {s₀ : Diffeo F.reverse F'}
    (hs₀ : ∀ x, σ (s₀ x) = x) {d : m.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (h : IsDiagramPair s m.diagram d P) {d₁ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (h₁ : IsDiagramPair s₁ n.diagram d₁ P)
    (hd : m.diagram.inclusion ∘ d.symm = n.diagram.inclusion ∘ d₁.symm)
    (hPO : Body.IsIn O P.lower) (hPO' : Body.IsIn O P.upper)
    {ϑ : N.toSurgeryTheory.obj P ≅ N.toSurgeryTheory.obj (P.turn.move s₀)}
    {d' : (conjugateVertex hs n).diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F.reverse}
    (hd' : ∀ x, d' (Conjugation.conjugateHomeomorph n.diagram x) = d₁ x)
    (h' : IsDiagramPair s (conjugateVertex hs n).diagram d' P.turn)
    (hϑ : (conjugateIso hs n).hom ≫ Rd.homAll (h'.map s₀) = Rd₁.homAll h₁ ≫ ϑ.hom)
    {κ : N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P}
    (hκ : IsFlip σ O u v p q p' q' U N ϑ κ) {ι : n.Chains →ₗ[ZMod 2] m.Chains}
    (hι : IsConjugationInvolution n m ι)
    (h₀ : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential ι) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex m) ι h₀ ≫ Rd.homAll h =
      Rd₁.homAll h₁ ≫ κ := by
  let r : ∀ V : BasedSide X, VertexReading (vertexOver f s V) := fun V =>
    (nonempty_vertexReading (H.genus_pos _) (hne _)).some
  obtain ⟨η, hη⟩ := (r m.side).exists_diffeo (side_vertexOver m.side).symm h
  obtain ⟨η', hη'⟩ := (r (otherSide m.side)).exists_diffeo ((side_conjugateVertex hs n).trans
    ((congrArg otherSide (side_eq_of_diagram_eq (congrArg Sigma.fst hι.2.1)).symm).trans
      (side_vertexOver _).symm)) h'
  obtain ⟨L, Ξ, hΞ⟩ := L₀.exists_isImage (R₁ := Rd.sideReading H hne r) (V₁ := m.side)
    (θ₀.symm.trans η)
  have hL := hL₀.image (η' := θ₀'.symm.trans (s₀.symm.trans η')) hΞ ?_
  · refine hF.homMk_comp hs hT hT' hB hpar rfl hL hs₀ h h₁ (h.isTorsion hY (hne m))
      ((r L.side).isDiagramPair.isTorsion hY (hne _)) hPO hPO' (fun x => ?_) (h'.map s₀)
      (fun x => ?_) hϑ hκ hι h₀
    · exact (congrArg (fun y => (r m.side).incl (η y))
        (θ₀.toDiffeomorph.symm_apply_apply (d x))).trans (hη x)
    · refine (congrArg (fun y => (r (otherSide m.side)).incl (η' (s₀.symm y)))
        (θ₀'.toDiffeomorph.symm_apply_apply (s₀ (d' x)))).trans ?_
      exact (congrArg (fun y => (r (otherSide m.side)).incl (η' y))
        (s₀.toDiffeomorph.symm_apply_apply (d' x))).trans (hη' x)
  · intro y x hxy
    obtain ⟨σ₁, -, -, -, hσ₁, hθ, -⟩ := hL₀.exists_upperCollapse
    obtain ⟨y, rfl⟩ := θ₀'.toDiffeomorph.surjective y
    obtain ⟨z, rfl⟩ := s₀.toDiffeomorph.surjective y
    obtain ⟨w, rfl⟩ := d₁.surjective z
    obtain rfl : θ₀ (d₁ w) = x := by
      refine (R₀.isSmoothEmbedding V₀).isEmbedding.injective (Eq.trans ?_ hxy.symm)
      refine Eq.trans ?_ (hσ₁ (θ₀' (s₀ (d₁ w))))
      rw [hθ, hs₀]
    have h1 := hη (d.symm (d₁ w))
    rw [d.apply_symm_apply] at h1
    refine ((congrArg (fun y => (r m.side).incl (η y))
      (θ₀.toDiffeomorph.symm_apply_apply (d₁ w))).trans (h1.trans ((congrFun hd (d₁ w)).trans
        (congrArg n.diagram.inclusion (d₁.symm_apply_apply w))))).trans ?_
    refine Eq.symm ((congrArg (fun y => (r (otherSide m.side)).incl (η' (s₀.symm y)))
      (θ₀'.toDiffeomorph.symm_apply_apply (s₀ (d₁ w)))).trans ?_)
    refine (congrArg (fun y => (r (otherSide m.side)).incl (η' y))
      (s₀.toDiffeomorph.symm_apply_apply (d₁ w))).trans ?_
    rw [← hd']
    exact hη' _

end FurtherProofs.FloerNaturality

end
