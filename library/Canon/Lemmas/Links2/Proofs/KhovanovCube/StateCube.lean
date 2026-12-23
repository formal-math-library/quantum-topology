/-
Complexes over the states of a diagram and cube complexes.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.StateCube
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Face
import Canon.Lemmas.Links2.Proofs.KhovanovCube.Positions
import Canon.Lemmas.Links2.Proofs.ReducedCube.Standard

/-!
# State cubes and Khovanov cubes

In the proofs a state cube of a marked diagram `(D, p)` and a branch set `B` is a complex over the
states of a larger diagram that has `D` as a face.  Its generators over the face form a cubically
filtered complex in the official sense.  The first page of this complex is the reduced Khovanov
complex of `D`, and its homology is the hat Heegaard Floer homology of every double cover branched
along `B`.  So the diagram and the double cover have a Khovanov cube.

## Main statements

* `Published2.Links.KhovanovCube.forall_edge_face_iff`: the conditions on the maps along the edges
  agree.
* `Published2.Links.KhovanovCube.hasKhovanovCube_of_hasStateCube`: a state cube gives a Khovanov
  cube.
-/

open FloerAnalysis FloerAnalysis.CubeComplex HeegaardFloer Diagram KhovanovB Manifold3 Metric

universe u

noncomputable section

namespace Published2.Links.KhovanovCube

variable {D E : PD}

/-- The extension of states from a face keeps and reflects their order. -/
theorem ext_le_ext_iff (f : PD.FaceMap D E) (s t : D.State) : f.ext s ≤ f.ext t ↔ s ≤ t := by
  refine ⟨fun h c => ?_, fun h k => ?_⟩
  · rw [← f.ext_cr s c, ← f.ext_cr t c]
    exact h (f.cr c)
  · by_cases hk : k ∈ Set.range f.cr
    · obtain ⟨c, rfl⟩ := hk
      rw [f.ext_cr, f.ext_cr]
      exact h c
    · rw [f.ext_of_notMem _ hk]
      exact bot_le

/-- The extension of states from a face, as an embedding of ordered sets. -/
def extEmbedding (f : PD.FaceMap D E) : D.State ↪o E.State :=
  OrderEmbedding.ofMapLEIff f.ext (ext_le_ext_iff f)

/-- The functions on the reduced enhanced states of a state are the official module of that
vertex. -/
def vertexEquiv (p : D.Edge) (s : D.State) :
    ({x : ReducedState D p // x.1.state = s} → ZMod 2) ≃ₗ[ZMod 2]
      ReducedCube.VertexModule (ZMod 2) D p s :=
  (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Exterior.labelEquiv D p s)).trans
    (ReducedCube.stdEquiv p s)

/-- The official edge maps on functions of reduced enhanced states. -/
theorem edgeMap_vertexEquiv {p : D.Edge} {s : D.State} {c : D.Crossing} (hc : s c = false)
    (g : {x : ReducedState D p // x.1.state = s} → ZMod 2)
    (ℓ : Exterior.ReducedLabel D p (Function.update s c true)) :
    Published2.ReducedCube.edgeMap (ZMod 2) D p s (Function.update s c true) (vertexEquiv p s g) ℓ =
      ∑ x : {x : ReducedState D p // x.1.state = s}, g x *
        ((edgeIncidence mulCoeff comulCoeff D c x.1.1
          (Exterior.labelEquiv D p (Function.update s c true) ℓ).1.1 : ℤ) : ZMod 2) := by
  have h := Rigidity.stdMap_labelEquiv hc rfl (fun ℓ => g (Exterior.labelEquiv D p s ℓ))
    (Exterior.labelEquiv D p (Function.update s c true) ℓ)
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h
  have h' : vertexEquiv p s g =
      ReducedCube.stdEquiv p s fun ℓ => g (Exterior.labelEquiv D p s ℓ) := rfl
  rw [← h, h', ← ReducedCube.stdEquiv_stdMap]
  exact ReducedCube.stdEquiv_apply p _ _ ℓ

/-- A space that computes the hat Heegaard Floer homology may be replaced by an isomorphic one. -/
theorem isHatHomology_congr {Y : Type*} [TopologicalSpace Y] [T2Space Y] {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (e : V ≃ₗ[ZMod 2] W) (h : IsHatHomology Y V) : IsHatHomology Y W := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h₁, h₂, h₃, h₄, ⟨f⟩⟩ := h
  exact ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h₁, h₂, h₃, h₄, ⟨e.symm.trans f⟩⟩

section Face

variable {p : D.Edge} {q : E.Dart} {X : Type} {pos : X → E.State}
  {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y) (hd : d ∘ₗ d = 0)
  (f : PD.FaceMap D E)
  (hq : ∀ s, E.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p))

/-- The cubically filtered complex of the generators over a face of a diagram. -/
def ofFace : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) D.numCrossings :=
  ofPositions hmono hd (extEmbedding f) (KhovanovPage.ordConnected_range_ext f)

/-- The functions on the reduced enhanced states of an extended state are the official module of the
vertex. -/
def faceVertexEquiv (s : D.State) :
    ({x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s} → ZMod 2) ≃ₗ[ZMod 2]
      ReducedCube.VertexModule (ZMod 2) D p s :=
  (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (faceReducedEquiv f hq s)).trans (vertexEquiv p s)

/-- The maps along the edges of a face are those of the Khovanov complex in the proofs if and only
if they are so officially. -/
theorem forall_edge_face_iff
    (ψ : ∀ s : D.State, differentialHomology (CubeComplex.part pos d {f.ext s}) ≃ₗ[ZMod 2]
      ({x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s} → ZMod 2)) :
    (∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
      (a : differentialHomology (CubeComplex.part pos d {f.ext s}))
      (y : {y : ReducedState E (E.edgeOf q) // y.1.state = f.ext (Function.update s c true)}),
      ψ (Function.update s c true) (CubePage.edgeMap hmono KhovanovPage.height_strictMono
          (KhovanovPage.height_ext_update f hc) hd a) y =
        ∑ x : {x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s}, ψ s a x *
          ((edgeIncidence mulCoeff comulCoeff E (f.cr c) x.1.1 y.1.1 : ℤ) : ZMod 2)) ↔
      ∀ (I J : Fin D.numCrossings → Bool) (h : I ⋖ J) (z : (ofFace hmono hd f).VertexHomology I),
        faceVertexEquiv f hq J (ψ J ((ofFace hmono hd f).edgeMap h z)) =
          Published2.ReducedCube.edgeMap (ZMod 2) D p I J (faceVertexEquiv f hq I (ψ I z)) := by
  have key : ∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
      (a : differentialHomology (CubeComplex.part pos d {f.ext s}))
      (ℓ : Exterior.ReducedLabel D p (Function.update s c true)),
      (Published2.ReducedCube.edgeMap (ZMod 2) D p s (Function.update s c true)
          (faceVertexEquiv f hq s (ψ s a)) : Exterior.ReducedLabel D p _ → ZMod 2) ℓ =
        ∑ x : {x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s}, ψ s a x *
          ((edgeIncidence mulCoeff comulCoeff E (f.cr c) x.1.1
            (faceReducedEquiv f hq _ (Exterior.labelEquiv D p _ ℓ)).1.1 : ℤ) : ZMod 2) :=
    fun s c hc a ℓ => (edgeMap_vertexEquiv hc _ ℓ).trans <|
      Fintype.sum_equiv (faceReducedEquiv f hq s) _ _ fun x => by
        rw [← edgeIncidence_faceEnhanced mulCoeff comulCoeff f c x.1.1]
        rfl
  constructor
  · intro hψ I J hIJ z
    obtain ⟨c, b, hcb, rfl⟩ := Pi.covBy_iff_exists_right_eq.1 hIJ
    obtain ⟨hc, rfl⟩ := Bool.lt_iff.1 (Bool.covBy_iff.1 hcb)
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    exact funext fun ℓ => (hψ I c hc (homologyMk _ z) _).trans (key I c hc _ ℓ).symm
  · intro h s c hc a y
    have hcov : s ⋖ Function.update s c true := Pi.covBy_iff_exists_right_eq.2
      ⟨c, true, Bool.covBy_iff.2 (Bool.lt_iff.2 ⟨hc, rfl⟩), rfl⟩
    obtain ⟨z, rfl⟩ := homologyMk_surjective _ a
    obtain ⟨y, rfl⟩ := (faceReducedEquiv f hq (Function.update s c true)).surjective y
    obtain ⟨ℓ, rfl⟩ := (Exterior.labelEquiv D p (Function.update s c true)).surjective y
    exact (congrFun (h s _ hcov (Submodule.mkQ _ z)) ℓ).trans (key s c hc _ ℓ)

end Face

/-- **A state cube gives a Khovanov cube.**  If a marked diagram has a state cube for the branch set
`B`, then it has a Khovanov cube for every double cover branched along `B`. -/
theorem hasKhovanovCube_of_hasStateCube {p : D.Edge}
    {B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : FloerAnalysis.BDC.HasStateCube.{u} D p B)
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hπ : IsDoubleBranchedCover π B) :
    Published2.KhovanovCube.HasKhovanovCube D p Y := by
  obtain ⟨E, f, q, X, _, pos, d, hd, hmono, hq, ⟨ψ, hψ⟩, hY⟩ := h
  exact ⟨ofFace hmono hd f, ⟨fun I => (ψ I).trans (faceVertexEquiv f hq I),
    (forall_edge_face_iff hmono hd f hq ψ).1 hψ⟩,
    isHatHomology_congr (ofPositionsHomologyEquiv hmono hd (extEmbedding f)
      (KhovanovPage.ordConnected_range_ext f)) (hY Y π hπ)⟩

end Published2.Links.KhovanovCube
