/-
The reduced Khovanov complex as the first page of a cube: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.BDC.KhovanovPage
import Canon.Lemmas.Links2.Proofs.KhovanovCube.StateCube

/-!
# The first page of a cube complex

Let a complex have generators with positions at the states of a diagram.  In the proofs the homology
of every state is identified with the functions on the reduced enhanced states, in such a way that
the maps along the edges of the cube are those of the Khovanov complex.  This is the same as the
official condition that the reduced Khovanov complex is the first page of the cubically filtered
complex of these generators.  `FloerAnalysis.KhovanovPage.heightEquiv` puts the identifications of
all vertices with the same number of ones together.

## Main statements

* `Published2.Links.KhovanovCube.hasKhovanovPage_ofStates_iff`: the conditions agree.
* `Published2.Links.KhovanovCube.coefficients_heightEquiv`: the identifications of the vertices put
  together.
-/

open FloerAnalysis FloerAnalysis.CubeComplex HeegaardFloer Diagram KhovanovB

noncomputable section

namespace Published2.Links.KhovanovCube

variable {D : PD} {X : Type} {pos : X → D.State} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y) (hd : d ∘ₗ d = 0)

/-- The cubically filtered complex of generators with positions at the states of a diagram. -/
def ofStates : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) D.numCrossings :=
  ofPositions hmono hd (RelEmbedding.refl (· ≤ ·))
    (Set.range_id (α := D.State) ▸ Set.ordConnected_univ)

variable {p : D.Edge}
  (Ψ : ∀ s : D.State, differentialHomology (part pos d {s}) ≃ₗ[ZMod 2]
    ({x : ReducedState D p // x.1.state = s} → ZMod 2))

/-- The official identification of the homology of a vertex that belongs to one of the proofs. -/
def vertexHomologyEquiv (s : D.State) :
    (ofStates hmono hd).VertexHomology s ≃ₗ[ZMod 2] ReducedCube.VertexModule (ZMod 2) D p s :=
  (Ψ s).trans (vertexEquiv p s)

/-- The maps along the edges are those of the Khovanov complex in the proofs if and only if they are
so officially. -/
theorem forall_edge_iff :
    (∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
      (a : differentialHomology (part pos d {s}))
      (y : {y : ReducedState D p // y.1.state = Function.update s c true}),
      Ψ (Function.update s c true) (CubePage.edgeMap hmono KhovanovPage.height_strictMono
          (KhovanovPage.height_update hc) hd a) y =
        ∑ x : {x : ReducedState D p // x.1.state = s},
          Ψ s a x * ((edgeIncidence mulCoeff comulCoeff D c x.1.1 y.1.1 : ℤ) : ZMod 2)) ↔
      ∀ (I J : Fin D.numCrossings → Bool) (h : I ⋖ J) (z : (ofStates hmono hd).VertexHomology I),
        vertexHomologyEquiv hmono hd Ψ J ((ofStates hmono hd).edgeMap h z) =
          Published2.ReducedCube.edgeMap (ZMod 2) D p I J (vertexHomologyEquiv hmono hd Ψ I z) := by
  constructor
  · intro hΨ I J hIJ z
    obtain ⟨c, b, hcb, rfl⟩ := Pi.covBy_iff_exists_right_eq.1 hIJ
    obtain ⟨hc, rfl⟩ := Bool.lt_iff.1 (Bool.covBy_iff.1 hcb)
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    refine funext fun ℓ => ?_
    exact (hΨ I c hc (homologyMk _ z) (Exterior.labelEquiv D p _ ℓ)).trans
      (edgeMap_vertexEquiv hc _ ℓ).symm
  · intro h s c hc a y
    have hcov : s ⋖ Function.update s c true := Pi.covBy_iff_exists_right_eq.2
      ⟨c, true, Bool.covBy_iff.2 (Bool.lt_iff.2 ⟨hc, rfl⟩), rfl⟩
    obtain ⟨z, rfl⟩ := homologyMk_surjective _ a
    obtain ⟨ℓ, rfl⟩ := (Exterior.labelEquiv D p (Function.update s c true)).surjective y
    exact (congrFun (h s _ hcov (Submodule.mkQ _ z)) ℓ).trans (edgeMap_vertexEquiv hc _ ℓ)

/-- **The first page.**  The reduced Khovanov complex is officially the first page of the complex of
generators with positions at the states if and only if there are identifications of the homologies
of the states as the proofs ask for. -/
theorem hasKhovanovPage_ofStates_iff :
    Published2.KhovanovCube.HasKhovanovPage D p (ofStates hmono hd) ↔
      ∃ Ψ : ∀ s : D.State, differentialHomology (part pos d {s}) ≃ₗ[ZMod 2]
          ({x : ReducedState D p // x.1.state = s} → ZMod 2),
        ∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
          (a : differentialHomology (part pos d {s}))
          (y : {y : ReducedState D p // y.1.state = Function.update s c true}),
          Ψ (Function.update s c true) (CubePage.edgeMap hmono KhovanovPage.height_strictMono
              (KhovanovPage.height_update hc) hd a) y =
            ∑ x : {x : ReducedState D p // x.1.state = s},
              Ψ s a x * ((edgeIncidence mulCoeff comulCoeff D c x.1.1 y.1.1 : ℤ) : ZMod 2) := by
  simp only [forall_edge_iff]
  refine ⟨fun ⟨ψ, hψ⟩ => ⟨fun s => (ψ s).trans (vertexEquiv p s).symm, ?_⟩,
    fun ⟨Ψ, hΨ⟩ => ⟨vertexHomologyEquiv hmono hd Ψ, hΨ⟩⟩
  have h : ∀ s z, vertexHomologyEquiv hmono hd (fun s => (ψ s).trans (vertexEquiv p s).symm) s z =
      ψ s z := fun s z => (vertexEquiv p s).apply_symm_apply (ψ s z)
  simpa only [h] using hψ

/-- **The identifications of one height.**  The map `FloerAnalysis.KhovanovPage.heightEquiv` from
the homology of the generators of height `q` to the reduced Khovanov chains is made up of the
official identifications of the vertices with `q` ones: the coefficient of a chain at a reduced
enhanced state is the value of the part at its state on its labelling. -/
theorem coefficients_heightEquiv (q : ℤ)
    (a : differentialHomology (HeightPage.block (KhovanovPage.height D ∘ pos) d q q))
    (x : {x : ReducedState D p // x.1.height = q}) :
    KhovanovPage.coefficients (ZMod 2) D p q (KhovanovPage.heightEquiv hmono Ψ q a) x =
      (vertexHomologyEquiv hmono hd Ψ x.1.1.state (CubePage.vertexEquiv pos d hmono
        (KhovanovPage.height D) KhovanovPage.height_strictMono q a ⟨x.1.1.state, x.2⟩) :
          Exterior.ReducedLabel D p x.1.1.state → ZMod 2) ⟨x.1.1.label, x.1.2⟩ :=
  KhovanovPage.coeff_heightEquiv hmono Ψ q a x

end Published2.Links.KhovanovCube
