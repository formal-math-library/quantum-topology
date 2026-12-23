/-
Lemmas only: regular paths of a turned two-handle, for the data of its triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.DualRegular
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CarriedSigns
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedTriple

/-!
# Regular paths of a turned two-handle

The surfaces of the two diagrams of a turned two-handle are identified by a biholomorphism.  Read
backwards it carries the circles of the second diagram to the lower circles and the third family
of the triple, and regular paths to regular paths.

## Main definitions

* `FurtherProofs.ContactClass.backwards`: the identification of the surfaces, backwards.

## Main results

* `FurtherProofs.ContactClass.isRegularPath_turned`: the two paths are regular for the triple.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer FloerAnalysis Manifold3
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.ContactClass

section Pair

variable {N : ℕ} {T : MultiDiagram N} (Δ : MultiAnalyticData T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {i j : Fin N} (hij : i ≠ j)

/-- A nearly symmetric path that is regular for a pair of families is so in both readings. -/
theorem isRegularPath_of_isMinusRegular {P : T.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (h : (T.pair i j hij).IsMinusRegular p P) : Δ.IsRegularPath p i j hij P where
  path := hP
  regular hP' x y u hu hne := h x y _ u ⟨hP'.1, hu.1, rfl, hu.2⟩ (by
    obtain ⟨z, z', hzz⟩ := hne
    by_contra! hc
    exact hzz ((hc z).trans (hc z').symm))
  regular_reverse hP' x y u hu hne := h.dual x y _ u ⟨hP'.1, hu.1, rfl, hu.2⟩ (by
    obtain ⟨z, z', hzz⟩ := hne
    by_contra! hc
    exact hzz ((hc z).trans (hc z').symm))

end Pair

/-- A property of all paths holds for generic ones. -/
theorem holdsForGenericPath_of_forall {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (E : AnalyticDiagram o) {P : E.StructurePath → Prop}
    (h : ∀ J, P J) : E.HoldsForGenericPath P :=
  ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun J _ => h J.1⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- The identification of the surfaces of a turned two-handle, backwards. -/
def backwards (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D₀.Surface where
  toEquiv := σ.surfaceEquiv.1.symm.toEquiv
  contMDiff_toFun := (Transport.contMDiff_omega σ.surfaceEquiv.2.1.2.2.2.2.2.2).of_le le_top
  contMDiff_invFun := (Transport.contMDiff_omega σ.surfaceEquiv.2.1.2.2.2.2.2.1).of_le le_top

/-- The second diagram of a turned two-handle has circles. -/
theorem pos_of_turnedTwoHandle' (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    0 < D.genus + 1 - 1 := by
  have hr := σ.surfaceEquiv.2.1.1
  obtain ⟨i, -⟩ := hr ▸ mem_range_self (f := fun i => range (σ.surfaceEquiv.1 ∘ D₀.lower i))
    ⟨0, pos_of_turnedTwoHandle σ⟩
  exact i.pos

/-- A homeomorphism carries a family back when it carries it. -/
theorem range_symm_comp {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (e : S ≃ₜ S')
    {n n' : ℕ} {a : Fin n → Circle → S} {a' : Fin n' → Circle → S'}
    (h : (range fun i => range (e ∘ a i)) = range (range ∘ a')) :
    (range fun i => range (e.symm ∘ a' i)) = range (range ∘ a) := by
  have h1 : (range fun i => range (e.symm ∘ a' i)) = (e.symm '' ·) '' range (range ∘ a') := by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp _ _)
  rw [h1, ← h, ← range_comp]
  refine congrArg range (funext fun i => ?_)
  rw [comp_apply, ← range_comp, ← comp_assoc, e.symm_comp_self, id_comp]
  rfl

variable (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (hd : 0 < D₀.genus + 1 - 1)
  (hd' : 0 < D.genus + 1 - 1)

/-- The lower circles of the second diagram go to those of the triple. -/
theorem range_backwards_lower : (range fun i => range (backwards σ ∘ (pointed D hd').lower i)) =
    range (range ∘ ((triple σ.toTripleData hd).pair 0 2 (by decide)).lower) :=
  range_symm_comp σ.surfaceEquiv.1 σ.surfaceEquiv.2.1.1

/-- The upper circles of the second diagram go to the third family of the triple. -/
theorem range_backwards_upper : (range fun i => range (backwards σ ∘ (pointed D hd').upper i)) =
    range (range ∘ ((triple σ.toTripleData hd).pair 0 2 (by decide)).upper) :=
  range_symm_comp σ.surfaceEquiv.1 σ.surfaceEquiv.2.1.2.1

/-- The path of the second diagram goes to that of the output corner. -/
theorem intertwinesPaths_backwards : IntertwinesPaths (backwards σ) J σ.output :=
  σ.intertwines.symm (exists_diffeomorph_carries_of_mdifferentiable
    σ.surfaceEquiv.2.1.2.2.2.2.2.1 σ.surfaceEquiv.2.1.2.2.2.2.2.2
    (d_eq_of_range_eq (P := pointed D (pos_of_turnedTwoHandle' σ))
      (Q := (triple σ.toTripleData (pos_of_turnedTwoHandle σ)).pair 0 2 (by decide))
      (backwards σ) (range_backwards_lower σ _ _)).symm)

/-- **The paths of a turned two-handle are regular** for its triple, in both readings. -/
theorem isRegularPath_turned [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) :
    (tripleData σ.toTripleData hd).IsRegularPath 3 0 1 (by decide) J₀ ∧
      (tripleData σ.toTripleData hd).IsRegularPath 3 0 2 (by decide) σ.output := by
  refine ⟨isRegularPath_of_isMinusRegular _ _ σ.isNearlySymmetric.1 hJ₀.2,
    isRegularPath_of_isMinusRegular _ _ σ.isNearlySymmetric.2 ?_⟩
  exact isMinusRegular_of_intertwinesPaths (backwards σ) (range_backwards_lower σ hd hd')
    (range_backwards_upper σ hd hd') (intertwinesPaths_backwards σ) hJ.2

end FurtherProofs.ContactClass

end
