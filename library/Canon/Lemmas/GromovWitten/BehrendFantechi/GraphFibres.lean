/-
The fibres of the charts of the obstruction theory of the stable maps.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.SideFibres
import Canon.Lemmas.GromovWitten.BehrendFantechi.TangentObstruction
import Canon.Lemmas.GromovWitten.CurveBundle.SideAction
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Graph

/-!
# The fibres of the chart of the residues

The deformations and the obstructions of the chart of the residues are families of vectors at the
vertices of a fixed map.  They have the fibres of a torus bundle.

## Main definitions

* `GromovWitten.FixedMaps.graphFibres`: the fibres of the families of vectors at the vertices.
* `GromovWitten.FixedMaps.deformationFibres`, `GromovWitten.FixedMaps.obstructionFibres`: those of
  the chart of the residues.
-/

open StableMappingClass.Moduli GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

open CurveBundle

variable {g d a b e : ℕ} (hd : 0 < d) {Γ : FixedGraph g d 0 a b e} {ι : Fin a ⊕ Fin b → Type}
  [∀ v, Fintype (ι v)] {w : ∀ v, ι v → ℕ} {k : ∀ v, ι v → ℤ}
  {V : ∀ v, CurveBundle (Γ.genus v) (numPoints Γ ![] v) (w v)} (A : ∀ v, (V v).TorusAction (k v))
  {hw : ∀ v i, 0 < w v i} {hg : ∀ v, 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ ![] v}

/-- **The fibres of the vectors at all vertices.** -/
def graphFibres {ρ : (sides V hw hg).LinearAction} (hρ : torusAction hw hg A = ρ) :
    GraphFibres (Γ := Γ) ρ where
  bundle := sidesBundle A
  toTotal := (sidesBundleTotal A).trans (sidesTotal V hw hg)
  exists_linear C := by
    obtain ⟨L, hL⟩ := exists_toFun_sides (V := V) hw hg C
    exact ⟨(sidesEquiv A C).trans L, fun x => (hL _).symm⟩
  exists_act := by
    subst hρ
    exact ⟨fun i => i.2, fun _ => rfl, fun t _ x => (torusAction_sidesTotal hw hg A t _).trans
      (congrArg _ (funext fun v => congrArg Total.mk (sidesEquiv_zpow A t x v).symm))⟩

variable (Γ)

/-- The action of the scalars on the deformations at a vertex. -/
abbrev vertexAction (v : Fin a ⊕ Fin b) :=
  TorusAction.dilation (graphVertex hd Γ v).bundle (if v.isRight then -1 else 1)

/-- The action of the scalars on the obstructions at a vertex. -/
abbrev vertexFormAction (v : Fin a ⊕ Fin b) :=
  TorusAction.dilation ((hodgeBundle (Γ.genus v) (numPoints Γ ![] v)).dual.power d.factorial)
    (if v.isRight then -1 else 1)

/-- **The fibres of the deformations** of the chart of the residues. -/
def deformationFibres : GraphFibres (residueObstructionChart hd Γ).action :=
  graphFibres (hw := fun v => (graphVertex hd Γ v).weight_pos) (hg := two_lt_numPoints Γ ![])
    (ρ := graphDeformationAction hd Γ) (vertexAction hd Γ) (torusAction_dilation ..)

/-- **The fibres of the obstructions** of the chart of the residues. -/
def obstructionFibres : GraphFibres (residueObstructionChart hd Γ).obstructionAction :=
  graphFibres (ρ := VertexChart.sideFormsAction (two_lt_numPoints Γ ![]) d.factorial_pos)
    (vertexFormAction Γ) (torusAction_dilation ..)

end GromovWitten.FixedMaps
