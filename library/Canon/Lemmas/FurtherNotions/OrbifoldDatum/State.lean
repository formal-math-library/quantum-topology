import Canon.Lemmas.FurtherTheory.DefectMap.MappingCylinder
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue
import Canon.Lemmas.FurtherTheory.TrivialRT.InvariantStates
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Transport

/-!
# The point defect of a system of colours

A sphere with one and only one system of colours is the sphere of a point defect whose states are
given by this system.

## Main results

* `FurtherNotions.OrbifoldDatum.exists_pointDefect`.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation FurtherTheory FurtherTheory.EulerRT FurtherTheory.PointDefects

noncomputable section

universe u v₁ u₁

namespace FurtherNotions.OrbifoldDatum

variable {k : Type u} [Field k]

/-- Shells remain shells when labels of points are added. -/
theorem isShell_toPointed {S' S : DefectObj (eulerRTData k)} {W : DefectBordism S' S}
    (hW : IsShell W) : IsShell ((TrivialRT.toPointed k).bordism W) := by
  obtain ⟨e, he⟩ := isShell_iff.1 hW
  exact isShell_iff.2 ⟨e.mapLabel (TrivialRT.toPointed k).label,
    (congrArg (TrivialRT.toPointed k).functor.map he).trans ((TrivialRT.toPointed k).map_isoHom e)⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {n : ℕ} {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ} {A B : Type*}
  {edge : B → Fin 3 → A} {ι : Type*} [Fintype ι] {c : ι → k} {v : ι → A → Fin n}
  {s : ι → B → TriangleColour k S}

variable (ψ φ c v s) in
/-- The sum of the states of colours of a system. -/
def systemState {O : StratifiedComplex (trivialRTLabel k) 1} (F : Finset ℕ → A) (G : Finset ℕ → B) :
    ObjectColouring O → k :=
  ∑ i, c i • colourState ψ φ (fun t => v i (F t.cell)) fun p => s i (G p.cell)

/-- The state does not depend on the system. -/
theorem HasUniqueSystem.systemState_eq {O : StratifiedComplex (trivialRTLabel k) 1}
    {μ : ∀ p : LineCell O, Marking p} (hu : HasUniqueSystem S ψ φ edge O μ)
    (hO : HasLabels S ψ φ O) {F F' : Finset ℕ → A} {G G' : Finset ℕ → B}
    (h : IsSystem S ψ φ edge O μ F G) (h' : IsSystem S ψ φ edge O μ F' G') :
    systemState ψ φ c v s F G (O := O) = systemState ψ φ c v s F' G' := by
  obtain ⟨hF, hG⟩ := hu h h'
  have h1 (t : SurfaceCell O) : F t.cell = F' t.cell := hF _ (hO.surface t ▸ t.label_eq)
  have h2 (p : LineCell O) : G p.cell = G' p.cell := hG _ (hO.line p ▸ p.label_eq)
  unfold systemState
  simp only [h1, h2]

variable (hs : ∀ i, c i ≠ 0 → ∀ x j, (s i x).edge S j = v i (edge x j))
include hs

/-- The bordism between two isomorphic spheres takes the states of their systems to each other. -/
theorem stateSumMap_systemState {M N : DefectObj (_root_.trivialRTData k)} {W : DefectBordism M N}
    (hW : IsShell W) (hN : HasLabels S ψ φ N.complex) {μ : ObjectMarking M.complex}
    {ν : ObjectMarking N.complex} (D : Decoration W.complex W.inMap W.outMap μ ν)
    (hu : HasUniqueSystem S ψ φ edge N.complex ν) {F F' : Finset ℕ → A} {G G' : Finset ℕ → B}
    (h : IsSystem S ψ φ edge M.complex μ F G) (h' : IsSystem S ψ φ edge N.complex ν F' G') :
    D.stateSumMap (systemState ψ φ c v s F G) = systemState ψ φ c v s F' G' := by
  obtain ⟨F₁, G₁, h₁, hD⟩ := h.exists_transport hW hN D
  refine (map_sum D.stateSumMap _ _).trans (Eq.trans (sum_congr rfl fun i _ => ?_)
    (hu.systemState_eq hN h₁ h'))
  rw [map_smul]
  by_cases hc : c i = 0
  · rw [hc, zero_smul, zero_smul]
  · rw [hD _ _ (hs i hc)]

variable {T : DefectObj (eulerRTData k)}
  {μ₀ : ObjectMarking ((TrivialRT.toPointed k).obj T).complex} {F₀ : Finset ℕ → A}
  {G₀ : Finset ℕ → B}

/-- **A sphere with one and only one system of colours** is the sphere of a point defect with the
state of this system. -/
theorem exists_pointDefect (hT : IsDefectSphere (eulerRTData k).adjacency (i := 0) T.complex)
    (hl : HasLabels S ψ φ ((TrivialRT.toPointed k).obj T).complex)
    (h₀ : IsSystem S ψ φ edge ((TrivialRT.toPointed k).obj T).complex μ₀ F₀ G₀)
    (hu : HasUniqueSystem S ψ φ edge ((TrivialRT.toPointed k).obj T).complex μ₀) :
    ∃ (x : PointDefect k) (hx : Class.mk T.complex = x.sphere), ∀ μ F G,
      IsSystem S ψ φ edge ((TrivialRT.toPointed k).obj T).complex
        (endFraming fixesStrata_higherLabel T.complex μ) F G → x.state T hx μ =
          systemState ψ φ c v s F G ∘ endColouring fixesStrata_higherLabel T.complex := by
  have key (R : DefectObj (eulerRTData k)) (hR : Class.mk R.complex = .mk T.complex)
      (μ : ObjectMarking ((TrivialRT.toPointed k).obj R).complex) :
      HasLabels S ψ φ ((TrivialRT.toPointed k).obj R).complex ∧
        HasUniqueSystem S ψ φ edge ((TrivialRT.toPointed k).obj R).complex μ ∧
          ∃ F G, IsSystem S ψ φ edge ((TrivialRT.toPointed k).obj R).complex μ F G := by
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hR
    obtain ⟨W, hW, -⟩ := exists_isShell e
    obtain ⟨W', hW', -⟩ := exists_isShell e.symm
    replace hW := isShell_toPointed hW
    obtain ⟨D⟩ := nonempty_decoration ((TrivialRT.toPointed k).bordism W).isDecorated μ μ₀
    obtain ⟨D'⟩ := nonempty_decoration ((TrivialRT.toPointed k).bordism W').isDecorated μ₀ μ
    have hR := ((isCollar_of_isShell hW).2.hasLabels hl).of_end
      ((TrivialRT.toPointed k).bordism W).label_in
    obtain ⟨F, G, h, -⟩ := h₀.exists_transport (isShell_toPointed hW') hR D'
    exact ⟨hR, hu.of_shell hW hl D, F, G, h⟩
  choose hlab hu F G hFG using key
  refine ⟨⟨.mk T.complex, ⟨_, rfl, hT⟩, fun R hR μ => systemState ψ φ c v s
    (F R hR (endFraming fixesStrata_higherLabel R.complex μ))
    (G R hR (endFraming fixesStrata_higherLabel R.complex μ)) ∘
      endColouring fixesStrata_higherLabel R.complex, fun {R' R} hR' hR {μ ν} W d hW => ?_⟩, rfl,
        fun μ F G h => ?_⟩
  · obtain ⟨D⟩ := nonempty_decoration ((TrivialRT.toPointed k).bordism W).isDecorated
      (endFraming fixesStrata_higherLabel R'.complex μ)
      (endFraming fixesStrata_higherLabel R.complex ν)
    exact (value_comp d D _).trans (congrArg (· ∘ _) (stateSumMap_systemState hs
      (isShell_toPointed hW) (hlab R hR (endFraming fixesStrata_higherLabel R.complex ν)) D
        (hu R hR _) (hFG R' hR' _) (hFG R hR _)))
  · exact congrArg (· ∘ _) ((hu T rfl _).systemState_eq hl (hFG T rfl _) h)

end FurtherNotions.OrbifoldDatum
