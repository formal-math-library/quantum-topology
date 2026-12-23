/-
The two readings of a doubly pointed diagram of a knot in the three-sphere.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.HeegaardFloer.Positivity
import Canon.Lemmas.KnotFloer.SurgeryFormula.SweepFlip
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Basic

/-!
# The two readings of a diagram of a knot in the three-sphere

The knot complex `C` of a diagram `(Σ, α, β, w, z)` of a knot in the three-sphere has the quotients
`C{i ≥ 0}`, which is the complex `CF⁺` of the diagram read at `w`, and `C{j ≥ 0}`, which is the one
of the diagram read at `z`.

## Main definitions

* `FurtherNotions.KnotFloer.HeegaardFlip.column`: the complex read at `w` is `C{i ≥ 0}`.
* `FurtherNotions.KnotFloer.HeegaardFlip.row`: the complex read at `z` is `C{j ≥ 0}`.

## Main results

* `FurtherNotions.KnotFloer.HeegaardFlip.isEquivariantChainMap_column`, `isEquivariantChainMap_row`:
  these are isomorphisms of complexes over `F₂[U]`.
-/

open Finsupp FloerAnalysis HeegaardFloer StatementNotions KnotFloer KnotFloer.SurgeryFormula Set
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace FurtherNotions.KnotFloer.HeegaardFlip

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface} {J : D.StructurePath}
  {C : KnotComplex D.Generator}

/-- The points of the diagram read at the basepoint `p`, by their multiplicity. -/
abbrev countAt (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (J : D.StructurePath)
    (p : D.Surface) (x y : D.Generator) : ℤ → ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p J
    (x : D.SymProduct) (y : D.SymProduct)

/-- The counts at the first basepoint are the entries of the differential of `CFK^∞(K)`. -/
theorem countAt_basepoint (hC : IsKnotComplex K D z J C) (x y : D.Generator) (j : ℕ) :
    countAt D J D.basepoint x y j = (C.differential (single x 1) y).coeff (single 0 j) := by
  have := C.finite_generator
  obtain ⟨pieces, filtration, hK⟩ := hC
  rw [hK.differential_eq, Grid.coeff_minusDifferential (M := C.maslov) fun x y φ μ n hμ hn => by
      simpa [maslovDifference] using hK.relative.1 x y φ μ (n 0) hμ (hn 0)]
  simp only [Fin.forall_fin_one, single_eq_same, countAt, levelCount]
  exact if_neg (not_lt.2 (Int.natCast_nonneg j))

/-- The sphere has one structure, so every generator is in it. -/
theorem spinGenerators_eq_univ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (s) :
    D.spinGenerators s = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
    rwa [SphereVectorField.subsingleton_vectorFieldClass.elim s t]

/-- **The counts at the second basepoint** are the entries of the differential of `CFK^∞(K)`, moved
by the drop of the Alexander grading. -/
theorem countAt_second (hC : IsKnotComplex K D z J C)
    (hz : ∀ k, z ∉ range (D.lower k) ∧ z ∉ range (D.upper k))
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (x y : D.Generator) (j : ℤ) :
    countAt D J z x y j = coeffCounts C.differential (Equiv.refl _)
      (fun v => C.alexander v - C.alexander x) x y j := by
  have hw : ∀ j, D.basepoint ∉ range (D.lower j) ∧ D.basepoint ∉ range (D.upper j) := fun j =>
    DiagramClasses.basepoint_notMem D.isDiagram (fun _ _ => ⟨rfl, rfl⟩)
      (w' := fun _ => D.basepoint) (fun _ => rfl) 0 j
  simp only [coeffCounts, Equiv.refl_apply, countAt]
  rcases lt_or_ge j 0 with hj | hj
  · rw [levelCount, if_pos hj]
    by_cases hi : 0 ≤ j + (C.alexander y - C.alexander x)
    · refine Eq.trans ?_ (if_pos hi).symm
      by_contra hne
      have := C.alexander_differential x y _ (MvPolynomial.mem_support_iff.2 (Ne.symm hne))
      simp only [single_eq_same] at this
      omega
    · exact (if_neg hi).symm
  -- one class gives both multiplicities
  have key : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) z φ k
        ↔ k = j) ↔ ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint φ k ↔ k = j + (C.alexander y - C.alexander x) := fun φ => by
    obtain ⟨k, hk, hku⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hw k).1)
      (fun k => (hw k).2) φ
    obtain ⟨l, hl, hlu⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hz k).1)
      (fun k => (hz k).2) φ
    obtain ⟨_, _, hK⟩ := hC
    have := hK.relative.2 x y φ k l hk hl
    refine ⟨fun h i => ⟨fun hi => ?_, fun hi => ?_⟩, fun h i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have := (h l).1 hl
      have := hku i hi
      omega
    · have := (h l).1 hl
      rwa [show i = k by omega]
    · have := (h k).1 hk
      have := hlu i hi
      omega
    · have := (h k).1 hk
      rwa [show i = l by omega]
  by_cases hi : 0 ≤ j + (C.alexander y - C.alexander x)
  · refine Eq.trans ?_ (if_pos hi).symm
    rw [← countAt_basepoint hC, Int.toNat_of_nonneg hi]
    simp only [countAt, levelCount, if_neg (not_lt.2 hi), if_neg (not_lt.2 hj)]
    congr 1
    funext φ
    exact propext (and_congr_right fun _ => key φ)
  · refine Eq.trans ?_ (if_neg hi).symm
    by_contra hne
    simp only [levelCount, if_neg (not_lt.2 hj)] at hne
    obtain ⟨φ, -, ⟨-, hk⟩, hφ⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := D.exists_isNearlySymmetric
    refine hi (Positivity.nonneg_of_nonempty_unparametrizedModuli (fun k => (hw k).1)
      (fun k => (hw k).2) hV ?_ hJ.2.1 hφ (((key φ).1 hk _).2 rfl))
    rintro _ ⟨q, ⟨k, hk⟩, rfl⟩
    exact hBV ⟨q, ⟨k, hk ▸ D.basepoint_mem_marked⟩, rfl⟩

/-- Every generator of a diagram of the three-sphere belongs to its one structure. -/
def allGenerators (D : AnalyticDiagram (Manifold.sphereOrientation 3))
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    D.spinGenerators s ≃ D.Generator :=
  Equiv.subtypeUnivEquiv fun x => (spinGenerators_eq_univ D s).symm ▸ mem_univ x

variable {w p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : (sphereAt w).SpinClass}
  {n : FloerVertex (sphereAt w) .plus s}
  {m : FloerVertex { sphereAt w with basepoint := p } .plus s}

/-- **The second reading of a vertex**: its generators are those of the vertex, their discs are
counted at the second basepoint, and their gradings are relative there. -/
theorem exists_secondGenerators (h : IsSecondReading m n) {z : n.diagram.Surface}
    (hz : n.diagram.inclusion z = p) :
    (∀ k, z ∉ range (n.diagram.lower k) ∧ z ∉ range (n.diagram.upper k)) ∧
    ∃ e : m.diagram.spinGenerators s ≃ n.diagram.Generator,
      (∀ x y j, levelCount SymmetricProductSpace.mk (range ∘ m.diagram.lower)
        (range ∘ m.diagram.upper) m.diagram.basepoint m.path (x.1 : m.diagram.SymProduct)
        (y.1 : m.diagram.SymProduct) j = countAt n.diagram n.path z (e x) (e y) j) ∧
      (∀ a : m.diagram.Surface → n.diagram.Surface,
        n.diagram.inclusion ∘ a = m.diagram.inclusion → ∀ x, Carries a x.1.1 (e x).1) ∧
      ∀ N : n.diagram.Generator → ℤ, (∀ (x y : n.diagram.Generator) (φ : WhitneyClass
          (torus (range ∘ n.diagram.lower)) (torus (range ∘ n.diagram.upper))
            (x : n.diagram.SymProduct) (y : n.diagram.SymProduct)) μ k,
          HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ n.diagram.lower)
            (range ∘ n.diagram.upper) φ μ →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ n.diagram.lower)
            (range ∘ n.diagram.upper) z φ k → N x - N y = μ - 2 * k) →
        ∃ M : m.diagram.Generator → ℤ, m.diagram.IsRelativeGrading (m.diagram.spinGenerators s) M ∧
          ∀ x, M x.1 = N (e x) := by
  obtain ⟨z', hz', hm', e⟩ := h
  obtain ⟨Dm, Jm, hb, ha, hg⟩ := m
  cases e
  obtain rfl : z' = z :=
    n.diagram.isDiagram.complexStructure.isEmbedding.injective (hb.trans hz.symm)
  refine ⟨fun k => DiagramClasses.basepoint_notMem hz' (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => z')
    (fun _ => rfl) 0 k, allGenerators _ s, fun x y j => rfl, fun a h x => ?_, fun N hN => ⟨N,
      fun x _ y _ φ μ k hμ hk => (hN x y φ μ k hμ hk).symm ▸ rfl, fun x => rfl⟩⟩
  obtain rfl : a = id := funext fun q =>
    n.diagram.isDiagram.complexStructure.isEmbedding.injective (congrFun h q)
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1.1
  exact ⟨q, Equiv.refl _, hq, hq⟩

section Models

variable {z : n.diagram.Surface} (C : KnotComplex n.diagram.Generator)
  (h : IsSecondReading m n) (hz : n.diagram.inclusion z = p)

/-- The generators of the second reading are those of the diagram. -/
def secondGenerators : m.diagram.spinGenerators s ≃ n.diagram.Generator :=
  (exists_secondGenerators h hz).2.choose

/-- The complex of the diagram read at `w` is `C{i ≥ 0}`: the pair `[x, i]` is the basis element
`[x, i]` of the full knot complex. -/
def column : n.Chains ≃ₗ[ZMod 2] (bComplex C).Chain :=
  copyModel (allGenerators n.diagram s) (fun _ => 0) (mem_bRegion_iff C.alexander)

/-- The complex of the diagram read at `z` is `C{j ≥ 0}`: the pair `[x, i]` is the basis element
`[x, i - A x]` of the full knot complex. -/
def row : m.Chains ≃ₗ[ZMod 2] (bComplex' C).Chain :=
  copyModel (secondGenerators h hz) (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)

/-- The value of the first identification on a generator `x` and a level. -/
theorem column_single (x : n.diagram.spinGenerators s) (i : Flavour.plus.levels) :
    column C (single (x, i) 1) = single ⟨(x.1, i), i.2⟩ 1 :=
  (Finsupp.domLCongr_single _ _ _).trans (congrArg (single · 1) (Subtype.ext (Prod.ext rfl
    (add_zero _))))

/-- The value of the second identification on a generator `x` of the diagram read at `z`, whose
tuple of points is the generator `y` of the diagram, and a level. -/
theorem row_single {x : m.diagram.spinGenerators s} {y : n.diagram.Generator}
    {a : m.diagram.Surface → n.diagram.Surface}
    (ha : n.diagram.inclusion ∘ a = m.diagram.inclusion) (hxy : Carries a x.1.1 y.1)
    (i : Flavour.plus.levels) (hi : (y, i - C.alexander y) ∈ (bComplex' C).basis) :
    row C h hz (single (x, i) 1) = single ⟨(y, i - C.alexander y), hi⟩ 1 := by
  obtain rfl : y = secondGenerators h hz x :=
    Subtype.ext (hxy.unique ((exists_secondGenerators h hz).2.choose_spec.2.1 a ha x))
  exact (Finsupp.domLCongr_single _ _ _).trans
    (congrArg (single · 1) (Subtype.ext (Prod.ext rfl rfl)))

variable {C} (hC : IsKnotComplex K n.diagram z n.path C)
include hC

/-- The first identification is one of complexes. -/
theorem isEquivariantChainMap_column : IsEquivariantChainMap n.chainU n.chainDifferential
    (bComplex C).U (bComplex C).differential (column C).toLinearMap := by
  have := C.finite_generator
  have : Finite (n.diagram.spinGenerators s) := .of_equiv _ (allGenerators n.diagram s).symm
  exact ⟨LinearMap.ext fun u => copyModel_lowerLevel _ u, LinearMap.ext fun u =>
    copyModel_levelDifferential (C := C) (allGenerators n.diagram s)
      (c₀ := fun x y => countAt n.diagram n.path n.diagram.basepoint x.1 y.1)
      (fun x y j hj => if_pos hj) (fun x y j => countAt_basepoint hC x.1 y.1 j) u⟩

/-- The second identification is one of complexes. -/
theorem isEquivariantChainMap_row :
    IsEquivariantChainMap m.chainU m.chainDifferential (bComplex' C).U (bComplex' C).differential
      (row C h hz).toLinearMap := by
  have := C.finite_generator
  have : Finite (m.diagram.spinGenerators s) := .of_equiv _ (secondGenerators h hz).symm
  refine ⟨LinearMap.ext fun u => copyModel_lowerLevel_row _ u, LinearMap.ext fun u =>
    copyModel_levelDifferential_row (C := C) (secondGenerators h hz)
      (c := fun x y => levelCount SymmetricProductSpace.mk (range ∘ m.diagram.lower)
        (range ∘ m.diagram.upper) m.diagram.basepoint m.path (x.1 : m.diagram.SymProduct)
        (y.1 : m.diagram.SymProduct)) (fun x y j hj => if_pos hj) (fun x y j => ?_) u⟩
  rw [(exists_secondGenerators h hz).2.choose_spec.1, countAt_second hC
    (exists_secondGenerators h hz).1 n.mem_generic.1]
  rfl

/-- The Maslov grading of the knot complex is the relative grading of the diagram read at `w`. -/
theorem isRelativeGrading_maslov :
    n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) C.maslov := by
  obtain ⟨_, _, hK⟩ := hC
  intro x _ y _ φ μ k hμ hk
  exact (hK.relative.1 x y φ μ k hμ hk).symm ▸ rfl

/-- The grading `M - 2 A` is the relative grading of the diagram read at `z`. -/
theorem exists_isRelativeGrading_second :
    ∃ M : m.diagram.Generator → ℤ, m.diagram.IsRelativeGrading (m.diagram.spinGenerators s) M ∧
      ∀ x : m.diagram.spinGenerators s,
        M x = C.maslov (secondGenerators h hz x) - 2 * C.alexander (secondGenerators h hz x) := by
  refine (exists_secondGenerators h hz).2.choose_spec.2.2 (fun x => C.maslov x - 2 * C.alexander x)
    fun x y φ μ k hμ hk => ?_
  have hw : ∀ j, n.diagram.basepoint ∉ range (n.diagram.lower j) ∧
      n.diagram.basepoint ∉ range (n.diagram.upper j) := fun j =>
    DiagramClasses.basepoint_notMem n.diagram.isDiagram (fun _ _ => ⟨rfl, rfl⟩)
      (w' := fun _ => n.diagram.basepoint) (fun _ => rfl) 0 j
  obtain ⟨l, hl, -⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hw k).1)
    (fun k => (hw k).2) φ
  obtain ⟨_, _, hK⟩ := hC
  have h1 := hK.relative.1 x y φ μ l hμ hl
  have h2 := hK.relative.2 x y φ l k hl hk
  omega

end Models

end FurtherNotions.KnotFloer.HeegaardFlip

end
