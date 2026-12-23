/-
The hat group of a diagram over the integers as cycles modulo boundaries.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FurtherTheory.OrientationSystems.HatArrow
import Canon.Lemmas.FurtherNotions.SuturedPaths.Capped

/-!
# The hat group over the integers

The hat group `ĤF(D; ℤ)` of a diagram with analytic data is the homology of the signed counts of the
disks of index one that avoid the basepoint.  At paths that are regular for these disks it does not
depend on the path.  So one regular path gives the group of a generic path.

## Main definitions

* `FurtherNotions.KnotFloer.hatDiagram`, `FurtherNotions.KnotFloer.hatData`: the diagram without its
  three-manifold, and its data.

## Main results

* `FurtherNotions.KnotFloer.nonempty_integralHomology_hat_equiv`: the hat group as a homology of counts.
* `FurtherNotions.KnotFloer.holdsForGenericPath_hat_equiv`: one regular path gives that of generic ones.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FarFloer FarFloer.Based
open FurtherTheory.OrientationSystems

noncomputable section

namespace FurtherNotions.KnotFloer

/-- A pointed diagram as one whose basepoints need not be in different regions. -/
@[reducible] def basedDiagram (D : PointedDiagram) : BasedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  lower := D.lower
  upper := D.upper
  w := D.w
  lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := D.upper_isSmoothEmbedding
  lower_disjoint := D.lower_disjoint
  upper_disjoint := D.upper_disjoint
  transverse := D.transverse
  w_injective := D.w_injective
  w_notMem := D.w_notMem
  lower_component := D.lower_component
  upper_component := D.upper_component

/-- The data for nearly symmetric paths on it. -/
@[reducible] def basedData {D : PointedDiagram} (A : AnalyticData D) :
    Based.AnalyticData (basedDiagram D) where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  isData := A.isData
  meetsEveryRegion := A.meetsEveryRegion
  disjoint_closure := A.disjoint_closure
  w_mem := A.w_mem

/-- An isomorphism that carries one differential to another gives one of the homologies. -/
theorem nonempty_polynomialHomology_equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {U δ : Module.End ℤ M} (h : Commute U δ) {δ' : N →ₗ[ℤ] N} (L : M ≃ₗ[ℤ] N)
    (hL : ∀ v, L (δ v) = δ' (L v)) :
    Nonempty (polynomialHomology U δ ≃+ CyclesModBoundaries δ') := by
  have hδ : ∀ v : ↥(LinearMap.ker δ'), δ (L.symm v) = 0 := fun v => L.injective (by
    rw [hL, L.apply_symm_apply, v.2, map_zero])
  let g : ↥(LinearMap.ker δ') →ₗ[ℤ] polynomialHomology U δ := AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun v => cycleClass h (L.symm v) (hδ v)) fun v w =>
      (congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (Module.AEval'.of U)
        (map_add L.symm v.1 w.1)))).trans
        (FloerAnalysis.PolynomialHomology.cycleClass_add h _ _ (hδ v) (hδ w)))
  have hs : Function.Surjective g := fun c => by
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h c
    refine ⟨⟨L v, by rw [LinearMap.mem_ker, ← hL, hv, map_zero]⟩, ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (Module.AEval'.of U)
      (L.symm_apply_apply v)))
  have hk : (LinearMap.range δ').submoduleOf (LinearMap.ker δ') = LinearMap.ker g := by
    ext v
    refine Iff.trans ?_ (cycleClass_eq_zero h (hv := hδ v)).symm
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨L.symm w, L.injective (by rw [hL, L.apply_symm_apply, L.apply_symm_apply]; exact hw)⟩
    · rintro ⟨w, hw⟩
      exact ⟨L w, by rw [← hL, hw, L.apply_symm_apply]; rfl⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hs)).symm.toAddEquiv⟩

/-- **The hat group of a complex with levels** is the homology of the count without drop. -/
theorem nonempty_levelHomology_hat_equiv {G G' : Type*} [Finite G] (e : G ≃ G')
    {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ} (hc : ∀ x y, c x y 0 = c' (e x) (e y)) :
    Nonempty (levelHomology c Flavour.hat.levels ≃+ CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (c' x y))) := by
  have : Unique Flavour.hat.levels := ⟨⟨hatLevel⟩, eq_hatLevel⟩
  let E : G × Flavour.hat.levels ≃ G' := (Equiv.prodUnique G Flavour.hat.levels).trans e
  refine nonempty_polynomialHomology_equiv commute_hat (Finsupp.domLCongr E) fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p r =>
    have hL := fun q (a : ℤ) => Finsupp.domLCongr_single (R := ℤ) E q a
    rw [hL, levelDifferential, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul]
    refine congrArg (r • ·) ?_
    refine (map_finsum (Finsupp.domLCongr E) (toFinite _)).trans ?_
    refine finsum_eq_of_bijective E E.bijective fun q => (hL q _).trans ?_
    obtain ⟨y, i⟩ := q
    obtain ⟨x, j⟩ := p
    obtain rfl := eq_hatLevel i
    obtain rfl := eq_hatLevel j
    exact congrArg (Finsupp.single (e y)) ((congrArg (c x y) (sub_self _)).trans (hc x y))

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
  (hd : 0 < D.genus + 1 - 1)

/-- The diagram without its three-manifold. -/
abbrev hatDiagram : BasedDiagram := basedDiagram (AnalyticBridge.pointed D hd)

/-- Its data for nearly symmetric paths. -/
abbrev hatData : Based.AnalyticData (hatDiagram D hd) := basedData (AnalyticBridge.data D hd)

/-- It is admissible when the diagram is. -/
theorem isAdmissible_hatDiagram (h : D.IsAdmissible) : (hatDiagram D hd).IsAdmissible :=
  (PointedDiagram.isAdmissible_ofComplex_iff (a := D.lower) (b := D.upper)
    (w' := fun _ : Fin 1 => D.basepoint) D.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl).2
      (by rw [range_const]; exact h)

variable {D}

/-- The classes of the hat complex are those of index one that avoid the basepoint. -/
theorem isCounted_iff_avoids {x y : D.Generator} (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint φ 0 ↔
      SuturedPaths.Avoids (D := hatDiagram D hd) (x := x) (y := y) 1 φ :=
  ⟨fun h => ⟨fun _ => h.2, (h.1 1).2 rfl⟩, fun h => ⟨fun _ =>
    ⟨fun h' => Based.isMaslovIndex_unique (D := hatDiagram D hd) (x := x) (y := y) h' h.2,
      fun e => e ▸ h.2⟩, h.1 0⟩⟩

/-- The count without drop is the signed number of the disks of index one that avoid the
basepoint. -/
theorem count_eq_orbitCount (or : D.Orientations) {J : D.StructurePath} (x y : D.Generator)
    (hfin : Finite (SuturedPaths.HatOrbit (D := hatDiagram D hd) J x y)) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1 y.1
      (fun φ O => CoherentOrientation.diskSign or (x := x) (y := y) J φ O) 0 =
        SuturedPaths.orbitCount (D := hatDiagram D hd) or (fun _ _ _ => 1) J x y :=
  (if_neg (lt_irrefl 0)).trans (Eq.trans (finsum_congr fun φ =>
      @if_congr _ _ _ (_) (_) _ _ _ _ (isCounted_iff_avoids hd φ) rfl rfl)
    ((Signs.signedCount_eq_finsum or hfin).trans (finsum_congr fun _ => (one_mul _).symm)))

/-- **The hat group over the integers** is the homology of the signed counts of the disks of index
one that avoid the basepoint. -/
theorem nonempty_integralHomology_hat_equiv (or : D.Orientations) {J : D.StructurePath}
    (hfin : ∀ x y : D.Generator, Finite (SuturedPaths.HatOrbit (D := hatDiagram D hd) J x y))
    {G : Type*} (e : ↥(univ : Set D.Generator) ≃ G) :
    Nonempty (D.integralHomology or J .hat univ ≃+ CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (SuturedPaths.orbitCount
        (D := hatDiagram D hd) or (fun _ _ _ => 1) J (e.symm x).1 (e.symm y).1))) := by
  have : Finite D.Generator := (hatDiagram D hd).finite_generator
  have : Finite ↥(univ : Set D.Generator) := Subtype.finite
  exact nonempty_levelHomology_hat_equiv e fun x y => by
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact count_eq_orbitCount hd or x.1 y.1 (hfin _ _)

/-- **One regular path gives the hat group of a generic path.** -/
theorem holdsForGenericPath_hat_equiv (hD : D.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (or : D.Orientations) {J₀ : D.StructurePath} (hJ₀ : (hatData D hd).IsPath J₀)
    (hr₀ : (hatDiagram D hd).IsHatRegular p J₀) :
    (AnalyticBridge.data D hd).HoldsForGenericPath fun J =>
      Nonempty (D.integralHomology or J₀ .hat univ ≃+ D.integralHomology or J .hat univ) := by
  have hD' := isAdmissible_hatDiagram D hd hD
  have hat : ∀ {J : D.StructurePath}, (hatData D hd).IsPath J → (hatDiagram D hd).IsHatRegular p J →
      Nonempty (D.integralHomology or J .hat univ ≃+ CyclesModBoundaries
        (SuturedPaths.weightedDifferential (D := hatDiagram D hd) or (fun _ _ _ => 1) J univ)) :=
    fun hJ hr => nonempty_integralHomology_hat_equiv hd or
      (SuturedPaths.finite_hatOrbit (hatData D hd) hp hp' hD' hJ hr) (Equiv.refl _)
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp')) fun J ⟨hr, hJ⟩ => ?_
  obtain ⟨e⟩ := SuturedPaths.nonempty_cyclesModBoundaries_equiv_of_isHatRegular (A := hatData D hd)
    hD' hp hp' (fun _ h => h) or (fun _ _ _ => 1) (P := fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ => (one_mul 1).symm) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (S := univ) (fun _ _ _ _ => by simp) hJ₀ hJ hr₀ hr
  exact (hat hJ₀ hr₀).elim fun f => (hat hJ hr).map fun g => (f.trans e.toAddEquiv).trans g.symm

end Diagram

end FurtherNotions.KnotFloer
