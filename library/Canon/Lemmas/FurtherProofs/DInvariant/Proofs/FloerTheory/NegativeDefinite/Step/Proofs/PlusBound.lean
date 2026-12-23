import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorDegree.Proofs.Family
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.MemberTotal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.ClassSquare

/-!
# The total plus homology of a rational homology sphere

In every diagram of a rational homology sphere `Y` and at generic paths the homology of `+` of all
generators is the product over the `Spin^c` structures, and an absolute grading says that each
factor does not depend on the diagram.  So the variable has one index on it, the number of
structures, and some part on which it is onto has a codimension bounded by a number of `Y` alone.
The bound of the low onto member is thus independent of the diagram of the third manifold.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_plusBound`: the bound.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower

open Polynomial (X C)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- On the levels of `+` the action of `U` commutes with the differential. -/
private theorem commute_lowerLevel_plus {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel (ZMod 2) G Flavour.plus.levels)
      (levelDifferential c Flavour.plus.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel (ZMod 2) G Flavour.plus.levels (levelMap c Flavour.plus.levels v) =
    levelMap c Flavour.plus.levels (lowerLevel (ZMod 2) G Flavour.plus.levels v)
  exact lowerLevel_levelMap Flavour.plus (isSummable_hat_plus hc).2 hc v

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The coefficients of the differential of all generators of the diagram at a path. -/
@[reducible] def totalCount (D : AnalyticDiagram o) (J : D.StructurePath) (x y : D.Generator) :
    ℤ → ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
    (x : D.SymProduct) (y : D.SymProduct)

/-- The finitely many structures of a rational homology sphere. -/
theorem finite_vectorFieldClass (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    Finite (Manifold.VectorFieldClass (𝓡 3) Y) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  choose x hx using fun t => SpinClass.spinGenerators_nonempty D hY hg t
  refine Finite.of_injective x fun t t' e => ?_
  exact (SpinClass.existsUnique_mem_spinGenerators D (x t)).unique (hx t) (e ▸ hx t')

omit [CompactSpace Y] in
/-- A generic property may be weakened. -/
theorem holdsForGenericPath_imp (D : AnalyticDiagram o) {P Q : D.StructurePath → Prop}
    (hP : D.HoldsForGenericPath P) (h : ∀ J, P J → Q J) : D.HoldsForGenericPath Q := by
  obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := hP
  exact ⟨U, hUo, hU, G, hG, hGd, fun J hJ => h _ (hGP J hJ)⟩

omit [CompactSpace Y] in
/-- Finitely many generic properties hold together. -/
theorem holdsForGenericPath_finset {ι : Type*} (D : AnalyticDiagram o)
    {P₀ : D.StructurePath → Prop} (h₀ : D.HoldsForGenericPath P₀)
    {P : ι → D.StructurePath → Prop} (h : ∀ i, D.HoldsForGenericPath (P i)) (s : Finset ι) :
    D.HoldsForGenericPath fun J => P₀ J ∧ ∀ i ∈ s, P i J := by
  classical
  induction s using Finset.induction with
  | empty => exact holdsForGenericPath_imp D h₀ fun J hJ => ⟨hJ, fun i hi => absurd hi (by simp)⟩
  | insert i s _ ih =>
    refine holdsForGenericPath_imp D (holdsForGenericPath_and D ih (h i)) fun J hJ => ?_
    exact ⟨hJ.1.1, Finset.forall_mem_insert i s (P · J) |>.2 ⟨hJ.2, hJ.1.2⟩⟩

omit [CompactSpace Y] in
/-- A diagram of a rational homology sphere is admissible. -/
theorem isAdmissible (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) :
    D.IsAdmissible := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  exact fun φ hφ _ y hy => Diag.eq_zero_of_forall_isNull
    (Diag.isNull_of_isRationalHomologySphere hY) D.isDiagram.isPointed (mem_singleton _) hφ y hy

/-- The labels of the generators, with what makes the homology of all of them a product. -/
theorem exists_plusProduct (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (J : D.StructurePath) :
    ∃ (σ : D.Generator → Manifold.VectorFieldClass (𝓡 3) Y) (M : D.Generator → ℤ),
      (∀ t, σ ⁻¹' {t} = D.spinGenerators t) ∧
      (∀ x y n, totalCount D J x y n ≠ 0 → σ x = σ y) ∧
      (∀ t, IsGradedBy (restrictCoeff (totalCount D J) (σ ⁻¹' {t}) (σ ⁻¹' {t}))
        fun x => M x.1) ∧
      Nonempty (levelHomology (totalCount D J) Flavour.plus.levels ≃ₗ[(ZMod 2)[X]]
        ∀ t, D.homology J .plus (D.spinGenerators t)) := by
  classical
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have := finite_vectorFieldClass hY D hg
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) Y)
  choose σ hσ hσu using fun x => SpinClass.existsUnique_mem_spinGenerators D x
  choose M a hM using fun t => hdeg.lifts D t hg
    (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
  have hc := levelCount_of_neg D J
  have hblock : ∀ t, σ ⁻¹' {t} = D.spinGenerators t := fun t => Set.ext fun x =>
    ⟨fun h => (show σ x = t from h) ▸ hσ x, fun h => (hσu x t h).symm⟩
  have hlab : ∀ x y n, totalCount D J x y n ≠ 0 → σ x = σ y :=
    fun x y n => eq_of_levelCount_ne_zero D (hσ x) (hσ y)
  have H : ∀ t, IsGradedBy (restrictCoeff (totalCount D J) (σ ⁻¹' {t}) (σ ⁻¹' {t}))
      fun x => M (σ x.1) x.1 := fun t => by
    have e : (fun x : (σ ⁻¹' {t} : Set D.Generator) => M (σ x.1) x.1) = fun x => M t x.1 :=
      funext fun x => by rw [show σ x.1 = t from x.2]
    rw [e, hblock t]
    exact isGradedBy_levelCount J (hM t).1
      (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)
  obtain ⟨E, -⟩ := exists_piEquiv σ (isSummable_hat_plus hc).2 hlab
    (commute_lowerLevel_plus hc)
    fun t => (H t).commute Flavour.plus
  have eb : ∀ t, Nonempty (levelHomology (restrictCoeff (totalCount D J) (σ ⁻¹' {t}) (σ ⁻¹' {t}))
      Flavour.plus.levels ≃ₗ[(ZMod 2)[X]] D.homology J .plus (D.spinGenerators t)) := fun t => by
    rw [hblock t]
    exact ⟨LinearEquiv.refl _ _⟩
  exact ⟨σ, fun x => M (σ x) x, hblock, hlab, H,
    ⟨E.trans (LinearEquiv.piCongrRight fun t => (eb t).some)⟩⟩

/-- Total homologies are isomorphic when those of every structure are. -/
theorem nonempty_total_equiv (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {D D' : AnalyticDiagram o}
    (hg : 0 < D.genus) (hg' : 0 < D'.genus) {J : D.StructurePath} {J' : D'.StructurePath}
    (h : ∀ t, Nonempty (D.homology J .plus (D.spinGenerators t) ≃ₗ[(ZMod 2)[X]]
      D'.homology J' .plus (D'.spinGenerators t))) :
    Nonempty (levelHomology (totalCount D J) Flavour.plus.levels ≃ₗ[(ZMod 2)[X]]
      levelHomology (totalCount D' J') Flavour.plus.levels) := by
  obtain ⟨-, -, -, -, -, ⟨E⟩⟩ := exists_plusProduct hY hdeg D hg J
  obtain ⟨-, -, -, -, -, ⟨E'⟩⟩ := exists_plusProduct hY hdeg D' hg' J'
  exact ⟨E.trans ((LinearEquiv.piCongrRight fun t => (h t).some).trans E'.symm)⟩

/-- The variable on the total `HF⁺` at the path has as index the number of structures, and some
part on which it is onto has codimension at most `n`. -/
def HasPlusBound (D : AnalyticDiagram o) (J : D.StructurePath) (n : ℕ) : Prop :=
  ∀ [Module (ZMod 2) (levelHomology (totalCount D J) Flavour.plus.levels)]
    [IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology (totalCount D J) Flavour.plus.levels)],
    IndexAdditivity.HasFiniteIndex ((LinearMap.lsmul (ZMod 2)[X]
      (levelHomology (totalCount D J) Flavour.plus.levels) X).restrictScalars (ZMod 2)) ∧
    ((LinearMap.lsmul (ZMod 2)[X] (levelHomology (totalCount D J) Flavour.plus.levels)
      X).restrictScalars (ZMod 2)).index = Nat.card (Manifold.VectorFieldClass (𝓡 3) Y) ∧
    ∃ N : Submodule (ZMod 2) (levelHomology (totalCount D J) Flavour.plus.levels),
      FiniteDimensional (ZMod 2) (_ ⧸ N) ∧ Module.finrank (ZMod 2) (_ ⧸ N) ≤ n ∧
      ∀ x ∈ N, ∃ y ∈ N, (X : (ZMod 2)[X]) • y = x

/-- **One bound for all diagrams.** -/
theorem exists_plusBound (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (hinf : MirrorDegree.HaveInfinityTowers) :
    ∃ n : ℕ, ∀ D : AnalyticDiagram o, 0 < D.genus →
      D.HoldsForGenericPath fun J => HasPlusBound D J n := by
  classical
  have : ConnectedSpace Y := hY.2.2.2.2.1
  by_cases hex : ∃ D : AnalyticDiagram o, 0 < D.genus
  swap
  · exact ⟨0, fun D hg => absurd ⟨D, hg⟩ hex⟩
  obtain ⟨D₀, hg₀⟩ := hex
  have := finite_vectorFieldClass hY D₀ hg₀
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) Y)
  have hinv : ∀ (D D' : AnalyticDiagram o), 0 < D.genus → 0 < D'.genus → ∀ t,
      D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
        HasDegreeEquiv deg D t J deg D' t J' := fun D D' hg hg' t =>
    hdeg.invariant (Diffeomorph.refl (𝓡 3) Y ∞) t t D D' o.preserves_diffeomorph_refl
      (CorrectionTerm.isCarriedBy_refl t) (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
          hg hg'
      (RationalGrading.isAdmissibleFor hY D .plus t) (RationalGrading.isAdmissibleFor hY D' .plus t)
  obtain ⟨J₀, hsq₀, hinv₀⟩ := exists_path D₀ (holdsForGenericPath_finset D₀
    (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D₀ hg₀ (isAdmissible hY D₀))
    (hinv D₀ D₀ hg₀ hg₀) Finset.univ)
  have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
  -- the differential of all generators squares to zero at the reference path
  obtain ⟨σ₀, -, hblock₀, hlab₀, -, -⟩ := exists_plusProduct hY hdeg D₀ hg₀ J₀
  have hc₀ := levelCount_of_neg D₀ J₀
  have hsq : levelDifferential (totalCount D₀ J₀) Flavour.plus.levels ∘ₗ
      levelDifferential (totalCount D₀ J₀) Flavour.plus.levels = 0 := by
    refine LinearMap.ext fun v => Finsupp.ext fun p => ?_
    have hd : ∀ t w, toBlock (σ₀ ⁻¹' {t}) Flavour.plus.levels
        (levelDifferential (totalCount D₀ J₀) Flavour.plus.levels w) =
        levelDifferential (restrictCoeff (totalCount D₀ J₀) (σ₀ ⁻¹' {t}) (σ₀ ⁻¹' {t}))
          Flavour.plus.levels (toBlock (σ₀ ⁻¹' {t}) Flavour.plus.levels w) :=
      fun t w => toBlock_levelMap (respectsBlock_of_label hlab₀ {t}) (isSummable_hat_plus hc₀).2 w
    have hz : ∀ t w, levelDifferential (restrictCoeff (totalCount D₀ J₀) (σ₀ ⁻¹' {t})
        (σ₀ ⁻¹' {t})) Flavour.plus.levels (levelDifferential (restrictCoeff (totalCount D₀ J₀)
          (σ₀ ⁻¹' {t}) (σ₀ ⁻¹' {t})) Flavour.plus.levels w) = 0 := fun t => by
      rw [hblock₀ t]
      exact hsq₀ t
    have := DFunLike.congr_fun ((hd (σ₀ p.1) _).trans ((congrArg _ (hd (σ₀ p.1) v)).trans
      (hz (σ₀ p.1) _))) (⟨p.1, rfl⟩, p.2)
    simpa [toBlock_apply] using this
  let : Module (ZMod 2) (levelHomology (totalCount D₀ J₀) Flavour.plus.levels) :=
    Module.compHom _ (C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X]
      (levelHomology (totalCount D₀ J₀) Flavour.plus.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨n, hn⟩ := exists_divisible_finrank_le hc₀ hsq
  refine ⟨n, fun D hg => ?_⟩
  have hsq' := SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D hg
    (isAdmissible hY D)
  refine holdsForGenericPath_imp D (holdsForGenericPath_and D
    (holdsForGenericPath_finset D hsq' (hinv D D₀ hg hg₀) Finset.univ)
    (holdsForGenericPath_finset D hsq' (fun t => hinf D t hY hg) Finset.univ)) fun J hJ => ?_
  obtain ⟨⟨-, hiso⟩, -, htower⟩ := hJ
  intro _ _
  obtain ⟨J', hJ'⟩ := exists_path D₀ (holdsForGenericPath_finset D₀
    (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D₀ hg₀ (isAdmissible hY D₀))
    (fun t => holdsForGenericPath_and D₀ (hiso t (Finset.mem_univ t))
      (hinv₀ t (Finset.mem_univ t))) Finset.univ)
  obtain ⟨e⟩ := nonempty_total_equiv hY hdeg hg hg₀ fun t => by
    obtain ⟨⟨φ, -⟩, ⟨φ₀, -⟩⟩ := hJ'.2 t (Finset.mem_univ t)
    exact ⟨φ.trans φ₀.symm⟩
  obtain ⟨hfin, N, hN⟩ := hn _ ⟨e⟩
  obtain ⟨σ, M, hblock, hlab, H, -⟩ := exists_plusProduct hY hdeg D hg J
  have he : ∀ t, Nonempty (levelHomology (restrictCoeff (totalCount D J) (σ ⁻¹' {t}) (σ ⁻¹' {t}))
      Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) := fun t => by
    rw [hblock t]
    exact (htower t (Finset.mem_univ t)).2
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine ⟨hfin, ?_, N, hN⟩
  rw [Nat.card_eq_fintype_card]
  exact index_eq_card (levelCount_of_neg D J) hlab H (fun t => (he t).some) (LinearEquiv.refl _ _)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
