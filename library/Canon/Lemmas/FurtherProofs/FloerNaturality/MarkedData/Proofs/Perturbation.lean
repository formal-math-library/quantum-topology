/-
The Floer complex remains unchanged along regular choices of the complex structure and the path.
-/
import Canon.Lemmas.FloerTheory.Naturality.StabilisationEdge
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses

/-!
# Regular choices

Along a path of regular choices of the complex structure and the path of an embedded diagram the
discs of index at most one stay cut out transversally.  So their counts are locally constant in the
time, and the complexes at both ends agree.  Hence `[x, i] ↦ [x, i]` induces an isomorphism of Floer
groups.

## Main results

* `FurtherProofs.FloerNaturality.exists_levelCount_eq`: the counts along a smooth family.
* `FurtherProofs.FloerNaturality.exists_levelCount_eq_of_joined`: the counts of the two ends.
* `FurtherProofs.FloerNaturality.exists_bijective_sameGenerators`: the map.
-/

open scoped Manifold ContDiff Topology ENNReal Polynomial
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {E : ℝ → AnalyticDiagram X.orientation} {h : ∀ t, D.Surface ≃ₜ (E t).Surface}
  {F : ∀ t, D.SymProduct → (E t).SymProduct}

/-- Without circles nothing is counted. -/
theorem levelCount_eq_zero_of_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {n : ℕ} (hn : n = 0) (a b : Fin n → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n))
    (x y : SymmetricProductSpace S n) (k : ℤ) :
    levelCount SymmetricProductSpace.mk a b z J x y k = 0 := by
  subst hn
  unfold levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => by
      simpa using (PointModel.hasClassMaslovIndex_iff SymmetricProductSpace.mk a b φ 1).1 h.1

/-- The values of the smooth transition are times. -/
theorem smoothTransition_mem (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

section Family

variable (hA : ∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t))
  (K : ∀ t, (E t).StructurePath)

/-- The surfaces of a family of diagrams that agree with `D`, with times in the whole line. -/
def perturbedSurface (t : ℝ) : MarkedSurface D.Surface :=
  markedSurface (hA _ (smoothTransition_mem t))

/-- The paths of such a family. -/
def perturbedPath (t : ℝ) : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
    (SymmetricProductSpace (perturbedSurface hA t).Carrier (D.genus + 1 - 1)) :=
  markedPath (hA _ (smoothTransition_mem t)) (K _)

variable (hd : 0 < D.genus + 1 - 1)
  (hK : ∀ t ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk
    (E t).nearDiagonal (E t).metric (K t))
  (hs : DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
    (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ)
  (hsK : DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
    (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
    (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ)

/-- The time of a family, with times in the whole line, is smooth. -/
theorem contDiff_perturbedTime (t₀ : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t₀ + t) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)

include hs in
/-- The surfaces of a smooth family. -/
theorem isSurfaceFamily_perturbed (t₀ : ℝ) :
    IsSurfaceFamily univ fun t => (perturbedSurface hA (t₀ + t)).map :=
  isSurfaceFamily_of_dependsSmoothly
    (fun t _ p => (perturbedSurface hA (t₀ + t)).isOrientationPreservingOn p (mem_univ p))
    (hs.comp_param (contDiff_perturbedTime t₀) fun t _ => smoothTransition_mem _)

include hsK in
/-- The paths of a smooth family depend smoothly on the time along the surfaces. -/
theorem dependsSmoothly_perturbedPath (t₀ : ℝ) :
    DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ) (E' := fun _ => Fin (D.genus + 1 - 1) → ℂ)
      (Y := fun p : ℝ × ℝ =>
        SymmetricProductSpace (perturbedSurface hA (t₀ + p.1)).Carrier (D.genus + 1 - 1))
      (fun p => SymmetricProductSpace.map (perturbedSurface hA (t₀ + p.1)).map)
      (fun p => perturbedPath hA K (t₀ + p.1) p.2) (univ ×ˢ Icc (0 : ℝ) 1)
      (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ := by
  obtain ⟨L, hL, hLs⟩ := hsK.comp_param
    (φ := fun p : ℝ × ℝ => (Real.smoothTransition (t₀ + p.1), p.2)) (T' := univ ×ˢ Icc (0 : ℝ) 1)
    (((contDiff_perturbedTime t₀).comp contDiff_fst).prodMk contDiff_snd)
    fun p hp => ⟨smoothTransition_mem _, hp.2⟩
  exact ⟨L, fun p hp z hz v => mfderiv_map_markedPath _ (hL p hp z hz v), hLs⟩

include hd hK hs hsK in
/-- **The paths of a smooth family are continuous** along the surfaces. -/
theorem isContinuousCurve_perturbed (t₀ : ℝ) :
    IsContinuousCurve D.nearDiagonal (fun t => perturbedSurface hA (t₀ + t))
      fun t => perturbedPath hA K (t₀ + t) := by
  refine isContinuousCurve_of_dependsSmoothly
    (AnalyticBridge.data D hd).toNearlySymmetricData.isOpen_nearDiagonal
    (AnalyticBridge.data D hd).toNearlySymmetricData.diagonal_subset
    (isSurfaceFamily_perturbed hA hs t₀) (fun t s hs x hx v => ?_)
    (dependsSmoothly_perturbedPath hA K hsK t₀)
  refine (isPath_markedPath hd (hA _ (smoothTransition_mem (t₀ + t)))
    (hK _ (smoothTransition_mem (t₀ + t)))).2.1 s hs x ?_ v
  rw [nearDiagonal_markedData]
  exact hx

include hA hK hs hsK in
/-- **The counts of a smooth family remain unchanged**, if its discs of low index are cut out
transversally at all times. -/
theorem exists_levelCount_eq {s : X.SpinClass} (hadm : D.IsAdmissibleFor Flavour.minus s)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, HasRegularLowDiscs (range ∘ (E t).lower)
      (range ∘ (E t).upper) (Subtype.val '' (E t).spinGenerators s) (K t)) :
    ∃ m : D.Generator → D.Generator → ℤ → ZMod 2, ∀ t r, Real.smoothTransition t = r →
      ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ x' y' : (E r).SymProduct,
        Carries (h r) x.1 x' → Carries (h r) y.1 y' → ∀ n,
          levelCount SymmetricProductSpace.mk (range ∘ (E r).lower) (range ∘ (E r).upper)
            (E r).basepoint (K r) x' y' n = m x y n := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · refine ⟨fun _ _ _ => 0, ?_⟩
    rintro t _ rfl x - y - x' y' - - n
    exact levelCount_eq_zero_of_eq_zero (by rw [(hA _ (smoothTransition_mem t)).1.1]; exact hd)
      _ _ _ _ _ _ _
  set P := AnalyticBridge.pointed D hd with hP
  set c : ℝ → MarkedSurface D.Surface := perturbedSurface hA with hc
  set m : ℝ → D.Generator → D.Generator → ℤ → ZMod 2 := fun t x y n =>
    levelCount SymmetricProductSpace.mk (range ∘ (markedDiagram P (c t)).lower)
      (range ∘ (markedDiagram P (c t)).upper) ((c t).map D.basepoint) (perturbedPath hA K t)
      (markedGenerator P (c t) x).1 (markedGenerator P (c t) y).1 n with hm
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hloc : ∀ t₀, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ n,
      m (t₀ + t) x y n = m (t₀ + 0) x y n := by
    intro t₀
    filter_upwards [(isContinuousCurve_perturbed hA K hd hK hs hsK t₀).eventually (D := P)
      (A := AnalyticBridge.data D hd) (S := D.spinGenerators s)
      (fun t => isPath_markedPath hd _ (hK _ (smoothTransition_mem _))) rfl hp
      ENNReal.ofNat_ne_top
      (fun x hx y hxy => (SpinClass.mem_spinGenerators_iff_joined' D hx).2 hxy)
      (hasDomainOrder_of_isStronglyAdmissible D hd (hadm.1 (show (-1 : ℤ) < 0 by norm_num)))
      (isLowRegular_markedPath hd hp ENNReal.ofNat_ne_top _ (hK _ (smoothTransition_mem _))
        (hreg _ (smoothTransition_mem _)))] with t ht x hx y hy n
    exact levelCount_eq_of_classCount (ht.2 x hx y hy) D.basepoint n
  have hconst : ∀ t, ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ n,
      m t x y n = m 0 x y n := by
    intro t x hx y hy n
    have : IsLocallyConstant fun t => m t x y n := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
      have h1 := (hloc t₀).mono fun t ht => ht x hx y hy n
      have h2 : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
        simpa using (continuous_sub_right t₀).tendsto t₀
      filter_upwards [h2.eventually h1] with t ht
      simpa using ht
    exact this.apply_eq_of_preconnectedSpace t 0
  refine ⟨m 0, ?_⟩
  rintro t _ rfl x hx y hy x' y' hxx hyy n
  exact (levelCount_markedPath hd (hA _ (smoothTransition_mem t)) (K _) hxx hyy n).symm.trans
    (hconst t x hx y hy n)

end Family

variable {s : X.SpinClass} {D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath}

/-- **Choices that are joined by regular ones have the same counts.** -/
theorem exists_levelCount_eq_of_joined (hp : AreJoinedByRegularChoices s D J D' J') :
    ∃ h : D.Surface ≃ₜ D'.Surface, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h ∧
      ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ x' y' : D'.SymProduct,
        Carries h x.1 x' → Carries h y.1 y' → ∀ n,
          levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
              x' y' n =
            levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
              x.1 y.1 n := by
  obtain ⟨hadm, E, K, h, F, h0, h1, hall, -, hs, hsK⟩ := hp
  obtain ⟨m, hm⟩ := exists_levelCount_eq (fun t ht => (hall t ht).1) K (fun t ht => (hall t ht).2.1)
    hs hsK hadm fun t ht => (hall t ht).2.2
  set P : (C : AnalyticDiagram X.orientation) × C.StructurePath → Prop := fun C =>
    ∃ h : D.Surface ≃ₜ C.1.Surface,
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D C.1 h ∧
      ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ x' y' : C.1.SymProduct,
        Carries h x.1 x' → Carries h y.1 y' → ∀ n,
          levelCount SymmetricProductSpace.mk (range ∘ C.1.lower) (range ∘ C.1.upper)
            C.1.basepoint C.2 x' y' n = m x y n with hP
  have hP0 : P ⟨E 0, K 0⟩ := ⟨h 0, (hall 0 (by simp)).1.1,
    hm 0 0 (Real.smoothTransition.zero_of_nonpos le_rfl)⟩
  have hP1 : P ⟨E 1, K 1⟩ := ⟨h 1, (hall 1 (by simp)).1.1,
    hm 1 1 (Real.smoothTransition.one_of_one_le le_rfl)⟩
  rw [h0] at hP0
  rw [h1] at hP1
  obtain ⟨h₀, hI₀, hm₀⟩ := hP0
  obtain ⟨h₁, hI₁, hm₁⟩ := hP1
  have hid : ∀ p, h₀ p = p := fun p =>
    D.isDiagram.complexStructure.isEmbedding.injective (congrFun hI₀.2.2.2.1 p)
  have hself : ∀ x : D.Generator, Carries h₀ x.1 x.1 := fun x => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
    exact ⟨p, Equiv.refl _, hp, (congrArg SymmetricProductSpace.mk
      (funext fun i => hid (p i))).trans hp⟩
  exact ⟨h₁, hI₁, fun x hx y hy x' y' hxx hyy n => (hm₁ x hx y hy x' y' hxx hyy n).trans
    (hm₀ x hx y hy x.1 y.1 (hself x) (hself y) n).symm⟩

/-- **The map `[x, i] ↦ [x, i]`** between choices that are joined by regular ones induces an
isomorphism of Floer groups. -/
theorem exists_bijective_sameGenerators (f : Flavour) (hp : AreJoinedByRegularChoices s D J D' J') :
    ∃ h : D.Surface ≃ₜ D'.Surface, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h ∧
      ∃ m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
          D'.homology J' f (D'.spinGenerators s),
        InducesOnHomology (sameGenerators f s h) m ∧ Bijective m := by
  obtain ⟨h, hI, hcount⟩ := exists_levelCount_eq_of_joined hp
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hI
  obtain ⟨m, hm, hmb⟩ :=
    FloerTheory.NaturalityStabilisation.exists_bijective_inducesOnHomology_equiv e
      (cG := fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1)
      (cG' := fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk
        (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' x.1.1 y.1.1)
      (fun x y n => hcount x.1 x.2 y.1 y.2 _ _ ((he x _).2 rfl) ((he y _).2 rfl) n) f.levels
  have hsame : sameGenerators f s h = Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (Prod.map e id : D.spinGenerators s × f.levels → D'.spinGenerators s × f.levels) :=
    levelMap_pointCoefficient_equiv e he _
  exact ⟨h, hI, m, hsame ▸ hm, hmb⟩

end FurtherProofs.FloerNaturality
