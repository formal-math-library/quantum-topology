/-
The relatively graded plus homology of a rational homology sphere is an invariant.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.Proofs.GenusOneDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.DiagramTower
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GradedEquivUpTo
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.PlusStageSteps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DeltaLevels
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Invariance of `HF⁺` as a relatively graded module

On a rational homology sphere the relative degree between two generators of one structure is one
integer, so maps that pass degrees have a degree, and the plus homologies of any two diagrams are
isomorphic as relatively graded modules.  A diagram without circles has one generator, as has one
of genus one of the same manifold, and both count nothing.  Hence modules that are
`HF⁺(Y, s)` as relatively graded modules are isomorphic as such, also along orientation preserving
diffeomorphisms: Theorem 1.1 of Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, with the grading of its Section 4.

## Main results

* `FloerAnalysis.FlavourLevels.AreDegreeEquivalentUpTo.areGradedEquivalentUpTo`: maps that pass
  exact degrees have a degree.
* `HeegaardFloer.exists_equiv_isSpinPlusHomology_invariant`: the invariance.
-/

open scoped Manifold ContDiff Polynomial
open Set Function HeegaardFloer FurtherProofs.RationalSurgery.HeegaardFloer FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
open KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open FurtherProofs.RationalSurgery

variable {G G' R : Type*} [CommRing R] {P : G → G → ℤ → Prop} {P' : G' → G' → ℤ → Prop}
  {M : G → ℤ} {M' : G' → ℤ}

/-- Coefficients that pass exact degrees have a degree. -/
theorem PassesDegrees.exists_hasLevelShift {f : G → G' → ℤ → R} (hf : PassesDegrees P P' f)
    (hM : ∀ x y d, P x y d ↔ M x - M y = d) (hM' : ∀ x y d, P' x y d ↔ M' x - M' y = d) :
    ∃ k, HasLevelShift M M' k f := by
  by_cases h : ∃ x y n, f x y n ≠ 0
  · obtain ⟨x₀, y₀, n₀, h₀⟩ := h
    refine ⟨M' y₀ - 2 * n₀ - M x₀, fun x y n hne => ?_⟩
    have := (hM' _ _ _).1 ((hf x₀ y₀ n₀ x y n h₀ hne (M x₀ - M x)).2 ((hM _ _ _).2 rfl))
    omega
  · exact ⟨0, fun x y n hne => absurd ⟨x, y, n, hne⟩ h⟩

/-- **Equivalences that pass exact degrees have degrees.** -/
theorem AreDegreeEquivalentUpTo.areGradedEquivalentUpTo {N : ℕ} {c : G → G → ℤ → R}
    {c' : G' → G' → ℤ → R} (h : AreDegreeEquivalentUpTo N P P' c c')
    (hM : ∀ x y d, P x y d ↔ M x - M y = d) (hM' : ∀ x y d, P' x y d ↔ M' x - M' y = d) :
    AreGradedEquivalentUpTo N c M c' M' := by
  obtain ⟨⟨f, hf, hfd⟩, g, hg, hgd⟩ := h
  obtain ⟨k, hk⟩ := hfd.exists_hasLevelShift hM hM'
  obtain ⟨l, hl⟩ := hgd.exists_hasLevelShift hM' hM
  exact ⟨⟨k, f, hf, hk⟩, l, g, hg, hl⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.AnalyticBridge (pointed data)
open FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticBridge (IsRegular)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A pointed diagram mapped to one with at most one generator has at most one. -/
theorem subsingleton_generator_of_isPointedDiffeomorphism {D D' : PointedDiagram}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : D.IsPointedDiffeomorphism D' e)
    [Subsingleton D'.Generator] : Subsingleton D.Generator := by
  obtain ⟨-, hl, hu, -⟩ := he
  have hinj : ∀ (c : Fin D.d → Circle → D.Surface),
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Injective fun i => range (e ∘ c i) := fun c hc i i' hii' =>
    Transport.injective_range_of_disjoint hc ((show Injective (⇑e) from e.injective).image_injective
      (by simpa only [range_comp] using hii'))
  obtain ⟨σ, hσ⟩ := Transport.exists_equiv_of_range_eq (hinj _ D.lower_disjoint)
    (Transport.injective_range_of_disjoint D'.lower_disjoint) hl
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq (hinj _ D.upper_disjoint)
    (Transport.injective_range_of_disjoint D'.upper_disjoint) hu
  refine ⟨fun ⟨_, ⟨p, hp, rfl⟩, r, hr, hrp⟩ ⟨_, ⟨q, hq, rfl⟩, t, ht, htq⟩ => Subtype.ext ?_⟩
  have hmem : ∀ (c : Fin D.d → Circle → D.Surface) (c' : Fin D'.d → Circle → D'.Surface)
      (π : Fin D'.d ≃ Fin D.d), (∀ i, range (c' i) = range (e ∘ c (π i))) →
      ∀ a : Fin D.d → D.Surface, (∀ i, a i ∈ range (c i)) →
        ∀ i, e (a (π i)) ∈ range (c' i) := fun c c' π hπ a ha i => by
    rw [hπ, range_comp]
    exact mem_image_of_mem _ (ha (π i))
  have key : ∀ a b : Fin D.d → D.Surface, (∀ i, a i ∈ range (D.lower i)) →
      (∀ i, b i ∈ range (D.upper i)) → SymmetricProductSpace.mk b = SymmetricProductSpace.mk a →
      SymmetricProductSpace.mk (fun i => e (a (σ i))) ∈
        torus (range ∘ D'.lower) ∩ torus (range ∘ D'.upper) := fun a b ha hb hab => by
    refine ⟨⟨_, hmem _ _ σ hσ a ha, rfl⟩, _, hmem _ _ τ hτ b hb, ?_⟩
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hab
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨(σ.trans π).trans τ.symm, funext fun i => by simp [hπ]⟩
  have heq : (⟨_, key p r hp hr hrp⟩ : D'.Generator) = ⟨_, key q t hq ht htq⟩ :=
    Subsingleton.elim _ _
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val heq)
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨σ.symm.trans (π.trans σ), funext fun i => e.injective ?_⟩
  simpa using congrFun hπ (σ.symm i)

/-- **A diagram without circles has beside it one of genus one with one generator at most.** -/
theorem exists_genus_one_of_genus_zero [ConnectedSpace Y] {D : AnalyticDiagram o}
    (hD : D.genus = 0) :
    ∃ E : AnalyticDiagram o, E.genus = 1 ∧ Subsingleton E.Generator := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  obtain ⟨P, hk, hg, ⟨K₁, K₂, κ, hP⟩, -, ⟨hU⟩⟩ := INV.exists_isDiagramOf_genus_one hdg
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  have hc := hP.complexStructure
  have hside : MOV.IsSide (MOV.Stage.ofDiagram (M := M) hk hP).side :=
    BP.isSide_interior_fst (M := M) hc.isHeegaardSplitting hc.contMDiff hc.isEmbedding
      hc.injective_mfderiv hc.range_eq
  obtain ⟨E, hE⟩ := exists_isDiagramOverStage _ hside
  obtain ⟨e, he, -⟩ := hE.exists_pointedDiffeomorphism hside
    (by have := hE.genus_pos; omega)
  have : Subsingleton (MOV.Stage.ofDiagram (M := M) hk hP).diagram.Generator :=
    inferInstanceAs (Subsingleton P.Generator)
  exact ⟨E, hE.1.trans hg, subsingleton_generator_of_isPointedDiffeomorphism he⟩

variable (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)

include hY

omit [CompactSpace Y] in
/-- **The relative degree of two generators of one structure** is the difference of the values of
a relative grading. -/
theorem hasDegreeDifference_iff_of_isRelativeGrading [CompactSpace Y] {D : AnalyticDiagram o}
    (hd : 0 < D.genus + 1 - 1) {s : Manifold.VectorFieldClass (𝓡 3) Y} {M : D.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators s) M) (x y : D.spinGenerators s) (d : ℤ) :
    (pointed D hd).HasDegreeDifference x.1 y.1 d ↔ M x.1 - M y.1 = d := by
  have h0 : gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint (D.spinGenerators s) = 0 :=
    RationalGrading.gradingIndeterminacy_eq_zero hY D (by omega) _
  have key : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x.1 : D.SymProduct) y.1) (μ : ℤ) (nw : Fin 1 → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ (nw 0) →
      maslovDifference μ nw = M x.1 - M y.1 := fun φ μ nw hμ hn => by
    have h := hM x.1 x.2 y.1 y.2 φ μ (nw 0) hμ hn
    rw [h0, Nat.cast_zero, Int.modEq_zero_iff] at h
    rw [h]
    simp [maslovDifference]
  refine ⟨fun ⟨φ, μ, nw, hμ, hn, hd'⟩ => (key φ μ nw hμ (hn 0)).symm.trans hd'.symm, fun h => ?_⟩
  obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D x.2 y.2
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves D)
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  exact ⟨φ, μ, fun _ => n, hμ, fun _ => hn, h.symm.trans (key φ μ (fun _ => n) hμ hn).symm⟩

omit hY [CompactSpace Y] in
/-- Without indeterminacy the pieces of the homology of `+` are those of one degree. -/
theorem homologyDegree_eq_piece {D : AnalyticDiagram o} {G : Set D.Generator}
    (h0 : D.gradingIndeterminacy G = 0) (J : D.StructurePath)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) :
    D.homologyDegree J .plus G M = homologyPiece (lowerLevel (ZMod 2) G Flavour.plus.levels)
      (levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) Flavour.plus.levels) (levelDegree fun x : G => M.1 x) := by
  funext k
  rw [AnalyticDiagram.homologyDegree, h0]
  exact homologyPiece_levelResidue_zero _ k

/-- At a generic path of a diagram the discs are regular and the differential of `+` squares to
zero on the generators of a structure. -/
theorem holdsForGenericPath_isRegular_and_sq (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => IsRegular D hd J ∧
      ∀ v, levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
        Flavour.plus.levels (levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
          Flavour.plus.levels v) = 0 :=
  holdsForGenericPath_and D (AnalyticBridge.holdsForGenericPath_isRegular D hd)
    (AnalyticBridge.holdsForGenericPath_of_data D hd
      (hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs rfl
        (RationalGrading.isAdmissible_pointed hY D hd) (isClassClosed_spinGenerators hd s)
        (data D hd) (0 : Fin 1)))

/-- **Two diagrams of positive genus have isomorphic relatively graded plus homologies.** -/
theorem hasRelativelyGradedEquiv_homologyDegree [ConnectedSpace Y] {D D' : AnalyticDiagram o}
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {J : D.StructurePath} {J' : D'.StructurePath}
    (hJ : IsRegular D hd J) (hJ' : IsRegular D' hd' J')
    (hsq : ∀ v, levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
      Flavour.plus.levels (levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
        Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap (setCount (pointed D' hd') (0 : Fin 1) J' (D'.spinGenerators s))
      Flavour.plus.levels (levelMap (setCount (pointed D' hd') (0 : Fin 1) J'
        (D'.spinGenerators s)) Flavour.plus.levels v) = 0)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M})
    (M' : {M : D'.Generator → ℤ // D'.IsRelativeGrading (D'.spinGenerators s) M}) :
    HasRelativelyGradedEquiv (R := ZMod 2) (D.homologyDegree J .plus (D.spinGenerators s) M)
      (D'.homologyDegree J' .plus (D'.spinGenerators s) M') := by
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D (by omega) (D.spinGenerators s)
  have h0' := RationalGrading.gradingIndeterminacy_eq_zero hY D' (by omega) (D'.spinGenerators s)
  have := AnalyticBridge.finite_generator D
  have := AnalyticBridge.finite_generator D'
  have H := GradedTower.isGradedBy_levelCount J M.2 h0
  have H' := GradedTower.isGradedBy_levelCount J' M'.2 h0'
  have key := hasRelativelyGradedEquiv_plus H H' hsq hsq' fun N =>
    (arePlusEquivalentOn_spinGenerators hY D D' hd hd' s (data D hd) (data D' hd') J J' hJ hJ'
      (0 : Fin 1) (0 : Fin 1) N).areGradedEquivalentUpTo
      (hasDegreeDifference_iff_of_isRelativeGrading hY hd M.2)
      (hasDegreeDifference_iff_of_isRelativeGrading hY hd' M'.2)
  rw [homologyDegree_eq_piece h0, homologyDegree_eq_piece h0']
  exact key

omit hY [CompactSpace Y] in
/-- Without circles nothing is counted. -/
theorem levelCount_eq_zero_of_genus_eq_zero {D : AnalyticDiagram o} (hD : D.genus = 0)
    (J : D.StructurePath) (x y : D.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x.1 : D.SymProduct) (y.1 : D.SymProduct) n = 0 := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  unfold levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S)
        _ _ z φ).1 1 h.1)

omit hY [CompactSpace Y] in
/-- Without circles the grading has no indeterminacy, and there is one generator. -/
theorem gradingIndeterminacy_eq_zero_of_genus_eq_zero {D : AnalyticDiagram o} (hD : D.genus = 0)
    (G : Set D.Generator) :
    D.gradingIndeterminacy G = 0 ∧ Nonempty (Unique D.Generator) := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  refine ⟨?_, PointModel.nonempty_unique_torus_inter _ _⟩
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, eq_bot_iff,
    Ideal.span_le]
  rintro k ⟨x, -, ψ, μ, n, hμ, hn, rfl⟩
  have key := SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S) _ _ z ψ
  simp [key.1 μ hμ, key.2 n hn]

/-- **Without circles** the plus homology is that of a diagram of genus one with one generator at
most, as a relatively graded module. -/
theorem hasRelativelyGradedEquiv_homologyDegree_of_genus_eq_zero [ConnectedSpace Y]
    {D E : AnalyticDiagram o} (hD0 : D.genus = 0) (hdE : 0 < E.genus + 1 - 1)
    [Subsingleton E.Generator]
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (J : D.StructurePath) (K : E.StructurePath)
    (hsq : ∀ v, levelMap (setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s))
      Flavour.plus.levels (levelMap (setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s))
        Flavour.plus.levels v) = 0)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M})
    (M' : {M : E.Generator → ℤ // E.IsRelativeGrading (E.spinGenerators s) M}) :
    HasRelativelyGradedEquiv (R := ZMod 2) (D.homologyDegree J .plus (D.spinGenerators s) M)
      (E.homologyDegree K .plus (E.spinGenerators s) M') := by
  have hgE : 0 < E.genus := by omega
  obtain ⟨h0, ⟨hU⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero hD0 (D.spinGenerators s)
  have h0E := RationalGrading.gradingIndeterminacy_eq_zero hY E hgE (E.spinGenerators s)
  have : Subsingleton D.Generator := @Unique.instSubsingleton _ hU
  let x₀ : D.Generator := hU.default
  obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty E hY hgE s
  have hsD : x₀ ∈ D.spinGenerators s := by
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x₀
    obtain ⟨y', hy'⟩ := SpinClass.spinGenerators_nonempty E hY hgE t
    rw [@Subsingleton.elim E.Generator _ y' y] at hy'
    rwa [(SpinClass.existsUnique_mem_spinGenerators E y).unique hy hy']
  let e : D.spinGenerators s ≃ E.spinGenerators s :=
    ⟨fun _ => ⟨y, hy⟩, fun _ => ⟨x₀, hsD⟩,
      fun _ => Subtype.ext (@Subsingleton.elim D.Generator _ _ _),
      fun _ => Subtype.ext (@Subsingleton.elim E.Generator _ _ _)⟩
  have : Finite (E.spinGenerators s) := Finite.of_subsingleton
  have : Finite (D.spinGenerators s) := Finite.of_equiv _ e.symm
  have : Subsingleton (E.spinGenerators s) :=
    ⟨fun u v => Subtype.ext (@Subsingleton.elim E.Generator _ _ _)⟩
  have hzero : ∀ u v n, setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s) u v n = 0 :=
    @eq_zero_of_unique (ZMod 2) _ (E.spinGenerators s) this inferInstance
      (setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s))
      (setCount_of_neg (D := pointed E hdE) (0 : Fin 1) K (E.spinGenerators s)) hsq
  have key := hasRelativelyGradedEquiv_plus (GradedTower.isGradedBy_levelCount J M.2 h0)
    (GradedTower.isGradedBy_levelCount K M'.2 h0E)
    (fun v => LinearMap.congr_fun
      (SphereDiagram.levelDifferential_levelCount_eq_zero D hD0 J _ Flavour.plus.levels) _)
    hsq fun N => AreGradedEquivalentUpTo.of_eq e
      (fun x x' n _ _ => (hzero _ _ n).trans
        (levelCount_eq_zero_of_genus_eq_zero hD0 J x.1 x'.1 n).symm)
      (k := M'.1 y - M.1 x₀) fun x => by
        rw [@Subsingleton.elim D.Generator _ x.1 x₀]
        exact (add_sub_cancel _ _).symm
  rw [homologyDegree_eq_piece h0, homologyDegree_eq_piece h0E]
  exact key

/-- **Every witness can be taken of positive genus, at a regular path.** -/
theorem exists_of_isSpinPlusHomology [ConnectedSpace Y]
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {V : Type*} [AddCommGroup V]
    [Module (ZMod 2)[X] V] {P : ℤ → AddSubgroup V} (h : IsSpinPlusHomology o s P) :
    ∃ (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) (J : D.StructurePath),
      (IsRegular D hd J ∧ ∀ v, levelMap (setCount (pointed D hd) (0 : Fin 1) J
        (D.spinGenerators s)) Flavour.plus.levels (levelMap (setCount (pointed D hd) (0 : Fin 1) J
          (D.spinGenerators s)) Flavour.plus.levels v) = 0) ∧
      ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M},
        HasRelativelyGradedEquiv (R := ZMod 2) P
          (D.homologyDegree J .plus (D.spinGenerators s) M) := by
  obtain ⟨D, -, hD⟩ := h
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  swap
  · exact ⟨D, hd, exists_path D (holdsForGenericPath_and D
      (holdsForGenericPath_isRegular_and_sq hY D hd s) hD)⟩
  obtain ⟨J, M, hPD⟩ := exists_path D hD
  obtain ⟨E, hE1, hEsub⟩ := exists_genus_one_of_genus_zero (D := D) (by omega)
  have hdE : 0 < E.genus + 1 - 1 := by omega
  obtain ⟨K, hK⟩ := exists_path E (holdsForGenericPath_isRegular_and_sq hY E hdE s)
  obtain ⟨M', hM'⟩ := RationalGrading.exists_isRelativeGrading hY E (by omega)
  exact ⟨E, hdE, K, hK, ⟨M', hM' _⟩, hasRelativelyGradedEquiv_trans hPD
    (hasRelativelyGradedEquiv_homologyDegree_of_genus_eq_zero hY (by omega) hdE J K hK.2 M
      ⟨M', hM' _⟩)⟩

/-- **Two modules that are `HF⁺(Y, s)` as relatively graded modules are isomorphic as such.** -/
theorem hasRelativelyGradedEquiv_of_isSpinPlusHomology [ConnectedSpace Y]
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2)[X] V] [AddCommGroup W] [Module (ZMod 2)[X] W]
    {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (hP : IsSpinPlusHomology o s P) (hQ : IsSpinPlusHomology o s Q) :
    HasRelativelyGradedEquiv (R := ZMod 2) P Q := by
  obtain ⟨D, hd, J, hJ, M, hPD⟩ := exists_of_isSpinPlusHomology hY hP
  obtain ⟨D', hd', J', hJ', M', hQD⟩ := exists_of_isSpinPlusHomology hY hQ
  exact hasRelativelyGradedEquiv_trans hPD (hasRelativelyGradedEquiv_trans
    (hasRelativelyGradedEquiv_homologyDegree hY hd hd' hJ.1 hJ'.1 hJ.2 hJ'.2 M M')
    (hasRelativelyGradedEquiv_symm hQD))

omit hY in
/-- **An orientation preserving diffeomorphism carries `HF⁺`.** -/
theorem isSpinPlusHomology_of_isCarriedBy {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    {Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'} (hΦ : o.Preserves o' Φ)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hs : IsCarriedBy Φ s s') {V : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V]
    {P : ℤ → AddSubgroup V} (h : IsSpinPlusHomology o s P) : IsSpinPlusHomology o' s' P := by
  obtain ⟨D, -, hD⟩ := h
  refine ⟨pushforwardDiagram D Φ hΦ, RationalGrading.isAdmissibleFor hY' _ _ _, ?_⟩
  rw [spinGenerators_pushforwardDiagram D Φ hΦ hs]
  exact hD

omit hY in
/-- **The relatively graded `HF⁺` of rational homology spheres is invariant** under orientation
preserving diffeomorphisms. -/
theorem exists_equiv_isSpinPlusHomology_invariant {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ConnectedSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    [IsManifold (𝓡 3) ∞ Y'] {o' : Manifold.Orientation (𝓡 3) Y'}
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y') (h : o.Diffeomorphic o') :
    ∃ f : Manifold.VectorFieldClass (𝓡 3) Y ≃ Manifold.VectorFieldClass (𝓡 3) Y',
      ∀ (s) (V W : Type) [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W]
        [Module (ZMod 2)[X] W] (P : ℤ → AddSubgroup V) (Q : ℤ → AddSubgroup W),
        IsSpinPlusHomology o s P → IsSpinPlusHomology o' (f s) Q →
          HasRelativelyGradedEquiv (R := ZMod 2) P Q := by
  obtain ⟨Φ, hΦ⟩ := h
  choose f hf using exists_isCarriedBy Φ
  choose g hg using exists_isCarriedBy Φ.symm
  exact ⟨⟨f, g, fun s => (hg (f s)).eq _ (IsCarriedBy.symm Φ (hf s)),
      fun t => (hf (g t)).eq _ (IsCarriedBy.symm Φ.symm (hg t))⟩,
    fun s V W _ _ _ _ P Q hP hQ => hasRelativelyGradedEquiv_of_isSpinPlusHomology hY'
      (isSpinPlusHomology_of_isCarriedBy hY' hΦ (hf s) hP) hQ⟩

end FurtherProofs.RationalSurgery.HeegaardFloer

end
