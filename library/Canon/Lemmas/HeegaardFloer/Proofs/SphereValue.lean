/-
The correction term of the three-sphere over the field with two elements.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HeegaardFloer.DiagramTransport
import Canon.Lemmas.HeegaardFloer.PlusDegree
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.SingularHomology.HurewiczCyclic

/-!
# The correction term of the three-sphere

The standard diagram of genus one of the three-sphere has one generator, so it counts no disk and
every class of `HF⁺` comes from `HF^∞`.  So the normalisation of an absolute grading, the bottom
of `HF⁺(S³)` in degree zero, says that the bottom of the tower is zero there, and as the grading is
carried by orientation preserving diffeomorphisms this holds on every manifold diffeomorphic to the
sphere, with either orientation.

## Main results

* `FloerAnalysis.GradedTower.isLevelTowerBottom_of_eq_zero`: with no counts the bottom of the
  tower is the bottom of `HF⁺`.
* `FloerAnalysis.exists_bottom_zero_of_diffeomorph_sphere`: the value zero.
-/

open scoped Manifold ContDiff Polynomial
open Set Metric HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {R G : Type*} [CommRing R] {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        by_cases h : (k : ℤ) - e ∈ L
        · rw [dif_pos h, Finsupp.single_apply, if_neg]
          intro h'
          have h2 := congrArg (fun q : G × L => (q.2 : ℤ)) h'
          dsimp only at h2
          omega
        · exact dif_neg h
      refine Eq.trans ?_ hL.symm
      by_cases h : (i : ℤ) + e ∈ L'
      · rw [dif_pos h, Finsupp.smul_single, Finsupp.single_apply, if_neg]
        intro h'
        have h2 := congrArg (fun q : G × L' => (q.2 : ℤ)) h'
        dsimp only at h2
        omega
      · simp [h]

namespace GradedTower

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

/-- Without counts every class of the plus complex comes from the infinity complex, so the bottom
of the tower is the least degree of a non-zero class. -/
theorem isLevelTowerBottom_of_eq_zero (H : IsGradedBy c M) (h0 : ∀ x y n, c x y n = 0) {a d : ℚ}
    (hd : IsLeast {q : ℚ | ∃ (k : ℤ) (g : levelHomology c Flavour.plus.levels),
      g ∈ levelPlusPiece c M k ∧ g ≠ 0 ∧ q = k + a} d) :
    IsLevelTowerBottom c M a d := by
  classical
  have hδ : ∀ L : Set ℤ, levelDifferential c L = 0 := fun L => by
    refine Finsupp.lhom_ext fun p r => ?_
    simp [levelDifferential, h0]
  unfold IsLevelTowerBottom IsLeastFreeDegree
  convert hd using 1
  ext q
  refine exists_congr fun k => exists_congr fun g => and_congr_right fun hg =>
    ⟨fun ⟨_, hr, hq⟩ => ⟨fun e => hr 1 one_ne_zero (by rw [e, smul_zero]), hq⟩,
      fun ⟨hne, hq⟩ => ⟨?_, fun r hr => ?_, hq⟩⟩
  · obtain ⟨v, hv, -, rfl⟩ := exists_of_mem_piece (H.commute Flavour.plus) hg
    refine Submodule.subset_span ⟨_, (mapsToPlus_iff H
      (levelShift (ZMod 2) G 0 Flavour.plus.levels Flavour.infinity.levels v)
      (by rw [hδ, LinearMap.zero_apply]) _).2 (cycleClass_eq _ ?_)⟩
    convert Submodule.zero_mem _
    refine sub_eq_zero.2 (Finsupp.ext fun ⟨x, i⟩ => ?_)
    rw [projection_apply, levelShift_apply,
      dif_pos (show ((i : ℤ) - 0) ∈ Flavour.plus.levels by rw [sub_zero]; exact i.2)]
    simp
  · rwa [show r = 1 by revert r; decide, map_one, one_smul]

end GradedTower

section Graded

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The counts between the generators in a set, modulo two. -/
private abbrev counts (D : AnalyticDiagram o) (J : D.StructurePath) (G : Set D.Generator) :
    G → G → ℤ → ZMod 2 :=
  fun x y => levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
    (x.1 : D.SymProduct) (y.1 : D.SymProduct)

omit [CompactSpace Y] in
/-- On a rational homology sphere and a diagram with at most one generator there is no count. -/
private theorem levelCount_eq_zero_of_subsingleton (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) [Subsingleton D.Generator] (J : D.StructurePath)
    {G : Set D.Generator} (x y : G) (n : ℤ) :
    (counts D J G) x y n = 0 := by
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  by_contra hne
  have h := (GradedTower.isGradedBy_levelCount J (hM G)
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg G)).degree_eq x y n hne
  rw [Subsingleton.elim (x : D.Generator) y] at h
  omega

/-- On a rational homology sphere, the degrees of the non-zero homogeneous classes of `HF⁺` are
read from any one lift of the grading. -/
private theorem setOf_hasPlusDegree_eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (deg : DegreeFamily) {s : Manifold.VectorFieldClass (𝓡 3) Y} (J : D.StructurePath)
    {M : D.Generator → ℤ} {a : ℚ} (hM : IsLiftedGrading deg D s M a) :
    {q | ∃ h, h ≠ 0 ∧ HasPlusDegree deg D s J q h} =
      {q : ℚ | ∃ (k : ℤ) (g : levelHomology (counts D J (D.spinGenerators s)) Flavour.plus.levels),
        g ∈ levelPlusPiece (counts D J (D.spinGenerators s)) (fun x => M x) k ∧ g ≠ 0 ∧
          q = k + a} := by
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators s)
  have hx : ∀ h : D.homology J .plus (D.spinGenerators s), h ≠ 0 →
      (D.spinGenerators s).Nonempty := fun h hne => by
    rcases (D.spinGenerators s).eq_empty_or_nonempty with hG | hG
    · have : IsEmpty (D.spinGenerators s) := isEmpty_coe_sort.2 hG
      obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq
        ((GradedTower.isGradedBy_levelCount J hM.1 h0).commute Flavour.plus) h
      refine absurd ((cycleClass_eq_zero _).2 ?_) hne
      rw [Subsingleton.elim v 0]
      exact zero_mem _
    · exact hG
  ext q
  constructor
  · rintro ⟨h, hne, hq⟩
    obtain ⟨x₀, hx₀⟩ := hx h hne
    obtain ⟨k, hk, hqk⟩ := (hasPlusDegree_iff h0 hx₀ hM q h).1 hq
    exact ⟨k, h, hk, hne, hqk⟩
  · rintro ⟨k, g, hk, hne, hqk⟩
    obtain ⟨x₀, hx₀⟩ := hx g hne
    exact ⟨g, hne, (hasPlusDegree_iff h0 hx₀ hM q g).2 ⟨k, hk, hqk⟩⟩

end Graded

/-- The three-sphere has a diagram of genus one with one generator at most. -/
theorem exists_diagram_threeSphere :
    ∃ D : AnalyticDiagram (Manifold.sphereOrientation 3),
      D.genus = 1 ∧ Subsingleton D.Generator := by
  obtain ⟨ι, H₁, H₂, z, hz⟩ := CliffordData.exists_isComplexHeegaardDiagram
  have h₁ : (fun _ => AngleTorus.mk 1 1) ∈ awayFromCircles := by
    refine ⟨?_, ?_⟩ <;>
    · show -(1 / 2) < ((1 : Circle) : ℂ).re
      norm_num
  refine ⟨diagramAt hz _ h₁, rfl, ⟨?_⟩⟩
  suffices h : ∀ x ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle),
      x = SymmetricProductSpace.mk fun _ : Fin (1 + 1 - 1) =>
        AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi) by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact Subtype.ext ((h x hx).trans (h y hy).symm)
  rintro x ⟨⟨p, hp, rfl⟩, p', hp', e⟩
  obtain rfl : p = p' := by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e.symm
    funext i
    have : Subsingleton (Fin (1 + 1 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Function.comp_apply, Subsingleton.elim (σ i) i]
  congr 1
  funext i
  obtain ⟨u, hu⟩ := hp i
  obtain ⟨v, hv⟩ := hp' i
  exact Prod.ext (congrArg Prod.fst hv).symm (congrArg Prod.snd hu).symm

/-- **The bottom of the tower of the three-sphere is zero**, over the field with two elements, on
some diagram for every orientation and structure of a manifold diffeomorphic to it. -/
theorem exists_bottom_zero_of_diffeomorph_sphere {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ D : AnalyticDiagram o, 0 < D.genus ∧ D.HoldsForGenericPath fun J =>
      ∃ (M : D.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D t M a ∧
        IsTowerBottomModTwo
          (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
            (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
          (fun x => M x) a 0 := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have : ConnectedSpace Y :=
    Φ.symm.toHomeomorph.surjective.connectedSpace Φ.symm.toHomeomorph.continuous
  obtain ⟨Ψ, hΨ⟩ : (Manifold.sphereOrientation 3).Diffeomorphic o := by
    have hc : ContMDiff (𝓡 3) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by exact_mod_cast le_top)
    have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ.symm x) := fun x =>
      (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
    have hp := Manifold.Orientation.preserves_comap o Φ.symm hc hb
    rcases Manifold.Orientation.eq_or_eq_neg (o.comap Φ.symm hc hb) (Manifold.sphereOrientation 3)
      with e | e
    · exact ⟨Φ.symm, e ▸ hp⟩
    · obtain ⟨R, hR⟩ :=
        Manifold.Orientation.diffeomorphic_neg_sphere (n := 3) (by norm_num)
          (Manifold.sphereOrientation 3)
      exact ⟨R.trans Φ.symm, hR.diffeomorph_trans (e ▸ hp)⟩
  have hY := isRationalHomologySphere_of_homeomorph_sphere Φ.toHomeomorph
  obtain ⟨s, hs⟩ := exists_isCarriedBy Ψ.symm t
  have hs : IsCarriedBy Ψ s t := IsCarriedBy.symm Ψ.symm hs
  have hts := hasTorsionChernClass_of_isRationalHomologySphere (Manifold.sphereOrientation 3) hS s
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  obtain ⟨D, hD1, hD⟩ := exists_diagram_threeSphere
  have hg : 0 < D.genus := by omega
  set D' := pushforwardDiagram D Ψ hΨ with hD'
  have hg' : 0 < D'.genus := hg
  have : Subsingleton D'.Generator := hD
  have hadm := RationalGrading.isAdmissibleFor hS D .plus s
  have hadm' := RationalGrading.isAdmissibleFor hY D'
  obtain ⟨M, a, hM⟩ := hdeg.lifts D' t hg' htt
  obtain ⟨J, hJ, hiso⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (holdsForGenericPath_and D (hdeg.sphere D s hg hadm)
      (hdeg.invariant Ψ s t D D' hΨ hs hts hg hg' hadm (hadm' .plus t)))
  obtain ⟨J', φ, hφ⟩ := AnalyticBridge.exists_of_holdsForGenericPath hiso
  have hleast : IsLeast {q | ∃ h, h ≠ 0 ∧ HasPlusDegree deg D' t J' q h} 0 := by
    unfold HasPlusBottomZero at hJ
    convert hJ using 1
    ext q
    exact ⟨fun ⟨h, hne, hq⟩ => ⟨φ.symm h, by simpa using hne,
        (hφ q _).2 (by rwa [φ.apply_symm_apply])⟩,
      fun ⟨h, hne, hq⟩ => ⟨φ h, by simpa using hne, (hφ q h).1 hq⟩⟩
  rw [setOf_hasPlusDegree_eq hY D' hg' deg J' hM] at hleast
  have hzero : ∀ J₁ : D'.StructurePath, (counts D' J₁ (D'.spinGenerators t)) = fun _ _ _ => 0 :=
    fun J₁ => funext fun x => funext fun y => funext fun n =>
      levelCount_eq_zero_of_subsingleton hY D' hg' J₁ x y n
  have : Finite D'.Generator := Finite.of_subsingleton
  have hbottom := GradedTower.isLevelTowerBottom_of_eq_zero
    (GradedTower.isGradedBy_levelCount J' hM.1
      (RationalGrading.gradingIndeterminacy_eq_zero hY D' hg' _))
    (fun x y n => levelCount_eq_zero_of_subsingleton hY D' hg' J' x y n) hleast
  change IsLevelTowerBottom (counts D' J' (D'.spinGenerators t)) (fun x => M x.1) a 0 at hbottom
  rw [hzero J'] at hbottom
  refine ⟨D', hg', ?_⟩
  obtain ⟨U, hUo, hU, G₀, hG₀, hd₀, -⟩ := hdeg.sphere D s hg hadm
  refine ⟨U, hUo, hU, G₀, hG₀, hd₀, fun J₁ _ => ⟨M, a, hM, ?_⟩⟩
  change IsLevelTowerBottom (counts D' J₁.1 (D'.spinGenerators t)) (fun x => M x.1) a 0
  rw [hzero J₁.1]
  exact hbottom

end FloerAnalysis
