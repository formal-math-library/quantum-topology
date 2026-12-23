/-
The complex of a knot with a lens space surgery of positive slope is a staircase.
-/
import Canon.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotHatModel
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.WideTorsion
import Canon.Lemmas.Sutured.ModTwoReduction

/-!
# The staircase of a knot with a lens space surgery

If a surgery of slope `p ≥ 1` on a knot is a lens space, the hooks of the signed full complex of
the knot have one dimension of homology modulo two.  Modulo two this complex counts the discs, so
its line `i = 0` is the hat complex, which is that of the grids of the knot: the complex is a
staircase (Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Theorem 1.2).

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_isStaircaseOf_of_lensSpace_surgery`
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Surgery FarFloer.Signs
open FarFloer.LensSpace Manifold3
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

/-- **The signed entries of the line `i = 0` modulo two** are those of the hat complex. -/
theorem intCast_signedKnotEntry {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
    {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
          μ - 2 * n = M x - M y)
    (hadm : D.IsAdmissible) (A : AnalyticData D) [Fact ((1 : ℝ≥0∞) ≤ 3)]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J)
    (o : CoherentOrientation {Q | A.IsPath Q} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) (x y : D.Generator) :
    (signedKnotEntry o J (x, 0) (y, 0) : ZMod 2) = D.hatDifferential J (single x 1) y := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  have hfin := A.finite_indexOneDiscs_of_sum hp ENNReal.ofNat_ne_top hJ hreg hadm
    (AnalyticData.maslovDifference_of_subsingleton i₀ hM) x y
  refine (o.intCast_signedCount_eq_diskCount J x y (IsMinusClass D 0 x y)
    (fun φ h => h.isMaslovIndex_one) ?_ (fun φ h => ?_) fun φ h O hO => ?_).trans
      (HatDifferential.single_apply x y).symm
  · refine (Set.finite_range fun t : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 => t.1.1).subset ?_
    rintro φ ⟨h, O, hO⟩
    exact ⟨⟨⟨φ, h.isMaslovIndex_one⟩, O, hO⟩, rfl⟩
  · exact Set.finite_coe_iff.1 <| Finite.of_injective (fun O => (⟨⟨φ, h.isMaslovIndex_one⟩, O⟩ :
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) J x.1 y.1)) fun O O' h => by simpa using h
  · refine diskSign_eq_one_or_of_isRegularDisc A hp ENNReal.ofNat_ne_top (fun _ h => h) o hJ
      h.isMaslovIndex_one (fun u hu => hreg x y φ u hu ?_) hO
    obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.2 h.isMaslovIndex_one one_ne_zero hu.2.1 hu.2.2.1
    by_contra! hall
    exact hz ((hall z).trans (hall z').symm)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- At generic paths the hat complex of a diagram of a knot is that of the grids of the knot. -/
theorem holdsForGenericPath_isHatKnotComplex {D : PointedDiagram} (hk : D.k = 1)
    {z : Fin D.k → D.Surface} (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∃ C, IsHatComplex D J (Set.finite_range z).toFinset C ∧
      GridConcordance.IsHatKnotComplex K C := by
  obtain ⟨n, G, -, hG⟩ := _root_.Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨C₀, h₀⟩ := Grid.exists_isHatKnotComplex hG
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨hG', hcmp⟩ := Grid.exists_gridComparison hG
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    (fun D A h => counts_in_nice_diagrams_polygonDomain D A h)
    (fun D z hD hA data D' hk' z' hD' hA' data' =>
      hatComplex_equivalent_tensor_vPower_proved K D z hD hA data D' hk' z' hD' hA' data')
  exact Grid.holdsForGenericPath_exists_isHatKnotComplex hG' hcmp
    areEquivalentForGenericPaths_of_offCurves h₀ D hk z hK A.toNearlySymmetricData
    A.disjoint_closure

/-- **The staircase.**  If the surgery of slope `p ≥ 1` along a zero framed tube of a knot is a lens
space, the signed full complex of the knot modulo two is a staircase of the knot. -/
theorem exists_isStaircaseOf_of_lensSpace_surgery (hT : T.IsZeroFramed) {p : ℕ} {q : ℤ}
    (hp : 1 ≤ p) (hq : IsCoprime (p : ℤ) q)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : LensSpace p q ≃ₜ M) :
    ∃ (G : Type) (_ : Fintype G) (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
      (A M : G → ℤ), IsStaircaseOf K D A M := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨D, z, A, hk, hK, hpath⟩ := exists_diagram_hooks_eq_one hT hp hq hM e
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D z hK
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk.le
  have i₀ : Fin D.k := ⟨0, hk ▸ one_pos⟩
  have hz : (Set.finite_range z).toFinset = {z i₀} := Grid.finite_range_toFinset_eq i₀ z
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  obtain ⟨J, hJ, hreg, ⟨C, ⟨ε, hm, hl, hd⟩, hC⟩, h⟩ :=
    hpath _ (holdsForGenericPath_isHatKnotComplex hk hK A)
  obtain ⟨o⟩ := nonempty_pointedOrientation A
  have hMC : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
          μ - 2 * n = (C.maslov ∘ ε.symm) x - (C.maslov ∘ ε.symm) y := by
    intro x y φ μ n hμ hn
    obtain ⟨x, rfl⟩ := ε.surjective x
    obtain ⟨y, rfl⟩ := ε.surjective y
    simp only [comp_apply, Equiv.symm_apply_apply]
    exact (hm x y _ ⟨φ, μ, fun _ => n, hμ, fun i => Subsingleton.elim i₀ i ▸ hn, by
      rw [maslovDifference, Fintype.sum_subsingleton _ i₀]⟩).symm
  have hsq := (h o).1 (ZMod 2)
  have h1 := (h o).2 2 _ hl
  rw [hz] at hl
  have hfil := fun p q => filtered_of_signedKnotDifferential_ne_zero o i₀ hMC (ZMod 2) A hJ
    (notMem_iUnion_range_union (hz ▸ hR.vanishes)) hl (p := p) (q := q)
  have hent := signedKnotDifferential_single_apply o J i₀ hMC (ZMod 2)
  refine ⟨D.Generator, inferInstance, signedKnotDifferential o J (ZMod 2), C.level ∘ ε.symm,
    C.maslov ∘ ε.symm, hsq, hfil, signedKnotDifferential_translate o J i₀ hMC (ZMod 2),
    fun p q hpq => degree_of_signedKnotEntry_ne_zero o J i₀ hMC
      (signedKnotEntry_ne_zero_of_apply o J i₀ hMC (ZMod 2) hpq), fun s => ?_, ?_⟩
  · have := finite_regionBasis (A := C.level ∘ ε.symm)
      (S := {p : ℤ × ℤ | max p.1 (p.2 - s) = 0}) fun x a b ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb
        omega
    exact (regionDim_eq_regionRank hsq hfil fun p hp r hr t _ _ _ _ => by
      simp only [Set.mem_ofPred_eq] at hp hr ⊢
      omega).symm.trans (h1 s)
  · exact Grid.isHatKnotComplex_of_equivalent hC (GridConcordance.equivalent_of_entries
      (C' := columnComplex _ _ _ hsq hfil _) ε (fun x => congrArg C.maslov (ε.symm_apply_apply x))
      (fun x => congrArg C.level (ε.symm_apply_apply x)) fun x y =>
        (columnDifferential_single _ _ _).trans ((hent _ _).trans
          ((intCast_signedKnotEntry i₀ hMC hR.isAdmissible A hJ hreg o _ _).trans (hd x y).symm)))

end FurtherProofs.LensSpaceIntegral

end
