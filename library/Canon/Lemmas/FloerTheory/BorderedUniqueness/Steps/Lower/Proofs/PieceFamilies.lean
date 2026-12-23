/-
Lemmas only: one family of the two capped pieces of a half slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.RestrictedFamilies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData
import Canon.Lemmas.FloerApplications.Based.HS.PairData

/-!
# The families of a half slide on the capped pieces

The two capped pieces of a half slide share their surface, basepoint and upper circles, and the
upper circles lie in the right core.  On the closed edge of the upper circles all their triangles
take values in the upper torus.  So for right paths near the complex structure that are standard
outside the core there is one family of both pieces near the constant one that is standard outside
the core and near any compact set of times off this edge, with regular triangles on both pieces.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_lowerFamily`: the family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A nearly symmetric path serves every smaller set about the diagonal with the same metric. -/
private theorem isNearlySymmetricPathFor_of_subset {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    {U U' : Set (SymmetricProductSpace S d)}
    {g g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ U') (hle : U' ⊆ U)
    (hg : g' = g) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk U g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk U' g' J :=
  hg ▸ FarFloer.Sutured.isNearlySymmetricPathFor_mono hdiag hle hJ

/-- The upper circles of the capped pieces lie inside the right core. -/
private theorem range_upper_subset_interior (i : Fin 2) (k : Fin H.genus) :
    range ((cappedBased L H i).upper k) ⊆ interior (rightCore L H) := by
  rintro _ ⟨s, rfl⟩
  exact right_mem_interior_rightCore L H
    (notMem_disc H (beta_notMem H k s) (closedBall_subset_ball (by norm_num)))

variable {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}

/-- **One family of both capped pieces**: for paths near the complex structure that are standard
outside the right core, standard there and near given times off the closed upper edge, with
regular triangles on both pieces. -/
theorem exists_lowerFamily (h : IsLowerTriple b b') {Ω : Set ℂ} (hΩ : IsCompact Ω)
    (hΩd : Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im})
    {M : Set (GluedSurface L H)} (D : (i : Fin 2) → AnalyticData (h.pieceSource i))
    (D' : (i : Fin 2) → AnalyticData (h.pieceTarget i))
    (Δ : (i : Fin 2) → MultiAnalyticData (h.piece i))
    (hΔ : ∀ i, (Δ i).marked = M ∧ (Δ i).nearDiagonal = (Δ 0).nearDiagonal ∧
      (Δ i).metric = (Δ 0).metric)
    (hg : (Δ 0).metric = (D 0).metric) (hg' : (Δ 0).metric = (D' 0).metric)
    (hV : (Δ 0).nearDiagonal ⊆ (D 0).nearDiagonal ∩ (D' 0).nearDiagonal) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ J J' : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface H.genus),
        J ∈ N → J' ∈ N → (D 0).IsPath J → (D' 0).IsPath J' →
        (∀ P ∈ ({J, J'} : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (gluedBased L H).Surface H.genus))),
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ a ∈ points z, a ∉ rightCore L H) →
            ∀ v : Fin H.genus → ℂ, P s z v = Complex.I • v) →
        (∀ i, ((Δ i).pairData 1 2 (by decide)).IsPath J ∧
          ((Δ i).pairData 1 2 (by decide)).IsPath J') ∧
        ∃ KR ∈ O, (∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
            (range ∘ cappedSelect b i) (range ∘ cappedSelect b' i)
            (range ∘ (cappedBased L H i).upper) M (Δ i).nearDiagonal (Δ i).metric
            (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
            J J' T KR) ∧
          (∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (gluedBased L H).Surface H.genus,
            (∃ p ∈ points y, p ∉ rightCore L H) → ∀ u : Fin H.genus → ℂ,
              KR z y u = Complex.I • u) ∧
          (∃ W : Set ℂ, IsOpen W ∧ Ω ⊆ W ∧ ∀ z ∈ W ∩ puncturedTriangle,
            ∀ (y : SymmetricProductSpace (gluedBased L H).Surface H.genus) (u : Fin H.genus → ℂ),
              KR z y u = Complex.I • u) ∧
          ∀ i, HasRegularTriangles (S := (gluedBased L H).Surface) (range ∘ cappedSelect b i)
            (range ∘ cappedSelect b' i) (range ∘ (cappedBased L H i).upper) 4 KR := by
  set z₀ : ℂ := (-(3 / 5) : ℝ) + (4 / 5 : ℝ) * Complex.I with hz₀
  have hz₀n : ‖z₀‖ = 1 := by rw [hz₀, Complex.norm_add_mul_I]; norm_num
  have hz₀e : z₀ ∈ {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} :=
    ⟨hz₀n, by norm_num [hz₀], by norm_num [hz₀]⟩
  have hmem : z₀ ∈ closedBall (0 : ℂ) 1 := by simp [hz₀n]
  -- the two pieces are two triples on one diagram
  obtain ⟨Tsz, hT, h'⟩ := exists_nhds_restrictedTriples (E := cappedBased L H 0) (ι := Fin 2)
    (a := fun i => cappedSelect b i) (b := fun i => cappedSelect b' i)
    (c := fun i => (cappedBased L H i).upper)
    (ha := fun i => ⟨(h.capped_fst i).isSmoothEmbedding, (h.capped_fst i).disjoint,
      (h.capped_fst i).w_notMem, (h.capped_fst i).component⟩)
    (hb := fun i => ⟨(h.capped_snd i).isSmoothEmbedding, (h.capped_snd i).disjoint,
      (h.capped_snd i).w_notMem, (h.capped_snd i).component⟩)
    (hc := fun _ => isDiagramFamily_upper (cappedBased L H 0))
    (hab := fun i => (h.capped_crosses i).1) (hbc := fun i => (h.capped_crosses i).2.2.1)
    (hac := fun i => (h.capped_crosses i).2.1) (h3 := fun i => (h.capped_crosses i).2.2.2)
    Δ (fun i => (hΔ i).2.1) (fun i => (hΔ i).2.2) (p := 4) (by norm_num) (by norm_num)
    (K := rightCore L H) (s := 2) (fun i k => range_upper_subset_interior i k) hΩ hmem
    (fun k => by fin_cases k <;> norm_num [hz₀, Complex.ext_iff])
    (fun hz => disjoint_left.1 hΩd hz hz₀e)
    (fun i u x y v hu => by
      rw [diskExtension, dif_pos hmem]
      exact hu.2.2.2.2.2 ⟨z₀, hmem⟩ hz₀n hz₀e.2.1 hz₀e.2.2)
  refine ⟨Tsz, hT, fun O hO => ?_⟩
  obtain ⟨N, hN, hNO⟩ := h' O hO
  refine ⟨N, hN, fun J J' hJN hJN' hJ hJ' hJK => ?_⟩
  obtain ⟨J₀, hJ₀⟩ := (Δ 0).exists_isNearlySymmetric
  have hdiag := (hJ₀ 0 1).1.2.2.2.1
  refine ⟨fun i => ⟨isNearlySymmetricPathFor_of_subset (hdiag.trans (hΔ i).2.1.symm.subset)
      ((hΔ i).2.1.subset.trans (hV.trans inter_subset_left)) ((hΔ i).2.2.trans hg) hJ,
    isNearlySymmetricPathFor_of_subset (hdiag.trans (hΔ i).2.1.symm.subset)
      ((hΔ i).2.1.subset.trans (hV.trans inter_subset_right)) ((hΔ i).2.2.trans hg') hJ'⟩, ?_⟩
  obtain ⟨KR, hKR, hfam, hout, hin, hreg⟩ := hNO
    ![complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus), J, J']
    (fun k => by
      fin_cases k
      exacts [mem_of_mem_nhds hN, hJN, hJN'])
    (fun k => by
      fin_cases k
      exacts [ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag _,
        isNearlySymmetricPathFor_of_subset hdiag (hV.trans inter_subset_left) hg hJ,
        isNearlySymmetricPathFor_of_subset hdiag (hV.trans inter_subset_right) hg' hJ'])
    (fun k => by
      fin_cases k
      exacts [fun _ _ _ _ _ => rfl, hJK J (mem_insert _ _), hJK J' (mem_insert_of_mem _ rfl)])
    (fun k hk => by
      fin_cases k
      · exact fun _ _ _ _ => rfl
      all_goals exact (disjoint_left.1 hΩd hk (by norm_num)).elim)
  refine ⟨KR, hKR, fun i => ?_, hout, hin, hreg⟩
  have := hfam i
  rw [(hΔ i).1] at this
  rw [(hΔ i).2.1, (hΔ i).2.2]
  exact this

end FloerTheory.BorderedUniqueness.Lower

end
