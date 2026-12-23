/-
The complex of a generic path of the data of Υ.
-/
import Canon.GridConcordance.Invariance.Proofs
import Canon.KnotFloer.Upsilon
import Canon.Lemmas.FurtherTheory.KnotFloer.KnotComplexLaws
import Canon.Lemmas.FloerAnalysis.ALG.TopClass
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.Grid.OneGeneratorTau
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.OneGenerator
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.KnotFloer.Upsilon.DataCompact
import Canon.Lemmas.FurtherNotions.Upsilon.Modified
import Canon.Lemmas.FurtherNotions.Upsilon.Proofs.Square

/-!
# The complex of a generic path of the data of Υ

At a generic path of data for `Υ` the complex `CF⁻` of the knot has finitely many generators, its
square is zero, at `U = 0` it has the homology of the sphere in the normalised Maslov grading, and
the Alexander gradings differ by integers.  The disks that count have one multiplicity, which is not
negative, at the second basepoint.

## Main results

* `FurtherNotions.Upsilon.holdsForGenericPath_multiplicity`: the multiplicities at the second basepoint.
* `FurtherNotions.Upsilon.holdsForGenericPath_pathLaws`: the complex.
-/

open Set HeegaardFloer KnotFloer FloerAnalysis
open Metric (sphere)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Upsilon

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The square of the differential is zero at a generic path, and normalised gradings have the
differences of all relative gradings. -/
theorem holdsForGenericPath_sub_eq (h : IsUpsilon.IsData a b w z B V η K) :
    HoldsForGenericPath h.2.2.2 fun J => ∀ M A,
      IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A →
        minusDifferential a b (fun _ : Fin 1 => w) J ∘ₗ
          minusDifferential a b (fun _ : Fin 1 => w) J = 0 ∧
        ∀ M' A', IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M' A' →
          ∀ x y, M x - M y = M' x - M' y ∧ A x 0 - A y 0 = A' x - A' y := by
  obtain ⟨hdiag, hB, hV, hT⟩ := h
  obtain ⟨hza, hzb⟩ := FurtherTheory.SurgeryCone.notMem_of_isDiagramOf hdiag
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hdiag
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := Grid.subsingleton_torus_inter_zero a b
    refine ⟨univ, IsGδ.univ, dense_univ, fun J _ M A hMA => ?_⟩
    rw [(MinusLaws.eq_zero_of_subsingleton hMA).1]
    refine ⟨LinearMap.comp_zero _, fun M' A' _ x y => ?_⟩
    rw [Subsingleton.elim x y]
    simp
  have hw : ι ∘ ![w] = ![ι w] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hz : ι ∘ ![z] = ![ι z] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [← hw] at hc hknot
  rw [← hz] at hknot
  obtain ⟨la, lb, -, hl, -⟩ := PointedDiagram.exists_lifts_of_isComplex hc
  have hι := hc.complexStructure.isEmbedding.injective
  obtain rfl : a = range ∘ la := funext fun k => by
    rw [ha, show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  obtain rfl : b = range ∘ lb := funext fun k => by
    rw [hb, show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  let D := PointedDiagram.ofComplex (w' := ![w]) hc hd hl fun _ => rfl
  let P : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  have hK := Grid.isKnotDiagramOf_ofComplex hc hd hl (fun _ => rfl) hknot
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_comp_self (D := D) (0 : Fin 1) P hV rfl hK
  refine ⟨U, hU, hUd, fun J hJ M A hMA => ⟨hUP J hJ, fun M' A' h' x y => ?_⟩⟩
  obtain ⟨φ, f, -, μ, hf, hμ, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf hK x y
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
  have hn := (hf w (D.w_notMem (0 : Fin 1)) _).2 rfl
  have h1 := hMA.1 x y φ μ (fun _ => f w) hμ fun _ => hn
  have h2 := hMA.2.1 x y φ 0 (fun _ => f w) (fun _ => m) (fun _ _ => hn) fun _ _ => hm
  have h3 := h'.1 x y φ μ _ hμ hn
  have h4 := h'.2 x y φ _ _ hn hm
  simp only [maslovDifference, Fin.sum_univ_one] at h1
  simp only [alexanderDifference, id, Subsingleton.elim _ (0 : Fin 1), Finset.filter_true,
    Fin.sum_univ_one] at h2
  refine ⟨h1.trans h3.symm, h2.trans ?_⟩
  exact_mod_cast h4.symm

/-- Of the gradings with given differences the one with the top class in grading zero is the one in
which the complex at `U = 0` has the homology of the sphere. -/
theorem isSphereHomology_of_sub_eq {G : Type*} [Finite G]
    {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))} {M M' : G → ℤ}
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1)) (hd : δ ∘ₗ δ = 0)
    (hS : IsKnotFilteredComplex.IsSphereHomology (constantPart δ) M')
    (hsub : ∀ x y, M x - M y = M' x - M' y)
    (htop : ∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ)
    (hpos : ∀ e, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ) :
    IsKnotFilteredComplex.IsSphereHomology (constantPart δ) M := by
  obtain ⟨x₀⟩ : Nonempty G := by
    obtain ⟨c, -, -, hc, -⟩ := hS
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hc ⟨0, Subsingleton.elim _ _⟩
  have hM' : M' = fun x => M x - (M x₀ - M' x₀) := funext fun x => by
    have := hsub x x₀
    omega
  rw [hM'] at hS
  simpa [eq_zero_of_isSphereHomology_sub hM hd hS htop hpos] using hS

/-- **The multiplicities at the second basepoint.** A class of disks with a holomorphic disk has one
multiplicity there, and it is not negative. -/
theorem holdsForGenericPath_multiplicity (h : IsUpsilon.IsData a b w z B V η K) :
    HoldsForGenericPath h.2.2.2 fun J => ∀ (x y : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus a) (torus b) x y),
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty →
        ∃ n : ℕ, ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n := by
  obtain ⟨hdiag, hB, hV, hT⟩ := h
  obtain ⟨hza, hzb⟩ := FurtherTheory.SurgeryCone.notMem_of_isDiagramOf hdiag
  obtain ⟨H₁, H₂, α, β, ι, -, hc, ha, hb⟩ := hdiag
  have hι := hc.complexStructure.isEmbedding.continuous
  have hca : ∀ k, IsClosed (a k) := fun k => ha k ▸ (isCompact_range
    (hc.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed.preimage hι
  have hcb : ∀ k, IsClosed (b k) := fun k => hb k ▸ (isCompact_range
    (hc.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed.preimage hι
  obtain ⟨J₀, ⟨-, -, hVo, -, hBV, -⟩, -⟩ := id hT
  refine ⟨univ, IsGδ.univ, dense_univ, fun J _ x y φ ⟨_, u, hu, _⟩ => ?_⟩
  obtain ⟨n, hn, huniq⟩ := CLS.existsUnique_hasClassMultiplicity hza hzb φ
  have hn0 := hasClassMultiplicity_nonneg hca hcb hB hVo hBV J.2.1.2.1 hu (p := z)
    (by simp [hza, hzb]) hn
  lift n to ℕ using hn0
  exact ⟨n, fun m => ⟨huniq m, fun hm => hm ▸ hn⟩⟩

/-- **The complex of a generic path** of data for `Υ`, with normalised gradings. -/
theorem holdsForGenericPath_pathLaws (h : IsUpsilon.IsData a b w z B V η K) :
    HoldsForGenericPath h.2.2.2 fun J => ∀ M A,
      IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A →
        PathLaws a b w z J M A := by
  have := h.compactSpace
  obtain ⟨C₀, -, hC₀, -⟩ :=
    GridConcordance.exists_hatComplex_invariant_and_existsUnique_isTau_proved K
  have hgen : HoldsForGenericPath h.2.2.2 fun J =>
      ∃ C, GridConcordance.IsHolomorphicHatComplex a b w z J K C ∧ C.Equivalent C₀ := by
    obtain ⟨⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩, hB, hV, hT⟩ := h
    exact hC₀ K S d H₁ H₂ α β ι a b w z B V η (.refl K) hknot hc ha hb hB hV hT
  obtain ⟨U, hU, hUd, hUP⟩ := hgen.and_of_compactSpace
    ((holdsForGenericPath_sub_eq h).and_of_compactSpace (holdsForGenericPath_multiplicity h))
  refine ⟨U, hU, hUd, fun J hJ M A hMA => ?_⟩
  obtain ⟨⟨C, ⟨M', A', δ, P, F, hF, e, -⟩, -⟩, hJ', hmult⟩ := hUP J hJ
  obtain ⟨hsq, hsub⟩ := hJ' M A hMA
  have hfin : Finite ↥(torus a ∩ torus b) := Finite.of_equiv _ e
  have hrel := hF.relative
  have hsub' := hsub M' A' hrel
  refine ⟨hfin, hMA, hmult, hsq, ?_, fun x y => ⟨A' x - A' y, by exact_mod_cast (hsub' x y).2⟩⟩
  -- the differential of the knot-filtered complex at `U = 0`
  have hhat : IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk a b w J.1 =
      constantPart (minusDifferential a b (fun _ : Fin 1 => w) J.1) := by
    refine Eq.trans ?_ (Grid.constantPart_minusDifferential_eq hMA.1).symm
    unfold IsKnotFilteredComplex.hatDifferential hatFloerDifferential
    refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
    refine HatDifferential.diskCount_congr fun φ h1 => ?_
    have hφ := hrel.1 x y φ
    refine ⟨fun h0 => ⟨fun μ hμ => ?_, fun _ => ⟨fun n => ?_, fun n => ?_⟩⟩,
      fun h => ((h.2 0).1 0).2 rfl⟩
    · linarith [hφ 1 0 h1 h0, hφ μ 0 hμ h0]
    all_goals exact ⟨fun hn => by linarith [hφ 1 0 h1 h0, hφ 1 n h1 hn], fun hn => hn ▸ h0⟩
  have hS := hF.hat_homology
  rw [hhat] at hS
  exact isSphereHomology_of_sub_eq (G := ↥(torus a ∩ torus b)) (fun e c hc =>
    Grid.map_mem_maslovPiece (fun x => Grid.minusDifferential_single_mem hMA.1 x) hc) hsq hS
    (fun x y => (hsub' x y).1) hMA.2.2.1 hMA.2.2.2.1

end FurtherNotions.Upsilon
