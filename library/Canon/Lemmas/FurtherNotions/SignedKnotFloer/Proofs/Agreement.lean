/-
Lemmas only: signed knot Floer homology of a diagram is signed grid homology.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SpannedDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.Normalisation
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.UnmarkedBasepoints

/-!
# Signed knot Floer homology and signed grid homology

The signed count of the rigid discs that avoid both basepoints of a doubly pointed Heegaard diagram
of a knot has, for a generic path, every system of orientations and every ring, in each bidegree the
hat homology of the grids of the knot with signs.

## Main results

* `FurtherNotions.SignedKnotFloer.holdsForGenericPath_linearEquiv_gridHomology`.
-/

open Set Function Finsupp HeegaardFloer GridConcordance FloerAnalysis FarFloer.Signs
open AnalyticDiagram.integralHomology (IsCounted)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Positive genus.**  For relative gradings of a diagram with circles, the signed count has the
integral hat groups of every grid of the knot, up to a shift. -/
theorem holdsForGenericPath_exists_shift (hd : 0 < d)
    (hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K) (hB : MeetsEveryRegion a b B)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) :
    HoldsForGenericPath hT fun J =>
      ∀ (o : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V η J}
          (torus a) (torus b)) (δ : (↥(torus a ∩ torus b) →₀ ℤ) →ₗ[ℤ] (↥(torus a ∩ torus b) →₀ ℤ)),
        IsSignedCount o w z J δ → ∀ {M A : ↥(torus a ∩ torus b) → ℤ},
          IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A →
        ∀ {n : ℕ} {E : _root_.Grid.Diagram n}, E.Presents K →
          ∀ (Sg : _root_.Grid.SignAssignment n) (i : Fin n), ∃ c : ℤ × ℤ, ∀ b' : ℤ × ℤ,
            Nonempty (supportedHomology δ {x | (M x, A x) = b' + c}
              {x | (M x, A x) = b' + c + (1, 0)} ≃+
                E.gridHomology ℤ Sg.sign {i} b'.1 fun _ => (b'.2 : ℚ)) := by
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hdiag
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
  have hK := Grid.isKnotDiagramOf_ofComplex hc hd hl (fun _ => rfl) hknot
  let P : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  obtain ⟨U, hU, hUd, h⟩ :=
    holdsForGenericPath_bidegreeGroup_of_nearlySymmetricData (D := D) ![z] rfl hK P hV
  refine ⟨U, hU, hUd, fun J hJ o δ hδ M A hMA n E hE Sg i => ?_⟩
  obtain ⟨m, rfl⟩ := hE.exists_add_two
  set Z := (Set.finite_range ![z]).toFinset
  have hZ : Z = {z} := by
    ext p
    simp [Z]
  have hN : IsBigrading D Z fun x => (M x, A x) := by
    refine ⟨?_, fun x y φ c n hc hn => ?_⟩
    · rintro x y _ ⟨φ, μ, nw, hμ, hn, rfl⟩
      rw [maslovDifference]
      exact (hMA.1 x y φ μ (nw (0 : Fin 1)) hμ (hn (0 : Fin 1))).trans (by simp)
    · rw [hZ, Finset.sum_singleton]
      exact hMA.2 x y φ c (n z) (hc (0 : Fin 1)) (hn z (hZ ▸ Finset.mem_singleton_self z))
  have hδ' : δ = blockedDifferential (D := D) Z o J.1 := by
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    refine ((hδ x y).trans Int.cast_id).trans (Eq.trans ?_
      (blockedDifferential_single_apply (D := D) (z := Z) o J.1 x y).symm)
    refine congrArg (o.signedCount J.1 x y) (funext fun φ => propext ?_)
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := D) φ
    refine ⟨fun h => ⟨fun ν hν => (h.1.1 ν).1 hν, fun i => ?_, fun p hp => ?_⟩, fun h => ?_⟩
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h.1.2
    · obtain rfl := Finset.mem_singleton.1 (hZ ▸ hp)
      exact h.2.2
    · obtain rfl := h.1 μ hμ
      exact (isCounted_and_iff hMA φ).2 ⟨hμ, (h.2.1 (0 : Fin 1) 0).2 rfl,
        (h.2.2 z (hZ ▸ Finset.mem_singleton_self z) 0).2 rfl⟩
  rw [hδ']
  exact h J hJ o _ hN E hE Sg i

/-- **Genus zero.**  A knot with a diagram without circles has one integral hat group, and this is
infinite cyclic: up to a shift the hat groups of its grids are those of one generator. -/
theorem exists_shift_of_genus_zero {a b : Fin 0 → Set S}
    (hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K) {n : ℕ} {E : _root_.Grid.Diagram n}
    (hE : E.Presents K) (Sg : _root_.Grid.SignAssignment n) (i : Fin n) {G₀ : Type*} [Unique G₀]
    (N : G₀ → ℤ × ℤ) :
    ∃ c : ℤ × ℤ, ∀ b' : ℤ × ℤ, Nonempty (supportedHomology (0 : (G₀ →₀ ℤ) →ₗ[ℤ] (G₀ →₀ ℤ))
      {x | N x = b' + c} {x | N x = b' + c + (1, 0)} ≃+
        E.gridHomology ℤ Sg.sign {i} b'.1 fun _ => (b'.2 : ℚ)) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨D, z', hk, -, hK, -, hsub⟩ := Grid.exists_isKnotDiagramOf_genus_one_of_isDiagramOf hdiag
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨o⟩ := nonempty_pointedOrientation A
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D z' hK
  obtain ⟨H₁, H₂, ι, hι, -⟩ := id hK
  obtain ⟨N₁, hN₁⟩ := exists_isBigrading
    (PointedDiagram.IsDiagramOf.isSpanned ⟨H₁, H₂, ι, hι⟩) hR.vanishes
  obtain ⟨J, hJ⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
    (holdsForGenericPath_bidegreeGroup_addEquiv_gridGroup z' hk hK A)
  obtain ⟨m, rfl⟩ := hE.exists_add_two
  obtain ⟨c, hc⟩ := hJ o N₁ hN₁ E hE Sg i
  -- the signed count lowers the degree, so it vanishes on one generator
  have hzero : blockedDifferential (Set.finite_range z').toFinset o J = 0 :=
    lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => by
      by_contra hne
      have h := hN₁.blockedDifferential_single_mem o J x (Finsupp.mem_support_iff.2 hne)
      have h' : N₁ y = N₁ x - (1, 0) := h
      rw [Subsingleton.elim y x, eq_sub_iff_add_eq, add_eq_left] at h'
      simp at h')
  obtain ⟨x₀⟩ : Nonempty D.Generator := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨b', hb'⟩ := exists_nontrivial_gridHomology hE i
    rw [← E.gridHomology_eq_of_two_eq_zero (by decide) Sg.sign] at hb'
    obtain ⟨e, he⟩ := E.exists_nontrivial_gridHomology_of_zmod Sg {i} _ hb'
    have hs : Subsingleton (bidegreeGroup D (Set.finite_range z').toFinset o J N₁
        ((e, b'.2) + c)) := inferInstanceAs (Subsingleton (_ ⧸ _))
    exact not_subsingleton _ ((hc (e, b'.2)).some.toEquiv.subsingleton_congr.1 hs)
  have : Unique D.Generator := ⟨⟨x₀⟩, fun x => Subsingleton.elim x x₀⟩
  refine ⟨c + (N default - N₁ x₀), fun b' => ?_⟩
  have h := nonempty_supportedHomology_image_linearEquiv (Equiv.ofUnique D.Generator G₀)
    (fun _ => 1) (blockedDifferential (Set.finite_range z').toFinset o J) 0
    (fun x y => by simp [hzero])
    {x | N₁ x = b' + c} {x | N₁ x = b' + c + (1, 0)}
  have himage : ∀ p : ℤ × ℤ, Equiv.ofUnique D.Generator G₀ '' {x | N₁ x = p} =
      {y | N y = p + (N default - N₁ x₀)} := fun p => by
    ext y
    rw [Unique.eq_default y]
    constructor
    · rintro ⟨x, rfl : N₁ x = p, -⟩
      rw [Subsingleton.elim x x₀]
      exact (add_sub_cancel _ _).symm
    · intro hp
      have hp' : N default = p + (N default - N₁ x₀) := hp
      exact ⟨x₀, by rw [← add_sub_assoc, add_comm, add_sub_assoc, left_eq_add, sub_eq_zero] at hp'
                    exact hp'.symm, Subsingleton.elim _ _⟩
  rw [himage, himage] at h
  have e₁ : b' + (c + (N default - N₁ x₀)) = b' + c + (N default - N₁ x₀) := (add_assoc _ _ _).symm
  rw [e₁, add_right_comm _ _ ((1 : ℤ), (0 : ℤ))]
  exact ⟨h.some.symm.toAddEquiv.trans (hc b').some⟩

/-- **Signed knot Floer homology is signed grid homology.**  For a generic path on a doubly pointed
diagram of a knot there are normalised gradings, for which every system of orientations has in each
bidegree and over every ring the hat groups of every grid of the knot. -/
theorem holdsForGenericPath_linearEquiv_gridHomology
    (hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K) (hB : MeetsEveryRegion a b B)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) :
    HoldsForGenericPath hT fun J => ∃ M A δ' P F, IsKnotFilteredComplex a b w z J K M A δ' P F ∧
      ∀ (o : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V η J}
          (torus a) (torus b)) {R : Type*} [CommRing R] {δ : (↥(torus a ∩ torus b) →₀ R) →ₗ[R]
          (↥(torus a ∩ torus b) →₀ R)}, IsSignedCount o w z J δ →
        ∀ {n : ℕ} {E : _root_.Grid.Diagram n}, E.Presents K →
          ∀ (Sg : _root_.Grid.SignAssignment n) (i : Fin n) (m s : ℤ),
            Nonempty (supportedHomology δ {x | M x = m ∧ A x = s} {x | M x = m + 1 ∧ A x = s} ≃ₗ[R]
              E.gridHomology R Sg.sign {i} m fun _ => (s : ℚ)) := by
  have hn := holdsForGenericPath_normalised hdiag hB hV hT
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨U, hU, hUd, h⟩ := hn
    refine ⟨U, hU, hUd, fun J hJ => ?_⟩
    obtain ⟨M, A, δ', P, F, hC, h⟩ := h J hJ
    refine ⟨M, A, δ', P, F, hC, fun o R _ δ hδ n E hE Sg i =>
      h o hE Sg i (fun δ₀ hδ₀ => ?_) hδ⟩
    obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter a b
    have hu' : Unique ↥(torus a ∩ torus b) := hu
    obtain rfl := eq_zero_of_subsingleton hC.relative hδ₀
    exact exists_shift_of_genus_zero hdiag hE Sg i _
  · have : CompactSpace S := by
      obtain ⟨H₁, H₂, α, β, ι, -, hc, -, -⟩ := hdiag
      exact INV.compactSpace_surface hc
    obtain ⟨U, hU, hUd, h⟩ :=
      hn.and_of_compactSpace (holdsForGenericPath_exists_shift hd hdiag hB hV hT)
    refine ⟨U, hU, hUd, fun J hJ => ?_⟩
    obtain ⟨⟨M, A, δ', P, F, hC, h₁⟩, h₂⟩ := h J hJ
    exact ⟨M, A, δ', P, F, hC, fun o R _ δ hδ n E hE Sg i =>
      h₁ o hE Sg i (fun δ₀ hδ₀ => h₂ o δ₀ hδ₀ hC.relative hE Sg i) hδ⟩

end FurtherNotions.SignedKnotFloer

end
