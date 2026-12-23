/-
The hat groups of a link from holomorphic discs are those of its grid diagrams.
-/
import Canon.Grid.KnotFloer.Proofs
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkAgreement.EulerCharacteristic

/-!
# The two forms of the hat groups of a link

The hat link Floer homology of a link in the three-sphere is defined by holomorphic discs on a
Heegaard diagram with one pair of basepoints on every component.  Over the field with two elements
it is the grid homology of every grid diagram of the link, with one variable on every component set
to zero, and its Euler characteristics are those of the grid homology over the integers.

## Main results

* `FurtherNotions.KnotFloer.holdsForGenericPath_isFilteredComplex`: the minus complex of a link is a
  filtered complex at a generic path.
* `FurtherNotions.KnotFloer.holdsForGenericPath_hatLinkHomology`: the comparison.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Link Module
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- **The minus complex of a link is filtered**: at a generic path this holds for all gradings that
change along the classes of discs by the Maslov index and the multiplicities. -/
theorem holdsForGenericPath_isFilteredComplex (P : LinkPointed l)
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id) (hadm : P.D.IsAdmissible)
    (A : NearlySymmetricData P.D)
    (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper))) :
    A.HoldsForGenericPath fun J => ∀ M L', P.IsRelativeGrading id M L' →
      _root_.Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id L')
        (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J) := by
  refine P.holdsForGenericPath_of_good A hA (fun w' J => ∀ M L', P.IsRelativeGrading id M L' →
      _root_.Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id L') (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) w' J))
    (fun w' hw' J h M L' hML => ?_) fun w' hw' a J hJ M L' hML => ?_
  · rw [← minusDifferential_eq_of_mem_region P.D P.w w' P.w_mem_offCurves hw' J]
    exact h M L' hML
  obtain ⟨z', hz', hinj, hpush⟩ := P.exists_withZ_areDiffeomorphic hP.z_mem_offCurves w' hw'
  have hc := (hP.isComparable hadm).moved_withZ w' hw' hz' (hinj hP.injective_z)
  have hW := (LinkPointed.IsOverSphereTower.of_isDiagramOfLink hP hadm).of_isMove
    (.inl hpush.symm) hc.isAdmissible
  have hsq := hW.differential_comp_self BDC.moveInputs (fun D A hnice =>
    (counts_in_nice_diagrams_polygonDomain D A hnice).imp fun S ⟨hS, hd, h⟩ =>
      ⟨hS, hd, fun K hK x y φ hw hμ =>
        ⟨fun f hf hp => ((h K hK x y φ hw hμ).1 f hf hp).2, (h K hK x y φ hw hμ).2⟩⟩) hc hJ
  exact LinkPointed.IsGood.isFilteredComplex hJ
    (LinkPointed.IsValid.moved P w' hw' (hP.isComparable hadm).isValid) hsq
    ((P.isRelativeGrading_moved_iff w' hw').2 hML)

variable {n : ℕ} {G : Diagram n} {start : Fin l → Fin n}
  {g : ℕ} {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {α β : Fin (g + l - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w z : Fin l → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {a b : Fin (g + l - 1) → Circle → S} {w' z' : Fin l → S}
  {B : Set S} {W : Set (SymmetricProductSpace S (g + l - 1))}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- On an admissible diagram of a link with one pair of basepoints on every component, a generic
path has gradings for which the minus complex is filtered and the hat groups over the field with two
elements are the grid homology groups. -/
theorem holdsForGenericPath_linearEquiv_gridHomology (hl : 1 ≤ l) (hG : G.PresentsAt start L)
    (hL : Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L)
    (hwzL : ∀ i, w i ∈ range (L i) ∧ z i ∈ range (L i))
    (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    (hcross : ∀ i j s t, α i s = β j t → ∃ ε, Manifold3.IsHeegaardCrossing
      (Manifold.sphereOrientation 3) H₁ H₂ (α i) (β j) s t ε)
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
    (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀)
    (hB : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
    (hW : Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) :
    HoldsForGenericPath hT fun J =>
      ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
        (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin l → ℚ)
        (hMA : IsGrading (range ∘ a) (range ∘ b) w' z' J id M A),
        _root_.Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
          (alexanderLevel id A) (minusDifferential (range ∘ a) (range ∘ b) w' J) ∧
        (∀ i, z' i ∈ offCurves (range ∘ a) (range ∘ b)) ∧
        ∀ (e : ℤ) (s : G.Component → ℚ),
          Nonempty (hatLinkHomology (range ∘ a) (range ∘ b) w' z' J hMA e
              (fun i => s (G.comp (start i))) ≃ₗ[ZMod 2]
            G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) e s) := by
  have h1 := ((gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved L hl G start
    hG).2 g H₁ H₂ α β w z hL hwzL hadm hcross S ι a b w' z' hc hab hwz).2 B W η hT hB hW
  rcases Nat.eq_zero_or_pos (g + l - 1) with h0 | hd
  · -- without circles the differential vanishes
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ l = 1 := ⟨by omega, by omega⟩
    obtain ⟨U, hU, hUd, hUP⟩ := h1
    refine ⟨U, hU, hUd, fun J hJ => ?_⟩
    obtain ⟨M, A, hMA, -, h⟩ := hUP J hJ
    obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter (range ∘ a) (range ∘ b)
    have hz : ∀ i, z' i ∈ offCurves (range ∘ a) (range ∘ b) := fun i h =>
      h.elim (fun h => (mem_iUnion.1 h).elim fun k _ => k.elim0)
        fun h => (mem_iUnion.1 h).elim fun k _ => k.elim0
    have hY : _root_.Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id A) (minusDifferential (range ∘ a) (range ∘ b) w' J.1) := by
      have : Fintype ↥(torus (range ∘ a) ∩ torus (range ∘ b)) := hu.fintype
      rw [minusDifferential_eq_zero_of_genus_zero (range ∘ a) (range ∘ b) w' J.1]
      refine MinusLaws.isFilteredComplex M id A 0 ?_ ?_ ?_ <;> simp
    exact ⟨M, A, hMA, hY, hz,
      nonempty_hatHomology_linearEquiv_gridHomology hMA.1 hMA.2.1 hz hY hG h⟩
  obtain rfl : z = ι ∘ z' := funext fun i => ((hwz i).2).symm
  let P := LinkPointed.ofComplex hc hd hab (fun i => (hwz i).1) z'
  let A : NearlySymmetricData P.D := ⟨B, W, η, hT.elim fun _ h => h.1, hB⟩
  have hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id :=
    LinkPointed.isDiagramOfLink_ofComplex hc hd hab (fun i => (hwz i).1) (fun _ => rfl) hL hwzL
  have h2 := holdsForGenericPath_isFilteredComplex P hP
    ((PointedDiagram.isAdmissible_ofComplex_iff hc hd hab fun i => (hwz i).1).2 hadm) A hW
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_and h2 (A := A) h1
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨hY, M, A', hMA, -, h⟩ := hUP J hJ
  have := P.D.finite_generator
  exact ⟨M, A', hMA, hY M A' ⟨hMA.1, hMA.2.1⟩, hP.z_mem_offCurves,
    nonempty_hatHomology_linearEquiv_gridHomology hMA.1 hMA.2.1 hP.z_mem_offCurves
      (hY M A' ⟨hMA.1, hMA.2.1⟩) hG h⟩

/-- **The hat groups of a link are those of its grid diagrams.**  On an admissible diagram of the
link with one pair of basepoints on every component, a generic path has gradings with which the
groups over the field with two elements are the grid homology groups.  The integral groups of the
grid diagram have the same Euler characteristic in every Alexander multi-grading. -/
theorem holdsForGenericPath_hatLinkHomology (hl : 1 ≤ l) (hG : G.PresentsAt start L)
    (hL : Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L)
    (hwzL : ∀ i, w i ∈ range (L i) ∧ z i ∈ range (L i))
    (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    (hcross : ∀ i j s t, α i s = β j t → ∃ ε, Manifold3.IsHeegaardCrossing
      (Manifold.sphereOrientation 3) H₁ H₂ (α i) (β j) s t ε)
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
    (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀)
    (hB : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
    (hW : Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) :
    HoldsForGenericPath hT fun J =>
      ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
        (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin l → ℚ)
        (hMA : IsGrading (range ∘ a) (range ∘ b) w' z' J id M A),
        (∀ (e : ℤ) (s : G.Component → ℚ),
          Nonempty (hatLinkHomology (range ∘ a) (range ∘ b) w' z' J hMA e
              (fun i => s (G.comp (start i))) ≃ₗ[ZMod 2]
            G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) e s)) ∧
        ∀ (T : Grid.SignAssignment n) (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}),
          (∀ c, u.1 c ∈ range start) → ∀ s : G.Component → ℚ,
            ∑ᶠ e : ℤ, (e.negOnePow : ℤ) * (finrank ℤ (KnotFloer.hatLinkHomology G T u e s) : ℤ) =
              ∑ᶠ e : ℤ, (e.negOnePow : ℤ) * (finrank (ZMod 2) (hatLinkHomology (range ∘ a)
                (range ∘ b) w' z' J hMA e fun i => s (G.comp (start i))) : ℤ) := by
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_linearEquiv_gridHomology hl hG hL hwzL hadm hcross
    hc hab hwz hT hB hW
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨M, A, hMA, -, -, h⟩ := hUP J hJ
  refine ⟨M, A, hMA, h, fun T u hu s => ?_⟩
  rw [finsum_negOnePow_finrank_hatLinkHomology G T u s, show Finset.univ.image u.1 =
    Finset.univ.image start from ?_]
  · exact finsum_congr fun e => by rw [LinearEquiv.finrank_eq (h e s).some]
  refine Finset.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨i, hi⟩ := hu c
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj⟩ := hu (G.comp (start i))
    refine Finset.mem_image.2 ⟨_, Finset.mem_univ (G.comp (start i)), ?_⟩
    rw [← hj, hG.bijective.injective (show G.comp (start j) = G.comp (start i) by rw [hj, u.2])]

end FurtherNotions.KnotFloer
