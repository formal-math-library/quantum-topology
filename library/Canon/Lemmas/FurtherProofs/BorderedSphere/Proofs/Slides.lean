/-
Invariance of the type A module of a manifold whose boundary is a sphere.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerReduction
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.TypeAInvariance
import Canon.Lemmas.FurtherProofs.BorderedSphere.MatchedNice
import Canon.Lemmas.FurtherProofs.BorderedSphere.Modules
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.Cells
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.ClosedMoves
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.Counts

/-!
# Type A modules of manifolds with sphere boundary

The type A module of a nice diagram with sphere boundary is the hat complex of the closed diagram
of its circles.  Slides join the closed diagrams by admissible moves, so the hat complexes are
homotopy equivalent, and so are the modules.

## Main results

* `FurtherProofs.BorderedSphere.haveNearModule_of_isSlide`: slides keep the module.
* `FurtherProofs.BorderedSphere.typeAInvariant`: invariance of the type A module.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer BorderedFloer BorderedFloer.Gluing FloerAnalysis
open FloerTheory.BorderedMoves FloerTheory.BorderedPairing FloerTheory.BorderedNice
open FurtherProofs.BorderedGlue FurtherProofs.BorderedInvariance

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} {S T : AnalyticBorderedDiagram Z}

/-- In nice diagrams the curves without chords are counted by the rigid domains. -/
theorem curveCount_nil (hn : IsNiceBordered S) {V : Set S.Surface} (hV : V ∈ 𝓝 S.puncture)
    {J : S.StructureFamily}
    (hJ : (J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, ℂ) S.Surface) ∈ S.structuresSplitOver V)
    (x y : S.Generator) : S.curveCount J x y [] = (rigidDomains S x y []).ncard := by
  refine curveCount_eq_ncard hV hJ fun n hn' => ?_
  obtain ⟨C⟩ := nonempty_cell hn hn'
  exact BorderedCells.exists_moduliSpace_eq_singleton C hn'.2.1 hJ

/-- Filtered homotopy equivalent complexes are homotopy equivalent. -/
theorem isChainHomotopyEquivalent_of_filtered {G G' Γ : Type*} [Preorder Γ]
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] G →₀ ZMod 2} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] G' →₀ ZMod 2}
    {deg : G → G → ℤ → Prop} {deg' : G' → G' → ℤ → Prop} {A : G → Γ} {A' : G' → Γ}
    (h : AreFilteredHomotopyEquivalent d deg A d' deg' A') : IsChainHomotopyEquivalent d d' := by
  obtain ⟨-, -, f, g, k, k', R, -, -, -, -, -, hf, hg, hgf, hfg⟩ := h
  refine ⟨f, g, k, k', hf.symm, hg.symm, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · rw [add_assoc, hgf]
    exact (add_sub_cancel x (g (f x))).symm
  · rw [add_assoc, hfg]
    exact (add_sub_cancel x (f (g x))).symm

/-- On a nice closed diagram a generic path counts polygons. -/
theorem holdsForGenericPath_countsAsNice (hd : 0 < S.genus) (hn : (pointed S).IsNice)
    (A : AnalyticData (closedDiagram S hd)) :
    A.HoldsForGenericPath fun J => BP.CountsAsNice (closedDiagram S hd) J := by
  obtain ⟨G, hG, hGd, h⟩ := counts_in_nice_diagrams_polygonDomain (closedDiagram S hd) A
    (isNiceDiagram_closedDiagram hd hn)
  exact ⟨G, hG, hGd, fun J hJ x y φ hfree hind => ⟨fun f hf hpoly =>
    ((h J hJ x y φ hfree hind).1 f hf hpoly).2, (h J hJ x y φ hfree hind).2⟩⟩

/-- **Nice diagrams with joined closed diagrams** have equivalent modules, where the curves are
counted by the rigid domains. -/
theorem isHomotopyEquivalent_of_joined (hS : 0 < S.genus) (hT : 0 < T.genus) (hgS : 2 ≤ S.genus)
    (hgT : 2 ≤ T.genus) (hnS : (pointed S).IsNice) (hnT : (pointed T).IsNice)
    (h : (closedDiagram S hS).AreJoinedByAdmissibleMoves ∅ (closedDiagram T hT) ∅)
    {M M' : AInfinityModule (borderedDGA Z)} (e : M.Gen ≃ S.Generator) (e' : M'.Gen ≃ T.Generator)
    (he : ∀ a b, M.op [] a b = (rigidDomains S (e a) (e b) []).ncard)
    (he' : ∀ a b, M'.op [] a b = (rigidDomains T (e' a) (e' b) []).ncard) :
    M.IsHomotopyEquivalent M' := by
  obtain ⟨A⟩ := BDC.moveInputs.nonempty_data (closedDiagram S hS)
  obtain ⟨A'⟩ := BDC.moveInputs.nonempty_data (closedDiagram T hT)
  obtain ⟨U, U', hU, hU', hUU⟩ := INV.areEquivalentForAllData_of_joined BDC.moveInputs h A A'
  obtain ⟨J, hJ, hJc⟩ := BDC.moveInputs.meet _ A _ _ hU (holdsForGenericPath_countsAsNice hS hnS A)
  obtain ⟨J', hJ', hJc'⟩ :=
    BDC.moveInputs.meet _ A' _ _ hU' (holdsForGenericPath_countsAsNice hT hnT A')
  obtain ⟨g₁, hg₁⟩ := exists_equiv_hatDifferential hS hnS hgS
  obtain ⟨g₂, hg₂⟩ := exists_equiv_hatDifferential hT hnT hgT
  refine isHomotopyEquivalent_of_complexes (isChainHomotopyEquivalent_of_filtered
    (hUU J J' hJ hJ').1) (g₁.trans e.symm) (g₂.trans e'.symm) (fun x y => ?_) fun x y => ?_
  · rw [hg₁ J hJc, he]
    simp
  · rw [hg₂ J' hJc', he']
    simp

/-- **Nice diagrams** that are identified off the punctures have the same generic module, the
complex of the rigid domains. -/
theorem exists_hasGenericModule (hn : IsNiceBordered S) (hS : S.IsProvinciallyAdmissible) :
    ∃ M : AInfinityModule (borderedDGA Z),
      (∀ T, Nonempty (EndMatch S T) → HasGenericModule M T) ∧ ∃ e : M.Gen ≃ S.Generator,
        ∀ a b, M.op [] a b = (rigidDomains S (e a) (e b) []).ncard := by
  have hcount : ∀ {H : AnalyticBorderedDiagram Z}, IsNiceBordered H → ∀ {V : Set H.Surface},
      V ∈ 𝓝 H.puncture → ∀ {J : H.StructureFamily},
      (J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V →
      ∀ ρs, (ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) → ∀ x y,
        H.curveCount J x y ρs = (rigidDomains H x y ρs).ncard := by
    rintro H hH V hV J hJ _ (rfl | ⟨c, -, -⟩) x y
    exacts [curveCount_nil hH hV hJ x y, c.1.elim0]
  obtain ⟨V, hV, hp, -, J, hJ, M, hM⟩ := exists_of_holdsForGenericStructure S
    (FloerTheory.Bordered.holdsForGenericStructure_typeA S hS)
  refine ⟨M, fun T ⟨e⟩ V' hV' hp' _ => ⟨univ, IsGδ.univ, dense_univ, fun J' _ M' hM' => ?_⟩, ?_⟩
  · exact (e.isHomotopyEquivalent hn (isNiceBordered_of_endMatch e hn)
      (hcount hn (hV.mem_nhds hp) hJ) (hcount (isNiceBordered_of_endMatch e hn) (hV'.mem_nhds hp')
        J'.2) hM hM').symm
  · obtain ⟨-, e, -, he⟩ := hM
    refine ⟨e, fun a b => ?_⟩
    rw [he, ← curveCount_nil hn (hV.mem_nhds hp) hJ]
    exact FurtherProofs.typeAOperation_nil _ _ _ _

variable (Z) in
/-- There is an admissible diagram of positive genus. -/
theorem exists_cap : ∃ L : AnalyticBorderedDiagram Z, 0 < L.genus ∧ L.IsAdmissible := by
  obtain rfl := Subsingleton.elim AnalyticDiagramTest.emptyCircle Z
  obtain ⟨L, ⟨-, -, -, -, -, -, σ, -⟩, hL, -⟩ := exists_isBetaIsotopy_isNice
    AnalyticDiagramTest.crossing
  exact ⟨L, Fin.equiv_iff_eq.1 ⟨σ⟩ ▸ one_pos, hL⟩

/-- A module of all diagrams identified with `S` off the punctures serves near the puncture. -/
theorem holdsNearPuncture_of_endMatch {M : AInfinityModule (borderedDGA Z)}
    (h : ∀ T, Nonempty (EndMatch S T) → HasGenericModule M T) :
    HoldsNearPuncture (HasGenericModule M) S :=
  ⟨univ, univ_mem, fun H f fa fb fc _ _ _ => h H ⟨.ofSurfaceMatch f fa fb fc⟩⟩

/-- **A provincially admissible diagram has a module near the puncture.** -/
theorem haveNearModule_self (hS : S.IsProvinciallyAdmissible) : HaveNearModule S S := by
  obtain ⟨L, hL₀, hL⟩ := exists_cap Z.reverse
  have : NeZero L.genus := ⟨hL₀.ne'⟩
  obtain ⟨N, hNS, hN, -, hn⟩ := exists_isBetaIsotopy_isNice S
  have hpN : N.IsProvinciallyAdmissible := fun n hn' _ => hN n hn'
  obtain ⟨M, hM, -⟩ := exists_hasGenericModule hn hpN
  have hM := holdsNearPuncture_of_endMatch hM
  obtain ⟨M', -, hM'⟩ := HaveNearModule.of_isBetaIsotopy ⟨M, hM, hM⟩ hL hpN hS hNS
  exact ⟨M', hM', hM'⟩

/-- An isotopy of the β-circles keeps the genus. -/
theorem genus_eq_of_isBetaIsotopy (h : IsBetaIsotopy S T) : S.genus = T.genus :=
  let ⟨_, _, _, _, _, _, σ, _⟩ := h
  Fin.equiv_iff_eq.1 ⟨σ⟩

/-- Slides need two circles. -/
theorem two_le_genus_of_isSlide (h : IsBetaSlide S T ∨ IsAlphaSlide S T) :
    2 ≤ S.genus ∧ 2 ≤ T.genus := by
  have key : ∀ {n m : ℕ} (_ : Fin n ≃ Fin m) (i j : Fin n), i ≠ j → 2 ≤ n ∧ 2 ≤ m :=
    fun σ i j hij => by
      have := Fin.equiv_iff_eq.1 ⟨σ⟩
      omega
  rcases h with ⟨-, -, -, -, -, -, σ, i, j, hij, -⟩ | ⟨-, -, -, σ, i, j, hij, -⟩
  · exact key σ i j hij
  · exact (key σ i j hij).imp (fun h => h.trans (Nat.le_add_left _ _))
      fun h => h.trans (Nat.le_add_left _ _)

/-- **Slides** keep the module near the puncture. -/
theorem haveNearModule_of_isSlide (hS : S.IsProvinciallyAdmissible)
    (hT : T.IsProvinciallyAdmissible) (h : IsBetaSlide S T ∨ IsAlphaSlide S T) :
    HaveNearModule S T := by
  obtain ⟨L, hL₀, hL⟩ := exists_cap Z.reverse
  have : NeZero L.genus := ⟨hL₀.ne'⟩
  obtain ⟨hgS, hgT⟩ := two_le_genus_of_isSlide h
  obtain ⟨S₁, hS₁, haS₁, hnS₁, hbS₁⟩ := exists_isBetaIsotopy_isNice S
  obtain ⟨T₁, hT₁, haT₁, hnT₁, hbT₁⟩ := exists_isBetaIsotopy_isNice T
  have hpS₁ : S₁.IsProvinciallyAdmissible := fun n hn' _ => haS₁ n hn'
  have hpT₁ : T₁.IsProvinciallyAdmissible := fun n hn' _ => haT₁ n hn'
  have hgS₁ : 2 ≤ S₁.genus := hgS.trans_eq (genus_eq_of_isBetaIsotopy hS₁).symm
  have hgT₁ : 2 ≤ T₁.genus := hgT.trans_eq (genus_eq_of_isBetaIsotopy hT₁).symm
  obtain ⟨M, hM, e, he⟩ := exists_hasGenericModule hbS₁ hpS₁
  obtain ⟨M', hM', e', he'⟩ := exists_hasGenericModule hbT₁ hpT₁
  have hj := MOV.areJoined_trans (areJoined_of_isBetaIsotopy (by omega) (by omega) hpS₁ hS hS₁)
    (MOV.areJoined_trans (areJoined_of_isSlide (by omega) (by omega) hS hT h)
      (areJoined_of_isBetaIsotopy (by omega) (by omega) hT hpT₁ hT₁.symm))
  have hMM := isHomotopyEquivalent_of_joined _ _ hgS₁ hgT₁ hnS₁ hnT₁ hj e e' he he'
  have h₁ : HaveNearModule S₁ T₁ := ⟨M, holdsNearPuncture_of_endMatch hM,
    (holdsNearPuncture_of_endMatch hM').mono fun _ h => h.congr hMM.symm⟩
  exact ((haveNearModule_self hS).of_isBetaIsotopy hL hS hpS₁ hS₁.symm).trans hpS₁
    (h₁.trans hpT₁ ((haveNearModule_self hpT₁).of_isBetaIsotopy hL hpT₁ hT hT₁))

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- **Invariance of the type A module** of a manifold whose boundary is a sphere. -/
theorem typeAInvariant : TypeAInvariant o φ := by
  obtain ⟨L, hL₀, hL⟩ := exists_cap Z.reverse
  have : NeZero L.genus := ⟨hL₀.ne'⟩
  refine typeAInvariant_of_haveNearModule (fun S => haveNearModule_self) (fun S T hS hT h => ?_) hL
    fun S hS hpS => ⟨S, hS, hpS, fun q => q.elim0, haveNearModule_self hpS⟩
  rcases h with h | h | ⟨-, -, -, i, -⟩
  exacts [haveNearModule_of_isSlide hS hT (.inl h), haveNearModule_of_isSlide hS hT (.inr h),
    i.elim0]

end FurtherProofs.BorderedSphere

end
