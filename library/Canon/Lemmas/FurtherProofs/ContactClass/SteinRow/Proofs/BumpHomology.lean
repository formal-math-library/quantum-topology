/-
The product of the wound triple from the hat groups of two structures.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SpinChains
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.SelectedProduct

/-!
# The product of the wound triple from two hat groups

The lower circles `L` and the wound circles `W` bound a diagram of one manifold for each of the two
basepoints `F.bumpPoint n 0` and `F.bumpPoint n 1`, which lie on the two sides of the last turn but
one. If the hat group of the class of the least generator is not zero for the second basepoint and
is zero for the first, and the generator of `L` and the cores `C` is a cycle that is no boundary,
then some cycle of the first hat complex has a product that is not zero
(`hasNonzeroProduct_bump_of_homology`).
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.FlavourLevels (IsClassClosed)
open KnotFloer.SurgeryFormula (analyticDiagramOfData isAdmissible_analyticDiagramOfData_iff)
open scoped Manifold ContDiff Real ENNReal Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : BasedThreeManifold} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {d : ℕ} {F : WindingFrame S d} {n : ℕ} {i₀ : Fin d}
  {A : C(S, Circle)} {c : Fin d → Circle}

/-- For some data with the basepoints on both sides of the last turn but one, and generic paths near
the complex structure, the generator `c` of the lower circles and the cores is a cycle that is no
boundary. -/
def HasCoreClass (F : WindingFrame S d) (c : Fin d → Circle) (n : ℕ) : Prop :=
  ∃ (hw : F.bumpPoint n 1 ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (Δ : MultiAnalyticData (F.bumpTriple n hw)) (v : (F.bumpTriple n hw).Generator 0 2),
    F.bumpPoint n 0 ∈ Δ.marked ∧ v.1 = SymmetricProductSpace.mk (fun j => F.core j (c j)) ∧
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath fun R => R ∈ O →
        ((F.bumpTriple n hw).pair 0 2 (by decide)).hatDifferential R (Finsupp.single v 1) = 0 ∧
        Finsupp.single v 1 ∉
          LinearMap.range (((F.bumpTriple n hw).pair 0 2 (by decide)).hatDifferential R)

/-- The selected product of the wound triple, from the hat groups for the two basepoints. -/
theorem hasNonzeroProduct_bump_of_homology [Fact (1 ≤ (3 : ℝ≥0∞))] (hn : 3 ≤ n) (hd : d < n)
    (hw : F.bumpPoint n 1 ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (hfar : F.HasFarData) (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1})
    (h : IsFrameAngle F i₀ A) (hc : IsLeastTuple F A c)
    {H₁ H₂ : Set M.carrier} {ι : S → M.carrier}
    (hD : ∀ j < 2, IsComplexHeegaardDiagram M.orientation d 1 H₁ H₂
      (fun i : Fin (d + 1 - 1) => ι ∘ F.lower i)
      (fun i : Fin (d + 1 - 1) => ι ∘ F.wound (bumpShift n) i) (fun _ => ι (F.bumpPoint n j)) ι)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)) → ∀ z, u z = u 0)
    {s : M.SpinClass}
    (hx : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift n) i) (ι (F.bumpPoint n 1))
      (fun j => ι (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) s)
    (hne : ∀ D : AnalyticDiagram M.orientation, 0 < D.genus → D.HoldsForGenericPath fun J =>
      IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} →
        Nontrivial (D.homology J Flavour.hat (D.spinGenerators s)))
    (hex : ∀ s', IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift n) i) (ι (F.bumpPoint n 0))
      (fun j => ι (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) s' →
      ∀ D : AnalyticDiagram M.orientation, 0 < D.genus → D.IsAdmissibleFor Flavour.hat s' →
        D.HoldsForGenericPath fun J =>
          Subsingleton (D.homology J Flavour.hat (D.spinGenerators s')))
    (hcore : HasCoreClass F c n) :
    ∃ G, IsClassClosed ((F.bumpTriple n hw).pair 0 1 (by decide)) G ∧
      HasNonzeroProduct (F.bumpTriple n hw) 0 1 2 G ∧
      ∀ x ∈ G, ∃ p, SymmetricProductSpace.mk p = x.1 ∧ IsGeneratorSpinClass H₁ H₂
        (fun i => ι ∘ F.lower i) (fun i => ι ∘ F.wound (bumpShift n) i) (ι (F.bumpPoint n 1))
        (ι ∘ p) s := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hw' := F.bumpPoint_notMem (n := n) (j := 0) (by omega)
  have hd0 : 0 < d := i₀.pos
  obtain ⟨_, Δ, v, hmark, hv, O₂, hO₂, h₂⟩ := hcore
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  let D₁ : AnalyticDiagram M.orientation :=
    analyticDiagramOfData (g := d) (lower := F.lower) (upper := F.wound (bumpShift n))
      (w := F.bumpPoint n 1) (hD 1 one_lt_two) hs ⟨J, hJ 0 1⟩
      (Δ.pairData 0 1 h01).meetsEveryRegion (Δ.w_mem ⟨0, one_pos⟩)
      (Δ.pairData 0 1 h01).disjoint_closure
  let D₀ : AnalyticDiagram M.orientation :=
    analyticDiagramOfData (g := d) (lower := F.lower) (upper := F.wound (bumpShift n))
      (w := F.bumpPoint n 0) (hD 0 two_pos) hs ⟨J, hJ 0 1⟩
      (Δ.pairData 0 1 h01).meetsEveryRegion hmark (Δ.pairData 0 1 h01).disjoint_closure
  -- the two structures have the same generators
  let x₀ : (F.bumpTriple n hw).Generator 0 1 :=
    ⟨_, mk_turns_mem hc.isCrossingTuple (k := 0) (by omega) (Or.inl rfl)⟩
  have hx₀ : (x₀ : D₁.Generator) ∈ D₁.spinGenerators s := ⟨_, rfl, hx⟩
  obtain ⟨s', hx₀', -⟩ := SpinClass.existsUnique_mem_spinGenerators D₀ x₀
  have hG : D₀.spinGenerators s' = D₁.spinGenerators s := Set.ext fun y =>
    (SpinClass.mem_spinGenerators_iff_joined D₀ hx₀').trans
      (SpinClass.mem_spinGenerators_iff_joined D₁ hx₀).symm
  have hx' : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift n) i) (ι (F.bumpPoint n 0))
      (fun j => ι (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) s' := by
    obtain ⟨p, hp, hps⟩ := hx₀'
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p fun j =>
      F.wound (bumpShift n) j (F.fallTuple n c 0 j)).1 hp
    have h := SpinClass.isGeneratorSpinClass_comp_perm σ hps
    rwa [comp_assoc, ← hσ] at h
  -- both diagrams are admissible
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 0) (by omega)
  obtain ⟨ht', -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  have hadm₀ : D₀.IsAdmissible := (isAdmissible_analyticDiagramOfData_iff _ _ _ _ _ _).2
    (F.isAdmissibleDiagram_bump_zero (n := n) (by omega) (isAdmissibleDiagram_radius
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hadm))
  have hadm₁ : IsAdmissibleDiagram univ D₁.lower D₁.upper {D₁.basepoint} := by
    have := (F.isAdmissible_bump (hw := hw) one_pos (by omega) hadm).pair h01
    exact range_const (ι := Fin 1) (c := F.bumpPoint n 1) ▸ this
  obtain ⟨O₁, hO₁, h₁⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D₁ hd0 (hne D₁ hd0)
  obtain ⟨O₀, hO₀, h₀⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D₀ hd0
    (hex s' hx' D₀ hd0 ⟨fun h => absurd h (by simp [Flavour.hat]),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm₀ s'⟩)
  have hcl := isClassClosed_spinGenerators (D := D₁) hd0 s
  refine ⟨_, hcl, hasNonzeroProduct_bump (hw' := hw') hn hd hfar hadm h hc Δ hmark hcl (x₀ := x₀)
    rfl hx₀ (fun x hx => (SpinClass.mem_spinGenerators_iff_joined D₁ hx₀).1 hx) (O := O₀ ∩ O₁ ∩ O₂)
    (Filter.inter_mem (Filter.inter_mem hO₀ hO₁) hO₂) hv ?_ ?_ ?_, fun x hx => hx⟩
  · obtain ⟨V, hV, hVd, hVP⟩ := h₂
    exact ⟨V, hV, hVd, fun R hR hRO => hVP R hR hRO.2⟩
  · obtain ⟨V, hV, hVd, hVP⟩ := h₀
    exact ⟨V, hV, hVd, fun P hP hPO x hx hx0 => hG ▸
      exists_hatFloerDifferential_eq D₀ (hVP P hP hPO.1.1) (hG ▸ hx) hx0⟩
  · obtain ⟨V, hV, hVd, hVP⟩ := h₁
    exact ⟨V, hV, hVd, fun P hP hPO =>
      exists_hatFloerDifferential_ne D₁ (hVP P hP hPO.1.2 hadm₁)⟩

end FurtherProofs.ContactClass

end
