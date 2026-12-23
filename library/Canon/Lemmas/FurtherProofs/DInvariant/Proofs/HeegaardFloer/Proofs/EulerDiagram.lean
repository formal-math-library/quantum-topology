import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.EulerCharacteristic.ClassComponents
import Canon.Manifold3.RationalHomologySphere

/-!
# The generators joined by classes, for a rational homology sphere

On a diagram with one basepoint of a rational homology sphere the generators have labels in a
group with as many elements as `H₁`: two are joined by a class of Whitney disks exactly when the
labels agree, and every element is the label of an odd number of generators.  The group is the
cokernel of the degrees along the upper circles of maps of degree zero along the lower ones.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.4; *properties and applications*, Proposition 5.1.

## Main results

*
  `FurtherProofs.DInvariant.FloerAnalysis.CrossingRing.exists_label_turns_of_isComplexHeegaardDiagram`,
  `FurtherProofs.DInvariant.FloerAnalysis.CrossingRing.exists_label_turns_of_isRationalHomologySphere`,
  `FurtherProofs.DInvariant.FloerAnalysis.CrossingRing.exists_label_of_isRationalHomologySphere`.
* `FurtherProofs.DInvariant.FloerAnalysis.CrossingRing.odd_ncard_joined`. -/

noncomputable section

open Set Topology Manifold3 HeegaardFloer Bruschlinsky Function

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerAnalysis.CrossingRing

open _root_.FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Labels on a diagram of a rational homology sphere**, and the residues that the turns of a
map to the circle along the upper circles reach from one generator. -/
theorem exists_label_turns_of_isComplexHeegaardDiagram {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
    {lower upper : Fin g → Circle → S} {w₀ : S} {H₁ H₂ : Set Y} {ι : S → Y}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i : Fin (g + 1 - 1) => ι ∘ lower i)
      (fun i : Fin (g + 1 - 1) => ι ∘ upper i) (fun _ => ι w₀) ι) (hg : 0 < g) :
    ∃ (a b : Fin g → C(Circle, S)) (u : Fin g → C(S, Circle))
      (lab : ↥(torus (range ∘ lower) ∩ torus (range ∘ upper)) →
        (Fin g → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))),
      (∀ i, ⇑(a i) = lower i ∧ ⇑(b i) = upper i ∧ Injective (a i) ∧ Injective (b i)) ∧
      (∀ i k, Circle.degree ((u i).comp (a k)) = 0) ∧
      Finite ((Fin g → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))) ∧
      Nat.card ((Fin g → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))) =
        Manifold3.firstHomologyOrder Y ∧
      (∀ x y : ↥(torus (range ∘ lower) ∩ torus (range ∘ upper)),
        Nonempty (WhitneyClass (torus (range ∘ lower)) (torus (range ∘ upper)) x.1 y.1) ↔
          lab x = lab y) ∧
      (∀ η, Odd {x | lab x = η}.ncard) ∧
      ∀ (n : ℕ) (w : C(S, Circle)), (∀ i z, w (lower i z) = 1) →
        (∀ j, (Circle.degree (w.comp (b j)) : ZMod n) = 0) →
        ∀ l : C(Circle, S), Circle.degree (w.comp l) = 1 →
        ∀ (x : ↥(torus (range ∘ lower) ∩ torus (range ∘ upper))) (r : ZMod n),
          ∃ y : ↥(torus (range ∘ lower) ∩ torus (range ∘ upper)), ∀ θ θ' : Fin g → ℝ,
          SymmetricProductSpace.mk (fun j => upper j (Circle.exp (θ j))) = x.1 →
          SymmetricProductSpace.mk (fun j => upper j (Circle.exp (θ' j))) = y.1 →
          ∀ (hb : ∀ j, Continuous (upper j)) (k : ℤ), ∑ j, Circle.displacement w
            (curvePath (upper j) (hb j) (θ j) (θ' j)) = k →
            (k : ZMod n) = r := by
  classical
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨-, -, -, -, hc, hfin⟩ := id hY
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 hc
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses hD
    (a := lower) (b := upper) fun _ _ => ⟨rfl, rfl⟩
  have hι := hD.complexStructure.isEmbedding
  have hdiag := hD.isPointed.isHeegaardDiagram
  have hsp := hdiag.isHeegaardSplitting
  obtain ⟨j, hj⟩ : ∃ j : S ≃ₜ ↥(H₁ ∩ H₂),
      ∀ p, (j p : Y) = ι p :=
    ⟨hι.toHomeomorph.trans (Homeomorph.setCongr hD.complexStructure.range_eq),
      fun _ => rfl⟩
  have : T2Space S := hι.t2Space
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hX : Canon.IsSurfaceOfType g 0 S :=
    (Surface.isSurfaceOfType_standard g).of_homeomorph (j.trans eS).symm
  have hS : Surface.IsOfType S g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (j.trans eS)
  have : CompactSpace S := hS.compactSpace
  have hcirc : ∀ {c : Fin g → Circle → S},
      CurveFamily.IsCurveFamily c → ∀ i, IsEmbedding (c i) :=
    fun hc i => ((hc.continuous i).isClosedEmbedding (hc.injective i)).isEmbedding
  obtain ⟨_, _, o₂, hsa, hsb, -⟩ := Bridge.exists_smooth_curveSystem (k := 0) hX lower upper
    Fin.elim0 (hcirc ha) (hcirc hb) ha.disjoint hb.disjoint fun p hp => by
      obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hp.1
      obtain ⟨l, w', hw'⟩ := mem_iUnion.1 hp.2
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective w'
      obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
        one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hw'.symm (U := univ) Filter.univ_mem
      exact ⟨Ψ, hΨ.mem_source, hΨ.map_self, hax⟩
  choose fa hfa hfar using hsa
  choose fb hfb hfbr using hsb
  have hdfa : Pairwise fun i i' => Disjoint (range (fa i)) (range (fa i')) := fun i i' h => by
    simp only [hfar]; exact ha.disjoint h
  have hdfb : Pairwise fun i i' => Disjoint (range (fb i)) (range (fb i')) := fun i i' h => by
    simp only [hfbr]; exact hb.disjoint h
  have hconn : ∀ {c : Fin g → Circle → S} {f : Fin g → Circle → S},
      (∀ i, range (f i) = range (c i)) →
      IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (ι ∘ c i)) →
      IsPreconnected (⋃ i, range (f i))ᶜ := fun {c f} hf hc => by
    rw [iUnion_congr hf]
    refine hι.toIsInducing.isPreconnected_image.1 ?_
    rw [image_compl_eq_range_sdiff_image hι.injective,
      hD.complexStructure.range_eq, image_iUnion]
    simp only [← range_comp]
    exact hc.isPreconnected
  have hconA := hconn hfar hdiag.lower_connected
  have hconB := hconn hfbr hdiag.upper_connected
  obtain ⟨u, W, ht, γ, hband, hnull, hdual⟩ := BDC.exists_bandMaps o₂ hfa hdfa hconA
  choose hW hWA hcont hzero hsign hroot him using hband
  obtain ⟨v, hv⟩ := BDC.exists_dual_circleMaps o₂ hfa hdfa hconA
    (fun i => ⟨lower i, ha.continuous i⟩) (hcirc ha) fun i => (hfar i).symm
  obtain ⟨v', hv'⟩ := BDC.exists_dual_circleMaps o₂ hfb hdfb hconB
    (fun i => ⟨upper i, hb.continuous i⟩) (hcirc hb) fun i => (hfbr i).symm
  have hnullA : ∀ i k, Circle.degree ((u i).comp ⟨lower k, ha.continuous k⟩) = 0 := fun i k => by
    obtain ⟨ε, hε⟩ := BDC.exists_units_degree_comp ⟨lower k, ha.continuous k⟩
      ⟨fa k, (hfa k).isEmbedding.continuous⟩ (hcirc ha k) (hfa k).isEmbedding (hfar k).symm
    exact (hε (u i)).trans (by rw [hnull, mul_zero])
  obtain ⟨lab, hlab, hodd, hturns⟩ := exists_label hS hg ha hb hab u W ht hW
    (fun i => hfar i ▸ hWA i) hcont (fun i => by simpa only [hfar i] using hzero i)
    (fun i => by simpa only [hfar i] using hsign i) (fun i => by simpa only [hfar i] using hroot i)
    him hnullA γ hdual v hv
  -- the labels form the first homology
  let N := degreeMatrix u fun j => ⟨upper j, hb.continuous j⟩
  obtain ⟨x₀⟩ : Nonempty ↥(H₁ ∩ H₂) := hsp.inter_nonempty.to_subtype
  let js : C(↥(H₁ ∩ H₂), S) := j.symm
  let jc : C(S, ↥(H₁ ∩ H₂)) := j
  have hcomp : ∀ (w : C(S, Circle)) (c : C(Circle, S)),
      Circle.degree ((w.comp js).comp (jc.comp c)) = Circle.degree (w.comp c) :=
    fun w c => congrArg _ (ContinuousMap.ext fun z => congrArg w (j.symm_apply_apply (c z)))
  obtain ⟨E⟩ := BDC.nonempty_abelianization_equiv_quotient hdiag x₀
    (fun i => jc.comp ⟨lower i, ha.continuous i⟩)
    (fun i => jc.comp ⟨upper i, hb.continuous i⟩)
    (fun i z => hj (lower i z)) (fun i z => hj (upper i z)) (fun i => (u i).comp js)
    (fun i => (v i).comp js)
    (fun i => (v' i).comp js) (fun k => jc.comp (γ k))
    (fun i k => (hcomp _ _).trans (hnullA i k)) (fun i k => (hcomp _ _).trans (hdual i k))
    (fun i k => (hcomp _ _).trans (hv i k)) (fun i k => (hcomp _ _).trans (hv' i k))
  have hH : Finite (Additive (Abelianization (FundamentalGroup Y (x₀ : Y)))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift ℤ))
      ULift.moduleEquiv (x₀ : Y)).symm.toEquiv
  have hq : AddSubgroup.closure (range fun k i => Circle.degree (((u i).comp js).comp
      (jc.comp ⟨upper k, hb.continuous k⟩))) = (Submodule.span ℤ (range N)).toAddSubgroup := by
    rw [Submodule.span_int_eq_addSubgroupClosure]
    exact congrArg _ (congrArg range (funext fun k => funext fun i => hcomp _ _))
  let E' := E.trans (QuotientAddGroup.quotientAddEquivOfEq hq)
  have hfinK : Finite ((Fin g → ℤ) ⧸ Submodule.span ℤ (range N)) :=
    Finite.of_equiv _ E'.toEquiv
  have hdet : N.det ≠ 0 := by
    intro h0
    have := Matrix.infinite_quotient_span_range N h0
    exact not_finite ((Fin g → ℤ) ⧸ Submodule.span ℤ (range N))
  refine ⟨fun i => ⟨lower i, ha.continuous i⟩, fun i => ⟨upper i, hb.continuous i⟩, u, lab,
    fun i => ⟨rfl, rfl, ha.injective i, hb.injective i⟩, hnullA, hfinK, ?_, hlab, hodd hdet,
    fun n w hw hdeg l hl x r => (hturns hdet n w hw hdeg l hl x r).imp
      fun _ h θ θ' hθ hθ' _ => h θ θ' hθ hθ'⟩
  exact (Nat.card_congr E'.toEquiv).symm.trans <| Nat.card_congr
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift ℤ))
      ULift.moduleEquiv (x₀ : Y)).toEquiv

/-- The labels, and the residues that the turns of a map to the circle along the upper circles
reach from one generator. -/
theorem exists_label_turns_of_isRationalHomologySphere
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    ∃ (a b : Fin D.genus → C(Circle, D.Surface)) (u : Fin D.genus → C(D.Surface, Circle))
      (lab : D.Generator → (Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))),
      (∀ i, ⇑(a i) = D.lower i ∧ ⇑(b i) = D.upper i ∧ Injective (a i) ∧ Injective (b i)) ∧
      (∀ i k, Circle.degree ((u i).comp (a k)) = 0) ∧
      Finite ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))) ∧
      Nat.card ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))) =
        Manifold3.firstHomologyOrder Y ∧
      (∀ x y : D.Generator,
        Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) ↔ lab x = lab y) ∧
      (∀ η, Odd {x | lab x = η}.ncard) ∧
      ∀ (n : ℕ) (w : C(D.Surface, Circle)), (∀ i z, w (D.lower i z) = 1) →
        (∀ j, (Circle.degree (w.comp (b j)) : ZMod n) = 0) →
        ∀ l : C(Circle, D.Surface), Circle.degree (w.comp l) = 1 →
        ∀ (x : D.Generator) (r : ZMod n), ∃ y : D.Generator, ∀ θ θ' : Fin D.genus → ℝ,
          SymmetricProductSpace.mk (fun j => D.upper j (Circle.exp (θ j))) = (x : D.SymProduct) →
          SymmetricProductSpace.mk (fun j => D.upper j (Circle.exp (θ' j))) = (y : D.SymProduct) →
          ∀ (hb : ∀ j, Continuous (D.upper j)) (k : ℤ), ∑ j, Circle.displacement w
            (curvePath (D.upper j) (hb j) (θ j) (θ' j)) = k →
            (k : ZMod n) = r :=
  exists_label_turns_of_isComplexHeegaardDiagram hY D.isDiagram hg

/-- **Labels for a rational homology sphere**: there are as many as elements of `H₁`, generators
have equal labels exactly when a class joins them, and each is that of an odd number of
generators.  They are the degrees along the upper circles modulo those of maps `u` of degree zero
along the lower circles. -/
theorem exists_label_of_isRationalHomologySphere
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    ∃ (a b : Fin D.genus → C(Circle, D.Surface)) (u : Fin D.genus → C(D.Surface, Circle))
      (lab : D.Generator → (Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))),
      (∀ i, ⇑(a i) = D.lower i ∧ ⇑(b i) = D.upper i ∧ Injective (a i) ∧ Injective (b i)) ∧
      (∀ i k, Circle.degree ((u i).comp (a k)) = 0) ∧
      Finite ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))) ∧
      Nat.card ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range (degreeMatrix u b))) =
        Manifold3.firstHomologyOrder Y ∧
      (∀ x y : D.Generator,
        Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) ↔ lab x = lab y) ∧
      ∀ η, Odd {x | lab x = η}.ncard := by
  obtain ⟨a, b, u, lab, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ :=
    exists_label_turns_of_isRationalHomologySphere hY D hg
  exact ⟨a, b, u, lab, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- **The generators joined to one by classes are odd in number** on a diagram of positive genus of
a rational homology sphere. -/
theorem odd_ncard_joined (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o)
    (hg : 0 < D.genus) (x : D.Generator) :
    Odd {y : D.Generator | Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y)}.ncard := by
  obtain ⟨a, b, u, lab, -, -, -, -, hlab, hodd⟩ := exists_label_of_isRationalHomologySphere hY D hg
  simp only [hlab]
  simpa only [eq_comm] using hodd (lab x)

end FurtherProofs.DInvariant.FloerAnalysis.CrossingRing

end
