/-
Choices for diagrams of genus zero.
-/
import Canon.Lemmas.HeegaardFloer.PointTransverse
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.ChoiceSequence
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.Local
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.RecordChoice
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.SmoothCurve

/-!
# Choices in genus zero

A diagram of genus zero has no circles and the symmetric product is a point.  So every complex
structure on the surface belongs to a choice, all discs are cut out transversally, and the choices
near a given one are joined to it.

## Main results

* `FurtherNotions.exists_isChoice_of_genus_eq_zero`: the choice of a complex structure.
* `FurtherNotions.eventually_areJoined_of_genus_eq_zero`: the choices near a given one.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.SymFamily FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {p₀ : StructurePair D}

/-- The surface of a diagram is connected. -/
theorem connectedSpace_surface (D : AnalyticDiagram X.orientation) : ConnectedSpace D.Surface :=
  (D.isDiagram.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr D.isDiagram.complexStructure.range_eq)).symm)).connectedSpace

/-- **Every complex structure belongs to a choice** in genus zero. -/
theorem exists_isChoice_of_genus_eq_zero (h0 : D.genus + 1 - 1 = 0) {Y : MarkedSurface D.Surface}
    {p : StructurePair D} (hp : IsStructure Y p.1) :
    ∃ (E : AnalyticDiagram X.orientation) (K : E.StructurePath), IsChoice D p E K := by
  have hF : ∀ (k : Fin (D.genus + 1 - 1)) {P : Prop}, P := fun k => (Fin.cast h0 k).elim0
  have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun k => hF k⟩
  have := connectedSpace_surface D
  have : ConnectedSpace Y.Carrier := Y.map.surjective.connectedSpace Y.map.continuous
  have hsub : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S],
      Subsingleton (SymmetricProductSpace S (D.genus + 1 - 1)) := fun S _ _ _ _ => ⟨fun x y => by
    obtain ⟨c, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨c', rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact congrArg _ (Subsingleton.elim c c')⟩
  have hdet := BP.det_mfderiv_symm_pos Y.map fun x => Y.isOrientationPreservingOn x (mem_univ x)
  obtain ⟨g, hgI, hg⟩ := Beltrami.exists_hermitianMetric_sameArea Y.map.symm.contMDiff hdet D.metric
    (FurtherProofs.FloerNaturality.metric_mul_I D)
  have hU : (⋃ k : Fin (D.genus + 1 - 1), (range ∘ fun i => Y.map ∘ D.lower i) k ∪
      (range ∘ fun i => Y.map ∘ D.upper i) k) = ∅ := iUnion_of_empty _
  have hpath : IsNearlySymmetricPathFor (d := D.genus + 1 - 1)
      (SymmetricProductSpace.mk (S := Y.Carrier)) ∅ g
      (complexStructurePath (SymmetricProductSpace Y.Carrier (D.genus + 1 - 1))) :=
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, fun _ _ _ h => h.elim,
      fun _ _ _ _ _ _ hv => (hv (Subsingleton.elim _ _)).elim⟩
  obtain ⟨J, hJ⟩ := D.exists_isNearlySymmetric
  let E : AnalyticDiagram X.orientation :=
    { genus := D.genus
      lowerBody := D.lowerBody
      upperBody := D.upperBody
      Surface := Y.Carrier
      inclusion := D.inclusion ∘ Y.map.symm
      lower := fun i => Y.map ∘ D.lower i
      upper := fun i => Y.map ∘ D.upper i
      basepoint := Y.map D.basepoint
      isDiagram := FloerTheory.GradingDefect.isComplexHeegaardDiagram_of_range_eq (e := Y.map.symm)
        rfl hdet (fun i => hF i) (fun i => hF i)
        (congrArg range (funext fun i => hF i)) (congrArg range (funext fun i => hF i))
        (Y.map.symm_apply_apply _)
      sphere_eq_const := fun u v _ _ _ _ z => (hsub _).elim _ _
      marked := Y.map '' D.marked
      nearDiagonal := ∅
      metric := g
      exists_isNearlySymmetric := ⟨_, ⟨hJ.1.1.image _, hU ▸ disjoint_empty _, isOpen_empty,
        fun _ ⟨c, hc, _⟩ => (hc fun i => hF i).elim, fun _ ⟨c, ⟨k, _⟩, _⟩ => hF k,
        empty_disjoint _, hgI⟩, hpath⟩
      meetsEveryRegion := fun x _ => ⟨Y.map D.basepoint, mem_image_of_mem _ D.basepoint_mem_marked,
        by
          rw [hU, compl_empty, connectedComponentIn_univ,
            PreconnectedSpace.connectedComponent_eq_univ]
          trivial⟩
      basepoint_mem_marked := mem_image_of_mem _ D.basepoint_mem_marked
      disjoint_closure := by simp }
  have hinv : ∀ (x : D.Surface) (v : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map.symm (Y.map x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x v)) = v := fun x u =>
    congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x => L u)
      ((Y.map.toOpenPartialHomeomorph_mdifferentiable (by simp)).symm_comp_deriv (x := x)
        (mem_univ _))
  have key : ∀ (x x' : D.Surface) (_ : x' = x) (v w : ℂ),
      D.metric.inner x' v w = D.metric.inner x v w := by
    rintro x _ rfl v w
    rfl
  have hV : D.nearDiagonal = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨c, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact disjoint_left.1 D.disjoint_closure (subset_closure hx) (.inl ⟨c, fun i => hF i, rfl⟩)
  refine ⟨E, _, hpath, Y.map.toHomeomorph, SymmetricProductSpace.map Y.map, ⟨⟨rfl, image_id _,
    image_id _, funext fun x => congrArg D.inclusion (Y.map.symm_apply_apply x),
    congrArg range (funext fun i => hF i), congrArg range (funext fun i => hF i), rfl⟩, fun x => ?_,
    rfl, hV.symm, fun x v w => ?_⟩, hp, fun r x v =>
      Subsingleton.elim (α := Fin (D.genus + 1 - 1) → ℂ) _ _⟩
  · obtain ⟨c, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨c, Equiv.refl _, rfl, (SymmetricProductSpace.map_mk _ _).symm⟩
  · refine (hg (Y.map x) _ _).trans ((key _ _ (Y.map.symm_apply_apply x) _ _).trans ?_)
    exact congrArg₂ (fun a b : ℂ => D.metric.inner x (Complex.I * a) b) (hinv x v) (hinv x w)

/-- **Choices near a choice** in genus zero: their discs are cut out transversally, and they are
joined to it. -/
theorem eventually_areJoined_of_genus_eq_zero (h0 : D.genus + 1 - 1 = 0)
    (h₀ : IsRegularChoice s p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ E K, IsChoice D p E K →
      HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
        (Subtype.val '' E.spinGenerators s) K ∧ AreJoined s p₀ p := by
  have hreg : ∀ (p : StructurePair D) (E : AnalyticDiagram X.orientation) (K : E.StructurePath),
      IsChoice D p E K → HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
        (Subtype.val '' E.spinGenerators s) K := fun p E K h => by
    obtain ⟨-, i, F, hA, -⟩ := h
    have hE : E.genus + 1 - 1 = 0 := hA.1.1 ▸ h0
    have : Subsingleton E.SymProduct := ⟨fun x y => by
      obtain ⟨c, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨c', rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact congrArg _ (funext fun k => (Fin.cast hE k).elim0)⟩
    exact fun _ _ _ _ φ _ _ _ => PointModel.isTransverseClass _ _ _ hE K φ
  obtain ⟨E₀, K₀, h₀, -⟩ := h₀
  obtain ⟨hK₀, i₀, F₀, hA₀, -⟩ := id h₀
  by_contra hne
  obtain ⟨Z, p, E, K, i, F, hA, hZ, hZ0, hZi, -, hch⟩ := exists_curve_of_frequently hA₀ h₀
    (Q := fun p E K => ¬ (HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' E.spinGenerators s) K ∧ AreJoined s p₀ p))
    (by simpa only [not_eventually, not_forall, exists_prop] using hne)
  have : Subsingleton (Fin (D.genus + 1 - 1) → ℂ) :=
    ⟨fun a b => funext fun k => (Fin.cast h0 k).elim0⟩
  have hagree : ∀ {Y : MarkedSurface D.Surface} {q q' : StructurePair D}, IsStructure Y q.1 →
      IsStructure Y q'.1 → AgreePairs q q' := fun {Y q q'} h h' =>
    ⟨funext fun x => ContinuousLinearMap.ext fun v =>
      (Y.map.mfderivToContinuousLinearEquiv (by simp) x).injective ((h x v).trans (h' x v).symm),
      fun r _ => funext fun x => ContinuousLinearMap.ext fun v =>
        Subsingleton.elim (α := Fin (D.genus + 1 - 1) → ℂ) _ _⟩
  refine (hch 0).2 ⟨hreg _ _ _ (hch 0).1, ?_⟩
  choose P hP using fun t => exists_reads (Z t)
    (complexStructurePath (SymmetricProductSpace (Z t).Carrier (D.genus + 1 - 1)))
  refine ⟨P, isSmoothCurve_of_reads (fun t _ => hP t) (hZ.dependsSmoothly.mono (subset_univ _)
    subset_rfl) ?_, hagree (hP 0).1 ?_, hagree (hP 1).1 ?_, fun t _ => ?_⟩
  · exact ((hZ.dependsSmoothly_map (D.genus + 1 - 1)).mono (subset_univ (Icc (0 : ℝ) 1))
      subset_rfl).comp_param (φ := Prod.fst) (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) contDiff_fst
        fun q hq => hq.1
  · exact hZ0 ▸ ((isChoice_iff_reads hA₀ hK₀ p₀).1 h₀).1
  · have h1 : Z 1 = markedSurface (hA 0) := by simpa using hZi 0
    exact h1 ▸ ((isChoice_iff_reads (hA 0) (hch 0).1.1 (p 0)).1 (hch 0).1).1
  · obtain ⟨E, K, h⟩ := exists_isChoice_of_genus_eq_zero h0 (hP t).1
    exact ⟨E, K, h, hreg _ _ _ h⟩

end FurtherNotions
