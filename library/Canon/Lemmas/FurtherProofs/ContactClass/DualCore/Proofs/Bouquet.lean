/-
Turned two-handle triples are the triples subordinate to a bouquet.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Numbering
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Taming
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.WeakBody
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.SolidTorus

/-!
# Triples subordinate to a bouquet

A Heegaard triple is subordinate to a bouquet of a framed knot if the upper body is, outside
two-handles along all its circles but one, a solid torus about the knot, with that circle as
meridian and a framing circle as parallel.  `FloerAnalysis.TurnedTwoHandleTriple` asks instead for
discs and an annulus that show the knot to be the core dual to the circle.  The two are the same.

## Main results

* `FurtherProofs.ContactClass.DualCore.IsCoreSystem.exists_solidTorus`
* `FurtherProofs.ContactClass.DualCore.exists_turnedTwoHandleTriple_iff_bouquet`
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis
  BorderedFloer FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

/-- **The handlebody cut along the two-handles off the knot is a solid torus about the knot.** -/
theorem IsCoreSystem.exists_solidTorus (hs : IsCoreSystem σ b g) :
    ∃ (E : Fin n → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X.carrier)
      (V : Circle × closedBall (0 : ℂ) 1 → X.carrier),
      (∀ i, IsEmbedding (E i) ∧ range (E i) ⊆ D.upperBody \ T.closedTube ∧
        (∀ w, E i w ∈ D.lowerBody ↔ ‖(w.1 : ℂ)‖ = 1) ∧
        E i '' {w | ‖(w.1 : ℂ)‖ = 1 ∧ (w.2 : ℝ) = 0} = range (surfaceMap σ ∘ b i.succ)) ∧
      (Pairwise fun i j => Disjoint (range (E i)) (range (E j))) ∧
      IsEmbedding V ∧ range V = D.upperBody \ ⋃ i, E i '' {w | |(w.2 : ℝ)| < 1} ∧
      (∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ ≤ 1 / 2 →
        V (Circle.exp t, w) = T 0 (t, 2 * w)) ∧
      V '' {w | w.1 = 1 ∧ ‖(w.2 : ℂ)‖ = 1} = range (surfaceMap σ ∘ b 0) ∧
      V '' {w | (w.2 : ℂ) = 1} = range (surfaceMap σ ∘ g 0) := by
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  have hTU := σ.surfaceEquiv.2.2.1
  have hT : T.closedTube ⊆ D.upperBody := hTU.trans sdiff_subset
  have hTo : T.openTube ⊆ T.closedTube := by
    rw [T.closedTube_eq]
    exact subset_union_left
  obtain ⟨_, _, φ, hφT, hφ⟩ := exists_exterior T
  obtain ⟨a, l, ha, hl0, hl1, hweak⟩ := hs.exists_isWeakCompressionBody hφ hφT
  -- the upper body lies in space
  obtain ⟨k, -⟩ := hsp.exists_homeomorph_snd
  obtain ⟨ψ⟩ : Nonempty ((ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  classical
  let j : ↥T.exterior → EuclideanSpace ℝ (Fin 3) := fun y =>
    if hy : (y : X.carrier) ∈ D.upperBody then ψ (k ⟨y, hy⟩) else 0
  have hj : ∀ y : (Subtype.val ⁻¹' D.upperBody : Set ↥T.exterior),
      j y = ψ (k ⟨(y : ↥T.exterior), y.2⟩) := fun y => dif_pos y.2
  have hjc : ContinuousOn j (Subtype.val ⁻¹' D.upperBody) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun y => (hj y).symm
    fun_prop
  have hji : InjOn j (Subtype.val ⁻¹' D.upperBody) := fun y hy z hz hyz => by
    rw [hj ⟨y, hy⟩, hj ⟨z, hz⟩] at hyz
    exact Subtype.ext (congrArg (fun x : D.upperBody => (x : X.carrier))
      (k.injective (Subtype.ext (ψ.injective hyz))))
  obtain ⟨e, P, hP⟩ := exists_isTameCompressionBody_of_injOn hφ hweak hjc hji
  obtain ⟨V, hV, hVr, hVin, hVout⟩ := DualCore.exists_solidTorus T (P := fun p => P p)
    (continuous_subtype_val.comp_continuousOn hP.continuousOn)
    (fun x y r hr r' hr' => by
      rw [← hφT, ← hφT, ← Subtype.ext_iff, ← Subtype.ext_iff, hP.apply_eq_iff x y r hr r' hr'])
    (fun x => (congrArg Subtype.val (hP.apply_zero x)).trans (hφT x)) fun x r hr => (P (x, r)).2
  have hoff : ∀ i w, (e i w : X.carrier) ∉ T.closedTube := fun i w hw => by
    rw [T.closedTube_eq] at hw
    refine ((hP.slab_isEmbedding i).2 (mem_range_self w)).2 ?_
    rw [← hφ.range_eq, mem_range_iff_of_tubeTorus hφT]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hw.resolve_left (e _ w).2)
    rwa [Subsingleton.elim i 0] at hi
  refine ⟨fun i w => e i w, V, fun i => ⟨IsEmbedding.subtypeVal.comp (hP.slab_isEmbedding i).1,
    ?_, fun w => ?_, ?_⟩, fun i i' hi => ?_, hV, ?_, hVin, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨((hP.slab_isEmbedding i).2 (mem_range_self w)).1, hoff i w⟩
  · rw [← hP.slab_mem_iff i w]
    exact (and_iff_left ((hP.slab_isEmbedding i).2 (mem_range_self w)).1).symm
  · exact (image_image _ _ _).symm.trans ((congrArg _ (hP.slab_rim i)).trans
      ((range_comp _ _).symm.trans (congrArg range (funext (ha i)))))
  · show Disjoint (range (Subtype.val ∘ e i)) (range (Subtype.val ∘ e i'))
    rw [range_comp, range_comp, disjoint_image_iff Subtype.val_injective]
    exact hP.slab_disjoint hi
  · rw [hVr, show (fun p => (P p : X.carrier)) '' (univ ×ˢ Icc 0 1) =
      Subtype.val '' (P '' (univ ×ˢ Icc 0 1)) from (image_image _ _ _).symm, hP.image_eq]
    ext y
    constructor
    · rintro (hy | ⟨y, ⟨hy, hy'⟩, rfl⟩)
      · refine ⟨hT hy, fun h => ?_⟩
        obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 h
        exact hoff i w hy
      · refine ⟨hy, fun h => hy' ?_⟩
        obtain ⟨i, w, hw, h⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, w, hw, Subtype.ext h⟩
    · rintro ⟨hy, hy'⟩
      by_cases h : y ∈ T.closedTube
      · exact .inl h
      · refine .inr ⟨⟨y, fun h' => h (hTo h')⟩, ⟨hy, fun h' => hy' ?_⟩, rfl⟩
        obtain ⟨i, w, hw, h⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨i, w, hw, congrArg Subtype.val h⟩
  · rw [← hl0]
    have key : ∀ (y : ℝ) (w : closedBall (0 : ℂ) 1), (w : ℂ) = Circle.exp (2 * π * y) →
        V (1, w) = l 0 (Circle.exp (2 * π * y)) := fun y w hw => by
      have h1 := hVout 0 y w hw
      rw [mul_zero, Circle.exp_zero] at h1
      rw [h1, ← hP.apply_axis 0 y]
      rfl
    ext z
    constructor
    · rintro ⟨⟨_, w⟩, ⟨rfl, hw⟩, rfl⟩
      obtain ⟨y, hy⟩ := exists_fraction ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
      exact ⟨_, ⟨_, rfl⟩, (key y w (by rw [hy])).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨y, rfl⟩ := exists_fraction u
      exact ⟨(1, ⟨Circle.exp (2 * π * y), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩),
        ⟨rfl, Circle.norm_coe _⟩, key y _ rfl⟩
  · rw [← hl1]
    have key : ∀ (x : ℝ) (w : closedBall (0 : ℂ) 1), (w : ℂ) = 1 →
        V (Circle.exp (2 * π * x), w) = l 1 (Circle.exp (2 * π * x)) := fun x w hw => by
      rw [hVout x 0 w (by simp [hw]), ← hP.apply_axis 1 x]
      rfl
    ext z
    constructor
    · rintro ⟨⟨u, w⟩, hw, rfl⟩
      obtain ⟨x, rfl⟩ := exists_fraction u
      exact ⟨_, ⟨_, rfl⟩, (key x w hw).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := exists_fraction u
      exact ⟨(_, ⟨1, by simp⟩), rfl, key x _ rfl⟩

/-- **Turned two-handle triples are the triples subordinate to a bouquet** of the framed knot
(Ozsváth–Szabó, Holomorphic triangles and invariants for smooth four-manifolds, Definition 4.2).

On the right the clause about the core dual to a circle is replaced by the source's: the surface
with the lower circles and all circles of the third family but one, number `i₀`, is a diagram of the
complement of the bouquet.  That is, outside the two-handles `E i` along these circles the upper
body is a neighbourhood `V` of the knot, a solid torus in which the tube has half the radius.  For a
knot the bouquet is the knot with an arc, here `V (1, [0, 1])`.  On the boundary of `V` the circle
number `i₀` is the meridian and one of the upper circles of the surgered manifold is the parallel
that the framing gives.  The other clauses are those of the definition. -/
theorem exists_turnedTwoHandleTriple_iff_bouquet (h : W.IsTwoHandle T c)
    (S : @TripleData (TurnedTwoHandleTriple.reversed X₀) D₀) (e : D₀.Surface ≃ₜ D.Surface)
    (J₁ : D₀.StructurePath) :
    (∃ σ : TurnedTwoHandleTriple h D₀ J₀ D J,
      σ.toTripleData = S ∧ σ.surfaceEquiv.1 = e ∧ σ.output = J₁) ↔
    (IntertwinesPaths e J₁ J ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk S.nearDiagonal S.metric J₀ ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk S.nearDiagonal S.metric J₁) ∧
    TurnedTwoHandleTriple.IsCommonSurface W.bordism.outEnd (fun x => c (x, 1)) D₀.inclusion
      D.inclusion D₀.lowerBody D.lowerBody D₀.basepoint D.basepoint D₀.lower D.lower S.third
      D.upper e ∧
    T.closedTube ⊆ D.upperBody \ D.lowerBody ∧
    (∃ (i₀ j₀ : Fin (D₀.genus + 1 - 1))
        (E : Fin (D₀.genus + 1 - 1) → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X.carrier)
        (V : Circle × closedBall (0 : ℂ) 1 → X.carrier),
      (∀ i, i ≠ i₀ → IsEmbedding (E i) ∧ range (E i) ⊆ D.upperBody \ T.closedTube ∧
        (∀ w, E i w ∈ D.lowerBody ↔ ‖(w.1 : ℂ)‖ = 1) ∧
        E i '' {w | ‖(w.1 : ℂ)‖ = 1 ∧ (w.2 : ℝ) = 0} = range (D.inclusion ∘ e ∘ S.third i) ∧
        ∀ k, k ≠ i₀ → k ≠ i → Disjoint (range (E i)) (range (E k))) ∧
      IsEmbedding V ∧
      range V = D.upperBody \ ⋃ i, ⋃ (_ : i ≠ i₀), E i '' {w | |(w.2 : ℝ)| < 1} ∧
      (∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ ≤ 1 / 2 →
        V (Circle.exp t, w) = T 0 (t, 2 * w)) ∧
      V '' {w | w.1 = 1 ∧ ‖(w.2 : ℂ)‖ = 1} = range (D.inclusion ∘ e ∘ S.third i₀) ∧
      V '' {w | (w.2 : ℂ) = 1} = range (D.inclusion ∘ e ∘ D₀.upper j₀)) ∧
    IsTwoHandleTriple D₀.lower S.third D₀.upper D₀.basepoint 1 ∧
    ∀ P, IsTriplyPeriodicDomain D₀.lower D₀.upper S.third D₀.basepoint P →
      (∀ p ∈ (Manifold3.circleSet D₀.lower ∪ Manifold3.circleSet D₀.upper ∪
        Manifold3.circleSet S.third)ᶜ, 0 ≤ P p) →
      ∀ p ∈ (Manifold3.circleSet D₀.lower ∪ Manifold3.circleSet D₀.upper ∪
        Manifold3.circleSet S.third)ᶜ, P p = 0 := by
  constructor
  · rintro ⟨σ, rfl, rfl, rfl⟩
    obtain ⟨hcom, htube, -, htriple, hadm⟩ := σ.surfaceEquiv.2
    refine ⟨⟨σ.intertwines, σ.isNearlySymmetric⟩, hcom, htube, ?_, htriple, hadm⟩
    obtain ⟨n, b, g, hs⟩ := exists_isCoreSystem σ
    obtain ⟨E, V, hE, hdis, hV, hVr, hVT, hVb, hVg⟩ := hs.exists_solidTorus
    obtain ⟨r₁, hr₁⟩ := hs.range_fst
    obtain ⟨r₂, hr₂⟩ := hs.range_snd
    -- the numbers of the circles
    have hdisj {A B : Type} {f : A → B} (hf : Injective f) (a b : Circle → A) :
        Disjoint (range (f ∘ a)) (range (f ∘ b)) ↔ Disjoint (range a) (range b) := by
      rw [range_comp, range_comp, disjoint_image_iff hf]
    obtain ⟨r, hr⟩ := Transport.exists_equiv_of_range_eq (f := range ∘ D.upper)
      (Transport.injective_range_of_disjoint fun i j hij =>
        (hdisj D.isDiagram.complexStructure.isEmbedding.injective _ _).1
          (D.isDiagram.isPointed.upper_disjoint hij))
      (Transport.injective_range_of_disjoint fun i j hij =>
        (hdisj σ.surfaceEquiv.1.injective _ _).2 (htriple.1.2.2.1.2.1 hij)) hcom.2.1.symm
    let f : Fin (n + 1) ≃ Fin (D₀.genus + 1 - 1) := r₁.trans r.symm
    have hf (i) : range (surfaceMap σ ∘ b i) = range (surfaceMap σ ∘ σ.third (f i)) := by
      have h1 : range (σ.surfaceEquiv.1 ∘ σ.third (f i)) = range (D.upper (r (f i))) := hr (f i)
      rw [Equiv.trans_apply, Equiv.apply_symm_apply] at h1
      rw [hr₁, range_comp, ← h1, ← range_comp]
      rfl
    have hne (i) (hi : i ≠ f 0) : ∃ m : Fin n, i = f m.succ := by
      obtain ⟨k, rfl⟩ := f.surjective i
      obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 fun h => hi (congrArg f h)
      exact ⟨m, rfl⟩
    let E' (i : Fin (D₀.genus + 1 - 1)) : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X.carrier :=
      Fin.cases (fun _ => T 0 0) E (f.symm i)
    have hE' (m : Fin n) : E' (f m.succ) = E m := by
      simp only [E', Equiv.symm_apply_apply, Fin.cases_succ]
    refine ⟨f 0, r₂ 0, E', V, fun i hi => ?_, hV, ?_, hVT, hVb.trans (hf 0), hVg.trans ?_⟩
    · obtain ⟨m, rfl⟩ := hne i hi
      rw [hE']
      refine ⟨(hE m).1, (hE m).2.1, (hE m).2.2.1, (hE m).2.2.2.trans (hf _), fun k hk hki => ?_⟩
      obtain ⟨l, rfl⟩ := hne k hk
      rw [hE']
      exact hdis fun hml => hki (by rw [hml])
    · rw [hVr]
      congr 1
      ext y
      simp only [mem_iUnion]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨f m.succ, f.injective.ne (Fin.succ_ne_zero m), (hE' m).symm ▸ hm⟩
      · rintro ⟨i, hi, hm⟩
        obtain ⟨m, rfl⟩ := hne i hi
        exact ⟨m, hE' m ▸ hm⟩
    · rw [range_comp, hr₂, ← range_comp]
      rfl
  · rintro ⟨⟨hJ, hsym⟩, hcom, htube, ⟨i₀, j₀, E, V, hE, hV, hVr, hVT, hVβ, hVγ⟩, htriple, hadm⟩
    refine ⟨{
      toTripleData := S
      surfaceEquiv := ⟨e, hcom, htube, ?_, htriple, hadm⟩
      output := J₁
      intertwines := hJ
      isNearlySymmetric := hsym }, rfl, rfl, rfl⟩
    have hι : IsEmbedding (D.inclusion ∘ e) :=
      D.isDiagram.complexStructure.isEmbedding.comp e.isEmbedding
    have hsp := D.isDiagram.isPointed.isHeegaardSplitting
    have hfr : range (D.inclusion ∘ e) = frontier D.upperBody := by
      rw [e.surjective.range_comp, D.isDiagram.complexStructure.range_eq,
        hsp.isClosed_snd.frontier_eq, MOV.interior_fst_eq hsp.symm, sdiff_compl, inter_comm]
    refine isDualCore_of_solidTorus (fun i => hι.comp (S.third_isSmoothEmbedding i).isEmbedding)
      (γ := D.inclusion ∘ e ∘ D₀.upper j₀)
      ((range_comp_subset_range (D₀.upper j₀) _).trans hfr.subset)
      (fun i hi => ⟨(hE i hi).1, (hE i hi).2.1.trans sdiff_subset, (hE i hi).2.2.2.1⟩) hV hVr ?_
      hVβ hVγ ?_
    · ext y
      constructor
      · rintro ⟨⟨u, w⟩, hw, rfl⟩
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u
        have hw : (w : ℂ) = 0 := hw
        exact ⟨t, by rw [hVT t w (by simp [hw]), hw, mul_zero, T.core]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, by rw [hVT _ _ (by simp), mul_zero, T.core]⟩
    · -- the circles cross where the meridian and the parallel do
      obtain ⟨s, hs⟩ := hVβ.subset (mem_image_of_mem V (show (1, ⟨1, by simp⟩) ∈
        {w : Circle × closedBall (0 : ℂ) 1 | w.1 = 1 ∧ ‖(w.2 : ℂ)‖ = 1} from ⟨rfl, norm_one⟩))
      obtain ⟨t, ht⟩ := hVγ.subset (mem_image_of_mem V
        (show (1, ⟨1, by simp⟩) ∈ {w : Circle × closedBall (0 : ℂ) 1 | (w.2 : ℂ) = 1} from rfl))
      have hst : S.third i₀ s = D₀.upper j₀ t := hι.injective (hs.trans ht.symm)
      have hfam {γ : Circle → D₀.Surface} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
          CurveFamily.IsCurveFamily fun _ : Fin 1 => γ :=
        Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hγ) fun i k hik =>
          (hik (Subsingleton.elim _ _)).elim
      obtain ⟨c, hc, hc0, hcz⟩ := MOV.exists_isCrossingChart_of_crosses
        (hfam (S.third_isSmoothEmbedding i₀)) (hfam (htriple.1.2.2.2.1.1 j₀)) (p := S.third i₀ s)
        (fun _ _ s t hst h0 => S.transverse_upper j₀ i₀ t s hst.symm (by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
          linarith))
        ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩, mem_iUnion.2 ⟨0, t, hst.symm⟩⟩
      let k : D₀.Surface ≃ₜ frontier D.upperBody := hι.toHomeomorph.trans (.setCongr hfr)
      refine ⟨(k.symm.trans (Homeomorph.Set.univ _).symm).transOpenPartialHomeomorph c, hc, ?_,
        fun z hz => ?_⟩
      · exact (congrArg (D.inclusion ∘ e) hc0).trans hs
      · have hmem {γ : Circle → D₀.Surface} (x : D₀.Surface) :
            D.inclusion (e x) ∈ range (D.inclusion ∘ e ∘ γ) ↔
              x ∈ Manifold3.circleSet fun _ : Fin 1 => γ := by
          rw [Manifold3.circleSet, iUnion_const]
          exact ⟨fun ⟨u, hu⟩ => ⟨u, hι.injective hu⟩,
            fun ⟨u, hu⟩ => ⟨u, congrArg (D.inclusion ∘ e) hu⟩⟩
        exact ⟨(hmem _).trans (hcz z hz).1, (hmem _).trans (hcz z hz).2⟩

end FurtherProofs.ContactClass.DualCore
