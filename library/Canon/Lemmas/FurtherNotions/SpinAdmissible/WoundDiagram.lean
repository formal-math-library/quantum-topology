/-
Every pointed Heegaard diagram becomes admissible by an isotopy of its upper circles.
-/
import Canon.Lemmas.Checks.Heegaard.Transverse
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.ISO.RelativeAdmissible
import Canon.Lemmas.FurtherNotions.SpinAdmissible.SurfaceIsotopy

/-!
# Winding the upper circles of a pointed Heegaard diagram

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, make
a pointed Heegaard diagram admissible by winding its circles.  Here the upper circles move by an
isotopy of the Heegaard surface which fixes the basepoints.  Afterwards they still bound discs in
the upper handlebody, so the result is a pointed diagram on the same Heegaard splitting.

## Main results

* `HeegaardFloer.IsSurfaceComplexStructure.isComplexHeegaardDiagram`: transverse circles which bound
  discs in the handlebodies form a diagram.
* `HeegaardFloer.IsComplexHeegaardDiagram.map_upper`: a diagram with upper circles moved by an
  isotopy to circles transverse to the lower ones is a diagram.
* `HeegaardFloer.IsComplexHeegaardDiagram.exists_isotopy_isAdmissible`: the wound diagram.
-/

open Set Topology Manifold3
open FloerAnalysis.Isotopy (AmbientIsotopy)
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer

section Components

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] {H : Set M} {ι : S → M}
  {n k : ℕ} {w : Fin k → S} {c : Fin n → Circle → S}

/-- The basepoints in the components of the complement of circles, on the surface and in the
manifold. -/
theorem forall_existsUnique_mem_component_iff (hι : IsEmbedding ι) (hr : range ι = H) :
    (∀ x ∈ H \ circleSet (fun i => ι ∘ c i),
      ∃! i, (ι ∘ w) i ∈ connectedComponentIn (H \ circleSet fun i => ι ∘ c i) x) ↔
      ∀ x ∉ circleSet c, ∃! i, w i ∈ connectedComponentIn (circleSet c)ᶜ x := by
  have hS : ι '' (circleSet c)ᶜ = H \ circleSet fun i => ι ∘ c i := by
    rw [image_compl_eq_range_sdiff_image hι.injective, hr, circleSet_comp]
  have hiff : ∀ x ∉ circleSet c, ∀ i, (ι ∘ w) i ∈
      connectedComponentIn (H \ circleSet fun i => ι ∘ c i) (ι x) ↔
        w i ∈ connectedComponentIn (circleSet c)ᶜ x := fun x hx i => by
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding hι hS, Function.comp_apply,
      hι.injective.mem_set_image]
  rw [← hS]
  simp only [forall_mem_image, mem_compl_iff]
  rw [hS]
  exact forall₂_congr fun x hx => existsUnique_congr (hiff x hx)

end Components

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M}
  {a b : Fin (g + k - 1) → Circle → S} {w : Fin k → S} {ι : S → M}

/-- The surface of a complex structure on a Heegaard surface is a compact Riemann surface. -/
theorem IsSurfaceComplexStructure.riemannSurface_compactSpace
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) : RiemannSurface S ∧ CompactSpace S :=
  have : T2Space S := h.isEmbedding.t2Space
  ⟨⟨⟩, ⟨by
    rw [h.isEmbedding.isCompact_iff, image_univ, h.range_eq]
    exact h.isHeegaardSplitting.isCompact_fst.inter_right h.isHeegaardSplitting.isClosed_snd⟩⟩

/-- Two transverse circles of the surface of a complex structure cross in the manifold. -/
theorem IsSurfaceComplexStructure.exists_isHeegaardCrossing
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {c d : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ c))
    (hd : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ d)) {s t : Circle} (hst : c s = d t)
    (hx : (conj (velocity c s) * velocity d t).im ≠ 0) :
    ∃ ε : ℤˣ, IsHeegaardCrossing o H₁ H₂ (ι ∘ c) (ι ∘ d) s t ε := by
  have hr : ∀ c : Circle → S, range (ι ∘ c) ⊆ H₁ ∩ H₂ := fun c =>
    h.range_eq ▸ range_comp_subset_range c ι
  refine (Checks.Heegaard.exists_isHeegaardCrossing_iff h hc hd (hr c) (hr d)
    (congrArg ι hst)).2 ?_
  have hdiff := h.contMDiff.mdifferentiable (by simp)
  have hcont : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ c) →
      Continuous c := fun hc => h.isEmbedding.continuous_iff.2 hc.isEmbedding.continuous
  have h1 := Checks.Heegaard.hasDerivAt_comp_of_velocity_ne_zero (hdiff (c s))
    (hcont hc).continuousAt fun h0 => hx (by simp [h0])
  have h2 := Checks.Heegaard.hasDerivAt_comp_of_velocity_ne_zero (hdiff (d t))
    (hcont hd).continuousAt fun h0 => hx (by simp [h0])
  rw [← hst] at h2
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (c s)
  have hL : Function.Injective L := h.injective_mfderiv (c s)
  have e1 : deriv (fun θ : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) ((ι ∘ c) s)
      ((ι ∘ c) (s * Circle.exp θ))) 0 = L (velocity c s) := h1.deriv
  have e2 : deriv (fun θ : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) ((ι ∘ c) s)
      ((ι ∘ d) (t * Circle.exp θ))) 0 = L (velocity d t) := h2.deriv
  rw [e1, e2, LinearIndependent.pair_iff]
  intro x y hxy
  have h0 : x • velocity c s + y • velocity d t = 0 := hL (by
    rw [map_add, map_smul, map_smul, hxy, map_zero])
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im] at hre him
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hx
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right hx
    linear_combination (velocity d t).im * hre - (velocity d t).re * him
  · refine (mul_eq_zero.1 ?_).resolve_right hx
    linear_combination (velocity c s).re * him - (velocity c s).im * hre

/-- **Diagrams of circles on a complex Heegaard surface.**  Two families of disjoint smooth circles
which are transverse to each other, bound discs in the two handlebodies and leave one basepoint in
every component of the complement of each family form a pointed Heegaard diagram. -/
theorem IsSurfaceComplexStructure.isComplexHeegaardDiagram
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hx : CurveFamily.Crosses a b)
    (haF : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (a i u))
    (hbF : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (b i u))
    (hk : 0 < k) (hw : Function.Injective w) (hwab : ∀ i, w i ∉ circleSet a ∪ circleSet b)
    (hwa : ∀ x ∉ circleSet a, ∃! i, w i ∈ connectedComponentIn (circleSet a)ᶜ x)
    (hwb : ∀ x ∉ circleSet b, ∃! i, w i ∈ connectedComponentIn (circleSet b)ᶜ x) :
    IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι ∘ w) ι := by
  have hinj := h.isEmbedding.injective
  obtain ⟨_, _⟩ := h.riemannSurface_compactSpace
  have hfa := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding ha had
  have hfb := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hb hbd
  have hM : ∀ {c : Fin (g + k - 1) → Circle → S}, CurveFamily.IsCurveFamily c →
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
      ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ c i) := fun hfc hc i =>
    SmoothEmbedding.isSmoothEmbedding_comp_circle h.contMDiff h.injective_mfderiv
      (fun _ => rfl) (hinj.comp (hfc.injective i))
      ((hc i).contMDiff.comp (contMDiff_circleExp.of_le le_top)) (hfc.velocity_ne_zero i)
  have hset : ∀ c : Fin (g + k - 1) → Circle → S,
      (circleSet fun i => ι ∘ c i) = ι '' circleSet c := fun c => circleSet_comp ι c
  have hsub : ∀ c : Circle → S, range (ι ∘ c) ⊆ H₁ ∩ H₂ := fun c =>
    h.range_eq ▸ range_comp_subset_range c ι
  have hdis : ∀ {c : Fin (g + k - 1) → Circle → S},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (ι ∘ c i)) (range (ι ∘ c j)) := fun hc i j hij => by
    simp only [range_comp ι]
    exact disjoint_image_of_injective hinj (hc hij)
  refine ⟨⟨h.isHeegaardSplitting, fun i => (hM hfa ha i).isEmbedding,
    fun i => (hM hfb hb i).isEmbedding, fun i => hsub _, fun i => hsub _, hdis had, hdis hbd, haF,
    hbF, fun p hp => ?_, hk, hinj.comp hw, fun i => ⟨h.range_eq ▸ mem_range_self (w i), ?_⟩,
    (forall_existsUnique_mem_component_iff h.isEmbedding h.range_eq).2 hwa,
    (forall_existsUnique_mem_component_iff h.isEmbedding h.range_eq).2 hwb⟩, h, hM hfa ha,
    hM hfb hb, fun i j s t hst => h.exists_isHeegaardCrossing (hM hfa ha i) (hM hfb hb j)
      (hinj hst) (hx i j s t (hinj hst))⟩
  · rw [hset, hset, ← image_inter hinj] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨e, he⟩ := FloerAnalysis.MOV.exists_isCrossingChart_of_crosses hfa hfb hx hq
    rw [hset, hset, ← h.range_eq, ← image_univ]
    exact ⟨_, Manifold3.IsCrossingChart.imageChart h.isEmbedding he⟩
  · rw [hset, hset, ← image_union, Function.comp_apply, hinj.mem_set_image]
    exact hwab i

/-- A disc bounded by a circle of a Heegaard surface moves with an isotopy of the surface. -/
theorem IsSurfaceComplexStructure.exists_disc_map_one (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    {Z : Set S} (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Z) {c : Circle → S}
    (hc : ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (c u)) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (Φ.map 1 (c u)) :=
  h.isHeegaardSplitting.exists_disc_of_isotopy h.isEmbedding h.range_eq
    (f := fun t => (Φ.map t).toHomeomorph)
    (Φ.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) Φ.map_zero hc

/-- **Moving the upper circles.**  If an isotopy of the Heegaard surface that fixes the basepoints
carries the upper circles to circles transverse to the lower ones, then these form a diagram. -/
theorem IsComplexHeegaardDiagram.map_upper
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι ∘ w) ι)
    (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (range w))
    (hx : CurveFamily.Crosses a fun i => Φ.map 1 ∘ b i) :
    IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i)
      (ι ∘ w) ι := by
  have hC := h.complexStructure
  obtain ⟨_, _⟩ := hC.riemannSurface_compactSpace
  obtain ⟨hfa, hfb, -⟩ := DiagramClasses.isCurveFamily_and_crosses h fun i u => ⟨rfl, rfl⟩
  let e : S ≃ₜ S := (Φ.map 1).toHomeomorph
  have hfix : ∀ i, e (w i) = w i := fun i => Φ.map_eq_self 1 _ (mem_range_self i)
  have hcs : (circleSet fun i => Φ.map 1 ∘ b i) = e '' circleSet b := circleSet_comp (Φ.map 1) b
  have hw : ∀ i, w i ∉ circleSet a ∪ circleSet b := fun i hi => by
    refine (h.isPointed.basepoint_mem i).2 ?_
    rw [circleSet_comp, circleSet_comp, ← image_union]
    exact mem_image_of_mem ι hi
  refine hC.isComplexHeegaardDiagram
    (fun i => FloerAnalysis.PointedDiagram.isSmoothEmbedding_lift hC (fun _ => rfl)
      (h.lower_isSmoothEmbedding i)) hfa.disjoint
    (fun i => (FloerAnalysis.PointedDiagram.isSmoothEmbedding_lift hC (fun _ => rfl)
      (h.upper_isSmoothEmbedding i)).diffeomorph_comp (Φ.map 1))
    (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective (Φ.map 1).injective (hfb.disjoint hij)) hx
    h.isPointed.lower_bounds (fun i => hC.exists_disc_map_one Φ (h.isPointed.upper_bounds i))
    h.isPointed.basepoint_pos h.isPointed.basepoint_injective.of_comp (fun i => ?_)
    ((forall_existsUnique_mem_component_iff hC.isEmbedding hC.range_eq).1
      h.isPointed.lower_component) fun x hx => ?_
  · rintro (hi | hi)
    · exact hw i (Or.inl hi)
    · rw [hcs, ← hfix i, e.injective.mem_set_image] at hi
      exact hw i (Or.inr hi)
  · have hcc : (circleSet fun i => Φ.map 1 ∘ b i)ᶜ = e '' (circleSet b)ᶜ := by
      rw [hcs, image_compl_eq e.bijective]
    obtain ⟨y, rfl⟩ := e.surjective x
    have hy : y ∉ circleSet b := fun hy => hx (hcs ▸ mem_image_of_mem _ hy)
    rw [hcc, ← BordismB.image_connectedComponentIn_of_isEmbedding e.isEmbedding rfl]
    refine (existsUnique_congr fun i => ?_).1
      ((forall_existsUnique_mem_component_iff hC.isEmbedding hC.range_eq).1
        h.isPointed.upper_component y hy)
    conv_rhs => rw [← hfix i, e.injective.mem_set_image]

/-- **Winding.**  An isotopy of the Heegaard surface that fixes the basepoints carries the upper
circles of a pointed Heegaard diagram to circles that form, with the old lower circles and on the
same Heegaard splitting, an admissible pointed Heegaard diagram. -/
theorem IsComplexHeegaardDiagram.exists_isotopy_isAdmissible
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι ∘ w) ι) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (range w),
      IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i)
          (ι ∘ w) ι ∧
        IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i)
          (range (ι ∘ w)) := by
  have hC := h.complexStructure
  obtain ⟨_, _⟩ := hC.riemannSurface_compactSpace
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨hfa, hfb, -⟩ := DiagramClasses.isCurveFamily_and_crosses h fun i u => ⟨rfl, rfl⟩
  have hb := fun i => FloerAnalysis.PointedDiagram.isSmoothEmbedding_lift hC (fun _ => rfl)
    (h.upper_isSmoothEmbedding i)
  have hbo : IsOpen (circleSet b)ᶜ := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hb i).isEmbedding.continuous).isClosed).isOpen_compl
  have hw : ∀ i, w i ∉ circleSet a ∪ circleSet b := fun i hi => by
    refine (h.isPointed.basepoint_mem i).2 ?_
    rw [circleSet_comp, circleSet_comp, ← image_union]
    exact mem_image_of_mem ι hi
  have hcomp : ∀ {c : Fin (g + k - 1) → Circle → S},
      (∀ x ∉ circleSet c, ∃! i, w i ∈ connectedComponentIn (circleSet c)ᶜ x) →
      ∀ x ∉ circleSet c, ∃ y ∈ range w, y ∈ connectedComponentIn (circleSet c)ᶜ x :=
    fun hc x hx => let ⟨i, hi, _⟩ := hc x hx; ⟨w i, mem_range_self i, hi⟩
  obtain ⟨L, -, Φ, hΦ⟩ := FloerAnalysis.Isotopy.exists_ambientIsotopy_admissible
    (a := fun _ : Unit => a) (b := range w) (Z := range w)
    (fun _ i => FloerAnalysis.PointedDiagram.isSmoothEmbedding_lift hC (fun _ => rfl)
      (h.lower_isSmoothEmbedding i)) (fun _ => hfa.disjoint) hb hfb.disjoint
    (finite_range w).isClosed subset_rfl
    ((FloerAnalysis.Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_range w)).closure_eq ▸
      subset_univ _)
    (fun _ => disjoint_left.2 <| by rintro _ ⟨i, rfl⟩ hi; exact hw i (Or.inl hi))
    (disjoint_left.2 <| by rintro _ ⟨i, rfl⟩ hi; exact hw i (Or.inr hi))
    (fun y _ => Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) hbo.connectedComponentIn
      isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (finite_range w))
    (fun _ => hcomp ((forall_existsUnique_mem_component_iff hC.isEmbedding hC.range_eq).1
      h.isPointed.lower_component))
    (hcomp ((forall_existsUnique_mem_component_iff hC.isEmbedding hC.range_eq).1
      h.isPointed.upper_component))
  obtain ⟨hx, had, -⟩ := hΦ ()
  refine ⟨Φ.restrict subset_union_left, h.map_upper _ hx, ?_⟩
  rw [← hC.range_eq, ← image_univ, range_comp]
  exact (isAdmissibleDiagram_image_iff hC.isEmbedding).2 had

end HeegaardFloer
