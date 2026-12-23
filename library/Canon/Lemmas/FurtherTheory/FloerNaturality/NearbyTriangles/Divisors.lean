/-
The divisors met by the triangles of the families carried back from nearby surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Regularity
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackDivisors
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Positivity

/-!
# Divisors and triangles for nearby complex structures

The comparison map of a parameter near the base is homotopic to the identity, off the support.  So
a triangle of a family that is nearly symmetric through `Φ a`, followed by `Φ a`, has on `T a` the
multiplicities of its class, and the properties of holomorphic triangles on `T a` bound the points
at which the triangle, followed by the comparison map, meets a divisor.

## Main results

* `exists_homotopy_comparisonMap`, `exists_homotopicWith_comparisonMap`: the homotopy, and the
  triangle read on the fixed surface.
* `exists_class_comp`: the multiplicities of the triangle on `T a`.
* `multiplicity_nonneg`: positivity.
* `finite_and_ncard_comparison_le`, `forall_exists_mem_comparison`: the points on the divisors.
-/

open scoped Manifold ContDiff Topology
open Complex Metric Set Function FloerAnalysis HeegaardFloer HeegaardFloer.ModuliTransport
  SymmetricProductSpace

noncomputable section

namespace FurtherTheory.FloerNaturality

section Homotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {r : ℝ} {W : Set (SymmetricProductSpace S d)}

/-- **The homotopy.**  For a parameter in a ball in `U` about the base, the comparison map is
homotopic to the identity by maps that are the identity off the support. -/
theorem exists_homotopy_comparisonMap (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
    (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) :
    ∃ H : C(unitInterval × SymmetricProductSpace S d, SymmetricProductSpace S d),
      (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = comparisonMap h Φ a x) ∧
        ∀ s, ∀ x ∉ W, H (s, x) = x := by
  have hT : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set γ : unitInterval → P := fun s => a₀ + (s : ℝ) • (a - a₀) with hγdef
  have hγU : ∀ s, γ s ∈ U := fun s => hr <| by
    rw [mem_ball, dist_eq_norm, hγdef, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg s.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.2.2)
      (by rwa [← dist_eq_norm])
  let e : unitInterval × SymmetricProductSpace S d ≃ unitInterval × SymmetricProductSpace S d :=
    { toFun := fun q => (q.1, (Φ (γ q.1)).symm (SymmetricProductSpace.map (h (γ q.1)) q.2))
      invFun := fun q => (q.1, comparisonMap h Φ (γ q.1) q.2)
      left_inv := fun q => Prod.ext rfl <| by
        obtain ⟨p, hp⟩ := mk_surjective q.2
        show comparisonMap h Φ (γ q.1)
          ((Φ (γ q.1)).symm (SymmetricProductSpace.map (h (γ q.1)) q.2)) = q.2
        rw [← hp, SymmetricProductSpace.map_mk]
        exact comparisonMap_tupleMap (γ q.1) p
      right_inv := fun q => Prod.ext rfl <| by
        show (Φ (γ q.1)).symm (SymmetricProductSpace.map (h (γ q.1)) (comparisonMap h Φ _ q.2)) = _
        rw [map_comparisonMap, Diffeomorph.symm_apply_apply] }
  have he : Continuous e := by
    refine continuous_fst.prodMk (((IsOpenQuotientMap.id (X := unitInterval)).prodMap
      (isOpenQuotientMap_mk (S := S) (d := d))).isQuotientMap.continuous_iff.2 ?_)
    have hc : Continuous fun q : unitInterval × (Fin d → S) => tupleMap h Φ (γ q.1) q.2 :=
      hF.contMDiffOn_tupleMap.continuousOn.comp_continuous ((continuous_const.add
        ((continuous_subtype_val.smul continuous_const).comp continuous_fst)).prodMk
          continuous_snd) fun q => ⟨hγU q.1, mem_univ _⟩
    refine hc.congr fun q => ?_
    show tupleMap h Φ (γ q.1) q.2 =
      (Φ (γ q.1)).symm (SymmetricProductSpace.map (h (γ q.1)) (SymmetricProductSpace.mk q.2))
    rw [SymmetricProductSpace.map_mk]
    rfl
  refine ⟨⟨fun q => comparisonMap h Φ (γ q.1) q.2, continuous_snd.comp
    (Continuous.homeoOfEquivCompactToT2 he).symm.continuous⟩, fun x => ?_, fun x => ?_,
    fun s x hx => hF.comparisonMap_of_notMem (hγU s) hx⟩
  · show comparisonMap h Φ (γ 0) x = x
    simpa [hγdef] using hF.comparisonMap_base x
  · show comparisonMap h Φ (γ 1) x = _
    simp [hγdef]

end Homotopy

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {r : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)
  (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) {i j l : Fin N}
  {x y v : SymmetricProductSpace D.Surface D.d}

include hF hWV in
/-- The comparison map is the identity on the tori. -/
theorem comparisonMap_of_mem_torus (ha : a ∈ U) {i : Fin N}
    {q : SymmetricProductSpace D.Surface D.d} (hq : q ∈ torus (range ∘ D.curve i)) :
    comparisonMap h Φ a q = q :=
  hF.comparisonMap_of_notMem ha fun hW =>
    disjoint_left.1 (Δ.disjoint_closure i) (subset_closure (hWV hW)) hq

/-- The image of a point off the circles is off the image circles. -/
theorem image_notMem_familySet (ha : a ∈ U) {q : D.Surface} (hq : q ∉ ⋃ c, familySet D.curve c) :
    h a q ∉ ⋃ c, familySet (diagramAt hF ha).curve c := fun hmem => by
  obtain ⟨c, hc⟩ := mem_iUnion.1 hmem
  obtain ⟨k, s, hs⟩ := mem_iUnion.1 hc
  exact hq (mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨k, s, (h a).injective hs⟩⟩)

/-- A map that fixes the tori carries a Whitney triangle to one. -/
theorem isWhitneyTriangle_of_eqOn_torus
    {f : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d}
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hf : ∀ i, ∀ q ∈ torus (range ∘ D.curve i), f q = q) (hw : ∀ z, w z = f (u z)) :
    IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v w := by
  obtain ⟨hx, hy, hv, hα, hβ, hγ⟩ := hu
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => ?_,
    fun z h₁ h₂ h₃ => ?_, fun z h₁ h₂ h₃ => ?_⟩ <;> rw [hw]
  · rw [hf i _ (hα z (by simp [hz]) (by simp [hz])), hx z hz]
  · rw [hf j _ (hβ z (by simp [hz]) (by simp [hz]) (by simp [hz])), hy z hz]
  · rw [hf i _ (hα z (by simp [hz]) (by simp [hz])), hv z hz]
  · exact (hf i _ (hα z h₁ h₂)).symm ▸ hα z h₁ h₂
  · exact (hf j _ (hβ z h₁ h₂ h₃)).symm ▸ hβ z h₁ h₂ h₃
  · exact (hf l _ (hγ z h₁ h₂ h₃)).symm ▸ hγ z h₁ h₂ h₃

include hF hWV hr ha in
/-- **The triangle read on the fixed surface.**  A Whitney triangle followed by the comparison map
is homotopic to it through Whitney triangles. -/
theorem exists_homotopicWith_comparisonMap
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u) :
    ∃ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ z, w z = comparisonMap h Φ a (u z)) ∧
        ContinuousMap.HomotopicWith u w (IsWhitneyTriangle (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v) := by
  obtain ⟨H, hH₀, hH₁, hHW⟩ := exists_homotopy_comparisonMap hF hr ha
  refine ⟨⟨fun z => H (1, u z), by fun_prop⟩, fun z => hH₁ (u z),
    ⟨{ toContinuousMap := H.comp ⟨fun q => (q.1, u q.2), by fun_prop⟩
       map_zero_left := fun z => hH₀ (u z)
       map_one_left := fun z => rfl
       prop' := fun s => isWhitneyTriangle_of_eqOn_torus (f := fun q => H (s, q)) hu
        (fun i q hq => hHW s q fun hW =>
          disjoint_left.1 (Δ.disjoint_closure i) (subset_closure (hWV hW)) hq) fun _ => rfl }⟩⟩

include hWV in
/-- **The class on `T a`.**  A Whitney triangle followed by `Φ a` is homotopic, through Whitney
triangles, to any triangle of its class followed by the map of the surfaces. -/
theorem homotopicWith_comp {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (huw : ContinuousMap.HomotopicWith w u (IsWhitneyTriangle (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v)) :
    ContinuousMap.HomotopicWith ((SymFamily.symmetricMap (h a)).comp w)
      (((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u)
      (IsWhitneyTriangle (torus (range ∘ (diagramAt hF (hr ha)).curve i))
        (torus (range ∘ (diagramAt hF (hr ha)).curve j))
        (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v)) := by
  set C := SymFamily.symmetricMap (d := D.d) (h a)
  have hT : ∀ i, ∀ q ∈ torus (range ∘ D.curve i), q ∉ W := fun i q hq hW =>
    disjoint_left.1 (Δ.disjoint_closure i) (subset_closure (hWV hW)) hq
  have hC : ∀ q ∉ W, C q = Φ a q := fun q hq => by
    obtain ⟨p, rfl⟩ := mk_surjective q
    rw [SymFamily.symmetricMap_mk, hF.apply_of_notMem a (hr ha) p hq]
  have hmap := mapsTo_torus hF (hr ha) hWV
  have hWhit : ∀ m, IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v m →
      IsWhitneyTriangle (torus (range ∘ (diagramAt hF (hr ha)).curve i))
        (torus (range ∘ (diagramAt hF (hr ha)).curve j))
        (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v) (C.comp m) := by
    rintro m ⟨hx, hy, hv, hα, hβ, hγ⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => ?_,
      fun z h₁ h₂ h₃ => ?_, fun z h₁ h₂ h₃ => ?_⟩ <;> rw [ContinuousMap.comp_apply]
    · rw [hC _ (hT i _ (hα z (by simp [hz]) (by simp [hz]))), hx z hz]
    · rw [hC _ (hT j _ (hβ z (by simp [hz]) (by simp [hz]) (by simp [hz]))), hy z hz]
    · rw [hC _ (hT i _ (hα z (by simp [hz]) (by simp [hz]))), hv z hz]
    · exact hC _ (hT i _ (hα z h₁ h₂)) ▸ hmap i (hα z h₁ h₂)
    · exact hC _ (hT j _ (hβ z h₁ h₂ h₃)) ▸ hmap j (hβ z h₁ h₂ h₃)
    · exact hC _ (hT l _ (hγ z h₁ h₂ h₃)) ▸ hmap l (hγ z h₁ h₂ h₃)
  obtain ⟨G⟩ := huw
  obtain ⟨w', hw', ⟨G'⟩⟩ := exists_homotopicWith_comparisonMap hF hWV hr ha
    (by simpa using G.prop 1)
  exact ContinuousMap.HomotopicWith.trans (g := C.comp u)
    ⟨{ toContinuousMap := C.comp G.toHomotopy.toContinuousMap
       map_zero_left := fun z => congrArg C (G.apply_zero z)
       map_one_left := fun z => congrArg C (G.apply_one z)
       prop' := fun s => hWhit _ (G.prop s) }⟩
    ⟨{ toContinuousMap := C.comp G'.toHomotopy.toContinuousMap
       map_zero_left := fun z => congrArg C (G'.apply_zero z)
       map_one_left := fun z => (congrArg C ((G'.apply_one z).trans (hw' z))).trans
        (map_comparisonMap a (u z))
       prop' := fun s => hWhit _ (G'.prop s) }⟩

variable
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K)
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ)

include hF hWV hr ha hu

/-- **The triangle on `T a`, with its multiplicities.** -/
theorem exists_class_comp :
    ∃ ψ' : TriangleClass (torus (range ∘ (diagramAt hF (hr ha)).curve i))
        (torus (range ∘ (diagramAt hF (hr ha)).curve j))
        (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v),
      ((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u ∈
          triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackFamily (Φ a).symm K) ψ' ∧
        ∀ q ∉ ⋃ c, familySet D.curve c, ∀ m,
          IsTriangleMultiplicity (h a q) ψ' m ↔ IsTriangleMultiplicity q ψ m := by
  obtain ⟨ψ', hu'⟩ := comp_mem_triangleModuli hF (hr ha) hWV hu
  refine ⟨ψ', hu', fun q hq m => ?_⟩
  have hpush : ∀ m, IsTriangleMultiplicity q ψ m → IsTriangleMultiplicity (h a q) ψ' m := by
    rintro m ⟨w, hw, hwψ, hm⟩
    obtain ⟨hW, hψ, -⟩ := hu
    obtain ⟨hW', rfl, -⟩ := hu'
    have H := homotopicWith_comp hF hWV hr ha
      ((triangleClass_mk_eq_mk_iff hw hW).1 (hwψ.trans hψ.symm))
    have hw' : IsWhitneyTriangle (torus (range ∘ (diagramAt hF (hr ha)).curve i))
        (torus (range ∘ (diagramAt hF (hr ha)).curve j))
        (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v)
        ((SymFamily.symmetricMap (h a)).comp w) := by simpa using H.some.prop 0
    exact ⟨_, hw', Quot.sound H, SymFamily.hasMultiplicity_symmetricMap (h a)
      (hF.isOrientationPreservingOn (hr ha) Δ.data_conditions.2.2.2) hm⟩
  have hoff := (diagramAt hF (hr ha)).notMem_circle (image_notMem_familySet hF (hr ha) hq)
  obtain ⟨m₀, hm₀, -⟩ := existsUnique_isTriangleMultiplicity (D.notMem_circle hq i)
    (D.notMem_circle hq j) (D.notMem_circle hq l) ψ
  refine ⟨fun hm => ?_, hpush m⟩
  rwa [(existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) ψ').unique hm
    (hpush m₀ hm₀)]

omit hu in
/-- **Positivity.**  The class of a triangle has no negative multiplicity off the circles, and
these are bounded by a bound at the marked points. -/
theorem multiplicity_nonneg {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hK : IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K)
    {ψ : D.TriClass x y v} (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) {q : D.Surface}
    (hq : q ∉ ⋃ c, familySet D.curve c) {m : ℤ} (hm : IsTriangleMultiplicity q ψ m) :
    0 ≤ m ∧ ∀ M : ℤ, (∀ z ∈ Δ.marked, ∀ m', IsTriangleMultiplicity z ψ m' → m' ≤ M) → m ≤ M := by
  obtain ⟨ψ', hu', hψ'⟩ := exists_class_comp hF hWV hr ha hu
  have hmap := mapsTo_torus hF (hr ha) hWV
  obtain ⟨h0, hle⟩ := (dataAt hF (hr ha) hWV).multiplicity_nonneg_of_triangle
    (x := ⟨Φ a x, hmap i x.2.1, hmap j x.2.2⟩) (y := ⟨Φ a y, hmap j y.2.1, hmap l y.2.2⟩)
    (v := ⟨Φ a v, hmap i v.2.1, hmap l v.2.2⟩)
    (isTriangleFamily_pullbackFamily_symm hF (hr ha) hWV i j l hK) hu'
    (image_notMem_familySet hF (hr ha) hq) ((hψ' q hq m).2 hm)
  refine ⟨h0, fun M hM => hle M ?_⟩
  rintro _ ⟨z, hz, rfl⟩ m' hm'
  exact hM z hz m' ((hψ' z (Δ.marked_finite_and_off.2 z hz) m').1 hm')

include hK in
/-- **The number of points on a divisor.**  A triangle, followed by the comparison map, meets the
divisor of a point off the circles, whose divisor lies in the set of the data, at finitely many
points of the open disc, no more than its multiplicity at the point. -/
theorem finite_and_ncard_comparison_le {q : D.Surface} (hq : q ∉ ⋃ c, familySet D.curve c)
    (hqV : ∀ p : Fin D.d → D.Surface, (∃ k, p k = q) → SymmetricProductSpace.mk p ∈ Δ.nearDiagonal)
    {m : ℤ} (hm : IsTriangleMultiplicity q ψ m) :
    {z ∈ ball (0 : ℂ) 1 | q ∈ points (comparisonMap h Φ a (diskExtension u z))}.Finite ∧
      ({z ∈ ball (0 : ℂ) 1 |
        q ∈ points (comparisonMap h Φ a (diskExtension u z))}.ncard : ℤ) ≤ m := by
  obtain ⟨ψ', hu', hψ'⟩ := exists_class_comp hF hWV hr ha hu
  have hset : {z ∈ ball (0 : ℂ) 1 | q ∈ points (comparisonMap h Φ a (diskExtension u z))} =
      {z ∈ ball (0 : ℂ) 1 | h a q ∈ points (diskExtension
        (((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u) z)} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, IsTrivialisedFamily.mem_points_comparisonMap,
      MaslovTransport.diskExtension_comp]
    rfl
  rw [hset]
  exact (dataAt hF (hr ha) hWV).finite_and_ncard_le_of_triangle
    (isTriangleFamily_pullbackFamily_symm hF (hr ha) hWV i j l hK) hu'
    (image_notMem_familySet hF (hr ha) hq)
    (hF.mk_mem_image_of_divisor (hr ha) hWV hqV) ((hψ' q hq m).2 hm)

include hK in
/-- **All divisors or none.**  In a compact part of the strip, in a turned chart shifted in time,
a triangle, followed by the comparison map, meets the divisors of a connected set of points off
the circles with divisors in the set of the data all or none, if it meets none on the boundary of
the part. -/
theorem forall_exists_mem_comparison {s : ℂ} (hs : ‖s‖ = 1) (τ : ℝ) {Q₀ : Set D.Surface}
    (hQ₀ : IsPreconnected Q₀) (hoff : ∀ q ∈ Q₀, q ∉ ⋃ c, familySet D.curve c)
    (hQV : ∀ q ∈ Q₀, ∀ p : Fin D.d → D.Surface, (∃ k, p k = q) →
      SymmetricProductSpace.mk p ∈ Δ.nearDiagonal)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hQT : Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (hin : ∀ q ∈ Q₀, ∀ z ∈ Q, q ∈ points (comparisonMap h Φ a
      (Bubble.shiftTime (cornerForm s (diskExtension u)) τ z)) → z ∈ interior Q)
    {q₁ : D.Surface} (hq₁ : q₁ ∈ Q₀) {z₁ : ℝ × ℝ} (hz₁ : z₁ ∈ Q)
    (hqz : q₁ ∈ points (comparisonMap h Φ a
      (Bubble.shiftTime (cornerForm s (diskExtension u)) τ z₁))) {q : D.Surface} (hq : q ∈ Q₀) :
    ∃ z ∈ interior Q, q ∈ points (comparisonMap h Φ a
      (Bubble.shiftTime (cornerForm s (diskExtension u)) τ z)) := by
  have : CompactSpace (T a) := (h a).toHomeomorph.compactSpace
  obtain ⟨ψ', hu', -⟩ := exists_class_comp hF hWV hr ha hu
  have hfam := isTriangleFamily_pullbackFamily_symm hF (hr ha) hWV i j l hK
  set u' := ((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u with hu'def
  set f := Bubble.shiftTime (cornerForm s (diskExtension u')) τ with hf
  have hiff : ∀ q z, q ∈ points (comparisonMap h Φ a
      (Bubble.shiftTime (cornerForm s (diskExtension u)) τ z)) ↔ h a q ∈ points (f z) :=
    fun q z => by
      rw [IsTrivialisedFamily.mem_points_comparisonMap]
      simp only [hf, Bubble.shiftTime, cornerForm, hu'def, MaslovTransport.diskExtension_comp]
      rfl
  simp only [hiff] at hin hqz ⊢
  have key := Bubble.forall_exists_mem_strip (f := f) (dataAt hF (hr ha) hWV).data_conditions.1
    ?_ ?_ (hQ₀.image _ (h a).continuous.continuousOn)
    (forall_mem_image.2 fun q hq => hF.mk_mem_image_of_divisor (hr ha) hWV (hQV q hq))
    (forall_mem_image.2 fun q hq => ?_) hQ hQT (forall_mem_image.2 hin) (mem_image_of_mem _ hq₁) hz₁
    hqz (mem_image_of_mem _ hq)
  · exact key
  · exact (continuousOn_cornerForm_diskExtension u' hs).comp
      (f := fun y : ℝ × ℝ => (y.1, y.2 + τ)) (Continuous.continuousOn (by fun_prop))
      fun z hz => ⟨hz.1, mem_univ _⟩
  · intro w hw
    have hsol := ((dataAt hF (hr ha) hWV).isStripSolution_interior hfam hu' hs).translate_preimage τ
    have hfun : (fun z : ℝ × ℝ => cornerForm s (diskExtension u') (z + (0, τ))) = f :=
      funext fun z => congrArg (cornerForm s (diskExtension u')) (Prod.ext (by simp) rfl)
    rw [hfun] at hsol
    obtain ⟨hd, hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hsol (w := w)
      (by simp [Complex.equivRealProdCLM_apply, hw.1, hw.2])
    refine ⟨hd, fun hwV => hCR fun ξ => ?_⟩
    refine (hfam.2.1 _ (mem_puncturedTriangle_of_mem_ball (mem_ball_zero_iff.2
      (norm_discChart_lt hs ?_)))).1.2.2.1 0 (left_mem_Icc.2 zero_le_one) _ hwV ξ
    simpa [Complex.equivRealProdCLM_apply] using hw
  · obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity (D.notMem_circle (hoff q hq) i)
      (D.notMem_circle (hoff q hq) j) (D.notMem_circle (hoff q hq) l) ψ
    refine Finite.of_finite_image ((finite_and_ncard_comparison_le hF hWV hr ha hK hu (hoff q hq)
      (hQV q hq) hm).1.subset ?_)
      (f := fun z : ℝ × ℝ => discChart s (z.1 + (z.2 + τ : ℝ) * I)) fun z hz z' hz' heq => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_ball_zero_iff.2 (norm_discChart_lt hs (by simpa using hz.1.1)), (hiff q z).2 hz.2⟩
    · have h' := injOn_discChart (fun h0 : s = 0 => by simp [h0] at hs)
        (show ((z.1 : ℂ) + (z.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
          simpa using hz.1.1)
        (show ((z'.1 : ℂ) + (z'.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
          simpa using hz'.1.1) heq
      exact Prod.ext (by simpa using congrArg Complex.re h') (by simpa using congrArg Complex.im h')

end FurtherTheory.FloerNaturality
