/-
Comparable triangle domains of an admissible triangle step are equal.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.LoopPairing

/-!
# Antichains of triangle domains from admissibility

Let two triangles of one index have the same corners: generators of the structure `s` and a
torsion generator of the pair of equivalent families.  A loop at the torsion corner makes their
jumps across one family equal, so they differ by a loop at one of the other corners; the three
periodic domains so found pair in sum to twice the difference of the multiplicities at the
basepoint.  Admissibility of the triple then makes comparable domains equal, at equal
multiplicities at the basepoint, and at all of them for the flavours with a negative level
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemmas 8.11 and 4.14).

## Main results

* `FloerTheory.TriangleEdges.eq_of_le_of_isAdmissibleForPairings`: the use of admissibility.
* `FloerTheory.TriangleEdges.eq_of_le_upper_pair`, `FloerTheory.TriangleEdges.eq_of_le_lower_pair`: the
  equality of comparable domains, for equivalent second and third, first and second families.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS

noncomputable section

namespace FloerTheory.TriangleEdges

section Sums

variable {M : Type*} [TopologicalSpace M] {S : Type*} [TopologicalSpace S] {g : ℕ} {ι : S → M}
  {H : Set M} {A B C : Fin g → Circle → S} {z : S} {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop} {fl : Flavour}

/-- A periodic domain of the surface is one on its image. -/
theorem isPeriodicDomain_extend (hι : Topology.IsEmbedding ι) (hH : range ι = H) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet A) (circleSet B) {z} P) :
    IsPeriodicDomain H (circleSet fun i => ι ∘ A i) (circleSet fun i => ι ∘ B i) {ι z}
      (extend ι P 0) := by
  have he : extend ι P 0 ∘ ι = P := funext fun x => hι.injective.extend_apply P 0 x
  have h := Diag.isPeriodicDomain_image hι (φ := extend ι P 0) (by rwa [he])
  rwa [image_univ, hH, ← circleSet_comp, ← circleSet_comp, image_singleton] at h

/-- **Comparable functions that differ by sums of periodic domains agree** on an admissible
triple, when the pairings add up to twice the difference at the basepoint and functions that
differ by a constant are equal there. -/
theorem eq_of_le_of_isAdmissibleForPairings (hι : Topology.IsEmbedding ι) (hH : range ι = H)
    (h : IsAdmissibleForPairings H (fun i => ι ∘ A i) (fun i => ι ∘ B i) (fun i => ι ∘ C i) (ι z)
      c₁ c₂ c₃ fl)
    (hz : z ∉ circleSet A ∪ circleSet B ∪ circleSet C) {P₁ P₂ P₃ : S → ℤ}
    (h₁ : IsPeriodicDomain univ (circleSet A) (circleSet B) {z} P₁)
    (h₂ : IsPeriodicDomain univ (circleSet B) (circleSet C) {z} P₂)
    (h₃ : IsPeriodicDomain univ (circleSet A) (circleSet C) {z} P₃) {k₁ k₂ k₃ : ℤ}
    (hk₁ : c₁ (extend ι P₁ 0) k₁) (hk₂ : c₂ (extend ι P₂ 0) k₂) (hk₃ : c₃ (extend ι P₃ 0) k₃)
    {f f₀ : S → ℤ} (hk : k₁ + k₂ + k₃ = 2 * (f₀ z - f z))
    (hsum : ∀ w ∉ circleSet A ∪ circleSet B ∪ circleSet C,
      P₁ w + P₂ w + P₃ w = (f w - f z) - (f₀ w - f₀ z))
    (hle : ∀ w ∉ circleSet A ∪ circleSet B ∪ circleSet C, f w ≤ f₀ w)
    (hlev : f z = f₀ z ∨ (-1 : ℤ) ∈ fl.levels)
    (hconst : (∀ w ∉ circleSet A ∪ circleSet B ∪ circleSet C, f w - f₀ w = f z - f₀ z) →
      f z = f₀ z) :
    ∀ w ∉ circleSet A ∪ circleSet B ∪ circleSet C, f w = f₀ w := by
  by_cases hall : ∀ w ∉ circleSet A ∪ circleSet B ∪ circleSet C, f w - f₀ w = f z - f₀ z
  · exact fun w hw => by have := hall w hw; have := hconst hall; omega
  exfalso
  push Not at hall
  obtain ⟨p, hp, hne⟩ := hall
  have hR : H \ (circleSet (fun i => ι ∘ A i) ∪ circleSet (fun i => ι ∘ B i) ∪
      circleSet fun i => ι ∘ C i) = ι '' (univ \ (circleSet A ∪ circleSet B ∪ circleSet C)) := by
    rw [circleSet_comp, circleSet_comp, circleSet_comp, image_sdiff hι.injective, image_univ, hH,
      image_union, image_union]
  have hval : ∀ w ∉ circleSet A ∪ circleSet B ∪ circleSet C,
      extend ι P₁ 0 (ι w) + extend ι P₂ 0 (ι w) + extend ι P₃ 0 (ι w) =
        (f w - f z) - (f₀ w - f₀ z) := fun w hw => by
    simp only [hι.injective.extend_apply, hsum w hw]
  have hnz := hle z hz
  obtain ⟨hs, hw⟩ := h _ _ _ (isPeriodicDomain_extend hι hH h₁) (isPeriodicDomain_extend hι hH h₂)
    (isPeriodicDomain_extend hι hH h₃)
    ⟨ι p, hR ▸ mem_image_of_mem _ ⟨mem_univ _, hp⟩, by rw [hval p hp]; omega⟩
    k₁ k₂ k₃ hk₁ hk₂ hk₃
  simp only [hR, exists_mem_image] at hs hw
  by_cases hneg : (-1 : ℤ) ∈ fl.levels
  · obtain ⟨w, hwR, hlt⟩ := hs hneg (f₀ z - f z).toNat (by omega)
    rw [hval w hwR.2] at hlt
    have := hle w hwR.2
    omega
  · obtain ⟨⟨w, hwR, hlt⟩, -⟩ := hw hneg (by have := hlev.resolve_right hneg; omega)
    rw [hval w hwR.2] at hlt
    have := hle w hwR.2
    have := hlev.resolve_right hneg
    omega

end Sums

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b c : Fin d → Circle → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A point off three families is off each of their circles. -/
theorem notMem_range_of_notMem {w : S} (h : w ∉ circleSet a ∪ circleSet b ∪ circleSet c) :
    (∀ k, w ∉ range (a k)) ∧ (∀ k, w ∉ range (b k)) ∧ ∀ k, w ∉ range (c k) := by
  simp only [circleSet, mem_union, mem_iUnion, not_or, not_exists] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A point off the circles of two families is off their curves. -/
theorem mem_offCurves {w : S} (h₁ : ∀ k, w ∉ range (a k)) (h₂ : ∀ k, w ∉ range (b k)) :
    w ∈ offCurves (range ∘ a) (range ∘ b) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨h₁, h₂⟩

/-- Close to a point of one family off another, the points on the two sides are off both. -/
theorem eventually_sidePoint_notMem (hc : IsCurveFamily c) (he : IsCurveFamily a) (k : Fin d)
    (t : ℝ) (ht : ∀ j, c k (Circle.exp t) ∉ range (a j)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, (sidePoint (c k) t η ∉ range (c j) ∧
      sidePoint (c k) t η ∉ range (a j)) ∧ sidePoint (c k) t (-η) ∉ range (c j) ∧
      sidePoint (c k) t (-η) ∉ range (a j) := by
  obtain ⟨ε, hεt, hside⟩ := exists_sidePoint_eq (c k) t
  filter_upwards [hside, hεt.eventually (eventually_arguments hc he k t ht)] with η ⟨h1, h2⟩ h
  obtain ⟨hforms, -, -⟩ := h _ rfl
  rw [← h1, ← h2]
  exact fun j =>
    ⟨⟨fun hm => (hforms _ ⟨j, Or.inl hm⟩).1 ((pencilForm_eq_zero_iff _ _).2 rfl),
      fun hm => (hforms _ ⟨j, Or.inr hm⟩).1 ((pencilForm_eq_zero_iff _ _).2 rfl)⟩,
      fun hm => (hforms _ ⟨j, Or.inl hm⟩).2 ((pencilForm_eq_zero_iff _ _).2 rfl),
      fun hm => (hforms _ ⟨j, Or.inr hm⟩).2 ((pencilForm_eq_zero_iff _ _).2 rfl)⟩

/-- Functions that differ by a constant off three families jump equally across one of them. -/
theorem hasJump_congr_const (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {f f₀ : S → ℤ} {m : ℤ}
    (h : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      f w = f₀ w + m)
    {k : Fin d} {t : ℝ} (hta : ∀ j, b k (Circle.exp t) ∉ range (a j))
    (htc : ∀ j, b k (Circle.exp t) ∉ range (c j)) {n : ℤ} (hn : HasJump f₀ (b k) t n) :
    HasJump f (b k) t n := by
  filter_upwards [eventually_sidePoint_notMem hb ha k t hta,
    eventually_sidePoint_notMem hb hc k t htc, hn] with η h₁ h₂ e
  rw [h _ (fun j => (h₁ j).1.2) (fun j => (h₁ j).1.1) fun j => (h₂ j).1.2,
    h _ (fun j => (h₁ j).2.2) (fun j => (h₁ j).2.1) fun j => (h₂ j).2.2]
  omega

/-- A loop whose domain is one constant off its two families and a third has twice it as index. -/
theorem index_eq_two_mul_of_const [Nonempty S] {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hgd : d = g)
    (ha : IsCurveFamily a) (hc : IsCurveFamily c) (hac : Crosses a c)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c i (Circle.exp θ))
    (hb : IsCurveFamily b) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x x} {μ m : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) φ μ)
    (h : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      IsClassMultiplicity (range ∘ a) (range ∘ c) w φ m) :
    μ = 2 * m := by
  have : ConnectedSpace S := hS.connectedSpace
  have : CompactSpace S := hS.compactSpace
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have heq : EqOn f (fun p => (fun _ : S => (0 : ℤ)) p + m)
      (offCurves (range ∘ a) (range ∘ c)) := fun p hp => by
    obtain ⟨w, hw, hwb⟩ := (dense_compl_iUnion_range hb).inter_nhds_nonempty
      (inter_mem (hf.eventually_eq ha hc hp) ((isOpen_offCurves (a := range ∘ a) (b := range ∘ c)
        ha.isClosed_range hc.isClosed_range).mem_nhds hp))
    simp only [mem_inter_iff, mem_ofPred_eq] at hwb
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hw
    have hoff := hwb.2
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hoff
    simp only [zero_add]
    rw [← hwb.1, (hf w hwb.2 m).1 (h w hoff.1 hw hoff.2)]
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hc hac hsa hsc
  have hind := IND.index_formula_of_section ha hc hac hσ hzero hsgn hσa
    (fun k => hψ.comp (hc.continuous k)) hσb hψX hsum hx hx hμ hf
  let P : Cells.CurvePair S d := ⟨fun i => if i then c else a,
    fun i => by cases i <;> assumption, hac⟩
  have hcross : ∀ u ∈ SymmetricProductSpace.points x, IsCrossing (range ∘ a) (range ∘ c) u :=
    fun u hu => (Cells.CurvePair.isCrossing_iff P).2
      (Cells.CurvePair.mem_crossings_of_mem_points (P := P) hx hu)
  have hreg : ∀ R ∈ regions (range ∘ a) (range ∘ c), ∀ s ∈ R,
      (fun _ : S => (0 : ℤ)) s = regionValue (fun _ => (0 : ℤ)) R := fun R _ s _ => by
    simp [regionValue]
  rw [eulerMeasure_congr heq, pointMeasure_congr heq, eulerMeasure_add_const ha hc hac hsa hsc hreg,
    pointMeasure_add_const _ _ hcross, hS.eulerCharacteristic_eq_of_punctured] at hind
  have h0 : eulerMeasure (range ∘ a) (range ∘ c) (fun _ : S => (0 : ℤ)) = 0 := by
    simp [eulerMeasure, regionValue]
  have h0' : pointMeasure (range ∘ a) (range ∘ c) (fun _ : S => (0 : ℤ)) x = 0 := by
    refine Multiset.sum_eq_zero fun q hq => ?_
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hq
    simp [pointMeasureAt]
  subst hgd
  have key : (μ : ℚ) = ((2 * m : ℤ) : ℚ) := by
    rw [hind, h0, h0']
    push_cast
    ring
  exact_mod_cast key

/-- The constant class at a common point has index and multiplicities zero. -/
theorem exists_trivial_loop [Nonempty S] (ha : IsCurveFamily a) (hc : IsCurveFamily c)
    (hac : Crosses a c) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x x,
      IsMaslovIndex (range ∘ a) (range ∘ c) φ 0 ∧ ∀ w, (∀ k, w ∉ range (a k)) →
        (∀ k, w ∉ range (c k)) → IsClassMultiplicity (range ∘ a) (range ∘ c) w φ 0 :=
  ⟨_, MaslovSplice.maslovIndex_refl ha hc hac hx, fun _ h₁ _ =>
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff h₁ hx
      (Equiv.apply_symm_apply _ _)⟩

end Surface

section Pair

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → M}
  {n : ℕ} {H₁ H₂ : Set M} {a b c : Fin (n + 1 - 1) → Circle → S} {z : S}

omit [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The basepoint of a pointed diagram on an embedded surface is off its circles. -/
theorem notMem_of_diagram
    (hD : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j)
      fun _ => ι z) : z ∉ circleSet a ∧ z ∉ circleSet b := by
  have h := hD.basepoint_mem 0
  simp only [circleSet, Set.mem_sdiff, mem_union, mem_iUnion, not_or, not_exists] at h ⊢
  have he : ∀ (d : Circle → S), z ∈ range d → ι z ∈ range (ι ∘ d) := fun d hd => by
    rw [range_comp]; exact mem_image_of_mem _ hd
  exact ⟨fun k hk => h.2.1 k (he _ hk), fun k hk => h.2.2 k (he _ hk)⟩

/-- **Comparable domains for equivalent upper families are equal.** -/
theorem eq_of_le_upper_pair
    (hD : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j)
      fun _ => ι z)
    (hD' : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c j)
      fun _ => ι z)
    (o : Manifold.Orientation (𝓡 3) M) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hemb : Topology.IsEmbedding ι) (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hrange : range ι = H₁ ∩ H₂) (hd : 0 < n) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hsc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c i (Circle.exp θ))
    (hbe : ∀ k, Topology.IsEmbedding (b k)) (hce : ∀ k, Topology.IsEmbedding (c k))
    (hequiv : AreEquivalentFamilies z b c) {s : Manifold.VectorFieldClass (𝓡 3) M} {fl : Flavour}
    (hadm : IsAdmissibleForPairings (H₁ ∩ H₂) (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun i => ι ∘ c i) (ι z)
      (fun P k => HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) P s k)
      (fun _ k => k = 0)
      (fun P k => HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ c i) P s k) fl)
    {x v : SymmetricProductSpace S (n + 1 - 1)}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hxs : ∃ p, SymmetricProductSpace.mk p = x ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) (ι z) (ι ∘ p) s)
    {θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
    (hθ : IsTorsionGenerator (range ∘ b) (range ∘ c) z θ)
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hvs : ∃ p, SymmetricProductSpace.mk p = v ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c j) (ι z) (ι ∘ p) s)
    {ψ ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ.1 v}
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ)
    (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ)
    {f f₀ : S → ℤ} (hf : IsTriangleMultiplicities a b c ψ f)
    (hf₀ : IsTriangleMultiplicities a b c ψ₀ f₀)
    (hlev : f z = f₀ z ∨ (-1 : ℤ) ∈ fl.levels)
    (hle : ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, f w ≤ f₀ w) :
    ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, f w = f₀ w := by
  let j : S ≃ₜ ↥(H₁ ∩ H₂) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  obtain ⟨eS⟩ := hD.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType S n 0 0 :=
    Surface.isOfType_of_homeomorph_standard (j.trans eS)
  have hz : z ∉ circleSet a ∪ circleSet b ∪ circleSet c := by
    simp [notMem_of_diagram hD, (notMem_of_diagram hD').2]
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_notMem hz
  choose t hta htb using fun k => exists_angle_notMem_two ha hc hb
    (Duality.crosses_symm hac) (Duality.crosses_symm hbc) k
  choose jf hjf using fun k => exists_hasJump_third ha hb hc hf (hta k) (htb k)
  choose j₀ hj₀ using fun k => exists_hasJump_third ha hb hc hf₀ (hta k) (htb k)
  obtain ⟨π, hπ⟩ := exists_loop_jumps_second hS (by omega) hb hc hbe hce θ.2
    (windingSpan_eq_of_areEquivalentFamilies hequiv)
    fun k => j₀ k - jf k
  obtain ⟨e, he⟩ := exists_isDomain π
  obtain ⟨νπ, hνπ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π
  have hmult : ∀ w, (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      IsClassMultiplicity (range ∘ b) (range ∘ c) w π (e w) := fun w h₁ h₂ =>
    (he w (mem_offCurves h₁ h₂) _).2 rfl
  obtain rfl : νπ = 2 * e z := hθ π νπ (e z) hνπ (hmult z hzb hzc)
  obtain ⟨φ, hφ, hφm⟩ := exists_class_difference_third ha hb hc hab hbc hac hx.1 hx.2 hx.1 hx.2
    θ.2.1 θ.2.2 hv.1 hv.2 hμ₀ (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hνπ hμ)
    hf₀ (f := fun w => e w + f w) (fun w h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ (hmult w h₂ h₃) (hf w h₁ h₂ h₃)) fun k => by
      refine ⟨t k, j₀ k, hta k, htb k, ?_, hj₀ k⟩
      filter_upwards [hπ e he k (t k) (htb k), hjf k] with η h₁ h₂
      omega
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hgv : ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, g w = e w + f w - f₀ w := fun w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hw
    exact ((hg w (mem_offCurves h₁ h₂) _).1 (hφm w h₁ h₂ h₃)).symm
  obtain ⟨hP₁, hk₁⟩ := hasChernPairing_loop hD o hι hemb hdι hrange ha hb hab hsa hsb hx hxs hφ hg
  obtain ⟨φ₃, hφ₃, hφm₃⟩ := exists_trivial_loop ha hc hac hv
  obtain ⟨g₃, hg₃⟩ := exists_isDomain φ₃
  have hgv₃ : ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, g₃ w = 0 := fun w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hw
    have := (hg₃ w (mem_offCurves h₁ h₃) _).1 (hφm₃ w h₁ h₃)
    omega
  obtain ⟨hP₃, hk₃⟩ :=
    hasChernPairing_loop hD' o hι hemb hdι hrange ha hc hac hsa hsc hv hvs hφ₃ hg₃
  have hP₂ : IsPeriodicDomain univ (circleSet b) (circleSet c) {z} fun p => e p - e z :=
    he.isPeriodicDomain_sub_const hb.isClosed_range hc.isClosed_range fun p hp =>
      congrArg e (mem_singleton_iff.1 hp)
  refine eq_of_le_of_isAdmissibleForPairings (k₂ := 0) hemb hrange hadm hz hP₁ hP₂.neg hP₃ hk₁ rfl
    hk₃ ?_
    (fun w hw => ?_) hle hlev fun hall => ?_
  · have := hgv z hz
    have := hgv₃ z hz
    omega
  · have := hgv z hz
    have := hgv w hw
    have := hgv₃ z hz
    have := hgv₃ w hw
    omega
  · have hjump : ∀ k, HasJump f (c k) (t k) (j₀ k) := fun k =>
      hasJump_congr_const ha hc hb (m := f z - f₀ z)
        (fun w h₁ h₂ h₃ => by
          have := hall w (by simp [circleSet, mem_iUnion, h₁, h₂, h₃])
          omega) (hta k) (htb k) (hj₀ k)
    obtain ⟨φ₀, hφ₀, hφm₀⟩ := exists_class_difference_third ha hb hc hab hbc hac hx.1 hx.2
      hx.1 hx.2 θ.2.1 θ.2.2 hv.1 hv.2 hμ₀ hμ hf₀ hf
      fun k => ⟨t k, j₀ k, hta k, htb k, hjump k, hj₀ k⟩
    have := index_eq_two_mul_of_const (b := c) (m := f z - f₀ z) hS (by omega) ha hb hab hsa hsb hc
      hx hφ₀ fun w h₁ h₂ h₃ => by
        have := hφm₀ w h₁ h₃ h₂
        rwa [hall w (by simp [circleSet, mem_iUnion, h₁, h₂, h₃])] at this
    omega

/-- **Comparable domains for equivalent lower families are equal.** -/
theorem eq_of_le_lower_pair
    (hD : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ (fun i => ι ∘ b i) (fun j => ι ∘ c j)
      fun _ => ι z)
    (hD' : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c j)
      fun _ => ι z)
    (o : Manifold.Orientation (𝓡 3) M) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hemb : Topology.IsEmbedding ι) (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hrange : range ι = H₁ ∩ H₂) (hd : 0 < n) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hsc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c i (Circle.exp θ))
    (hae : ∀ k, Topology.IsEmbedding (a k)) (hbe : ∀ k, Topology.IsEmbedding (b k))
    (hequiv : AreEquivalentFamilies z b a) {s : Manifold.VectorFieldClass (𝓡 3) M} {fl : Flavour}
    (hadm : IsAdmissibleForPairings (H₁ ∩ H₂) (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun i => ι ∘ c i) (ι z)
      (fun _ k => k = 0)
      (fun P k => HasChernPairing o H₁ H₂ (fun i => ι ∘ b i) (fun i => ι ∘ c i) P s k)
      (fun P k => HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ c i) P s k) fl)
    {θ : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (hθ : IsTorsionGenerator (range ∘ a) (range ∘ b) z θ)
    {x v : SymmetricProductSpace S (n + 1 - 1)}
    (hx : x ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hxs : ∃ p, SymmetricProductSpace.mk p = x ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ b i) (fun j => ι ∘ c j) (ι z) (ι ∘ p) s)
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hvs : ∃ p, SymmetricProductSpace.mk p = v ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c j) (ι z) (ι ∘ p) s)
    {ψ ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) θ.1 x v}
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ)
    (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ)
    {f f₀ : S → ℤ} (hf : IsTriangleMultiplicities a b c ψ f)
    (hf₀ : IsTriangleMultiplicities a b c ψ₀ f₀)
    (hlev : f z = f₀ z ∨ (-1 : ℤ) ∈ fl.levels)
    (hle : ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, f w ≤ f₀ w) :
    ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, f w = f₀ w := by
  let j : S ≃ₜ ↥(H₁ ∩ H₂) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  obtain ⟨eS⟩ := hD.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType S n 0 0 :=
    Surface.isOfType_of_homeomorph_standard (j.trans eS)
  have hz : z ∉ circleSet a ∪ circleSet b ∪ circleSet c := by
    simp [notMem_of_diagram hD, (notMem_of_diagram hD').1]
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_notMem hz
  choose t hta htc using fun k => exists_angle_notMem_two ha hb hc
    (Duality.crosses_symm hab) hbc k
  choose jf hjf using fun k => exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose j₀ hj₀ using fun k => exists_hasJump_second ha hb hc hf₀ (hta k) (htc k)
  obtain ⟨π, hπ⟩ := exists_loop_jumps_second hS (by omega) ha hb hae hbe θ.2
    (windingSpan_eq_of_areEquivalentFamilies hequiv).symm fun k => j₀ k - jf k
  obtain ⟨e, he⟩ := exists_isDomain π
  obtain ⟨νπ, hνπ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab π
  have hmult : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w π (e w) := fun w h₁ h₂ =>
    (he w (mem_offCurves h₁ h₂) _).2 rfl
  obtain rfl : νπ = 2 * e z := hθ π νπ (e z) hνπ (hmult z hza hzb)
  obtain ⟨φ, hφ, hφm⟩ := exists_class_difference_second ha hb hc hab hbc hac θ.2.1 θ.2.2
    hx.1 hx.2 hv.1 hv.2 hv.1 hv.2 hμ₀
    (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hνπ hμ) hf₀
    (f := fun w => e w + f w) (fun w h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ (hmult w h₁ h₂) (hf w h₁ h₂ h₃)) fun k => by
      refine ⟨t k, j₀ k, hta k, htc k, ?_, hj₀ k⟩
      filter_upwards [hπ e he k (t k) (hta k), hjf k] with η h₁ h₂
      omega
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hgv : ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, g w = e w + f w - f₀ w := fun w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hw
    exact ((hg w (mem_offCurves h₁ h₃) _).1 (hφm w h₁ h₂ h₃)).symm
  obtain ⟨hP₃, hk₃⟩ := hasChernPairing_loop hD' o hι hemb hdι hrange ha hc hac hsa hsc hv hvs hφ hg
  obtain ⟨φ₂, hφ₂, hφm₂⟩ := exists_trivial_loop hb hc hbc hx
  obtain ⟨g₂, hg₂⟩ := exists_isDomain φ₂
  have hgv₂ : ∀ w ∉ circleSet a ∪ circleSet b ∪ circleSet c, g₂ w = 0 := fun w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hw
    have := (hg₂ w (mem_offCurves h₂ h₃) _).1 (hφm₂ w h₂ h₃)
    omega
  obtain ⟨hP₂, hk₂⟩ :=
    hasChernPairing_loop hD o hι hemb hdι hrange hb hc hbc hsb hsc hx hxs hφ₂ hg₂
  have hP₁ : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} fun p => e p - e z :=
    he.isPeriodicDomain_sub_const ha.isClosed_range hb.isClosed_range fun p hp =>
      congrArg e (mem_singleton_iff.1 hp)
  refine eq_of_le_of_isAdmissibleForPairings (k₁ := 0) hemb hrange hadm hz hP₁.neg hP₂ hP₃ rfl hk₂
    hk₃ ?_ (fun w hw => ?_) hle hlev fun hall => ?_
  · have := hgv z hz
    have := hgv₂ z hz
    omega
  · have := hgv z hz
    have := hgv w hw
    have := hgv₂ z hz
    have := hgv₂ w hw
    omega
  · have hjump : ∀ k, HasJump f (b k) (t k) (j₀ k) := fun k =>
      hasJump_congr_const ha hb hc (m := f z - f₀ z)
        (fun w h₁ h₂ h₃ => by
          have := hall w (by simp [circleSet, mem_iUnion, h₁, h₂, h₃])
          omega) (hta k) (htc k) (hj₀ k)
    obtain ⟨φ₀, hφ₀, hφm₀⟩ := exists_class_difference_second ha hb hc hab hbc hac θ.2.1 θ.2.2
      hx.1 hx.2 hv.1 hv.2 hv.1 hv.2 hμ₀ hμ hf₀ hf
      fun k => ⟨t k, j₀ k, hta k, htc k, hjump k, hj₀ k⟩
    have := index_eq_two_mul_of_const (b := b) (m := f z - f₀ z) hS (by omega) ha hc hac hsa hsc hb
      hv hφ₀ fun w h₁ h₂ h₃ => by
        have := hφm₀ w h₁ h₂ h₃
        rwa [hall w (by simp [circleSet, mem_iUnion, h₁, h₂, h₃])] at this
    omega

end Pair

end FloerTheory.TriangleEdges

end
