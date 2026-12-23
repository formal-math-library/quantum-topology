/-
The variation of the graph integrals along a polar family comes from the full faces.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.FaceSum
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourLimit
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourReading
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ConstantPieces
import Canon.Lemmas.Manifold3.KKT.Stokes.LogVariation

/-!
# The variation in colours

Along a polar family the integral of a graph varies by minus the faces of the coloured edges on
the pieces.  Summed over the connected graphs only the blocks of all vertices are left; they are
the pieces whose places are one point, and if each of them gives a multiple of a three-form at
its place the integrals vary by the multiple of the time integral of that form.

## Main definitions

* `Gauge.AxelrodSinger.pairFaceForms`: the pairs on a face, colour by colour.

## Main results

* `Gauge.AxelrodSinger.IsPolarFamily.sub_eq_colour_faces`: one graph.
* `Gauge.AxelrodSinger.IsPolarFamily.sum_sub_eq_colourGraphFace`: the faces summed over colours.
* `Gauge.AxelrodSinger.IsPolarFamily.sum_sub_eq_full`: the sum over the connected graphs.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Module Manifold Jacobi Jacobi.PointClusters Jacobi.Diagram
open scoped Manifold ContDiff Topology Interval Classical
open Manifold3.KKT (BlockMap pieceBox pieceMap pieceWeight pieceSign placeSign IsPieceSupported
  IsSmoothOnTuples twoFormBilin)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- On the support of the weight of a small piece two points of one cluster are at distance at most
one. -/
theorem norm_sub_le_one_of_pieceWeight [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {m : ℕ}
    {f₀ : E3 → M} {z : Fin m → M} {ε : ℝ} {φ : (Fin m → M) → ℝ} (he : IsEndParametrisation o f₀)
    (hε : IsRadius f₀ 1 z ε) (hε2 : ε ≤ 1 / 2) (hK : IsPieceSupported f₀ z ε φ) :
    ∀ w ∈ tsupport (pieceWeight f₀ z ε φ), ∀ a b : Option (Fin m),
      place f₀ z a = place f₀ z b → ‖a.elim 0 w - b.elim 0 w‖ ≤ 1 := by
  intro w hw a b hab
  have hmem : ∀ c : Option (Fin m),
      c.elim 0 w ∈ Metric.closedBall (placeCentre f₀ (place f₀ z c)) ε := by
    rintro (_ | v)
    · rw [show place f₀ z none = f₀ 0 from rfl, placeCentre_infinity]
      exact Metric.mem_closedBall_self hε.pos.le
    · exact Manifold3.KKT.mem_closedBall_of_mem_pieceBox
        ((Manifold3.KKT.tsupport_pieceWeight he le_rfl hε hK).2 hw) v
  have ha := Metric.mem_closedBall.1 (hmem a)
  have hb := Metric.mem_closedBall.1 (hmem b)
  rw [hab] at ha
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (a.elim 0 w) (b.elim 0 w) (placeCentre f₀ (place f₀ z b))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  [T2Space M] [CompactSpace M]
  {b : Basis (Fin (finrank ℝ E)) ℝ E} {m : ℕ} {ι : Type*} [Fintype ι]
  {f₀ : ι → E3 → M} {z : ι → Fin m → M} {ε : ι → ℝ} {w : ι → (Fin m → M) → ℝ}
  {U : ι → Set M} {s : ι → M → P.E} {J : Set ℝ}
  (h : IsPolarFamily Θ B τ α Ω ρ) (hd : IsFamilyData o τ α)
  (hBs : ∀ x y, B x y = B y x) (hinv : IsInvariantUnderAdjointAction I G B)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  (he : ∀ k, IsEndParametrisation o (f₀ k)) (hε : ∀ k, IsRadius (f₀ k) 1 (z k) (ε k))
  (hε2 : ∀ k, ε k ≤ 1 / 2) (hz : ∀ k v, z k v ≠ f₀ k 0)
  (hzU : ∀ k v, ∀ u ∈ Metric.closedBall (placeCentre (f₀ k) (z k v)) (ε k),
    placeMap (f₀ k) (z k v) u ∈ U k)
  (hs : ∀ k, IsParallelSection Θ (U k) (s k)) (hw1 : ∀ x, ∑ k, w k x = 1)
  (hws : ∀ k, IsSmoothOnTuples (w k))
  (hwK : ∀ k, IsPieceSupported (f₀ k) (z k) (ε k) (w k)) (hJ : IsCompact J)

/-- The coloured pairs on a face, colour by colour. -/
def pairFaceForms {κ : Type*} (Ω : ℝ → P.E → P.E →
      (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (B : LinearMap.BilinForm ℝ E) (e : κ → E) (s : M → P.E) (f₀ : E3 → M) (z : Fin m → M)
    {ι : Type*} {cl : Option (Fin m) → ι} (f : BlockMap cl)
    (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (ξ ζ : κ) (a a' : Fin m) (v : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ :=
  twoFormBilin (colourFaceTwoForm Ω B s f₀ z f τ α ρ (e ξ) (e ζ) a a' v)

omit [CompactSpace M] [Fintype ι] [FiniteDimensional ℝ E] in
include h hd he hε hε2 hz hzU hs hws hwK hJ in
/-- The coloured faces of a piece are integrable, also in the parameter. -/
theorem IsPolarFamily.integrable_colourFace {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop)
    {κ : Type*} (e : κ → E) (c : Fin m × Fin 3 → κ) (k : ι)
    {f : BlockMap (place (f₀ k) (z k))} (hf : f.Nontrivial) :
    (∀ t ∈ J, Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
      (pieceWeight (f₀ k) (z k) (ε k) (w k))
      (colourFaceForms Ω e D B (s k) (f₀ k) (z k) f τ α ρ c) t)) ∧
    ∀ t₀ t₁ : ℝ, [[t₀, t₁]] ⊆ J → IntervalIntegrable (fun t => ∫ q,
      f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
        (pieceWeight (f₀ k) (z k) (ε k) (w k))
        (colourFaceForms Ω e D B (s k) (f₀ k) (z k) f τ α ρ c) t q) volume t₀ t₁ := by
  have hW := (Manifold3.KKT.contDiff_pieceWeight (he k) le_rfl (hε k) (hws k) (hwK k)).continuous
  have hWc := Manifold3.KKT.hasCompactSupport_pieceWeight (he k) le_rfl (hε k) (hwK k)
  have hWU := (Manifold3.KKT.tsupport_pieceWeight (he k) le_rfl (hε k) (hwK k)).2
  have hdiam := norm_sub_le_one_of_pieceWeight (he k) (hε k) (hε2 k) (hwK k)
  have hcont : ∀ a ∈ D.tailSlots, ∀ t, ∀ x ∈ pieceBox (f₀ k) (z k) (ε k),
      x ∈ Manifold3.KKT.separatedSet (place (f₀ k) (z k)) →
      ContinuousAt (pieceColourForms Ω e D (s k) (f₀ k) (z k) c a) (t, x) := fun a _ t x hx hsep =>
    (h.contDiffAt_pieceColourForms (he k) le_rfl (hε k) (hzU k) hD (hs k) c t hx hsep
      a).continuousAt
  have hbdd := h.isTreeBounded_pieceColourForms (he k) le_rfl (hε k) (hz k) (hzU k) (hs k)
    (b := e) hD c hJ (K := tsupport (pieceWeight (f₀ k) (z k) (ε k) (w k)))
    fun x hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox (hWU hx)
  have hlim := fun g (_ : BlockMap.Nontrivial g) => h.hasScaledLimit_colourFaceForms g (he k) le_rfl
    (hε k) (hz k) (hzU k) (fun _ _ => Iff.rfl)
    (fun _ hx => Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx) (hs k) hd e hD c hJ
  exact ⟨fun t ht => Manifold3.KKT.integrable_faceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) (Manifold3.KKT.isOpen_pieceBox _ _ _) hW hWc hWU hdiam hcont hbdd hlim
      hf ht,
    fun t₀ t₁ hI => Manifold3.KKT.intervalIntegrable_integral_faceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) (Manifold3.KKT.isOpen_pieceBox _ _ _) hW hWc hWU hdiam hcont hbdd hlim
      hf hI⟩

include h hd hBs hinv hb he hε hε2 hz hzU hs hw1 hws hwK hJ

/-- **One graph varies by minus the coloured faces of the pieces.** -/
theorem IsPolarFamily.sub_eq_colour_faces [∀ k, Fintype (BlockMap (place (f₀ k) (z k)))]
    {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) {q : M → P.E} (hq : ∀ y, P.proj (q y) = y)
    {t₀ t₁ : ℝ} (hI : [[t₀, t₁]] ⊆ J) {r₀ r₁ : ℝ}
    (h₀ : IsGraphIntegral I o D B (familySlice Ω t₀) r₀)
    (h₁ : IsGraphIntegral I o D B (familySlice Ω t₁) r₁) :
    r₁ - r₀ = -∑ k, pieceSign o (f₀ k) (z k) *
      ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E), colouringWeight (G := G) D I B b c *
        ∫ t in t₀..t₁, ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial,
          ∫ x, f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
            (pieceWeight (f₀ k) (z k) (ε k) (w k))
            (colourFaceForms Ω (⇑b) D B (s k) (f₀ k) (z k) f τ α ρ c) t x := by
  have hball := fun k => fun x (hx : x ∈ pieceBox (f₀ k) (z k) (ε k)) =>
    Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx
  have hint : ∀ {t r}, IsGraphIntegral I o D B (familySlice Ω t) r →
      IsIntegralOverConfigurations o
        (Manifold3.KKT.densityOf (graphParameterForm Ω D I B b q) t) r := fun {t r} hr => by
    rw [show Manifold3.KKT.densityOf (graphParameterForm Ω D I B b q) t =
        fun x u => graphForm I D B b (familySlice Ω t) q x
          fun a i => Jacobi.Diagram.slotVector i u a from
      funext fun x => funext fun u => densityOf_graphParameterForm (D := D) (q := q) t x u]
    exact hr.2 b hb q hq
  exact Manifold3.KKT.sub_eq_neg_sum_faces (o := o) (C := Fin m × Fin 3 → Fin (finrank ℝ E))
    (slotPair_involutive D) (mem_tailSlots_iff D) he le_rfl hε (hρ1 := hw1) (hρs := hws)
    (hρK := hwK) (hdiam := fun k => norm_sub_le_one_of_pieceWeight (he k) (hε k) (hε2 k) (hwK k))
    (hB := fun k => isColouredReading_graphParameterForm (b := b) (D := D) hBs hinv h.equivariant
      hb hq
      (he k) le_rfl (hε k) fun x hx i =>
        ((hs k).2.2 _ (hzU k i _ (hball k x hx i))).1)
    (hC1 := fun k c a _ t x hx hsep => (h.contDiffAt_pieceColourForms (he k) le_rfl (hε k) (hzU k)
      hD (hs k) c t hx hsep a).of_le (by simp))
    (hbdd := fun k c => h.isTreeBounded_pieceColourForms (he k) le_rfl (hε k) (hz k) (hzU k) (hs k)
      hD c hJ fun x hx => hball k x
        ((Manifold3.KKT.tsupport_pieceWeight (he k) le_rfl (hε k) (hwK k)).2 hx))
    (hclosed := fun k c a _ t x hx hsep u v w' => h.pieceColourForms_closed (he k) le_rfl (hε k)
      (hzU k) hD (hs k) c t hx hsep a u v w')
    (γ := fun k c f => colourFaceForms Ω (⇑b) D B (s k) (f₀ k) (z k) f τ α ρ c)
    (hlim := fun k c f _ => h.hasScaledLimit_colourFaceForms f (he k) le_rfl (hε k) (hz k)
      (hzU k) (fun _ _ => Iff.rfl) (hball k) (hs k) hd (⇑b) hD c hJ)
    (hI := hI) (h₀ := hint h₀) (h₁ := hint h₁)

/-- **Summed over graphs the variation is that of the faces summed over colourings.** -/
theorem IsPolarFamily.sum_sub_eq_colourGraphFace [∀ k, Fintype (BlockMap (place (f₀ k) (z k)))]
    {t₀ t₁ : ℝ} (hI : [[t₀, t₁]] ⊆ J) {S : Finset (Diagram (Fin m) Empty)}
    (hS' : ∀ D ∈ S, D.HasNoLoop) {r₀ r₁ : Diagram (Fin m) Empty → ℝ}
    (h₀ : ∀ D ∈ S, IsGraphIntegral I o D B (familySlice Ω t₀) (r₀ D))
    (h₁ : ∀ D ∈ S, IsGraphIntegral I o D B (familySlice Ω t₁) (r₁ D)) :
    (∀ k, IntervalIntegrable (fun t => ∑ D ∈ S,
      ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial,
        colourGraphFace f (structureConstant I (G := G) B b)
          (pieceWeight (f₀ k) (z k) (ε k) (w k))
          (pairFaceForms Ω B (⇑b) (s k) (f₀ k) (z k) f τ α ρ) t D) volume t₀ t₁) ∧
    ∑ D ∈ S, (r₁ D - r₀ D) = -∑ k, pieceSign o (f₀ k) (z k) * ∫ t in t₀..t₁, ∑ D ∈ S,
      ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial,
        colourGraphFace f (structureConstant I (G := G) B b)
          (pieceWeight (f₀ k) (z k) (ε k) (w k))
          (pairFaceForms Ω B (⇑b) (s k) (f₀ k) (z k) f τ α ρ) t D := by
  obtain ⟨q, hq⟩ : ∃ q : M → P.E, ∀ y, P.proj (q y) = y := P.surjective_proj.hasRightInverse
  set σ := structureConstant I (G := G) B b
  have hint := fun (D : Diagram (Fin m) Empty) (hD : D ∈ S) k (f : BlockMap (place (f₀ k) (z k)))
      (hf : f.Nontrivial) (c : Fin m × Fin 3 → Fin (finrank ℝ E)) =>
    h.integrable_colourFace hd he hε hε2 hz hzU hs hws hwK hJ (hS' D hD) (⇑b) c k hf
  let F : ι → ℝ → ℝ := fun k t => ∑ D ∈ S,
    ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial,
      colourGraphFace f σ (pieceWeight (f₀ k) (z k) (ε k) (w k))
        (pairFaceForms Ω B (⇑b) (s k) (f₀ k) (z k) f τ α ρ) t D
  -- a face as the combination over the colourings
  let T : ∀ k, BlockMap (place (f₀ k) (z k)) → Diagram (Fin m) Empty →
      (Fin m × Fin 3 → Fin (finrank ℝ E)) → ℝ → ℝ := fun k f D c t =>
    colouringWeight (G := G) D I B b c * ∫ x, f.faceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) (pieceWeight (f₀ k) (z k) (ε k) (w k))
      (colourFaceForms Ω (⇑b) D B (s k) (f₀ k) (z k) f τ α ρ c) t x
  have hexpand : ∀ k, ∀ t ∈ [[t₀, t₁]],
      F k t = ∑ D ∈ S, ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial, ∑ c, T k f D c t := by
    intro k t ht
    refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun f hf => ?_
    show _ * ∫ x, ∑ c, vertexWeight σ c * f.faceDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) (pieceWeight (f₀ k) (z k) (ε k) (w k))
      (colourFaceForms Ω (⇑b) D B (s k) (f₀ k) (z k) f τ α ρ c) t x = _
    rw [integral_finsetSum _ fun c _ =>
      ((hint D hD k f (Finset.mem_filter.1 hf).2 c).1 t (hI ht)).const_mul _, Finset.mul_sum]
    simp only [integral_const_mul, ← mul_assoc]
    rfl
  have hTi : ∀ k, ∀ D ∈ S, ∀ f : BlockMap (place (f₀ k) (z k)), f.Nontrivial → ∀ c,
      IntervalIntegrable (T k f D c) volume t₀ t₁ := fun k D hD f hf c =>
    ((hint D hD k f hf c).2 t₀ t₁ hI).const_mul _
  have hTf : ∀ k, ∀ D ∈ S, ∀ f : BlockMap (place (f₀ k) (z k)), f.Nontrivial →
      IntervalIntegrable (fun t => ∑ c, T k f D c t) volume t₀ t₁ := fun k D hD f hf => by
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum _ fun c _ => hTi k D hD f hf c
  have hTD : ∀ k, ∀ D ∈ S, IntervalIntegrable (fun t =>
      ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial, ∑ c, T k f D c t) volume t₀ t₁ :=
    fun k D hD => by
      rw [← Finset.sum_fn]
      exact IntervalIntegrable.sum _ fun f hf => hTf k D hD f (Finset.mem_filter.1 hf).2
  have hFi : ∀ k, IntervalIntegrable (F k) volume t₀ t₁ := fun k => by
    have hcongr : EqOn (F k) (fun t => ∑ D ∈ S,
        ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial, ∑ c, T k f D c t) (Ι t₀ t₁) :=
      fun t ht => hexpand k t (uIoc_subset_uIcc ht)
    rw [intervalIntegrable_congr hcongr]
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum _ fun D hD => hTD k D hD
  have hvar : ∑ D ∈ S, (r₁ D - r₀ D) =
      -∑ k, pieceSign o (f₀ k) (z k) * ∫ t in t₀..t₁, F k t := by
    rw [Finset.sum_congr rfl fun D hD => h.sub_eq_colour_faces hd hBs hinv hb he hε hε2 hz hzU hs
      hw1 hws hwK hJ (hS' D hD) hq hI (h₀ D hD) (h₁ D hD), Finset.sum_neg_distrib,
      Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [← Finset.mul_sum]
    refine congrArg _ ?_
    rw [intervalIntegral.integral_congr fun t ht => hexpand k t ht,
      intervalIntegral.integral_finsetSum fun D hD => hTD k D hD]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [intervalIntegral.integral_finsetSum fun f hf => hTf k D hD f (Finset.mem_filter.1 hf).2,
      Finset.sum_congr rfl fun f hf => intervalIntegral.integral_finsetSum fun c _ =>
        hTi k D hD f (Finset.mem_filter.1 hf).2 c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_finsetSum fun f hf =>
      (hint D hD k f (Finset.mem_filter.1 hf).2 c).2 t₀ t₁ hI, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => (intervalIntegral.integral_const_mul _ _).symm
  exact ⟨hFi, hvar⟩

variable [NeZero m]

/-- **Summed over the connected graphs the variation comes from the constant pieces alone**, where
the full face is a multiple of a three-form at the place. -/
theorem IsPolarFamily.sum_sub_eq_full (hm : Even m) {t₀ t₁ : ℝ} (hI : [[t₀, t₁]] ⊆ J)
    {S : Finset (Diagram (Fin m) Empty)} (hS : ∀ D, D ∈ S ↔ D.IsLoopFree ∧ D.Connected)
    (hS' : ∀ D ∈ S, D.HasNoLoop) {r₀ r₁ : Diagram (Fin m) Empty → ℝ}
    (h₀ : ∀ D ∈ S, IsGraphIntegral I o D B (familySlice Ω t₀) (r₀ D))
    (h₁ : ∀ D ∈ S, IsGraphIntegral I o D B (familySlice Ω t₁) (r₁ D))
    {sc : ∀ k, BlockMap (place (f₀ k) (z k)) → Fin m → Fin m → ℝ × (Fin m → E3) →
      (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ}
    {tr : ∀ k, BlockMap (place (f₀ k) (z k)) → Fin (finrank ℝ E) → Fin (finrank ℝ E) → Fin m →
      ℝ × (Fin m → E3) → (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ}
    (hshape : ∀ k, ∀ f : BlockMap (place (f₀ k) (z k)), f.Nontrivial →
      HasColourShape f (structureConstant I (G := G) B b)
        (pairFaceForms Ω B (⇑b) (s k) (f₀ k) (z k) f τ α ρ)
        (sc k f) (tr k f) [[t₀, t₁]] (pieceBox (f₀ k) (z k) (ε k)))
    {coef : Diagram (Fin m) Empty → ℝ} {β : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hβ : ∀ t, ContinuousInCharts (𝓡 3) (β t))
    (hfull : ∀ k, (∀ v, z k v = z k 0) → Nonempty (Fin (finrank ℝ E)) →
      ∀ f : BlockMap (place (f₀ k) (z k)), f.IsFullFace → ∀ t ∈ [[t₀, t₁]], ∀ D ∈ S,
        f.graphFace (pieceWeight (f₀ k) (z k) (ε k) (w k)) (sc k f) t D =
          coef D * (placeSign o (f₀ k) (z k 0) *
            ∫ p, pieceWeight (f₀ k) (z k) (ε k) (w k) (fun _ => p) *
              β t (placeMap (f₀ k) (z k 0) p) (fun i => mfderiv 𝓘(ℝ, E3) (𝓡 3)
                (placeMap (f₀ k) (z k 0)) p (EuclideanSpace.single i 1)))) :
    ∑ D ∈ S, (r₁ D - r₀ D) =
      -(∑ D ∈ S, colourWeight I G D B b * coef D) *
        ∫ t in t₀..t₁, Manifold.integral (𝓡 3) o (β t) := by
  have : ∀ k, Fintype (BlockMap (place (f₀ k) (z k))) := fun k => Fintype.ofFinite _
  have hm2 : 2 ≤ m := by
    obtain ⟨n, hn⟩ := hm
    have := NeZero.ne m
    omega
  set σ := structureConstant I (G := G) B b with hσdef
  have hσ : IsBracketTensor σ := isBracketTensor_structureConstant hBs hinv hb
  let W : ι → (Fin m → E3) → ℝ := fun k => pieceWeight (f₀ k) (z k) (ε k) (w k)
  have hint := fun (D : Diagram (Fin m) Empty) (hD : D ∈ S) k (f : BlockMap (place (f₀ k) (z k)))
      (hf : f.Nontrivial) (c : Fin m × Fin 3 → Fin (finrank ℝ E)) =>
    h.integrable_colourFace hd he hε hε2 hz hzU hs hws hwK hJ (hS' D hD) (⇑b) c k hf
  let F : ι → ℝ → ℝ := fun k t => ∑ D ∈ S,
    ∑ f : BlockMap (place (f₀ k) (z k)) with f.Nontrivial,
      colourGraphFace f σ (W k) (pairFaceForms Ω B (⇑b) (s k) (f₀ k) (z k) f τ α ρ) t D
  obtain ⟨hFi, hvar⟩ : (∀ k, IntervalIntegrable (F k) volume t₀ t₁) ∧
      ∑ D ∈ S, (r₁ D - r₀ D) = -∑ k, pieceSign o (f₀ k) (z k) * ∫ t in t₀..t₁, F k t :=
    h.sum_sub_eq_colourGraphFace hd hBs hinv hb he hε hε2 hz hzU hs hw1 hws hwK hJ hI hS' h₀ h₁
  set A : ℝ := ∑ D ∈ S, colourWeight I G D B b * coef D with hA
  let X : ι → ℝ → ℝ := fun k t => placeSign o (f₀ k) (z k 0) *
    ∫ p, W k (fun _ => p) * β t (placeMap (f₀ k) (z k 0) p) (fun i =>
      mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap (f₀ k) (z k 0)) p (EuclideanSpace.single i 1))
  have hF : ∀ k, ∀ t ∈ [[t₀, t₁]],
      pieceSign o (f₀ k) (z k) * F k t = if ∀ v, z k v = z k 0 then A * X k t else 0 := by
    intro k t ht
    have h1 : F k t = ∑ D ∈ S, if ∀ v, z k v = z k 0
        then colourWeight I G D B b * coef D * X k t else 0 := by
      refine (sum_colourFaces_eq_full hσ ht
        (Manifold3.KKT.tsupport_pieceWeight (he k) le_rfl (hε k) (hwK k)).2 (hshape k) hS
        fun f hf D hD c => (hint D hD k f hf c).1 t (hI ht)).trans
          (Finset.sum_congr rfl fun D hD => ?_)
      have hone : ∀ f : BlockMap (place (f₀ k) (z k)), f.IsFullFace →
          pairedWeight σ D.slotPair * f.graphFace (W k) (sc k f) t D =
            colourWeight I G D B b * coef D * X k t := fun f hf => by
        have hconst : ∀ v, z k v = z k 0 := fun v =>
          (f.place_eq_of_first_eq (fun _ _ => Iff.rfl) (a := some v) (b := some 0)
            (by rw [hf.first_some, hf.first_some]) :)
        rw [hσdef, pairedWeight_structureConstant]
        rcases isEmpty_or_nonempty (Fin (finrank ℝ E)) with hκ | hκ
        · simp [colourWeight]
        · rw [hfull k hconst hκ f hf t ht D hD, ← mul_assoc]
      exact Manifold3.KKT.BlockMap.sum_isFullFace hm2 _ _ hone
    rw [h1]
    split_ifs with hc
    · rw [Manifold3.KKT.pieceSign_of_constant hm hc, one_mul, ← Finset.sum_mul]
    · simp
  rw [hvar, neg_mul]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun k _ => (hFi k).const_mul _]
  refine congrArg Neg.neg (intervalIntegral.integral_congr fun t ht => ?_)
  show _ = A * _
  rw [Finset.sum_congr rfl fun k _ => hF k t ht, ← Finset.sum_filter, ← Finset.mul_sum,
    integral_eq_sum_constant_pieces he le_rfl hε hw1 hws hwK (hβ t)]

end Gauge.AxelrodSinger

end
