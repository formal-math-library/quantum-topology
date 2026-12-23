/-
The triangles of a long neck and their number.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Classes
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Equation

/-!
# The triangles of a long neck

A pair of a triangle of the surface and a triangle of the torus is a triangle of a long neck, of the
sum of the indices and the multiplicity of the first one.  Where all triangles of low index are such
pairs, their number is the product of the numbers of triangles of the surface and of the torus.

## Main definitions

* `FurtherProofs.NeckTriangles.levelTriangles`: the triangles of given index and multiplicity.
* `FurtherProofs.NeckTriangles.MarkedCircles.triangles`: those of the torus.
* `FurtherProofs.NeckTriangles.HasSplitTriangles`: the low triangles are pairs.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.mem_levelTriangles_iff`: pairs.
* `FurtherProofs.NeckTriangles.IsNeckTriple.ncard_levelTriangles_of_mem`: their number.
* `FurtherProofs.NeckTriangles.IsNeckTriple.exists_pair`: low triangles are rigid.
* `FurtherProofs.NeckTriangles.IsNeckTriple.triangleLevelCount_eq`: the product formula.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-! ### Triangles of given index and multiplicity -/

section Levels

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The triangles of a family of index `μ` with multiplicity `n` at the point `a`. -/
def levelTriangles (K : D.FamilyOn) (a : D.Surface) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) (μ n : ℤ) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  {u | ∃ ψ : D.TriClass x y v,
    (∀ μ', IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ' ↔
      μ' = μ) ∧
    (∀ m, IsTriangleMultiplicity a ψ m ↔ m = n) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ}

variable {K : D.FamilyOn} {a : D.Surface} {x : D.Generator i j} {y : D.Generator j l}
  {v : D.Generator i l} {μ n : ℤ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- Classes of triangles have exactly one index. -/
theorem existsUnique_index (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (ψ : D.TriClass x y v) :
    ∃! μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ :=
  Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) ψ

/-- The class of these triangles is their own. -/
theorem mem_levelTriangles (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hi : ∀ k, a ∉ range (D.curve i k)) (hj : ∀ k, a ∉ range (D.curve j k))
    (hl : ∀ k, a ∉ range (D.curve l k)) :
    u ∈ levelTriangles K a x y v μ n ↔
      ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 u, IsFamilyDisc K u ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          (Quot.mk _ ⟨u, h⟩ : D.TriClass x y v) μ ∧
        IsTriangleMultiplicity a (Quot.mk _ ⟨u, h⟩ : D.TriClass x y v) n := by
  constructor
  · rintro ⟨ψ, hμ, hn, hW, rfl, hu⟩
    exact ⟨hW, hu, (hμ μ).2 rfl, (hn n).2 rfl⟩
  · rintro ⟨hW, hu, hμ, hn⟩
    refine ⟨Quot.mk _ ⟨u, hW⟩, fun μ' => ⟨fun h => ?_, fun h => h ▸ hμ⟩,
      fun m => ⟨fun h => ?_, fun h => h ▸ hn⟩, hW, rfl, hu⟩
    · exact (existsUnique_index hij hjl hil _).unique h hμ
    · exact isTriangleMultiplicity_unique (fun k => ⟨hi k, hj k, hl k⟩) h hn

end Levels

/-- The holomorphic triangles of the torus with given corners. -/
def MarkedCircles.triangles (T : MarkedCircles) (p q r : AngleTorus) :
    Set C(closedBall (0 : ℂ) 1, AngleTorus) :=
  {e | IsWhitneyTriangle (range (T.circle 0)) (range (T.circle 1)) (range (T.circle 2)) p q r e ∧
    ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z}

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}

section Pairs

/-- The triangles of the surface have no negative index. -/
theorem TripleSetup.index_nonneg (S : TripleSetup Δ J K V T) {x : D.Generator 0 1}
    {y : D.Generator 1 2} {v : D.Generator 0 2} {ψ : D.TriClass x y v} {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ μ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) : 0 ≤ μ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hreg, τ, -, hfam⟩ := S.regular_family
  have hJ := fun i j (h : i < j) => (S.regular_path i j h).path
  exact Δ.index_nonneg_of_mem (J := ⟨K, hfam⟩) (by decide) (by decide) (by decide)
    (hJ 0 1 (by decide)) (hJ 1 2 (by decide)) (hJ 0 2 (by decide))
    (Δ.hasTriangleFredholmIndex (by decide) (by decide) (by decide) (hJ 0 1 (by decide))
      (hJ 1 2 (by decide)) (hJ 0 2 (by decide)) (p := 3) (by norm_num) (by norm_num) τ) hμ hreg hu

/-- The basepoints are not in the coordinate disc. -/
theorem TripleSetup.w_notMem (S : TripleSetup Δ J K V T) (m : Fin D.k) :
    D.w m ∉ (S.coord.coord 0).symm '' closedBall 0 2 := by
  rintro ⟨ζ, hζ, hw⟩
  exact disjoint_left.1 S.disjoint (hw ▸ (S.coord.coord 0).map_target
    (S.target ▸ closedBall_subset_ball (by norm_num) hζ)) (Or.inr ⟨m, rfl⟩)

variable {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) {b : ℕ → ℕ}
  (hold : T.HasOldTriangles b) (hk : D.k = 1)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u')
  {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2} {p q r : AngleTorus}
  {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
  {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
  {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
  (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
  (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c q))
  (hv : v'.1 = gluePoint (oldMap c) (v.1, newMap c r))
  {a : D.Surface} (ha : a ∉ (S.coord.coord 0).symm '' closedBall 0 2) (hac : a ∉ circleUnion D)
  {μ n : ℤ}

include h hold hk hu hx hy hv ha hac

/-- The index and the multiplicity of a pair, in terms of its first part. -/
theorem IsNeckTriple.index_iff_of_pair
    (hW : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u)
    (hW' : IsWhitneyTriangle
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2))
      x'.1 y'.1 v'.1 u') :
    (IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
        (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v')
        (μ + T.triangleIndex p q r) ↔
      IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
        (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) μ) ∧
    (IsTriangleMultiplicity (S := (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)
        (oldMap c a)
        (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v')
        n ↔
      IsTriangleMultiplicity a (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) n) := by
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities (a := D.curve 0) (b := D.curve 1)
    (c := D.curve 2) (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v)
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities
    (a := (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
    (b := (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
    (c := (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
    (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v')
  obtain ⟨μ₀, hμ₀, hu₀⟩ := existsUnique_index (by decide) (by decide) (by decide)
    (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v)
  obtain ⟨μ₁, hμ₁, hu₁⟩ := existsUnique_index (by decide) (by decide) (by decide)
    (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v')
  obtain ⟨hadd, hmul⟩ := h.index_eq_of_pair hu hold hk hx hy hv hW hW' hf hg hμ₀ hμ₁
  have hoff := D.notMem_circle hac
  have hoff' := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle
    (oldMap_notMem_circleUnion T.isTorusSystem (h.mem_oldMap_source ha) hac)
  have hfa := hf a (hoff 0) (hoff 1) (hoff 2)
  have hga := hg _ (hoff' 0) (hoff' 1) (hoff' 2)
  rw [hmul a ha hac] at hga
  constructor
  · refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have := hu₁ _ h'
      obtain rfl : μ = μ₀ := by linarith
      exact hμ₀
    · rw [hu₀ _ h', ← hadd]
      exact hμ₁
  · refine ⟨fun h' => ?_, fun h' => ?_⟩
    · exact isTriangleMultiplicity_unique
        (S := (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)
        (fun k => ⟨hoff' 0 k, hoff' 1 k, hoff' 2 k⟩) h' hga ▸ hfa
    · exact isTriangleMultiplicity_unique (fun k => ⟨hoff 0 k, hoff 1 k, hoff 2 k⟩) h' hfa ▸ hga

/-- **Pairs**: the image of a pair is a triangle of the model exactly when the parts are triangles
of the surface and of the torus. -/
theorem IsNeckTriple.mem_levelTriangles_iff (hρ : ρ ≤ 2 * T.radius) (hp : p ∈ crossNbhd 1)
    (hq : q ∈ crossNbhd 1) (hr : r ∈ crossNbhd 1) (h0 : T.triangleIndex p q r ≤ 0) :
    u' ∈ levelTriangles K' (oldMap c a) x' y' v' (μ + T.triangleIndex p q r) n ↔
      u ∈ levelTriangles K a x y v μ n ∧ e ∈ T.triangles p q r := by
  have hoff := D.notMem_circle hac
  have hoff' := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle
    (oldMap_notMem_circleUnion T.isTorusSystem (h.mem_oldMap_source ha) hac)
  have hx₀ := h.apply_of_mem_torus x.2.1 hp
  have hy₀ := h.apply_of_mem_torus y.2.1 hq
  have hv₀ := h.apply_of_mem_torus v.2.1 hr
  have hW := h.isWhitneyTriangle_iff hu hx₀.1 hy₀.1 hv₀.1 0 1 2
  rw [hx₀.2, hy₀.2, hv₀.2, ← hx, ← hy, ← hv] at hW
  have key := h.index_iff_of_pair hold hk hu hx hy hv ha hac (μ := μ) (n := n)
  refine (mem_levelTriangles (by decide) (by decide) (by decide) (hoff' 0) (hoff' 1)
    (hoff' 2)).trans (Iff.trans ?_ (and_congr_left' (mem_levelTriangles (by decide) (by decide)
      (by decide) (hoff 0) (hoff 1) (hoff 2))).symm)
  constructor
  · rintro ⟨hW', hF', hμ', hn'⟩
    obtain ⟨h₁, h₂⟩ := hW.1 hW'
    have he := ((h.isFamilyDisc_iff hu).1 hF').2
    exact ⟨⟨h₁, (h.isFamilyDisc_iff_of_isTriangle hu hρ ⟨⟨p, q, r, h0, h₂⟩, he⟩).1 hF',
      (key h₁ hW').1.1 hμ', (key h₁ hW').2.1 hn'⟩, h₂, he⟩
  · rintro ⟨⟨h₁, hF, hμ, hn⟩, h₂, he⟩
    have hW' := hW.2 ⟨h₁, h₂⟩
    exact ⟨hW', (h.isFamilyDisc_iff_of_isTriangle hu hρ ⟨⟨p, q, r, h0, h₂⟩, he⟩).2 hF,
      (key h₁ hW').1.2 hμ, (key h₁ hW').2.2 hn⟩

/-- The pairs of a low triangle of the surface and one of the torus are in the domain of `Θ`, and
the low triangles of the model in its image. -/
structure HasSplitTriangles (S : TripleSetup Δ J K V T) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    (K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) : Prop where
  /-- The pairs are in the domain. -/
  mem_source : ∀ u, IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u → ∀ e, T.IsTriangle e → ∀ z,
    sumTuple (u z) (e z) ∈ Θ.source
  /-- The low triangles are in the image. -/
  mem_target : ∀ p q r, ∀ n ≤ 0, n ≤ T.triangleIndex p q r → ∀ u,
    IsLowTriangle K' (generatorsOver V c hc hdis T.isTorusSystem p 0 1)
      (generatorsOver V c hc hdis T.isTorusSystem q 1 2)
      (generatorsOver V c hc hdis T.isTorusSystem r 0 2) n u → ∀ z, u z ∈ Θ.target

variable (hs : HasSplitTriangles S hc hdis K' Θ) (hxV : x ∈ V 0 1) (hyV : y ∈ V 1 2)
  (hvV : v ∈ V 0 2)

omit hold hk hu ha hac in
include hs hxV hyV hvV in
/-- Low triangles of a long neck are pairs. -/
theorem IsNeckTriple.exists_isPairDisc (h0 : T.triangleIndex p q r ≤ 0)
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v'} {μ' : ℤ}
    (hμ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' μ')
    (hle : μ' ≤ T.triangleIndex p q r) (hu' : u' ∈ triangleModuli
      𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) K' ψ') :
    ∃ u e, IsPairDisc Θ u e u' :=
  NeckTriangles.exists_isPairDisc
    (fun y hy => (h.source_subset y hy).imp fun _ ⟨e, _, he⟩ => ⟨e, he⟩)
    (hs.mem_target p q r _ (hle.trans h0) hle u' ⟨x', ⟨x, hxV, hx⟩, y', ⟨y, hyV, hy⟩,
      v', ⟨v, hvV, hv⟩, ψ', _, hμ', le_rfl, hu'⟩)

variable (hρ : ρ ≤ 2 * T.radius) (hp : p ∈ crossNbhd 1) (hq : q ∈ crossNbhd 1)
  (hr : r ∈ crossNbhd 1)
include hρ hp hq hr

omit hu in
/-- **The number of triangles of a long neck** of given index and multiplicity is the product of the
numbers of triangles of the surface and of the torus, when these are pairs. -/
theorem IsNeckTriple.ncard_levelTriangles_of_mem (h0 : T.triangleIndex p q r ≤ 0)
    (hsrc : ∀ u ∈ levelTriangles K a x y v μ n, ∀ e ∈ T.triangles p q r, ∀ z,
      sumTuple (u z) (e z) ∈ Θ.source)
    (htgt : ∀ u ∈ levelTriangles K' (oldMap c a) x' y' v' (μ + T.triangleIndex p q r) n, ∀ z,
      u z ∈ Θ.target) :
    (levelTriangles K' (oldMap c a) x' y' v' (μ + T.triangleIndex p q r) n).ncard =
      (levelTriangles K a x y v μ n).ncard * (T.triangles p q r).ncard := by
  have hpair : ∀ u' ∈ levelTriangles K' (oldMap c a) x' y' v' (μ + T.triangleIndex p q r) n,
      ∃ u e, IsPairDisc Θ u e u' := fun u' hu' => NeckTriangles.exists_isPairDisc
    (fun y hy => (h.source_subset y hy).imp fun _ ⟨e, _, he⟩ => ⟨e, he⟩) (htgt u' hu')
  choose f g hfg using hpair
  have hiff := fun {u e u'} (hu : IsPairDisc Θ u e u') =>
    h.mem_levelTriangles_iff hold hk hu hx hy hv ha hac hρ hp hq hr h0 (μ := μ) (n := n)
  rw [← ncard_prod]
  refine ncard_congr (fun u' hu' => (f u' hu', g u' hu')) (fun u' hu' => (hiff (hfg u' hu')).1 hu')
    (fun u' u'' hu' hu'' heq => ContinuousMap.ext fun z => ?_) fun ⟨u, e⟩ hue => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 heq
    exact ((hfg u' hu').apply z).trans ((congrArg₂ (fun u e => Θ (sumTuple (u z) (e z))) h₁
      h₂).trans ((hfg u'' hu'').apply z).symm)
  · obtain ⟨u', hu'⟩ := exists_isPairDisc_image (hsrc u hue.1 e hue.2)
    have hmem := (hiff hu').2 hue
    obtain ⟨h₁, h₂⟩ := (hfg u' hmem).eq_of_isPairDisc hu'
    exact ⟨u', hmem, Prod.ext h₁ h₂⟩

include hs hxV hyV hvV

omit hu in
/-- The number of low triangles of a long neck is this product when the low triangles are pairs. -/
theorem IsNeckTriple.ncard_levelTriangles (h0 : T.triangleIndex p q r ≤ 0) (hμ : μ ≤ 0) :
    (levelTriangles K' (oldMap c a) x' y' v' (μ + T.triangleIndex p q r) n).ncard =
      (levelTriangles K a x y v μ n).ncard * (T.triangles p q r).ncard :=
  h.ncard_levelTriangles_of_mem hold hk hx hy hv ha hac hρ hp hq hr h0
    (fun u ⟨ψ, hψ, _, hu⟩ e he => hs.mem_source u ⟨x, hxV, y, hyV, v, hvV, ψ, μ, (hψ _).2 rfl, hμ,
      hu⟩ e ⟨⟨p, q, r, h0, he.1⟩, he.2⟩)
    fun u' ⟨ψ', hψ', _, hu'⟩ => hs.mem_target p q r _ (by omega) (by omega) u' ⟨x', ⟨x, hxV, hx⟩,
      y', ⟨y, hyV, hy⟩, v', ⟨v, hvV, hv⟩, ψ', _, (hψ' _).2 rfl, le_rfl, hu'⟩

omit hu ha hac in
/-- **The product formula**: the triangles of a long neck at corners of index zero of the torus are
counted by the triangles of the surface and those of the torus. -/
theorem IsNeckTriple.triangleLevelCount_eq (h0 : T.triangleIndex p q r = 0) (m : Fin D.k) :
    triangleLevelCount (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) K' x'.1 y'.1 v'.1 n =
      triangleLevelCount (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) (D.w m) K
        x.1 y.1 v.1 n * (T.triangles p q r).ncard := by
  have := h.ncard_levelTriangles hold hk hx hy hv (S.w_notMem m) (D.w_notMem_familySet m) (n := n)
    hs hxV hyV hvV hρ hp hq hr h0.le le_rfl
  rw [h0, add_zero] at this
  exact (congrArg (Nat.cast (R := ZMod 2)) this).trans (Nat.cast_mul _ _)

omit hu ha hac in
/-- **Low triangles are rigid**: a triangle of a long neck has at least the index of the torus at
its corners, and one of this index is a pair with a triangle of the surface of index zero. -/
theorem IsNeckTriple.exists_pair (h0 : T.triangleIndex p q r ≤ 0)
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v'} {μ' : ℤ}
    (hμ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' μ')
    (hle : μ' ≤ T.triangleIndex p q r) (hu' : u' ∈ triangleModuli
      𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) K' ψ') :
    μ' = T.triangleIndex p q r ∧ ∃ u e, ∃ ψ : D.TriClass x y v, IsPairDisc Θ u e u' ∧
      IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ 0 ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ ∧ e ∈ T.triangles p q r := by
  obtain ⟨u, e, hu⟩ := h.exists_isPairDisc hx hy hv hs hxV hyV hvV h0 hμ' hle hu'
  set m : Fin D.k := Fin.cast hk.symm 0
  have hw := D.w_notMem_familySet m
  have hoff' := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle
    (oldMap_notMem_circleUnion T.isTorusSystem (h.mem_oldMap_source (S.w_notMem m)) hw)
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (hoff' 0) (hoff' 1) (hoff' 2) ψ'
  have hmem : u' ∈ levelTriangles K' (oldMap c (D.w m)) x' y' v'
      (μ' - T.triangleIndex p q r + T.triangleIndex p q r) n := by
    rw [sub_add_cancel]
    obtain ⟨hW, rfl, hF⟩ := hu'
    exact (mem_levelTriangles (by decide) (by decide) (by decide) (hoff' 0) (hoff' 1)
      (hoff' 2)).2 ⟨hW, hF, hμ', hn⟩
  obtain ⟨⟨ψ, hψ, -, huψ⟩, he⟩ := (h.mem_levelTriangles_iff hold hk hu hx hy hv (S.w_notMem m) hw hρ
    hp hq hr h0).1 hmem
  have := S.index_nonneg ((hψ _).2 rfl) huψ
  have heq : μ' - T.triangleIndex p q r = 0 := by linarith
  exact ⟨by linarith, u, e, ψ, hu, (hψ _).2 heq.symm, huψ, he⟩

end Pairs

end FurtherProofs.NeckTriangles

end
