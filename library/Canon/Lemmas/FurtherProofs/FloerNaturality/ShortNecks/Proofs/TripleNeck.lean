/-
The necks of triples of families are short necks for every pair of families.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.OuterPart
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MarkedNeckData
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TripleSetup
import Canon.Lemmas.FurtherProofs.NeckTriangles.SplitSum

/-!
# Necks of triples are short necks

A long neck on a triple of families of circles has three circles on the torus.  For two of them its
path is that of a short neck, over the surface of the model marked by a diffeomorphism of the torus
that carries the coordinate circles to these two.

## Main results

* `FurtherProofs.FloerNaturality.exists_split_of_isNeckTriple`: the paths are products.
* `FurtherProofs.FloerNaturality.exists_isShortNeck_of_isNeckTriple`: they are short necks, in
  either order of the two families.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open NeckTriangles

section Split

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] in
/-- Maps with the same values on the points of a tuple carry it to the same tuple. -/
theorem map_eq_map_of_eqOn {f f' : S → S'} {x : SymmetricProductSpace S d}
    (h : ∀ a ∈ points x, f a = f' a) :
    SymmetricProductSpace.map f x = SymmetricProductSpace.map f' x :=
  SymmetricProductSpace.ext (by
    rw [points_map, points_map]
    exact Multiset.map_congr rfl h)

/-- The derivative of the splitting depends on the values of the map only. -/
theorem splitDeriv_congr {f f' : OpenPartialHomeomorph S S'} {W W' : Set S'} (hW : IsOpen W)
    (hW' : IsOpen W') (hd : Disjoint f.target W) (hd' : Disjoint f'.target W')
    (h : EqOn f f' f.source) {p : SymmetricProductSpace S d × S'}
    (hp : p ∈ (splitChart f hW hd).source) :
    splitDeriv f hW hd p = splitDeriv f' hW' hd' p := by
  refine Filter.EventuallyEq.mfderiv_eq ?_
  filter_upwards [(splitChart f hW hd).open_source.mem_nhds hp] with q hq
  rw [splitChart_apply, splitChart_apply,
    map_eq_map_of_eqOn fun a ha => h (((mem_splitChart_source f hW hd).1 hq).1 a ha)]

end Split

/-- The part of the old piece outside a circle shrinks with the radius. -/
theorem outerPiece_source_mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c c₀ : BoundaryCoordinates X 1} {r r' : ℝ} (h : r ≤ r') :
    (outerPiece c c₀ r').source ⊆ (outerPiece c c₀ r).source := fun _ hx =>
  ⟨hx.1, fun h' => hx.2 (closure_mono (innerSide_mono h) h')⟩

/-- The parts outside a circle and inside a smaller one are apart. -/
theorem disjoint_outerPiece_innerSide_of_le {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] (c c₀ : BoundaryCoordinates X 1) {r r' : ℝ} (h : r ≤ r') :
    Disjoint (outerPiece c c₀ r').target (innerSide c c₀ r) :=
  (disjoint_outerPiece_innerSide c c₀ r').mono_right (innerSide_mono h)

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface => TangentSpace 𝓘(ℝ, ℂ) p}

include h in
/-- The paths of a neck are nearly symmetric for every metric that is the old one outside the neck
and flat on the torus. -/
theorem isNearlySymmetricPathFor_of_isNeckTriple
    (hold : ∀ x ∈ (oldMap c).source, oldMap c x ∉ innerSide c S.coord (2 * t ^ 10) → ∀ v w : ℂ,
      g.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v) (Stab.planeDeriv (oldMap c) x w) =
        Δ.metric.inner x v w)
    (hnew : ∀ y ∈ (newMap c).source, ∀ v w : ℂ,
      g.inner (newMap c y) (Stab.planeDeriv (newMap c) y v) (Stab.planeDeriv (newMap c) y w) =
        AngleTorus.flatMetric.inner y v w) {i j : Fin 3} (hij : i < j) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal g (J' i j) := by
  have hpath := h.path i j hij
  refine ⟨hpath.1, hpath.2.1, fun s hs p hp v w hv hw => ?_⟩
  refine (hpath.2.2 s hs p hp v w hv hw).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  suffices hk : ∀ a b : ℂ, Δ'.metric.inner (p k) a b = g.inner (p k) a b from hk _ _
  by_cases hpk : ∃ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, newMap c e = p k
  · obtain ⟨e, he, hek⟩ := hpk
    have hes : e ∈ (newMap c).source := by
      rw [newMap_source c hc]
      exact fun he' => he (image_mono (closedBall_subset_ball (by norm_num)) he')
    rw [← hek]
    intro a b
    obtain ⟨v, rfl⟩ := (Stab.bijective_mfderiv (newMap c) (contMDiffOn_newMap c).1
      (contMDiffOn_newMap c).2 hes).2 a
    obtain ⟨w, rfl⟩ := (Stab.bijective_mfderiv (newMap c) (contMDiffOn_newMap c).1
      (contMDiffOn_newMap c).2 hes).2 b
    exact (h.metric_new e he v w).trans (hnew e hes v w).symm
  · have h4 := h.four_mul_le
    have h10 : 2 * t ^ 10 ≤ t ^ 5 := by
      have h5 : t ^ 5 ≤ 1 / 2 := by
        linarith [h.radii.2.2.1, h.radii.2.2.2.1, h.radii.2.2.2.2, pow_pos h.pos 5]
      rw [show t ^ 10 = t ^ 5 * t ^ 5 by ring]
      nlinarith [pow_pos h.pos 5]
    have hin : p k ∉ innerSide c S.coord (t ^ 5) := fun hin =>
      hp (h.neck_mem _ ⟨p k, mem_points_mk.2 ⟨k, rfl⟩, hin, fun e he hek => hpk ⟨e, he, hek⟩⟩)
    obtain ⟨x, hx, hxk⟩ := exists_oldMap_of_notMem_innerSide hin
    have hmem := h.shrunk.oldMap_mem_innerSide_iff h4 hx
    rw [hxk] at hmem
    have hx2 : x ∉ (c.coord 0).symm '' ball 0 2 := by
      rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ (c.coord 0).target := hc ▸ ball_subset_ball (by norm_num) hz
      have hzs := (c.coord 0).map_target hzt
      refine hin (hmem.2 ⟨((h.shrunk.mem_source _).1 hzs).1, ?_⟩)
      rw [h.shrunk.coord_eq _ hzs, (c.coord 0).right_inv hzt, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h.shrunk.pos.le]
      nlinarith [h.shrunk.pos, mem_ball_zero_iff.1 hz]
    have hx10 : oldMap c x ∉ innerSide c S.coord (2 * t ^ 10) := fun h' =>
      hin (hxk ▸ innerSide_mono h10 h')
    rw [← hxk]
    intro a b
    obtain ⟨v, rfl⟩ := (Stab.bijective_mfderiv (oldMap c) (contMDiffOn_oldMap c).1
      (contMDiffOn_oldMap c).2 hx).2 a
    obtain ⟨w, rfl⟩ := (Stab.bijective_mfderiv (oldMap c) (contMDiffOn_oldMap c).1
      (contMDiffOn_oldMap c).2 hx).2 b
    exact (h.metric_eq x hx2 v w).trans (hold x hx hx10 v w).symm

include h in
/-- **The paths of a neck are products** where one point is inside the circle of radius `r / 2` and
the others are outside that of radius `2 r`, for `r = t ^ 2`. -/
theorem exists_split_of_isNeckTriple {i j : Fin 3} (hij : i < j) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r = t ^ 2)
    (hd : Disjoint (outerPiece c S.coord (2 * r)).target (innerSide c S.coord (r / 2)))
    {p : SymmetricProductSpace D.Surface D.d × ModelSurface c}
    (hp : p ∈ (splitChart (d := D.d) (outerPiece c S.coord (2 * r))
      (isOpen_innerSide c S.coord (r / 2)) hd).source) :
    ∃ L : D.PathOn, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric L ∧
      (torusFunction c χ p.2 = 1 → L s p.1 = J i j s p.1) ∧ ∀ (ξ : Fin D.d → ℂ) (τ : ℂ),
        J' i j s (appendPoint (SymmetricProductSpace.map (oldMap c) p.1, p.2))
            (splitDeriv (outerPiece c S.coord (2 * r)) (isOpen_innerSide c S.coord (r / 2)) hd p
              (ξ, τ)) =
          splitDeriv (outerPiece c S.coord (2 * r)) (isOpen_innerSide c S.coord (r / 2)) hd p
            (L s p.1 ξ, Complex.I * τ) := by
  subst hr
  have hstr := h.structure_path i j hij s hs
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hJ := (S.regular_path i j hij).path
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨⟨-, -, -, hV, -, -, hg⟩, -⟩ := hJ₀ i j
  have hκ : torusFunction c χ p.2 ∈ Icc (0 : ℝ) 1 := by
    rw [torusFunction]
    split_ifs
    exacts [h.cutoff_mem_Icc _, ⟨le_rfl, zero_le_one⟩]
  set κ := torusFunction c χ p.2
  refine ⟨Scaling.scaledPath (fun _ _ => κ) (J i j),
    Scaling.isNearlySymmetricPathFor_scaledPath hV hg hJ contMDiffOn_const fun _ _ _ => hκ,
    fun h1 => ?_, fun ξ τ => ?_⟩
  · show Scaling.scaleToI κ (Scaling.modelMap (J i j s p.1)) = J i j s p.1
    rw [h1]
    exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hJ.1.1 s hs p.1 v)
      (isUnit_scaling hV hg hJ hs hκ p.1).1
  have hp' := (mem_splitChart_source _ _ _).1 hp
  have h3 : t ^ 3 ≤ 2 * t ^ 2 := by nlinarith [h.pos, h.lt_half, pow_pos h.pos 2]
  by_cases hz3 : p.2 ∈ innerSide c S.coord (t ^ 3)
  · have hp3 : p ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
        (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _)).source :=
      (mem_splitChart_source _ _ _).2 ⟨fun a ha => outerPiece_source_mono h3 (hp'.1 a ha), hz3⟩
    obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c S.coord (t ^ 3)
    rw [splitDeriv_congr (isOpen_innerSide c S.coord (t ^ 2 / 2))
      (isOpen_innerSide c S.coord (t ^ 3)) hd (disjoint_outerPiece_innerSide c S.coord _)
      (fun x _ => by rw [coe_outerPiece, coe_outerPiece]) hp]
    have e1 := hstr.eq_split _ ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).map_source hp3)
      (splitDeriv (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord (t ^ 3))
        (disjoint_outerPiece_innerSide c S.coord _) p (ξ, τ))
    have e2 := splitPath_apply (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord (t ^ 3))
        (disjoint_outerPiece_innerSide c S.coord _) hf hf' (χ := torusFunction c χ)
        (J := fun _ => J i j s) 0 (x := p.1) (e := p.2) hp3 ξ τ
    exact e1.trans e2
  · obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c S.coord (2 * t ^ 2)
    have hκ0 : κ = 0 := if_neg fun h' => hz3 (Or.inl h')
    have hband : p.2 ∈ neckBand c S.coord (t ^ 4) 2 := by
      obtain ⟨x, hx, hxz⟩ := exists_oldMap_of_notMem_innerSide hz3
      have h1 := h.shrunk.oldMap_mem_innerSide_iff (ρ := t ^ 2 / 2) (by
        nlinarith [h.four_mul_le_cube, h.pos, h.lt_half, pow_pos h.pos 2]) hx
      have h2 := h.shrunk.oldMap_mem_innerSide_iff h.four_mul_le_cube hx
      rw [hxz] at h1 h2
      obtain ⟨hxs, hxn⟩ := h1.1 hp'.2
      refine ⟨x, ⟨hx, hxs, h.radii.2.2.2.1.trans_le (not_lt.1 fun h' => hz3 (h2.2 ⟨hxs, h'⟩)), ?_⟩,
        hxz⟩
      nlinarith [h.pos, h.lt_half]
    have hL : (show Fin D.d → ℂ from Scaling.scaledPath (fun _ _ => κ) (J i j) s p.1 ξ) =
        Complex.I • ξ := by
      show Scaling.scaleToI κ (Scaling.modelMap (J i j s p.1)) ξ = Complex.I • ξ
      rw [hκ0, Scaling.scaleToI_zero]
      rfl
    have e1 := hstr.eq_I_band (appendPoint (SymmetricProductSpace.map (oldMap c) p.1, p.2))
      ⟨p.2, by rw [points_appendPoint]; exact Multiset.mem_cons_self _ _, Or.inr hband⟩
      (splitDeriv (outerPiece c S.coord (2 * t ^ 2)) (isOpen_innerSide c S.coord (t ^ 2 / 2)) hd p
        (ξ, τ))
    refine e1.trans ((mfderiv_splitChart_smul_I _ _ _ hf hf' hp ξ τ).symm.trans ?_)
    exact congrArg (fun v : Fin D.d → ℂ => splitDeriv (outerPiece c S.coord (2 * t ^ 2))
      (isOpen_innerSide c S.coord (t ^ 2 / 2)) hd p (v, Complex.I * τ)) hL.symm

/-- A path read backwards satisfies the conditions of the path. -/
theorem isNearlySymmetricPathFor_comp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {L : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hL : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g L) {τ : ℝ → ℝ}
    (hτ : τ = id ∨ τ = fun s => 1 - s) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun s => L (τ s) := by
  obtain rfl | rfl := hτ
  · exact hL
  · exact ⟨Duality.isAlmostComplexPath_reversePath 𝓘(ℝ, Fin d → ℂ) hL.1,
      fun s hs => hL.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      fun s hs => hL.2.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

/-- **Necks of triples are short necks.**  Let a diffeomorphism of the torus carry the coordinate
circles to two of three circles near its cross.  The path of a long neck between the families with
these circles is that of a short neck over the surface marked by this diffeomorphism, with constants
that do not depend on the neck.  For the families in the other order it is the reversed path. -/
theorem exists_isShortNeck_of_isNeckTriple (R : TripleSetup Δ J K V T)
    (hT : ∀ k, range (T.circle k) ⊆ crossNbhd 1) {i j : Fin 3} (hij : i ≠ j)
    {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)
    (hφl : φ '' range torusLower = range (T.circle i))
    (hφu : φ '' range torusUpper = range (T.circle j)) (N : NeckPlace (D.pair i j hij))
    (hN : N.coord = R.coord) :
    ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K₁ : ℝ≥0,
      ∀ (B : ℝ) (C : ℝ≥0) (O : Set (SymmetricProductSpace D.Surface D.d)) ρ t χ c hc hdis β Δ'
        J' K' Θ, ρ ≤ 2 * T.radius → IsNeckTriple R B C O ρ t χ c hc hdis β Δ' J' K' Θ →
      ∀ hs : IsShrunkCoordinate c N.coord (t ^ 20), ∃ A',
        (i < j → IsShortNeck N hs (Δ.pairData i j hij) (J i j) U K₁ (t ^ 4) (pulledStructure φ)
          (torusMarking hs.target hφ) A' (J' i j)) ∧
        (j < i → IsShortNeck N hs (Δ.pairData i j hij) (fun s => J j i (1 - s)) U K₁ (t ^ 4)
          (pulledStructure φ) (torusMarking hs.target hφ) A' fun s => J' j i (1 - s)) := by
  obtain ⟨c₀, htar, hoff⟩ := N
  obtain rfl : c₀ = R.coord := hN
  obtain ⟨K₁, hK₁⟩ := exists_markedNeckMetric ⟨_, htar, hoff⟩ (Δ.pairData i j hij) hφ
  set W : Set AngleTorus := crossNbhd 1 ∩ (markDiscs T.mark (2 * T.radius))ᶜ
  have hWo : IsOpen W := (isOpen_crossNbhd 1).inter (isCompact_markDiscs _ _).isClosed.isOpen_compl
  have hφe : φ (AngleTorus.mk 1 1) ∈ W := by
    have h1 : φ (AngleTorus.mk 1 1) ∈ range (T.circle i) := hφl ▸ mem_image_of_mem φ ⟨1, rfl⟩
    exact ⟨hT i h1, fun h => disjoint_left.1 (T.markDiscs_disjoint i) h h1⟩
  refine ⟨φ ⁻¹' W, (hWo.preimage φ.continuous).mem_nhds hφe, K₁, ?_⟩
  intro B C O ρ t χ c hc hdis β Δ' J' K' Θ hρ h hs
  have hsqrt : √(t ^ 20) = t ^ 10 := by
    rw [show t ^ 20 = (t ^ 10) ^ 2 by ring, Real.sqrt_sq (pow_nonneg h.pos.le 10)]
  have hl : 64 * t ^ 20 ≤ 1 := by
    have := pow_le_pow_left₀ h.pos.le h.lt_half.le 20
    norm_num at this
    linarith
  obtain ⟨g, hg, hold, hnew, hdata⟩ := hK₁ _ c hs hl
  obtain ⟨A, hAn, hAm⟩ := exists_markedNeckData ⟨_, htar, hoff⟩ hs hφ Δ' hφl hφu hg
  let X : MarkedSurface (ModelSurface c) := torusMarking (D := D.pair i j hij) hs.target hφ
  have hmark : IsNeckMarking (D := D.pair i j hij) c (pulledStructure φ) X :=
    isNeckMarking_torusMarking hs.target hφ
  -- the path between two families, or the reversed one
  have key : ∀ τ : ℝ → ℝ, (τ = id ∨ τ = fun s => 1 - s) → ∀ a b, a < b →
      IsShortNeck ⟨_, htar, hoff⟩ hs (Δ.pairData i j hij) (fun s => J a b (τ s)) (φ ⁻¹' W) K₁
        (t ^ 4) (pulledStructure φ) X (pulledData (D := NeckPlace.model ⟨_, htar, hoff⟩ hs) X A)
        fun s => J' a b (τ s) := by
    intro τ hτ a b hab
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1 := by
      obtain rfl | rfl := hτ
      exacts [fun s hs => hs, fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    refine ⟨hmark, hdata A hAm, ?_, ?_, ?_⟩
    · refine (isPath_markedData_pulledData (D := NeckPlace.model ⟨_, htar, hoff⟩ hs) X A).2 ?_
      show IsNearlySymmetricPathFor _ A.nearDiagonal A.metric _
      rw [hAn, hAm]
      exact isNearlySymmetricPathFor_comp (isNearlySymmetricPathFor_of_isNeckTriple h
        (fun x hx hxo => hold x hx (by rwa [hsqrt])) hnew hab) hτ
    · rintro s hs' y ⟨a, ha, q, ⟨x, ⟨hx, hxs, hx1, hx2⟩, rfl⟩, rfl⟩ v
      refine (h.structure_path _ _ hab _ (hmem s hs')).eq_I_band y ⟨_, ha, Or.inr ⟨x, ⟨hx, hxs, hx1,
        ?_⟩, (extendTorusDiffeomorph_oldMap hφ hs.target hx).symm⟩⟩ v
      exact hx2.trans (by norm_num)
    · intro s hs' p hp
      have hb : √(t ^ 4) = t ^ 2 := by
        rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
      obtain ⟨hp1, q, hq, hqp⟩ := (mem_splitChart_source _ _ _).1 hp
      have hout : ∀ a ∈ points p.1, a ∈ (outerPiece c R.coord (2 * √(t ^ 4))).source :=
        fun a ha => (hp1 a ha).1
      have hin : p.2 ∈ innerSide c R.coord (√(t ^ 4) / 2) := by
        rw [← hqp]
        rcases hq with hq | ⟨x, hx, rfl⟩
        · have hy := (newMap c).map_target hq
          rw [← (newMap c).right_inv hq]
          refine Or.inl ?_
          show extendTorusDiffeomorph hφ hs.target _ ∈ _
          rw [extendTorusDiffeomorph_newMap hφ hs.target hy]
          exact (newMap c).map_source
            (FloerTheory.AbsoluteGrading.mapsTo_newMap_source hs.target φ.injective hφ hy)
        · exact Or.inr ⟨x, hx, (extendTorusDiffeomorph_oldMap hφ hs.target hx.1).symm⟩
      have hd : Disjoint (outerPiece c R.coord (2 * √(t ^ 4))).target
          (innerSide c R.coord (√(t ^ 4) / 2)) :=
        disjoint_outerPiece_innerSide_of_le c R.coord (by linarith [Real.sqrt_nonneg (t ^ 4)])
      have hp2 : p ∈ (splitChart (d := D.d) (outerPiece c R.coord (2 * √(t ^ 4)))
          (isOpen_innerSide c R.coord (√(t ^ 4) / 2)) hd).source :=
        (mem_splitChart_source _ _ _).2 ⟨hout, hin⟩
      obtain ⟨L, hL, hL1, hLs⟩ := exists_split_of_isNeckTriple h hab (hmem s hs') hb hd hp2
      refine ⟨fun s => L (τ s), isNearlySymmetricPathFor_comp hL hτ, fun h1 => hL1 ?_,
        fun ξ υ => ?_⟩
      · obtain ⟨_, ⟨u, hu, rfl⟩, hup⟩ := h1
        have hus : u ∉ (torusCoordinates.coord 0).source := fun hus =>
          disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) hus
            (hφ u hus ▸ hu.1)
        have hun : u ∈ (newMap c).source := by
          rw [newMap_source c hs.target]
          exact notMem_small_disc torusCoordinates hus
        have hφn := (mem_newMap_source_crossNbhd hs.target hu.1).1
        rw [← hup, show X.map (newMap c u) = newMap c (φ u) from
          extendTorusDiffeomorph_newMap hφ hs.target hun, torusFunction,
          if_pos ((newMap c).map_source hφn), (newMap c).left_inv hφn]
        exact h.cutoff_eq_one _ (crossNbhd_mono (by norm_num) hu.1) fun hm =>
          hu.2 (markDiscs_mono _ hρ hm)
      · have hfix : ∀ a ∈ (neckOuter R.coord X.map.toHomeomorph (2 * √(t ^ 4))).source,
            neckOuter R.coord X.map.toHomeomorph (2 * √(t ^ 4)) a =
              outerPiece c R.coord (2 * √(t ^ 4)) a := fun a ha =>
          extendTorusDiffeomorph_oldMap hφ hs.target ha.1.1
        have hmap := map_eq_map_of_eqOn fun a ha => hfix a (hp1 a ha)
        have hder := splitDeriv_congr (isOpen_neckInner X.map.toHomeomorph (√(t ^ 4) / 2))
          (isOpen_innerSide c R.coord (√(t ^ 4) / 2))
          (disjoint_neckOuter_neckInner X.map.toHomeomorph (by linarith [Real.sqrt_nonneg (t ^ 4)]))
          hd hfix hp
        rw [hder, hmap]
        exact hLs ξ υ
  exact ⟨_, fun hij => key id (.inl rfl) i j hij, fun hji => key _ (.inr rfl) j i hji⟩

end FurtherProofs.FloerNaturality

end
