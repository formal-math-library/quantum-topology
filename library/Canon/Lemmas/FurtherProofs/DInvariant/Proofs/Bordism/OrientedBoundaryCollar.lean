import Canon.Bordism.Empty
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Manifold.OrientedBoundary
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Oriented boundaries and bordisms

A collar of an oriented boundary reverses orientation for the convention outward normal first,
so a compact manifold with oriented boundary is a bordism from the empty manifold.  Hence it has
fundamental cycles with prescribed boundary, unique up to boundaries.

## Main results

* `FurtherProofs.DInvariant.Manifold.Orientation.IsBoundary.exists_collar_reverses`
-/

open scoped Manifold ContDiff Topology

open Set Module

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

open FurtherProofs.DInvariant

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- At a point sent to the boundary of a half-space model, the differential takes a vector that
points into the source to a vector with nonnegative first coordinate. -/
theorem mfderiv_apply_zero_nonneg {f : M → W} {x : M}
    (hf : MDifferentiableAt I (𝓡∂ (m + 1)) f x) (hb : (𝓡∂ (m + 1)).IsBoundaryPoint (f x))
    {v : E} (hv : extChartAt I x x + v ∈ range I) :
    0 ≤ @id (EuclideanSpace ℝ (Fin (m + 1))) (mfderiv I (𝓡∂ (m + 1)) f x v) 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at hb
  let F := writtenInExtChartAt I (𝓡∂ (m + 1)) x f
  let ℓ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
  have hd : HasFDerivWithinAt F (fderivWithin ℝ F (range I) (extChartAt I x x)) (range I)
      (extChartAt I x x) := ((mdifferentiableAt_iff _ _).1 hf).2.hasFDerivWithinAt
  have hmin : IsLocalMinOn (fun y => ℓ (F y)) (range I) (extChartAt I x x) := by
    refine Filter.Eventually.of_forall fun y => ?_
    have h0 : ℓ (F (extChartAt I x x)) = 0 := by
      simp only [F, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
      exact hb.symm
    show ℓ (F (extChartAt I x x)) ≤ ℓ (F y)
    rw [h0]
    have hr : F y ∈ range (𝓡∂ (m + 1)) := by
      simp only [F, writtenInExtChartAt, Function.comp_apply, extChartAt,
        OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
        ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe]
      exact mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at hr
    exact hr
  have h := hmin.hasFDerivWithinAt_nonneg (ℓ.hasFDerivAt.comp_hasFDerivWithinAt _ hd)
    (mem_posTangentConeAt_of_segment_subset (I.convex_range.segment_subset
      (mem_range_self _) hv))
  rw [hf.mfderiv]
  exact h

section Collar

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  {oY : Manifold.Orientation (𝓡 m) Y} {o : Manifold.Orientation (𝓡∂ (m + 1)) W} {j : Y → W}

/-- A collar of an oriented boundary reverses orientation. -/
theorem Orientation.IsBoundary.reverses_collar (hbd : oY.IsBoundary j o)
    {c : EuclideanHalfSpace 1 × Y → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = j x) :
    (BordismB.halfLine.prod oY).Reverses o c := by
  rintro ⟨t, x⟩
  refine (?_ : (BordismB.halfLine.prod oY).PreservesAt (-o) c (halfLineMk 0, x))
    |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_range (f := fun q : EuclideanHalfSpace 1 => (q, x))
        (Continuous.prodMk_left x)) (fun p _ => hc p) ⟨halfLineMk 0, rfl⟩ ⟨t, rfl⟩
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x) :=
    (hc _).mdifferentiableAt (by simp)
  have hbij : Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x)) :=
    ((hc _).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine (Orientation.preservesAt_or_neg (BordismB.halfLine.prod oY) o hbij).resolve_left
    fun hpres => ?_
  obtain ⟨hj, -, hrange, -, hfr, hor⟩ := hbd
  have hb : (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, x)) := by
    rw [hc0]
    have hx : j x ∈ (𝓡∂ (m + 1)).boundary W := hrange ▸ mem_range_self x
    exact hx
  -- the differential on the two factors
  have hDj : ∀ w : EuclideanSpace ℝ (Fin m),
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x) (0, w) =
        mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x w := by
    intro w
    have h := mfderiv_comp (I := 𝓡 m) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := 𝓡∂ (m + 1)) x hd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
        MDifferentiableAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : Y => (halfLineMk 0, y)) x)
    rw [show c ∘ (fun y => (halfLineMk 0, y)) = j from funext hc0, mfderiv_prod_right] at h
    exact (congrArg (fun L => L w) h).symm
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ℓ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x)
  have hj0 : ∀ w, ℓ (D (0, w)) = 0 := fun w => by
    show ℓ (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x) (0, w)) = 0
    rw [hDj]
    exact mfderiv_apply_zero_eq_zero ((hj x).mdifferentiableAt one_ne_zero)
      BoundarylessManifold.isInteriorPoint (by rwa [hc0] at hb) w
  have hinward : 0 < ℓ (D (e₁, 0)) := by
    refine lt_of_le_of_ne (mfderiv_apply_zero_nonneg hd hb (v := (e₁, 0)) ?_) fun h0 => ?_
    · rw [extChartAt_prod, ModelWithCorners.range_prod]
      refine ⟨?_, ?_⟩
      · show extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) + e₁ ∈ range (𝓡∂ 1)
        rw [range_modelWithCornersEuclideanHalfSpace]
        show 0 ≤ (extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) + e₁) 0
        have h := (chartAt (EuclideanHalfSpace 1) (halfLineMk 0) (halfLineMk 0)).2
        simp [e₁, extChartAt]
        linarith
      · simp
    have hℓD : ∀ v, ℓ (D v) = 0 := by
      intro v
      have hv : v = v.1 0 • (e₁, (0 : EuclideanSpace ℝ (Fin m))) + (0, v.2) := by
        refine Prod.ext ?_ (by simp)
        ext i
        fin_cases i
        simp [e₁]
      rw [hv, map_add, map_smul, map_add, map_smul, ← h0, hj0]
      simp
    obtain ⟨v, hv⟩ := hbij.2 (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
    have h1 := (congrArg ℓ hv).symm.trans (hℓD v)
    simp [ℓ] at h1
  -- a positive frame whose image, with the first vector reversed, is positive and negative
  obtain ⟨A₀, hA₀, hAo⟩ := hpres
  let A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)) := A₀
  have hA : ∀ v, A v = D v := hA₀
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) :=
    finBasis ℝ (EuclideanSpace ℝ (Fin m))
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  let B := (e.prod b).reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m)))
  have hBe : B.orientation = _root_.Orientation.prod e.orientation b.orientation :=
    (_root_.Orientation.prod_basis_orientation e b).symm
  let c₁ := (B.map A).reindex (finCongr A.finrank_eq)
  -- the image frame has the sign of the chosen basis of the boundary
  have hc₁ : (b.orientation = oY.toFun x ↔
      c₁.orientation = (o.toFun (c (halfLineMk 0, x)) : _root_.Orientation ℝ
        (EuclideanSpace ℝ (Fin (m + 1))) _)) := by
    have hpos : b.orientation = oY.toFun x →
        c₁.orientation = (o.toFun (c (halfLineMk 0, x)) : _root_.Orientation ℝ
          (EuclideanSpace ℝ (Fin (m + 1))) _) := fun hb' => by
      rw [Basis.orientation_reindex, Basis.orientation_map, hBe, hb']
      exact hAo
    refine ⟨hpos, fun hc' => ?_⟩
    rcases Basis.orientation_eq_or_eq_neg b (oY.toFun x) with hb' | hb'
    · exact hb'.symm
    · let u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) := oY.toFun x
      have hu : b.orientation = -u := (_root_.Orientation.neg_eq_iff.2 hb').symm
      rw [Basis.orientation_reindex, Basis.orientation_map, hBe, hu,
        _root_.Orientation.prod_neg_right, _root_.Orientation.map_neg,
        _root_.Orientation.reindex_neg] at hc'
      exact absurd (hc'.symm.trans (congrArg Neg.neg hAo)) (Module.Ray.ne_neg_self _)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have h0 : c₁ (Fin.cast hfr 0) = D (e₁, 0) := by
    have hi : (finCongr A.finrank_eq).symm (Fin.cast hfr 0) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin m)) (Sum.inl ⟨0, by omega⟩) := by
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv]
    simp only [c₁, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
    rw [hA, Basis.prod_apply]
    show D _ = D _
    congr 1
    simp [e, e₁]
  have hsucc : ∀ i, c₁ (Fin.cast hfr i.succ) = D (0, b i) := by
    intro i
    have hi : (finCongr A.finrank_eq).symm (Fin.cast hfr i.succ) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin m)) (Sum.inr i) := by
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv, hdim, Nat.add_comm]
    simp only [c₁, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
    rw [hA, Basis.prod_apply]
    show D _ = D _
    congr 1
  let c₂ := c₁.unitsSMul (Function.update 1 (Fin.cast hfr 0) (-1))
  have key : ∀ (z : W), z = j x →
      ∀ (cz : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (m + 1)))),
      cz (Fin.cast hfr 0) 0 < 0 →
      (∀ i, cz (Fin.cast hfr i.succ) = D (0, b i)) →
      (b.orientation = oY.toFun x ↔
        (cz.orientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1))) _) = o.toFun z) := by
    rintro z rfl cz hneg hcz
    refine hor x b cz ?_ fun i => ?_
    · exact (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨by rwa [hc0] at hb, hneg⟩
    · exact (hcz i).trans (hDj (b i))
  have h2 : (c₁.orientation = (o.toFun (c (halfLineMk 0, x)) : _root_.Orientation ℝ
      (EuclideanSpace ℝ (Fin (m + 1))) _) ↔ c₂.orientation = o.toFun (c (halfLineMk 0, x))) := by
    refine hc₁.symm.trans (key _ (hc0 x) c₂ ?_ fun i => ?_)
    · rw [Basis.unitsSMul_apply, Function.update_self, h0]
      show ℓ ((-1 : ℝˣ) • D (e₁, 0)) < 0
      rw [Units.smul_def, map_smul]
      simpa using hinward
    · rw [Basis.unitsSMul_apply, Function.update_of_ne, Pi.one_apply, one_smul, hsucc]
      exact fun h => Fin.succ_ne_zero i (Fin.cast_injective _ h)
  rw [Basis.orientation_neg_single] at h2
  rcases Basis.orientation_eq_or_eq_neg c₁ (o.toFun (c (halfLineMk 0, x)) : _root_.Orientation ℝ
      (EuclideanSpace ℝ (Fin (m + 1))) _) with h | h
  · exact Module.Ray.ne_neg_self _ ((h2.1 h.symm).trans h).symm
  · exact Module.Ray.ne_neg_self _ ((h2.2 h.symm).trans h)

/-- A compact manifold with oriented boundary has a collar that reverses orientation. -/
theorem Orientation.IsBoundary.exists_collar_reverses [T2Space W] [CompactSpace W]
    [CompactSpace Y] (hbd : oY.IsBoundary j o) (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) :
    ∃ c : EuclideanHalfSpace 1 × Y → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Function.Injective c ∧
      (∀ x, c (halfLineMk 0, x) = j x) ∧ (BordismB.halfLine.prod oY).Reverses o c := by
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding hj hbd.2.1.injective
    (fun x => (hbd.2.2.1 ▸ mem_range_self x : j x ∈ (𝓡∂ (m + 1)).boundary W)) hbd.2.2.2.1
  exact ⟨c, hc, hci, hc0, hbd.reverses_collar hc hc0⟩

end Collar

section Cycles

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {oY : Manifold.Orientation (𝓡 m) Y} {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {j : Y → X}

/-- A compact manifold with a collar of its boundary that reverses orientation, as a bordism from
the empty manifold to the boundary. -/
@[reducible] def bordismOfCollar {c : EuclideanHalfSpace 1 × Y → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Function.Injective c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = j x) (hjb : range j = (𝓡∂ (m + 1)).boundary X)
    (hrev : (BordismB.halfLine.prod oY).Reverses o c) :
    BordismB (BordismB.ClosedOrientedManifold.empty m) { carrier := Y, orientation := oY } :=
  { carrier := X
    orientation := o
    inCollar := fun p => isEmptyElim p.2
    outCollar := c
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    preserves_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := hc
    injective_outCollar := hci
    reverses_outCollar := hrev
    disjoint_range := Set.disjoint_left.2 fun z hz => by
      obtain ⟨p, -⟩ := hz
      exact isEmptyElim p.2
    boundary_eq := by
      rw [← hjb]
      refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
      · rintro _ ⟨x, rfl⟩
        exact Or.inr ⟨(halfLineMk 0, x), by simp [halfLineMk], hc0 x⟩
      · rintro _ ⟨p, -, rfl⟩
        exact isEmptyElim p.2
      · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
        have ht' : t = halfLineMk 0 := halfLine_ext (by
          show t.1 0 = _
          rw [show t.1 0 = 0 from ht]
          simp [halfLineCoord, halfLineMk])
        exact ⟨x, by rw [ht', hc0]⟩ }

end Cycles

end FurtherProofs.DInvariant.Manifold
