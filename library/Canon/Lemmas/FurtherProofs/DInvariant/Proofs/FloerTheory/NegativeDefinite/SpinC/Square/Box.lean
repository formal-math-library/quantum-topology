import Canon.Lemmas.AlgebraicTopology.BoxChain
import Canon.Lemmas.BordismPresentation.Signature.Wall.Value
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.RelativeRationalClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.Cylinder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.HandleOrientation

/-!
# The cup product on a box of the handle

The box is the product of a parallelogram round the origin of the first disc and of a square
round the origin of the second one, pushed into the discs.  If a cocycle `w₂` vanishes off the
middle disc `0 × D²` and a cocycle `x` vanishes near the boundary, the fundamental cycle may be
replaced by the box, and the cup product has there the product of the value of `w₂` on a triangle
round the origin of the first disc and of the value of `x` on the two triangles of a square in the
second one.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.linearCombination_cochainCup_handle`.
  -/

open Set Metric Filter Topology Module AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology

open SingularSimplex (affine affineSimplex)

open Manifold.FlatTorus (cubeVertex cubeCentre)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

open _root_.FloerTheory.NegativeDefinite.TraceSquare

open FurtherProofs.DInvariant

/-! ### The box -/

/-- A vector shortened to norm at most `s`, along its ray. -/
def clip (s : ℝ) (w : Plane) : Plane := (s / max s ‖w‖) • w

theorem continuous_clip {s : ℝ} (hs : 0 < s) : Continuous (clip s) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun _ =>
    (lt_of_lt_of_le hs (le_max_left _ _)).ne').smul continuous_id

theorem clip_of_le {s : ℝ} (hs : 0 < s) {w : Plane} (h : ‖w‖ ≤ s) : clip s w = w := by
  rw [clip, max_eq_left h, div_self hs.ne', one_smul]

theorem norm_clip_of_ge {s : ℝ} (hs : 0 < s) {w : Plane} (h : s ≤ ‖w‖) : ‖clip s w‖ = s := by
  rw [clip, max_eq_right h, norm_smul, Real.norm_of_nonneg (div_nonneg hs.le (norm_nonneg _)),
    div_mul_cancel₀ _ (hs.trans_le h).ne']

theorem norm_clip_le {s : ℝ} (hs : 0 < s) (w : Plane) : ‖clip s w‖ ≤ s := by
  rcases le_total ‖w‖ s with h | h
  · rwa [clip_of_le hs h]
  · exact (norm_clip_of_ge hs h).le

theorem eq_of_clip_eq {s : ℝ} (hs : 0 < s) {w v : Plane} (h : clip s w = v) (hv : ‖v‖ < s) :
    w = v := by
  rcases le_total ‖w‖ s with hw | hw
  · rwa [clip_of_le hs hw] at h
  · exact absurd (h ▸ norm_clip_of_ge hs hw) hv.ne

theorem clip_eq_zero_iff {s : ℝ} (hs : 0 < s) {w : Plane} : clip s w = 0 ↔ w = 0 :=
  ⟨fun h => eq_of_clip_eq hs h (by simpa using hs), fun h => by simp [clip, h]⟩

/-- The affine map taking the triangle `(0, 0), (1, 0), (1, 1)` to the equilateral triangle
round the origin with first vertex `(1/4, 0)`. -/
def frontTriangle (w : Plane) : Plane :=
  !₂[(1 - 3 / 2 * w 0) / 4, (Real.sqrt 3 / 2 * w 0 - Real.sqrt 3 * w 1) / 4]

theorem continuous_frontTriangle : Continuous frontTriangle := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem frontTriangle_injective : Function.Injective frontTriangle := by
  intro w w' h
  have h0 := congrArg (fun u : Plane => u 0) h
  have h1 := congrArg (fun u : Plane => u 1) h
  simp [frontTriangle] at h0 h1
  have e0 : w 0 = w' 0 := by linarith
  have e1 : w 1 = w' 1 := by
    rw [e0] at h1
    have h3 : Real.sqrt 3 * w 1 = Real.sqrt 3 * w' 1 := by linarith
    exact mul_left_cancel₀ (by positivity) h3
  ext i
  fin_cases i
  · exact e0
  · exact e1

theorem frontTriangle_eq_zero_iff {w : Plane} :
    frontTriangle w = 0 ↔ w = !₂[2 / 3, 1 / 3] := by
  have hz : frontTriangle !₂[2 / 3, 1 / 3] = 0 := by
    ext i
    fin_cases i <;> simp [frontTriangle] <;> ring
  exact ⟨fun h => frontTriangle_injective (h.trans hz.symm), fun h => h ▸ hz⟩

/-- The affine map taking the unit square to the square round the origin. -/
def backSquare (w : Plane) : Plane := !₂[2 * w 0 - 1, 2 * w 1 - 1]

theorem continuous_backSquare : Continuous backSquare := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem backSquare_injective : Function.Injective backSquare := by
  intro w w' h
  ext i
  have h0 := congrArg (fun u : Plane => u i) h
  fin_cases i <;> simp [backSquare] at h0 ⊢ <;> linarith

theorem norm_backSquare_of_side {w : Plane}
    (h : w 0 = 0 ∨ w 0 = 1 ∨ w 1 = 0 ∨ w 1 = 1) : 1 ≤ ‖backSquare w‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.one_le_sqrt]
  simp only [backSquare, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rcases h with h | h | h | h <;> rw [h] <;>
    nlinarith [sq_nonneg (2 * w 0 - 1), sq_nonneg (2 * w 1 - 1)]

variable {r : ℝ}

theorem mk_mem_fullHandle (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (u v : Plane) :
    (clip (1 / 2) u, clip r v) ∈ fullHandle :=
  ⟨mem_closedBall_zero_iff.2 ((norm_clip_le (by norm_num) _).trans (by norm_num)),
    mem_closedBall_zero_iff.2 ((norm_clip_le (by linarith [hr.1]) _).trans hr.2.le)⟩

/-- The box of the handle. -/
def boxMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(EuclideanSpace ℝ (Fin 4), ↥fullHandle) :=
  ⟨fun q => ⟨(clip (1 / 2) (frontTriangle !₂[q 0, q 1]), clip r (backSquare !₂[q 2, q 3])),
    mk_mem_fullHandle hr _ _⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_clip (by norm_num)).comp (continuous_frontTriangle.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop)))
    · exact (continuous_clip (by linarith [hr.1])).comp (continuous_backSquare.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop)))⟩

/-- The first factor of the box, at a corner of the second one. -/
def frontMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(Plane, ↥fullHandle) :=
  ⟨fun w => ⟨(clip (1 / 2) (frontTriangle w), clip r !₂[-1, -1]), mk_mem_fullHandle hr _ _⟩,
    Continuous.subtype_mk (((continuous_clip (by norm_num)).comp continuous_frontTriangle).prodMk
      continuous_const) _⟩

/-- The second factor of the box, at a corner of the first one. -/
def backMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(Plane, ↥fullHandle) :=
  ⟨fun w => ⟨(clip (1 / 2) (frontTriangle !₂[1, 1]), clip r (backSquare w)),
    mk_mem_fullHandle hr _ _⟩,
    Continuous.subtype_mk (continuous_const.prodMk
      ((continuous_clip (by linarith [hr.1])).comp continuous_backSquare)) _⟩

/-! ### Its class at a point -/

/-- The linear part of the box near its centre. -/
def boxLinear : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := !₂[-(3 / 8) * q 0, Real.sqrt 3 / 8 * q 0 - Real.sqrt 3 / 4 * q 1, 2 * q 2, 2 * q 3]
  invFun u := !₂[-(8 / 3) * u 0, -(4 / 3) * u 0 - 4 / Real.sqrt 3 * u 1, u 2 / 2, u 3 / 2]
  map_add' a b := by ext k; fin_cases k <;> simp <;> ring
  map_smul' t a := by ext k; fin_cases k <;> simp <;> ring
  left_inv q := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    ext k; fin_cases k <;> simp <;> field_simp <;> ring
  right_inv u := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    ext k; fin_cases k <;> simp <;> field_simp <;> ring

theorem orientation_map_boxLinear :
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map boxLinear).orientation =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
  rw [Basis.det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove,
    boxLinear]

theorem backSquare_cubeCentre : backSquare !₂[cubeCentre 4 2, cubeCentre 4 3] =
    !₂[-(1 / 5 : ℝ), -(3 / 5)] := by
  ext i
  fin_cases i <;> simp [backSquare, Manifold.FlatTorus.cubeCentre_apply] <;> norm_num

theorem frontTriangle_cubeCentre : frontTriangle !₂[cubeCentre 4 0, cubeCentre 4 1] =
    !₂[-(1 / 20 : ℝ), -(Real.sqrt 3 / 20)] := by
  ext i
  fin_cases i <;> simp [frontTriangle, Manifold.FlatTorus.cubeCentre_apply] <;> ring

theorem norm_centre_lt (hr : r ∈ Ioo (3 / 4 : ℝ) 1) :
    ‖frontTriangle !₂[cubeCentre 4 0, cubeCentre 4 1]‖ < 1 / 2 ∧
      ‖backSquare !₂[cubeCentre 4 2, cubeCentre 4 3]‖ < r := by
  rw [frontTriangle_cubeCentre, backSquare_cubeCentre]
  refine ⟨?_, lt_trans ?_ hr.1⟩ <;>
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' (by norm_num)] <;>
    simp <;> norm_num [div_pow]

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The box in the trace. -/
def traceBox (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(EuclideanSpace ℝ (Fin 4), W.carrier) :=
  (fullHandleMap hS).comp (boxMap hr)

/-- The box represents the orientation at the image of its centre. -/
theorem isLocalCycleAt_boxChain
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) :
    Manifold.IsLocalCycleAt W.orientation (boxChain (traceBox hS hr))
      (traceBox hS hr (cubeCentre 4)) := by
  obtain ⟨hn₁, hn₂⟩ := norm_centre_lt hr
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  set T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun q => boxLinear q + !₂[1 / 4, 0, -1, -1]
  set f : EuclideanSpace ℝ (Fin 4) → W.carrier := fun x => h (planes x)
  set p := cubeCentre 4
  have hT : ∀ q, planes (T q) =
      (frontTriangle !₂[q 0, q 1], backSquare !₂[q 2, q 3]) := fun q => by
    rw [planes_apply]
    refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;>
      simp [T, boxLinear, frontTriangle, backSquare] <;> ring
  have hmem : planes (T p) ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 := by
    rw [hT]
    exact ⟨mem_ball_zero_iff.2 (hn₁.trans (by norm_num)), mem_ball_zero_iff.2 (hn₂.trans hr.2)⟩
  have hnear : traceBox hS hr =ᶠ[𝓝 p] f ∘ T := by
    have hc₁ : Continuous fun q : EuclideanSpace ℝ (Fin 4) => frontTriangle !₂[q 0, q 1] :=
      continuous_frontTriangle.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop))
    have hc₂ : Continuous fun q : EuclideanSpace ℝ (Fin 4) => backSquare !₂[q 2, q 3] :=
      continuous_backSquare.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop))
    filter_upwards [(hc₁.norm.continuousAt.eventually (isOpen_Iio.mem_nhds hn₁)),
      (hc₂.norm.continuousAt.eventually (isOpen_Iio.mem_nhds hn₂))] with q h₁ h₂
    show h (clip (1 / 2) (frontTriangle !₂[q 0, q 1]), clip r (backSquare !₂[q 2, q 3])) =
      h (planes (T q))
    rw [hT, clip_of_le hs (le_of_lt h₁), clip_of_le hr0 (le_of_lt h₂)]
  -- only the centre reaches the point
  have hfull : ∀ q, traceBox hS hr q = traceBox hS hr p → q = p := fun q hq => by
    have h2 := hS.2.2.1 (boxMap hr q).2 (boxMap hr p).2 hq
    have hu : clip (1 / 2) (frontTriangle !₂[q 0, q 1]) =
        frontTriangle !₂[p 0, p 1] :=
      (congrArg Prod.fst h2).trans (clip_of_le hs hn₁.le)
    have hv : clip r (backSquare !₂[q 2, q 3]) = backSquare !₂[p 2, p 3] :=
      (congrArg Prod.snd h2).trans (clip_of_le hr0 hn₂.le)
    have e₁ := frontTriangle_injective (eq_of_clip_eq hs hu hn₁)
    have e₂ := backSquare_injective (eq_of_clip_eq hr0 hv hn₂)
    ext i
    fin_cases i
    · simpa using congrArg (fun w : Plane => w 0) e₁
    · simpa using congrArg (fun w : Plane => w 1) e₁
    · simpa using congrArg (fun w : Plane => w 0) e₂
    · simpa using congrArg (fun w : Plane => w 1) e₂
  have hyp : traceBox hS hr p = f (T p) := hnear.self_of_nhds
  obtain ⟨hfd, A, hA, hAo⟩ := preservesAt_handle hS hmem
  have hint : (𝓡∂ 4).IsInteriorPoint (traceBox hS hr p) := by
    rw [hyp]; exact isInteriorPoint_handle hS hmem
  -- the derivative in the chart
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 4) (𝓡∂ 4) f (T p)
  let A' : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := A
  have hAD : ∀ v, A' v = D v := hA
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (boxLinear.trans A').toContinuousLinearEquiv
  have hL : HasFDerivAt (fun q => extChartAt (𝓡∂ 4) (traceBox hS hr p) (traceBox hS hr q))
      (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) p := by
    have h1 : HasFDerivAt (fun x => extChartAt (𝓡∂ 4) (f (T p)) (f x)) D (T p) := by
      have h0 := hfd.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, Function.comp_def, id_eq, modelWithCornersSelf_coe, range_id]
        at h0
      exact hasFDerivWithinAt_univ.1 h0
    have h2 : HasFDerivAt T (boxLinear.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) p :=
      boxLinear.toContinuousLinearEquiv.hasFDerivAt.add_const _
    rw [hyp]
    refine ((h1.comp p h2).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hnear] with q hq
      rw [hq]
      rfl
    · ext1 v
      exact (hAD (boxLinear v)).symm
  have ho : (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L.toLinearEquiv).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        W.orientation.toFun (traceBox hS hr p) := by
    rw [hyp]
    refine Eq.trans ?_ hAo
    have e : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L.toLinearEquiv =
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map boxLinear).map A' :=
      Basis.eq_of_apply_eq fun i => rfl
    rw [e, Basis.orientation_reindex, Basis.orientation_map, orientation_map_boxLinear]
    simp [Manifold.Orientation.euclidean, Manifold.Orientation.ofModel]
    rfl
  obtain ⟨B, hB, hBo⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 4) one_pos
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (TangentSpace (𝓡∂ 4) (traceBox hS hr p)) := B.map L.toLinearEquiv
  have hb : b.orientation = W.orientation.toFun (traceBox hS hr p) := by
    refine Eq.trans ?_ ho
    show (B.map L.toLinearEquiv).orientation = _
    rw [Basis.orientation_map, hBo, Basis.orientation_reindex, Basis.orientation_map]
    simp [Manifold.Orientation.euclidean, Manifold.Orientation.ofModel]
    rfl
  have hcycle : Manifold.IsLocalCycleAt W.orientation
      (affineChain (traceBox hS hr) (cubeVertex (1 : Equiv.Perm (Fin 4))))
      (traceBox hS hr p) :=
    Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq
      (o := W.orientation) (g := traceBox hS hr) (D := Set.univ) finrank_euclideanSpace_fin
      (traceBox hS hr).continuous.continuousOn Filter.univ_mem rfl hint (fun q _ => hfull q) L hL
      (cubeVertex 1) (fun _ => Set.mem_univ _) stdSimplex.barycenter
      (fun k => lt_of_lt_of_eq (by positivity) (stdSimplex.barycenter_apply k).symm)
      Manifold.FlatTorus.affine_cubeVertex_one_barycenter b
      (fun i k hk => by
        show L.toLinearEquiv (B i) = _
        rw [hB i k hk, one_smul]
        rfl)
      1 (Or.inl ⟨hb, rfl⟩)
  exact hcycle.of_homologousRel ((homologousRel_boxChain (traceBox hS hr) hfull).symm)

/-! ### Near the boundary -/

/-- A neighbourhood of the boundary contains the outer part of the handle. -/
theorem exists_radius (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {O : Set W.carrier} (hO : IsOpen O)
    (hbO : (𝓡∂ 4).boundary W.carrier ⊆ O) :
    ∃ r ∈ Ioo (3 / 4 : ℝ) 1, ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h q ∈ O := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  set Bad : Set ↥fullHandle := (fullHandleMap hS) ⁻¹' Oᶜ
  have hBad : IsCompact Bad := (hO.isClosed_compl.preimage (map_continuous _)).isCompact
  have hlt : ∀ q ∈ Bad, ‖(q : Plane × Plane).2‖ < 1 := fun q hq =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2.2) fun h1 => hq (hbO (by
      obtain ⟨y, hy⟩ := handle_mem_range_outEnd hS q.2.1 (mem_sphere_zero_iff_norm.2 h1)
      show h q ∈ _
      rw [show ((q : Plane × Plane)) = ((q : Plane × Plane).1, (q : Plane × Plane).2) from rfl, ← hy]
      exact W.isBoundaryPoint_outEnd y))
  rcases Bad.eq_empty_or_nonempty with he | hne
  · exact ⟨4 / 5, by norm_num, fun q hq _ =>
      not_not.1 fun hn => (he ▸ notMem_empty (⟨q, hq⟩ : ↥fullHandle)) hn⟩
  · obtain ⟨q₀, hq₀, hmax⟩ := hBad.exists_isMaxOn hne
      (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
    set m := ‖(q₀ : Plane × Plane).2‖
    have hm := hlt q₀ hq₀
    obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt (show (3 / 4 : ℝ) < 1 by norm_num) hm)
    refine ⟨r, ⟨(le_max_left _ _).trans_lt hr1, hr2⟩, fun q hq hrq => not_not.1 fun hn => ?_⟩
    have hq' : (⟨q, hq⟩ : ↥fullHandle) ∈ Bad := hn
    have h3 : ‖q.2‖ ≤ m := isMaxOn_iff.1 hmax ⟨q, hq⟩ hq'
    linarith [le_max_right (3 / 4 : ℝ) m]

/-! ### The value -/

/-- Only two simplices of the box meet the middle disc in their front triangle. -/
theorem perm_eq_one_or_swap {π : Equiv.Perm (Fin 4)} (h0 : π.symm 0 = 0) (h1 : π.symm 1 = 1) :
    π = 1 ∨ π = Equiv.swap 2 3 := by
  have e0 : π 0 = 0 := by rw [← h0, Equiv.apply_symm_apply, h0]
  have e1 : π 1 = 1 := by rw [← h1, Equiv.apply_symm_apply, h1]
  have hne : ∀ j, j ≠ 0 → j ≠ 1 → π j = 2 ∨ π j = 3 := fun j hj0 hj1 => by
    have : π j ≠ 0 := fun hh => hj0 (π.injective (hh.trans e0.symm))
    have : π j ≠ 1 := fun hh => hj1 (π.injective (hh.trans e1.symm))
    omega
  have h23 : π 2 ≠ π 3 := fun hh => absurd (π.injective hh) (by decide)
  rcases hne 2 (by decide) (by decide) with h2 | h2 <;>
    rcases hne 3 (by decide) (by decide) with h3 | h3
  · exact absurd (h2.trans h3.symm) h23
  · exact Or.inl (Equiv.ext fun j => by fin_cases j <;> simp [e0, e1, h2, h3])
  · exact Or.inr (Equiv.ext fun j => by
      fin_cases j <;> simp [e0, e1, h2, h3, Equiv.swap_apply_def])
  · exact absurd (h2.trans h3.symm) h23

/-- The value on the fundamental cycle of a cocycle which vanishes on the complement of the
middle disc and near the boundary is its value on the box, whose sides lie in these two sets. -/
theorem linearCombination_eq_boxChain
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    {z : singularChain W.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle W.orientation z)
    {O : Set W.carrier} (hO : IsOpen O) (hbO : (𝓡∂ 4).boundary W.carrier ⊆ O)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (hrO : ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h q ∈ O) :
    singularChainBoundary W.carrier 4 (boxChain (traceBox hS hr)) ∈
        singularChainsIn W.carrier (middleCompl h) 3 ⊔ singularChainsIn W.carrier O 3 ∧
      ∀ χ ∈ relativeCocycles ℚ W.carrier ℚ (middleCompl h ∪ O) 4,
        Finsupp.linearCombination ℤ χ z =
          Finsupp.linearCombination ℤ χ (boxChain (traceBox hS hr)) := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  set g := traceBox hS hr with hgdef
  set Z := middleCompl h
  have hZ : IsOpen Z := isOpen_middleCompl hS
  -- the region round the centre of the box
  let Sq : Set Plane := {w | w 0 ∈ Ioo (0 : ℝ) 1 ∧ w 1 ∈ Ioo (0 : ℝ) 1}
  let P : Set Plane := frontTriangle '' Sq
  have hSqc : Convex ℝ Sq :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)
  have hPball : ∀ u ∈ P, ‖u‖ < 1 / 2 := by
    rintro _ ⟨w, ⟨⟨a₀, a₁⟩, b₀, b₁⟩, rfl⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hs]
    simp only [frontTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have e : ((Real.sqrt 3 / 2 * w 0 - Real.sqrt 3 * w 1) / 4) ^ 2 =
        3 * (w 0 / 2 - w 1) ^ 2 / 16 := by
      linear_combination ((w 0 / 2 - w 1) ^ 2 / 16) * h3
    rw [e]
    nlinarith [mul_pos a₀ (sub_pos.2 a₁), mul_pos b₀ (sub_pos.2 b₁), mul_pos a₀ b₀,
      mul_pos (sub_pos.2 a₁) (sub_pos.2 b₁)]
  have hPopen : IsOpen P := by
    let inv : Plane → Plane := fun u =>
      !₂[2 / 3 * (1 - 4 * u 0), 1 / 3 * (1 - 4 * u 0) - 4 / Real.sqrt 3 * u 1]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hleft : ∀ w, inv (frontTriangle w) = w := fun w => by
      ext i; fin_cases i <;> simp [inv, frontTriangle] <;> field_simp <;> ring
    have hright : ∀ u, frontTriangle (inv u) = u := fun u => by
      ext i; fin_cases i <;> simp [inv, frontTriangle] <;> field_simp <;> ring
    have e : P = inv ⁻¹' Sq := Set.ext fun u =>
      ⟨fun ⟨w, hw', hwu⟩ => by rw [mem_preimage, ← hwu, hleft]; exact hw',
        fun hu => ⟨inv u, hu, hright u⟩⟩
    have hinv : Continuous inv := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
    rw [e]
    exact ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).preimage hinv
  let U : Set (Plane × Plane) := P ×ˢ ball 0 r
  have hUsub : U ⊆ ball 0 1 ×ˢ ball 0 1 := fun q hq =>
    ⟨mem_ball_zero_iff.2 ((hPball _ hq.1).trans (by norm_num)),
      ball_subset_ball hr.2.le hq.2⟩
  have hUfull : U ⊆ fullHandle :=
    hUsub.trans (prod_mono ball_subset_closedBall ball_subset_closedBall)
  let Ω : Set W.carrier := h '' U
  have hΩ : IsOpen Ω := by
    have e : Ω = handleMap hS '' (Subtype.val ⁻¹' U) := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, (hUsub hq).1, ball_subset_closedBall (hUsub hq).2⟩, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
    rw [e]
    exact (isOpenEmbedding_handle hS).isOpenMap _
      ((hPopen.prod isOpen_ball).preimage continuous_subtype_val)
  have hΩc : IsPreconnected Ω := ((hSqc.isPreconnected.image frontTriangle
    continuous_frontTriangle.continuousOn).prod (convex_ball _ _).isPreconnected).image h
      (hS.2.1.mono hUfull)
  have hΩi : ∀ w ∈ Ω, (𝓡∂ 4).IsInteriorPoint w := by
    rintro _ ⟨q, hq, rfl⟩
    exact isInteriorPoint_handle hS (hUsub hq)
  obtain ⟨hn₁, hn₂⟩ := norm_centre_lt hr
  have hcentre : g (cubeCentre 4) ∈ Ω := by
    refine ⟨(frontTriangle !₂[cubeCentre 4 0, cubeCentre 4 1],
      backSquare !₂[cubeCentre 4 2, cubeCentre 4 3]),
      ⟨⟨!₂[cubeCentre 4 0, cubeCentre 4 1], ?_, rfl⟩, mem_ball_zero_iff.2 hn₂⟩, ?_⟩
    · constructor <;> simp [Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
    · show h _ = h (clip (1 / 2) _, clip r _)
      rw [clip_of_le hs hn₁.le, clip_of_le hr0 hn₂.le]
  -- the sides of the box
  have hout : ∀ q, g q ∈ Ω → ∃ w ∈ Sq, frontTriangle w = clip (1 / 2) (frontTriangle !₂[q 0, q 1]) ∧
      ‖clip r (backSquare !₂[q 2, q 3])‖ < r := by
    rintro q ⟨p, hp, hpq⟩
    obtain rfl := hS.2.2.1 (hUfull hp) (boxMap hr q).2 hpq
    obtain ⟨w, hw', e⟩ := hp.1
    exact ⟨w, hw', e, mem_ball_zero_iff.1 hp.2⟩
  have hA : ∀ q : EuclideanSpace ℝ (Fin 4), (q 0 = 0 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 1) →
      g q ∈ Z ∩ Ωᶜ := fun q hq => by
    refine ⟨handle_mem_middleCompl hS (boxMap hr q).2 fun h0 => ?_, fun hΩq => ?_⟩
    · have := frontTriangle_eq_zero_iff.1 ((clip_eq_zero_iff hs).1 h0)
      have a0 := congrArg (fun u : Plane => u 0) this
      have a1 := congrArg (fun u : Plane => u 1) this
      simp at a0 a1
      rcases hq with e | e | e | e <;> linarith
    · obtain ⟨w, hw', e, -⟩ := hout q hΩq
      have := frontTriangle_injective (eq_of_clip_eq hs e.symm (hPball _ ⟨w, hw', rfl⟩))
      rw [← this] at hw'
      obtain ⟨⟨a, b⟩, c', d⟩ := hw'
      simp at a b c' d
      rcases hq with e' | e' | e' | e' <;> linarith
  have hB : ∀ q : EuclideanSpace ℝ (Fin 4), (q 2 = 0 ∨ q 2 = 1 ∨ q 3 = 0 ∨ q 3 = 1) →
      g q ∈ O ∩ Ωᶜ := fun q hq => by
    have hn : ‖clip r (backSquare !₂[q 2, q 3])‖ = r :=
      norm_clip_of_ge hr0 (hr.2.le.trans (norm_backSquare_of_side (by simpa using hq)))
    exact ⟨hrO _ (boxMap hr q).2 hn.ge, fun hΩq => by
      obtain ⟨-, -, -, hlt⟩ := hout q hΩq
      exact hlt.ne hn⟩
  have hbd := singularChainBoundary_boxChain_mem g hA hB
  have hbd' : singularChainBoundary W.carrier 4 (boxChain g) ∈
      singularChainsIn W.carrier Z 3 ⊔ singularChainsIn W.carrier O 3 :=
    sup_le_sup (singularChainsIn_mono inter_subset_left _)
      (singularChainsIn_mono inter_subset_left _) hbd
  have hbdΩ : singularChainBoundary W.carrier 4 (boxChain g) ∈
      singularChainsIn W.carrier Ωᶜ 3 :=
    sup_le (singularChainsIn_mono inter_subset_right _) (singularChainsIn_mono inter_subset_right _)
      hbd
  -- replace the fundamental cycle by the box
  refine ⟨hbd', fun χ hχ' => ?_⟩
  obtain ⟨hχV, hχd⟩ := hχ'
  have hval : Finsupp.linearCombination ℤ χ z = Finsupp.linearCombination ℤ χ (boxChain g) := by
    set K : Set W.carrier := (Z ∪ O)ᶜ
    have hK : IsCompact K := (hZ.union hO).isClosed_compl.isCompact
    have hKi : ∀ w ∈ K, (𝓡∂ 4).IsInteriorPoint w := fun w hw' =>
      ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb => hw' (Or.inr (hbO hb))
    have hKΩ : K ⊆ Ω := fun w hw' => by
      obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ : w ∈ h '' ({0} ×ˢ closedBall (0 : Plane) 1) :=
        not_not.1 fun hn => hw' (Or.inl hn)
      have hlt : ‖q.2‖ < r := not_le.1 fun hle => hw' (Or.inr (hrO q
        ⟨(mem_singleton_iff.1 hq1).symm ▸ mem_closedBall_self zero_le_one, hq2⟩ hle))
      refine ⟨q, ⟨⟨!₂[2 / 3, 1 / 3], ?_, ?_⟩, mem_ball_zero_iff.2 hlt⟩, rfl⟩
      · constructor <;> simp <;> norm_num
      · rw [mem_singleton_iff.1 hq1]; exact frontTriangle_eq_zero_iff.2 rfl
    have hχK : IsVanishingOn χ Kᶜ := by
      rw [compl_compl]
      exact mem_relativeCochains_iff_isVanishingOn.1 hχV
    have key := BordismPresentation.SignatureLayer.linearCombination_eq_of_forall_isLocalCycleAt
      (o := W.orientation) (n := 4) finrank_euclideanSpace_fin hK hKi (z := z) (z' := boxChain g)
      (singularChainsIn_mono (hbO.trans (compl_compl (Z ∪ O) ▸ subset_union_right)) _ hz.2.1)
      (singularChainsIn_mono (compl_subset_compl.2 hKΩ) _ hbdΩ)
      (fun w hw' => hz.2.2 w (hKi w hw'))
      (fun w hw' => Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩ hΩc hΩi
        hbdΩ hcentre (hKΩ hw') (isLocalCycleAt_boxChain hS hr))
      (Φ := realCochain χ) (by
        rw [singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, show
          singularCoboundary ℚ W.carrier ℚ 4 χ = 0 from hχd]
        funext τ
        exact map_zero _)
      (fun σ hσ => by
        show (Rat.castHom ℝ).toAddMonoidHom (χ σ) = 0
        rw [hχK σ hσ, map_zero])
    rw [linearCombination_comp_addMonoidHom, linearCombination_comp_addMonoidHom] at key
    exact (Rat.castHom ℝ).injective key
  exact hval

/-- **The cup product of a class on the middle disc with one supported away from the boundary**
is, on a fundamental cycle, the product of the values on the two factors of the box. -/
theorem linearCombination_cochainCup_handle
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    {z : singularChain W.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle W.orientation z)
    {O : Set W.carrier} (hO : IsOpen O) (hbO : (𝓡∂ 4).boundary W.carrier ⊆ O)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (hrO : ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h q ∈ O)
    {w₂ x : singularCochain W.carrier ℚ 2}
    (hw : singularCoboundary ℚ W.carrier ℚ 2 w₂ = 0) (hwZ : IsVanishingOn w₂ (middleCompl h))
    (hx : singularCoboundary ℚ W.carrier ℚ 2 x = 0) (hxO : IsVanishingOn x O) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 w₂ x) z =
      w₂ (affineSimplex ((fullHandleMap hS).comp (frontMap hr))
          ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
        (x (affineSimplex ((fullHandleMap hS).comp (backMap hr))
            ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
          x (affineSimplex ((fullHandleMap hS).comp (backMap hr))
            ![!₂[0, 0], !₂[0, 1], !₂[1, 1]])) := by
  classical
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  set g := traceBox hS hr with hgdef
  set Z := middleCompl h
  have hZ : IsOpen Z := isOpen_middleCompl hS
  obtain ⟨χ, hχmem, -, hχ⟩ := exists_relativeCocycles_union_linearCombination_eq
    (LinearMap.mul ℚ ℚ) (isOpen_preimage_val_of_isOpen hZ (Z ∪ O))
    (isOpen_preimage_val_of_isOpen hO (Z ∪ O))
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hwZ, hw⟩)
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hxO, hx⟩)
  obtain ⟨hbd', hrep⟩ := linearCombination_eq_boxChain hS hz hO hbO hr hrO
  rw [← hχ z (Submodule.mem_sup_right (singularChainsIn_mono hbO _ hz.2.1)),
    hrep χ hχmem, hχ _ hbd']
  -- evaluation on the box
  have hterm : ∀ π : Equiv.Perm (Fin 4),
      cochainCup (LinearMap.mul ℚ ℚ) 2 2 w₂ x (affineSimplex g (cubeVertex π)) =
        w₂ (affineSimplex g ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) *
          x (affineSimplex g ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4]) := fun π => by
    rw [cochainCup_apply, SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex,
      LinearMap.mul_apply']
    congr 3 <;> funext i <;> fin_cases i <;> rfl
  have hzero : ∀ π : Equiv.Perm (Fin 4), ¬(π.symm 0 = 0 ∧ π.symm 1 = 1) →
      w₂ (affineSimplex g ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) = 0 := fun π hπ => by
    refine hwZ _ fun t => ?_
    rw [affineSimplex, SingularSimplex.toMap_ofMap]
    refine handle_mem_middleCompl hS (boxMap hr _).2 fun h0 => hπ ?_
    have := frontTriangle_eq_zero_iff.1 ((clip_eq_zero_iff hs).1 h0)
    have a0 := congrArg (fun u : Plane => u 0) this
    have a1 := congrArg (fun u : Plane => u 1) this
    simp at a0 a1
    exact symm_eq_of_affine_cubeVertex_front π (by norm_num) (by norm_num) a0 a1
  have hfront : ∀ π : Equiv.Perm (Fin 4), π = 1 ∨ π = Equiv.swap 2 3 →
      affineSimplex g ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] =
        affineSimplex ((fullHandleMap hS).comp (frontMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] := by
    intro π hπ
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [affineSimplex, SingularSimplex.toMap_ofMap, affineSimplex, SingularSimplex.toMap_ofMap]
    refine congrArg (fullHandleMap hS) (Subtype.ext (Prod.ext ?_ ?_))
    · show clip (1 / 2) (frontTriangle _) = clip (1 / 2) (frontTriangle _)
      rw [← affine_pair_apply]
      congr 4
      funext k
      rcases hπ with rfl | rfl <;> fin_cases k <;> ext l <;> fin_cases l <;>
        simp [Manifold.FlatTorus.cubeVertex_apply, Equiv.swap_apply_def, ← Equiv.Perm.inv_def]
    · show clip r (backSquare _) = clip r _
      refine congrArg (clip r) ?_
      ext l
      rcases hπ with rfl | rfl <;> fin_cases l <;>
        simp [backSquare, affine_cubeVertex_front_apply, ← Equiv.Perm.inv_def]
  have hback : ∀ π : Equiv.Perm (Fin 4), π = 1 ∨ π = Equiv.swap 2 3 →
      affineSimplex g ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] =
        affineSimplex ((fullHandleMap hS).comp (backMap hr))
          (if π = 1 then ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]
            else ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) := by
    intro π hπ
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [affineSimplex, SingularSimplex.toMap_ofMap, affineSimplex, SingularSimplex.toMap_ofMap]
    refine congrArg (fullHandleMap hS) (Subtype.ext (Prod.ext ?_ ?_))
    · show clip (1 / 2) (frontTriangle _) = clip (1 / 2) (frontTriangle _)
      refine congrArg (clip (1 / 2) ∘ frontTriangle) ?_
      have hsum : (s : Fin 3 → ℝ) 0 + (s : Fin 3 → ℝ) 1 + (s : Fin 3 → ℝ) 2 = 1 := by
        have := s.2.2
        rwa [Fin.sum_univ_three] at this
      ext l
      rcases hπ with rfl | rfl <;> fin_cases l <;>
        simp [affine_cubeVertex_back_apply, Equiv.swap_apply_def, hsum, ← Equiv.Perm.inv_def]
    · show clip r (backSquare _) = clip r (backSquare _)
      rw [← affine_pair_apply]
      congr 4
      funext k
      rcases hπ with rfl | rfl <;> fin_cases k <;> ext l <;> fin_cases l <;>
        simp [Manifold.FlatTorus.cubeVertex_apply, ← Equiv.Perm.inv_def]
  have hne : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 2 3 := fun e => by
    have := congrArg (fun π : Equiv.Perm (Fin 4) => π 2) e
    simp at this
  rw [boxChain, map_sum, ← Finset.sum_subset (Finset.subset_univ {1, Equiv.swap 2 3})]
  · rw [Finset.sum_pair hne]
    simp only [affineChain, Finsupp.linearCombination_single, one_smul,
      Equiv.Perm.sign_one, Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide), Units.val_one,
      Units.val_neg, neg_smul, map_neg]
    erw [hterm, hterm]
    rw [hfront _ (Or.inl rfl), hfront _ (Or.inr rfl), hback _ (Or.inl rfl), hback _ (Or.inr rfl),
      if_pos rfl, if_neg hne.symm]
    ring
  · intro π _ hπ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
    rw [map_zsmul, affineChain, Finsupp.linearCombination_single, one_smul, hterm,
      hzero π fun h01 => hπ (perm_eq_one_or_swap h01.1 h01.2), zero_mul, smul_zero]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

end
