/-
Disjoint circles on the sphere with marked points on a meridian.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Cuts
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Embeddings

/-!
# Disjoint circles on the sphere

The sphere is cut along two parallels, or along a parallel and the boundary of a disc on one side
of it.  The collapses of the two orders agree.

## Main results

* `LevelVacua.IsParallelCut.collapse_comm`: two parallels.
* `LevelVacua.IsDiscCut.collapse_before`, `LevelVacua.IsDiscCut.collapse_beyond`: a parallel and a
  disc.
-/

noncomputable section

open Set Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

/-- Every point of the sphere has a colatitude and a longitude. -/
theorem exists_sphPt_eq_of_mem (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ sphPt !₂[t, s] = x := by
  by_cases hN : x = north
  · exact ⟨0, 0, le_rfl, zero_le_one, (sphPt_of_fst_eq_zero rfl).trans hN.symm⟩
  by_cases hS : x = south
  · exact ⟨1, 0, zero_le_one, le_rfl, (sphPt_of_fst_eq_one rfl).trans hS.symm⟩
  obtain ⟨z, h0, h1, hz⟩ := exists_sphPt_eq x hN hS
  refine ⟨z 0, z 1, h0.le, h1.le, (congrArg sphPt ?_).trans hz⟩
  ext i
  fin_cases i <;> rfl

/-- The colatitude of a point. -/
theorem eq_of_sphPt_eq_sphPt {t s t' s' : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h0' : 0 ≤ t') (h1' : t' ≤ 1)
    (h : sphPt !₂[t, s] = sphPt !₂[t', s']) : t = t' := by
  have h2 : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩ ⟨by positivity, by nlinarith [Real.pi_pos]⟩ h2)

/-- The sphere has no first cohomology. -/
instance subsingleton_cohomology_meridianSphere {Λ : Type} (M : Finset ℝ)
    (l : (meridianSphere M).points → Λ) : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (Labeled.mk (meridianSphere M) l).toMarkedSurface.surface.carrier ℤ 1) :=
  AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl

section Parallel

variable {M M₁ M₂ : Finset ℝ} {c : ℝ} {k : _}
  {G : ((meridianSphere M₁).union (meridianSphere M₂)).Glueing (sumInl _ _ (northPoint 0 _ _))
    (sumInr _ _ (southPoint 0 _ _)) k (meridianSphere M)}

/-- The north pole lies before the parallel. -/
theorem IsParallelCut.collapse_north (hG : IsParallelCut c G) (h0 : 0 < c) :
    G.collapse north = Sum.inr north := by
  have h := hG.2.1 0 0 le_rfl h0
  rw [zero_div] at h
  rwa [sphPt_of_fst_eq_zero (z := !₂[0, 0]) rfl] at h

/-- The south pole lies beyond the parallel. -/
theorem IsParallelCut.collapse_south (hG : IsParallelCut c G) (h1 : c < 1) :
    G.collapse south = Sum.inl south := by
  have h := hG.1 1 0 h1 le_rfl
  rw [div_self (sub_pos.2 h1).ne'] at h
  rwa [sphPt_of_fst_eq_one (z := !₂[1, 0]) rfl] at h

/-- The points of the parallel. -/
theorem IsParallelCut.mem_range_seam_iff (hG : IsParallelCut c G) (h0 : 0 < c) (h1 : c < 1)
    {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : sphPt !₂[t, s] ∈ range G.seam ↔ t = c := by
  rw [hG.2.2]
  exact ⟨fun ⟨s', h⟩ => eq_of_sphPt_eq_sphPt ht ht' h0.le h1.le h, fun h => ⟨s, h ▸ rfl⟩⟩

end Parallel

section Parallels

variable {N₁ N₂ N₃ M M' Y : Finset ℝ} {c c' : ℝ} {k₁ k₂ k₃ k₄ : _}
  {G : ((meridianSphere N₁).union (meridianSphere N₂)).Glueing (sumInl _ _ (northPoint 0 _ _))
    (sumInr _ _ (southPoint 0 _ _)) k₁ (meridianSphere M)}
  {H : ((meridianSphere N₂).union (meridianSphere N₃)).Glueing (sumInl _ _ (northPoint 0 _ _))
    (sumInr _ _ (southPoint 0 _ _)) k₂ (meridianSphere M')}
  {G' : ((meridianSphere N₁).union (meridianSphere M')).Glueing (sumInl _ _ (northPoint 0 _ _))
    (sumInr _ _ (southPoint 0 _ _)) k₃ (meridianSphere Y)}
  {H' : ((meridianSphere M).union (meridianSphere N₃)).Glueing (sumInl _ _ (northPoint 0 _ _))
    (sumInr _ _ (southPoint 0 _ _)) k₄ (meridianSphere Y)}

/-- **The collapses along two parallels agree.** -/
theorem IsParallelCut.collapse_comm (hc : 0 < c) (hcc' : c < c') (hc' : c' < 1)
    (hG : IsParallelCut ((c' - c) / (1 - c)) G) (hH : IsParallelCut (c / c') H)
    (hG' : IsParallelCut c' G') (hH' : IsParallelCut c H') (y : (meridianSphere Y).surface.carrier)
    (hy : y ∉ range H'.seam) (hy' : y ∉ range G'.seam) :
    Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
      Sum.map id H.collapse (G'.collapse y) := by
  obtain ⟨t, s, h0, h1, rfl⟩ := exists_sphPt_eq_of_mem y
  replace hy : t ≠ c := fun h => hy ((hH'.mem_range_seam_iff hc (hcc'.trans hc') h0 h1).2 h)
  replace hy' : t ≠ c' := fun h => hy' ((hG'.mem_range_seam_iff (hc.trans hcc') hc' h0 h1).2 h)
  have h0' : 0 < c' := hc.trans hcc'
  have h1c : 0 < 1 - c := by linarith
  have h1c' : 0 < 1 - c' := by linarith
  -- the two sides, computed in the two orders
  have hl {w} (e : H'.collapse (sphPt !₂[t, s]) = w) :
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse (sphPt !₂[t, s]))) =
        Equiv.sumAssoc _ _ _ (Sum.map G.collapse id w) := congrArg _ (congrArg _ e)
  have hr {w} (e : G'.collapse (sphPt !₂[t, s]) = w) :
      Sum.map id H.collapse (G'.collapse (sphPt !₂[t, s])) = Sum.map id H.collapse w :=
    congrArg _ e
  rcases lt_or_gt_of_ne hy with ht | ht
  · refine (hl (hH'.2.1 t s h0 ht)).trans (Eq.trans ?_ (hr (hG'.2.1 t s h0 (ht.trans hcc'))).symm)
    refine Eq.trans ?_ (congrArg Sum.inr (hH.2.1 (t / c') s (by positivity) (by gcongr))).symm
    rw [div_div_div_cancel_right₀ h0'.ne']
    rfl
  rcases lt_or_gt_of_ne hy' with ht' | ht'
  · refine (hl (hH'.1 t s ht h1)).trans (Eq.trans ?_ (hr (hG'.2.1 t s h0 ht')).symm)
    refine (congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.inl w)) (hG.2.1 ((t - c) / (1 - c)) s
      (div_nonneg (by linarith) h1c.le) (by gcongr))).trans ?_
    refine Eq.trans ?_ (congrArg Sum.inr (hH.1 (t / c') s (by gcongr)
      ((div_le_one h0').2 ht'.le))).symm
    rw [div_div_div_cancel_right₀ h1c.ne']
    refine congrArg (fun u => Sum.inr (Sum.inl (sphPt !₂[u, s]))) ?_
    have : c' - c ≠ 0 := by linarith
    field_simp
  · refine (hl (hH'.1 t s ht h1)).trans (Eq.trans ?_ (hr (hG'.1 t s ht' h1)).symm)
    refine (congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.inl w)) (hG.1 ((t - c) / (1 - c)) s
      (by gcongr) ((div_le_one h1c).2 (by linarith)))).trans ?_
    refine congrArg (fun u => Sum.inl (sphPt !₂[u, s])) ?_
    rw [← sub_div, one_sub_div h1c.ne', div_div_div_cancel_right₀ h1c.ne']
    ring_nf

end Parallels

/-- **A map which carries one disc to another** commutes with the collapses, and the first collapse
stays in every set which contains the disc. -/
theorem collapse_eq_of_carry {X Y : MarkedSurface} (φ : CapChart X) (ψ : CapChart Y) (κ : CapModel)
    {g : X.surface.carrier → Y.surface.carrier} {U : Set X.surface.carrier}
    (hg : ∀ x, ψ.toFun x = g (φ.toFun x)) (hU : ∀ x, φ.toFun x ∈ U) (hinj : InjOn g U)
    {y : X.surface.carrier} (hy : y ∈ U) :
    ψ.collapse κ (g y) = Sum.map g id (φ.collapse κ y) ∧
      ∀ w, φ.collapse κ y = Sum.inl w → w ∈ U := by
  refine ⟨φ.collapse_carry κ (funext hg) (image_subset_iff.2 fun x _ => hU x) hinj hy,
    fun w hw => ?_⟩
  by_cases h : y ∈ φ.toFun '' ball 0 4
  · obtain ⟨x, hx, rfl⟩ := h
    rcases lt_trichotomy ‖x‖ 1 with h | h | h
    · rw [φ.collapse_of_lt_one κ h] at hw
      exact absurd hw Sum.inr_ne_inl
    · rw [φ.collapse_of_eq_one κ h] at hw
      exact Sum.inl_injective hw ▸ hU _
    · rw [φ.collapse_of_one_lt κ (mem_ball_zero_iff.1 hx) h] at hw
      exact Sum.inl_injective hw ▸ hU _
  · rw [φ.collapse_of_notMem κ h] at hw
    exact Sum.inl_injective hw ▸ hy

section Disc

variable {M M₁ : Finset ℝ} {κ : CapModel} {a b L : ℝ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
  {p : (meridianSphere M₁).points} {k : _}
  {H : ((meridianSphere M₁).union (κ.sphere P)).Glueing (sumInl _ _ p) (sumInr _ _ (κ.point P)) k
    (meridianSphere M)}

/-- A point over or under the disc stays. -/
theorem IsDiscCut.collapse_eq (hH : IsDiscCut κ a b L H) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {t s : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ht : t ∉ Ioo a b) :
    H.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[t, s]) := by
  obtain ⟨-, N, φ, hφ, hc, -⟩ := hH
  refine (congrFun hc _).trans (φ.collapse_of_notMem κ ?_)
  rintro ⟨x, -, hx⟩
  have hz := (squareChart_mem hab L x).1
  have he : squareChart a b L x = !₂[squareChart a b L x 0, squareChart a b L x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hφ, he] at hx
  exact ht (eq_of_sphPt_eq_sphPt (ha.trans hz.1.le) (hz.2.le.trans hb) h0 h1 hx ▸ hz)

end Disc

section Side

variable {N₁ N₂ M M' Y : Finset ℝ} {κ : CapModel} {a b c L : ℝ}
  {P : Finset (EuclideanSpace ℝ (Fin 2))} {q : (meridianSphere M).points} {k₁ k₂ : _}
  {G : ((meridianSphere N₁).union (meridianSphere N₂)).Glueing (sumInl _ _ (northPoint 0 _ _))
    (sumInr _ _ (southPoint 0 _ _)) k₁ (meridianSphere M)}
  {H' : ((meridianSphere M).union (κ.sphere P)).Glueing (sumInl _ _ q)
    (sumInr _ _ (κ.point P)) k₂ (meridianSphere Y)}

/-- **The collapses along a parallel and a disc before it agree.** -/
theorem IsDiscCut.collapse_before {p : (meridianSphere N₂).points} {k₃ k₄ : _}
    {H : ((meridianSphere N₂).union (κ.sphere P)).Glueing (sumInl _ _ p)
      (sumInr _ _ (κ.point P)) k₃ (meridianSphere M')}
    {G' : ((meridianSphere N₁).union (meridianSphere M')).Glueing (sumInl _ _ (northPoint 0 _ _))
      (sumInr _ _ (southPoint 0 _ _)) k₄ (meridianSphere Y)}
    (hH : IsDiscCut κ a b L H) (hH' : IsDiscCut κ (c * a) (c * b) L H') (hG : IsParallelCut c G)
    (hG' : IsParallelCut c G') (hc : 0 < c) (hc' : c < 1) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (y : (meridianSphere Y).surface.carrier) (hy : y ∉ range G'.seam) :
    Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
      Sum.map id H.collapse (G'.collapse y) := by
  obtain ⟨t, s, h0, h1, rfl⟩ := exists_sphPt_eq_of_mem y
  replace hy : t ≠ c := fun h => hy ((hG'.mem_range_seam_iff hc hc' h0 h1).2 h)
  rcases lt_or_gt_of_ne hy with ht | ht
  · obtain ⟨-, N, φ, hφ, hφc, -⟩ := hH
    obtain ⟨-, N', φ', hφ', hφc', -⟩ := hH'
    -- the stretch of the colatitude
    let g : (meridianSphere N').surface.carrier → (meridianSphere N).surface.carrier :=
      fun w => Sum.elim id id (G.collapse w)
    let U : Set (meridianSphere N').surface.carrier :=
      {w | ∃ t s : ℝ, 0 ≤ t ∧ t < c ∧ sphPt !₂[t, s] = w}
    have hgU : ∀ w ∈ U, G.collapse w = Sum.inr (g w) := by
      rintro _ ⟨t, s, h0, ht, rfl⟩
      have e := hG.2.1 t s h0 ht
      exact e.trans (congrArg Sum.inr (congrArg (Sum.elim id id) e).symm)
    have hinj : InjOn g U := by
      rintro w hw w' hw' e
      refine G.bijOn_collapse.injOn (fun h => ?_) (fun h => ?_)
        ((hgU w hw).trans ((congrArg Sum.inr e).trans (hgU w' hw').symm))
      · exact Sum.inr_ne_inl ((hgU w hw).symm.trans ((G.mem_range_seam_iff w).1 h))
      · exact Sum.inr_ne_inl ((hgU w' hw').symm.trans ((G.mem_range_seam_iff w').1 h))
    have hsq (x) : squareChart (c * a) (c * b) L x =
        !₂[c * squareChart a b L x 0, squareChart a b L x 1] := by
      ext i
      fin_cases i
      · simp only [squareChart, Matrix.cons_val_zero, Fin.zero_eta]
        ring
      · rfl
    have hz (x) := (squareChart_mem hab L x).1
    have hmem (x) : φ'.toFun x ∈ U := ⟨_, _, mul_nonneg hc.le (ha.trans (hz x).1.le),
      (mul_lt_of_lt_one_right hc ((hz x).2.trans_le hb)), (congrArg sphPt (hsq x)).symm.trans
        (hφ' x).symm⟩
    have hφg (x) : φ.toFun x = g (φ'.toFun x) := by
      have e := hG.2.1 _ (squareChart a b L x 1) (mul_nonneg hc.le (ha.trans (hz x).1.le))
        (mul_lt_of_lt_one_right hc ((hz x).2.trans_le hb))
      rw [mul_div_cancel_left₀ _ hc.ne'] at e
      refine (hφ x).trans (Eq.trans (congrArg sphPt ?_) (congrArg (Sum.elim id id)
        ((congrArg G.collapse ((hφ' x).trans (congrArg sphPt (hsq x)))).trans e)).symm)
      ext i
      fin_cases i <;> rfl
    have hyU : sphPt !₂[t, s] ∈ U := ⟨t, s, h0, ht, rfl⟩
    obtain ⟨hk, hw⟩ := collapse_eq_of_carry φ' φ κ hφg hmem hinj hyU
    have e' : G'.collapse (sphPt !₂[t, s]) = Sum.inr (g (sphPt !₂[t, s])) :=
      (hG'.2.1 t s h0 ht).trans ((hG.2.1 t s h0 ht).symm.trans (hgU _ hyU))
    refine Eq.trans ?_ (congrArg (Sum.map id H.collapse) e').symm
    refine Eq.trans ?_ (congrArg Sum.inr ((congrFun hφc _).trans hk)).symm
    refine (congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.map G.collapse id w))
      (congrFun hφc' _)).trans ?_
    rcases e : φ'.collapse κ (sphPt !₂[t, s]) with w | w
    · exact congrArg (fun v => Equiv.sumAssoc _ _ _ (Sum.inl v)) (hgU w (hw w e))
    · rfl
  · have e := hH'.collapse_eq (s := s) (mul_nonneg hc.le ha) (mul_lt_mul_of_pos_left hab hc)
      (mul_le_one₀ hc'.le (ha.trans hab.le) hb) h0 h1
      fun h => ht.not_gt (h.2.trans_le (mul_le_of_le_one_right hc.le hb))
    refine (congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.map G.collapse id w)) e).trans ?_
    refine Eq.trans ?_ (congrArg (Sum.map id H.collapse) (hG'.1 t s ht h1)).symm
    exact congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.inl w)) (hG.1 t s ht h1)

/-- **The collapses along a parallel and a disc beyond it agree.** -/
theorem IsDiscCut.collapse_beyond {p : (meridianSphere N₁).points} {k₃ k₄ : _}
    {H : ((meridianSphere N₁).union (κ.sphere P)).Glueing (sumInl _ _ p)
      (sumInr _ _ (κ.point P)) k₃ (meridianSphere M')}
    {G' : ((meridianSphere M').union (meridianSphere N₂)).Glueing (sumInl _ _ (northPoint 0 _ _))
      (sumInr _ _ (southPoint 0 _ _)) k₄ (meridianSphere Y)}
    (hH : IsDiscCut κ a b L H) (hH' : IsDiscCut κ (c + (1 - c) * a) (c + (1 - c) * b) L H')
    (hG : IsParallelCut c G) (hG' : IsParallelCut c G') (hc : 0 < c) (hc' : c < 1) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (y : (meridianSphere Y).surface.carrier)
    (hy : H'.collapse y ∉ Sum.inl '' range G.seam) :
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
        (Sum.map G.collapse id (H'.collapse y)) =
      Sum.map H.collapse id (G'.collapse y) := by
  obtain ⟨t, s, h0, h1, rfl⟩ := exists_sphPt_eq_of_mem y
  have h1c : 0 < 1 - c := sub_pos.2 hc'
  have hle : c ≤ c + (1 - c) * a := le_add_of_nonneg_right (mul_nonneg h1c.le ha)
  have hge : c + (1 - c) * b ≤ 1 := by nlinarith
  have hlt : c + (1 - c) * a < c + (1 - c) * b := by gcongr
  rcases le_or_gt t c with ht | ht
  · have e := hH'.collapse_eq (s := s) (hc.le.trans hle) hlt hge h0 h1
      fun h => ht.not_gt (hle.trans_lt h.1)
    replace ht : t < c := ht.lt_of_ne fun h => hy (e ▸
      ⟨_, (hG.mem_range_seam_iff hc hc' h0 h1).2 h, rfl⟩)
    refine (congrArg (fun w => Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
      (Sum.map G.collapse id w)) e).trans ?_
    refine Eq.trans ?_ (congrArg (Sum.map H.collapse id) (hG'.2.1 t s h0 ht)).symm
    exact congrArg (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (hG.2.1 t s h0 ht)
  · obtain ⟨-, N, φ, hφ, hφc, -⟩ := hH
    obtain ⟨-, N', φ', hφ', hφc', -⟩ := hH'
    -- the stretch of the colatitude
    let g : (meridianSphere N').surface.carrier → (meridianSphere N).surface.carrier :=
      fun w => Sum.elim id id (G.collapse w)
    let U : Set (meridianSphere N').surface.carrier :=
      {w | ∃ t s : ℝ, c < t ∧ t ≤ 1 ∧ sphPt !₂[t, s] = w}
    have hgU : ∀ w ∈ U, G.collapse w = Sum.inl (g w) := by
      rintro _ ⟨t, s, ht, h1, rfl⟩
      have e := hG.1 t s ht h1
      exact e.trans (congrArg Sum.inl (congrArg (Sum.elim id id) e).symm)
    have hoff : ∀ w ∈ U, w ∉ range G.seam := by
      rintro _ ⟨t, s, ht, h1, rfl⟩ h
      exact ht.ne' ((hG.mem_range_seam_iff hc hc' (hc.trans ht).le h1).1 h)
    have hinj : InjOn g U := fun w hw w' hw' e => G.bijOn_collapse.injOn (hoff w hw) (hoff w' hw')
      ((hgU w hw).trans ((congrArg Sum.inl e).trans (hgU w' hw').symm))
    have hsq (x) : squareChart (c + (1 - c) * a) (c + (1 - c) * b) L x =
        !₂[c + (1 - c) * squareChart a b L x 0, squareChart a b L x 1] := by
      ext i
      fin_cases i
      · simp only [squareChart, Matrix.cons_val_zero, Fin.zero_eta]
        ring
      · rfl
    have hz (x) := (squareChart_mem hab L x).1
    have hz0 (x) : c < c + (1 - c) * squareChart a b L x 0 :=
      lt_add_of_pos_right c (mul_pos h1c (ha.trans_lt (hz x).1))
    have hz1 (x) : c + (1 - c) * squareChart a b L x 0 ≤ 1 := by nlinarith [(hz x).2]
    have hmem (x) : φ'.toFun x ∈ U :=
      ⟨_, _, hz0 x, hz1 x, (congrArg sphPt (hsq x)).symm.trans (hφ' x).symm⟩
    have hφg (x) : φ.toFun x = g (φ'.toFun x) := by
      have e := hG.1 _ (squareChart a b L x 1) (hz0 x) (hz1 x)
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h1c.ne'] at e
      refine (hφ x).trans (Eq.trans (congrArg sphPt ?_) (congrArg (Sum.elim id id)
        ((congrArg G.collapse ((hφ' x).trans (congrArg sphPt (hsq x)))).trans e)).symm)
      ext i
      fin_cases i <;> rfl
    have hyU : sphPt !₂[t, s] ∈ U := ⟨t, s, ht, h1, rfl⟩
    obtain ⟨hk, hw⟩ := collapse_eq_of_carry φ' φ κ hφg hmem hinj hyU
    have e' : G'.collapse (sphPt !₂[t, s]) = Sum.inl (g (sphPt !₂[t, s])) :=
      (hG'.1 t s ht h1).trans ((hG.1 t s ht h1).symm.trans (hgU _ hyU))
    refine Eq.trans ?_ (congrArg (Sum.map H.collapse id) e').symm
    refine Eq.trans ?_ (congrArg Sum.inl ((congrFun hφc _).trans hk)).symm
    refine (congrArg (fun w => Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
      (Sum.map G.collapse id w)) (congrFun hφc' _)).trans ?_
    rcases e : φ'.collapse κ (sphPt !₂[t, s]) with w | w
    · exact congrArg (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (hgU w (hw w e))
    · rfl

end Side

end LevelVacua
