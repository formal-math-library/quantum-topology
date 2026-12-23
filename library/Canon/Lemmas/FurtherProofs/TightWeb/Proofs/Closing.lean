/-
The exterior of a tight link in a closed manifold with non-zero instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SeamVisible
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.LinkTaut
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.OddCurve
import Canon.Lemmas.FurtherProofs.TightWeb.Shell
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A closed manifold round a tight link

The complement of a link is closed up such that the ends become collars of tori.  If the link is
tight and the number of its circles is even, the closed manifold can be chosen with non-zero
instanton homology for a curve that runs once through each of the tori.

## Main definition and result

* `FurtherProofs.TightWeb.IsClosing`
* `FurtherProofs.TightWeb.exists_isClosing`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}

/-- The complement of a link in the manifold `Z`, embedded by `j`.  The end at a circle of the link
is one half of a collar `u i` of a torus, and the curve `w` meets the collar in one line. -/
structure IsClosing [IsManifold (𝓡 3) ∞ N] {Z : Type} [TopologicalSpace Z] [ChartedSpace Space Z]
    [IsManifold (𝓡 3) ∞ Z] (T : Knot.Tube L) (oN : Manifold.Orientation (𝓡 3) N)
    (oZ : Manifold.Orientation (𝓡 3) Z) (w : Set Z) (j : N → Z)
    (u : Fin n → (Circle × Circle) × ℝ → Z) : Prop where
  injOn : InjOn j L.carrierᶜ
  isLocalDiffeomorphAt : ∀ y ∉ L.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j y
  preservesAt : ∀ y ∉ L.carrier, oN.PreservesAt oZ j y
  isOpenEmbedding : ∀ i, IsOpenEmbedding (u i)
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (u i)
  preserves : ∀ i, (Surface.torusOrientation.prod Manifold3.realLine).Preserves oZ (u i)
  disjoint_closure : Pairwise fun i k => Disjoint (closure (range (u i))) (closure (range (u k)))
  apply_tube : ∀ i t (z : Circle) s, 0 ≤ s →
    j (T i (t, Real.exp (-s) * z)) = u i ((Circle.exp t, z), s)
  preimage_curve : ∀ i, u i ⁻¹' w = {1} ×ˢ univ

/-- A function with values near a number `c`, and one that agrees with it for positive arguments and
with the identity far to the left. -/
private theorem exists_radii {c : ℝ} (hc : -1 < c) {P : ℝ → Prop} (hP : ∀ᶠ s in 𝓝 c, P s) :
    ∃ (φ k : ℝ → ℝ) (K : Set ℝ), IsCompact K ∧ (∀ s ∈ K, P s) ∧ (∀ s, φ s ∈ K) ∧
      ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ ContDiff ℝ ∞ k ∧ (∀ s, 0 < deriv k s) ∧
      (∀ s ≤ -1, k s = s) ∧ ∀ s, 0 ≤ s → k s = φ s := by
  obtain ⟨e, he, hK⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hP
  have hd (s : ℝ) : 0 < deriv (fun s => c + e / 2 * Real.arctan s) s := by
    rw [(((Real.hasDerivAt_arctan s).const_mul (e / 2)).const_add c).deriv]
    positivity
  have hφ : ContDiff ℝ ∞ fun s => c + e / 2 * Real.arctan s :=
    contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  obtain ⟨k, hk, hk', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id hφ
    (fun t => by simp) hd (a := -1) (b := 0) (by simp) (by simpa using hc)
  refine ⟨_, k, Metric.closedBall c e, isCompact_closedBall c e, fun s hs => hK hs, fun s => ?_,
    hφ, hd, hk, hk', hl, hr⟩
  have h : |Real.arctan s| ≤ 2 :=
    (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩).le.trans
      (by linarith [Real.pi_le_four])
  rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos he)]
  nlinarith

variable {T : Knot.Tube L} {κ k : ℝ → ℝ}

/-- The shells in the exterior of the link. -/
private theorem level_shell_pos {i : Fin n} {x : (Circle × Circle) × ℝ} (hx : κ x.2 < 0) :
    0 < level T (shell T κ i x) := by
  rwa [shell, level_apply, GaugeAnalysis.KnotExterior.profile_pos_iff, sub_pos,
    one_lt_sq_iff₀ (norm_nonneg _), norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.one_lt_exp_iff, neg_pos]

/-- The distances in the tubes are changed by the function `k`. -/
private def stretch (T : Knot.Tube L) (k : ℝ → ℝ) : N → N :=
  extend (fun p : Fin n × (Circle × Circle) × ℝ => shell T id p.1 p.2)
    (fun p => shell T k p.1 p.2) id

private theorem stretch_shell (i : Fin n) (x : (Circle × Circle) × ℝ) :
    stretch T k (shell T id i x) = shell T k i x :=
  Injective.extend_apply (f := fun p : Fin n × (Circle × Circle) × ℝ => shell T id p.1 p.2)
    (fun _ _ h => Prod.ext (eq_of_shell_eq h).1
      (Prod.ext (eq_of_shell_eq h).2.1 (eq_of_shell_eq h).2.2)) _ _ (i, x)

private theorem stretch_of_notMem {y : N} (hy : ∀ i, y ∉ range (T i)) : stretch T k y = y :=
  extend_apply' _ _ _ fun ⟨p, hp⟩ => hy p.1 ⟨_, hp⟩

/-- Points off the link lie in the shells or off the tubes. -/
private theorem exists_shell_eq_or (T : Knot.Tube L) {y : N} (hy : y ∉ L.carrier) :
    (∃ i x, shell T id i x = y) ∨ ∀ i, y ∉ range (T i) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
  refine ⟨i, _, shell_log i t fun hw => hy ?_⟩
  rw [hw, T.core]
  exact mem_iUnion_of_mem i (mem_range_self t)

private theorem level_pos {y : N} (hy : ∀ i, y ∉ range (T i)) : 0 < level T y :=
  level_pos_of_notMem T fun h => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
    exact hy i ⟨p, hp⟩

variable [T2Space N]

/-- Off the tubes the distances are unchanged. -/
private theorem eventually_stretch_eq (hk : ∀ s ≤ -1, k s = s) {y : N}
    (hy : ∀ i, y ∉ range (T i)) : stretch T k =ᶠ[𝓝 y] id := by
  have hc : IsClosed (⋃ i, T i '' (univ ×ˢ Metric.closedBall 0 (Real.exp 1))) :=
    (isCompact_iUnion fun i => T.isCompact_image_closedBall i _).isClosed
  have hyc : y ∉ ⋃ i, T i '' (univ ×ˢ Metric.closedBall 0 (Real.exp 1)) := fun h => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
    exact hy i ⟨p, hp⟩
  filter_upwards [hc.isOpen_compl.mem_nhds hyc] with z hz
  by_cases h : ∃ i x, shell T id i x = z
  · obtain ⟨i, x, rfl⟩ := h
    have hx : x.2 ≤ -1 := by
      by_contra! h
      refine hz (mem_iUnion_of_mem i ⟨_, ⟨trivial, ?_⟩, rfl⟩)
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, id]
      linarith
    rw [stretch_shell, shell, hk _ hx]
    rfl
  · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => h ⟨p.1, p.2, hp⟩

variable [IsManifold (𝓡 3) ∞ N] {Z : Type} [TopologicalSpace Z] [ChartedSpace Space Z]
  [IsManifold (𝓡 3) ∞ Z] {oN : Manifold.Orientation (𝓡 3) N} {oZ : Manifold.Orientation (𝓡 3) Z}
  {J : N → Z}

omit [T2Space N] in
/-- The shells in the manifold `Z` are local diffeomorphisms and preserve the orientation. -/
private theorem IsInserted.comp_shell (hJ : IsInserted T oN oZ J) (hT : T.PreservesOrientation oN)
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ s, 0 < deriv κ s) (h0 : ∀ s, κ s < 0) (i : Fin n) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (J ∘ shell T κ i) ∧
      (Surface.torusOrientation.prod Manifold3.realLine).Preserves oZ (J ∘ shell T κ i) := by
  have h1 (x : (Circle × Circle) × ℝ) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ J (shell T κ i x) :=
    hJ.isLocalDiffeomorphAt _ (level_shell_pos (h0 x.2))
  have h2 : (Surface.torusOrientation.prod Manifold3.realLine).Preserves oZ (J ∘ shell T κ i) :=
    fun x => .comp (g := J) (f := shell T κ i) (hJ.preservesAt _ (level_shell_pos (h0 x.2)))
      (preserves_shell hT hκ hκ' i x) ((h1 x).mdifferentiableAt (by simp))
      ((contMDiff_shell hκ i).mdifferentiableAt (by simp))
  exact ⟨h2.isLocalDiffeomorph fun x => (h1 x).contMDiffAt.comp x (contMDiff_shell hκ i x), h2⟩

/-- The exterior of a link in a closed manifold, with longer ends. -/
private theorem IsInserted.exists_isClosing [T2Space Z] (hJ : IsInserted T oN oZ J)
    (hT : T.PreservesOrientation oN) {w : Set Z} (hw : ∀ i, ∀ᶠ r : ℝ in 𝓝 (5 / 4), ∀ (t : ℝ)
      (z : Circle), J (T i (t, r * z)) ∈ w ↔ Circle.exp t = 1 ∧ z = 1) :
    ∃ j u, IsClosing T oN oZ w j u := by
  have hlog : Real.log (5 / 4) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hP : ∀ᶠ s in 𝓝 (-Real.log (5 / 4)), s < 0 ∧ ∀ i (t : ℝ) (z : Circle),
      J (T i (t, Real.exp (-s) * z)) ∈ w ↔ Circle.exp t = 1 ∧ z = 1 := by
    refine (gt_mem_nhds (neg_lt_zero.2 (Real.log_pos (by norm_num)))).and
      (Filter.eventually_all.2 fun i => ?_)
    have h := (Real.continuous_exp.comp continuous_neg).tendsto (-Real.log (5 / 4))
    rw [comp_apply, neg_neg, Real.exp_log (by norm_num)] at h
    exact h.eventually (hw i)
  obtain ⟨φ, k, K, hK, hKP, hφK, hφ, hφ', hk, hk', hk1, hkφ⟩ := exists_radii (by linarith) hP
  have hφ0 (s : ℝ) : φ s < 0 := (hKP _ (hφK s)).1
  have hφm := (strictMono_of_deriv_pos hφ').injective
  have hkm := strictMono_of_deriv_pos hk'
  have hk0 (s : ℝ) : k s < 0 := (hkm.monotone (le_max_left s 0)).trans_lt
    ((hkφ _ (le_max_right s 0)).trans_lt (hφ0 _))
  have hid (i : Fin n) := preserves_shell hT contDiff_id (fun s => by simp) i
  have hdid (i : Fin n) := (hid i).isLocalDiffeomorph (contMDiff_shell contDiff_id i)
  have hcomp (i : Fin n) : (J ∘ stretch T k) ∘ shell T id i = J ∘ shell T k i :=
    funext fun x => congrArg J (stretch_shell i x)
  have hdiff (y : N) (hy : y ∉ L.carrier) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (J ∘ stretch T k) y := by
    obtain ⟨i, x, rfl⟩ | hn := exists_shell_eq_or T hy
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (hdid i x) ?_
      rw [hcomp]
      exact (hJ.comp_shell hT hk hk' hk0 i).1 x
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hJ.isLocalDiffeomorphAt y (level_pos hn))
        ((eventually_stretch_eq hk1 hn).fun_comp J).symm
  have hclosure (i : Fin n) : closure (range (J ∘ shell T φ i)) ⊆
      J ∘ shell T id i '' (univ ×ˢ K) := by
    refine closure_minimal ?_ (IsCompact.isClosed ?_)
    · rintro _ ⟨x, rfl⟩
      exact ⟨(x.1, φ x.2), ⟨trivial, hφK x.2⟩, rfl⟩
    · refine (isCompact_univ.prod hK).image_of_continuousOn fun x hx => ?_
      exact ((hJ.isLocalDiffeomorphAt _ (level_shell_pos (hKP _ hx.2).1)).contMDiffAt.comp x
        (contMDiff_shell contDiff_id i x)).continuousAt.continuousWithinAt
  refine ⟨J ∘ stretch T k, fun i => J ∘ shell T φ i, fun y hy y' hy' h => ?_, hdiff,
    fun y hy => ?_, fun i => ?_, fun i => (hJ.comp_shell hT hφ hφ' hφ0 i).1,
    fun i => (hJ.comp_shell hT hφ hφ' hφ0 i).2, fun i i' hii' => ?_, fun i t z s hs => ?_,
    fun i => ?_⟩
  · have hmem {y : N} {i : Fin n} {x : (Circle × Circle) × ℝ} (hn : ∀ i, y ∉ range (T i)) :
        J (shell T k i x) ≠ J y := fun h =>
      hn i ⟨_, hJ.injOn (level_shell_pos (hk0 _)) (level_pos hn) h⟩
    obtain ⟨i, x, rfl⟩ | hn := exists_shell_eq_or T hy <;>
      obtain ⟨i', x', rfl⟩ | hn' := exists_shell_eq_or T hy'
    · rw [comp_apply, comp_apply, stretch_shell, stretch_shell] at h
      obtain ⟨rfl, h1, h2⟩ :=
        eq_of_shell_eq (hJ.injOn (level_shell_pos (hk0 _)) (level_shell_pos (hk0 _)) h)
      rw [Prod.ext h1 (hkm.injective h2)]
    · rw [comp_apply, comp_apply, stretch_shell, stretch_of_notMem hn'] at h
      exact absurd h (hmem hn')
    · rw [comp_apply, comp_apply, stretch_shell, stretch_of_notMem hn] at h
      exact absurd h.symm (hmem hn)
    · rw [comp_apply, comp_apply, stretch_of_notMem hn, stretch_of_notMem hn'] at h
      exact hJ.injOn (level_pos hn) (level_pos hn') h
  · obtain ⟨i, x, rfl⟩ | hn := exists_shell_eq_or T hy
    · refine .of_comp_right (hid i x) ?_ ((hdiff _ hy).mdifferentiableAt (by simp))
        ((hdid i x).mdifferentiableAt (by simp))
      rw [hcomp]
      exact (hJ.comp_shell hT hk hk' hk0 i).2 x
    · exact (hJ.preservesAt y (level_pos hn)).congr_of_eventuallyEq
        ((eventually_stretch_eq hk1 hn).fun_comp J).symm
  · refine (hJ.comp_shell hT hφ hφ' hφ0 i).1.isLocalHomeomorph.isOpenEmbedding_of_injective
      fun x y h => ?_
    have h1 := eq_of_shell_eq (hJ.injOn (level_shell_pos (hφ0 _)) (level_shell_pos (hφ0 _)) h)
    exact Prod.ext h1.2.1 (hφm h1.2.2)
  · refine (disjoint_left.2 ?_).mono (hclosure i) (hclosure i')
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    exact hii' (eq_of_shell_eq (hJ.injOn (level_shell_pos (hKP _ hx'.2).1)
      (level_shell_pos (hKP _ hx.2).1) h)).1.symm
  · rw [comp_apply, show (Real.exp (-s) : ℂ) = Real.exp (-id s) from rfl, ← shell_exp,
      stretch_shell, comp_apply, shell, shell, hkφ s hs]
  · ext ⟨⟨a, b⟩, s⟩
    refine ((hKP _ (hφK s)).2 i _ b).trans ?_
    simp [Prod.ext_iff]

open InstantonFloer.Admissible InstantonKnot

/-- **A closed manifold round a tight link** with non-zero instanton homology. -/
theorem exists_isClosing [CompactSpace N] [ConnectedSpace N] (hT : T.PreservesOrientation oN)
    (hn : 0 < n) (he : Even n) (ht : IsTight L.carrier ∅) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : Sutured.SuturedManifold o)
      (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace Space Z) (_ : IsManifold (𝓡 3) ∞ Z)
      (_ : T2Space Z) (_ : CompactSpace Z) (_ : ConnectedSpace Z)
      (oZ : Manifold.Orientation (𝓡 3) Z) (C : γ.Closure oZ) (w : Set Z) (j : N → Z)
      (u : Fin n → (Circle × Circle) × ℝ → Z), IsClosing T oN oZ w j u ∧ 2 ≤ C.genus ∧
        MeetsOddly C.fibreSurface w ∧ ∀ (a : FloerData oZ w) (d : OrientationData a),
          d.suturedHomology C.fibreSurface ≠ ⊥ := by
  obtain ⟨M, i1, i2, i3, i4, i5, o, γ, e, hγe, hγ, hγt⟩ := exists_isTaut oN hn T ht
  obtain ⟨Z, j1, j2, j3, j4, j5, oZ, C, w₀, -, hg, hw₀, hv⟩ :=
    MonopoleKnot.Sides.exists_closure_isVisible hγ hγt le_rfl
  have hZ := connectedSpace_of_isBalanced C hγ
  obtain ⟨J, hJ, hJC⟩ := exists_isInserted hn hγe C
  obtain ⟨g, hgC, hgt⟩ := exists_isOfType_dual hγ C
  obtain ⟨h, -⟩ := exists_isOddSurface_closure C hw₀.isOddCurve.meetsOddly hgC hgt
  obtain ⟨w, hw, ho, hwT⟩ := hJ.exists_curve he h.toIsCircleMap h.mfderiv_ne_zero
    (isConnected_iff_connectedSpace.2 hgt.connectedSpace) (fun y hy => (hJC y hy).1)
    (isOdd_of_isTransverseCurve h.toIsCircleMap h.isTransverseCurve h.odd_ncard) fun y hy hyw => by
      obtain ⟨-, t, -, -, rfl⟩ := hw₀
      exact (hJC y hy).2 (image_subset_range _ _ hyw)
  obtain ⟨j, u, hju⟩ := hJ.exists_isClosing hT hwT
  have hwC : MeetsOddly C.fibreSurface w := ⟨hw, ho⟩
  exact ⟨M, i1, i2, i3, i4, i5, o, γ, Z, j1, j2, j3, j4, j5, hZ, oZ, C, w, j, u, hju, hg, hwC,
    fun a d => hv.suturedHomology_ne_bot allLaws hγ hwC d⟩

end FurtherProofs.TightWeb
