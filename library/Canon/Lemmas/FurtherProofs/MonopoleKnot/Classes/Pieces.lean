/-
Spin-c structures on disjoint pieces of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Union

/-!
# Spin-c structures on disjoint pieces

Let a four-manifold be the union of disjoint pieces with spin-c structures.  They make up one on the
manifold.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.gather`: the metric with the gauges of the pieces.
* `FurtherProofs.InstantonKnot.MetricBundle.gather`,
  `FurtherProofs.MonopoleKnot.SpincBundle.gather`: the bundle and the structure.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.isIso_gather`: its parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {κ : Type} [Countable κ] {M : κ → Type*}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ G K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]
  [IsManifold J ∞ W] {n : ℕ} {j : ∀ k, OpenPartialHomeomorph (M k) W}

namespace InstantonKnot

variable {T : ∀ k, MetricFrame I (M k) n} {U : MetricFrame J W n}

/-- The metric `U` with the gauges of pieces which cover the manifold. -/
def MetricFrame.gather (h : ∀ k, (T k).IsIdentification U (j k)) (hj : ⋃ k, (j k).target = univ) :
    MetricFrame J W n where
  frame := U.frame
  Index := Σ k, (T k).Index
  countable_index := by
    have := fun k => (T k).countable_index
    infer_instance
  source k := (j k.1).target ∩ (j k.1).symm ⁻¹' (T k.1).source k.2
  isOpen_source k := (j k.1).isOpen_inter_preimage_symm ((T k.1).isOpen_source k.2)
  exists_mem_source p := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hj.ge (mem_univ p))
    exact ⟨⟨k, (T k).index ((j k).symm p)⟩, hk, (T k).mem_source_index _⟩
  turn k := pushFun (j k.1) 1 ((T k.1).turn k.2)
  turn_mem k p := by
    unfold pushFun
    split_ifs
    exacts [(T k.1).turn_mem k.2 _, one_mem _]
  measurable_turn k a b := by
    have h1 := measurable_pushFun (j := j k.1) ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
      ((T k.1).measurable_turn k.2 a b)
    exact (funext fun p => apply_pushFun (fun A : Matrix (Fin n) (Fin n) ℝ => A a b) 1
      ((T k.1).turn k.2) p : _ = pushFun (j k.1) _ _) ▸ h1
  isLocalFrameOn k := by
    refine isLocalFrameOn_push ((T k.1).isLocalFrameOn k.2) (h k.1).contMDiffOn
      (h k.1).contMDiffOn_symm fun i x hx _ => ?_
    rw [pushFun_apply _ _ hx, map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
      (congrArg ((T k.1).turn k.2 x i l • ·) ((h k.1).mfderiv_frame l x hx))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (h : ∀ k, (T k).IsIdentification U (j k)) (hj : ⋃ k, (j k).target = univ)
  (hd : Pairwise (onFun Disjoint fun k => (j k).target))

/-- Bundles on disjoint pieces make up one. -/
def MetricBundle.gather (F : ∀ k, MetricBundle (T k) V) :
    MetricBundle (MetricFrame.gather h hj) V where
  turn k := pushFun (j k.1) (.refl ℝ V) ((F k.1).turn k.2)
  measurable_turn k p := (funext fun q => apply_pushFun (fun A : V ≃ₗᵢ[ℝ] V => A p) _
    ((F k.1).turn k.2) q : _ = pushFun (j k.1) _ _) ▸
      @measurable_pushFun _ _ _ _ (j k.1) _ (borel V) _ _ ((F k.1).measurable_turn k.2 p)
  contMDiffOn_turn := by
    rintro ⟨k, a⟩ ⟨l, b⟩ p
    obtain rfl | hkl := eq_or_ne k l
    · refine (((F k).contMDiffOn_turn a b p).comp ((h k).contMDiffOn_symm.mono
        fun q hq => hq.1.1) fun q hq => ⟨hq.1.2, hq.2.2⟩).congr fun q hq => ?_
      rw [pushFun_of_mem _ _ hq.1.1, pushFun_of_mem _ _ hq.1.1]
      rfl
    · exact fun q hq => (disjoint_left.1 (hd hkl) hq.1.1 hq.2.1).elim
  form k i := pushFun (j k.1) 0 ((F k.1).form k.2 i)
  contMDiffOn_form := by
    rintro ⟨k, a⟩ i p
    refine (((F k).contMDiffOn_form a i p).comp ((h k).contMDiffOn_symm.mono inter_subset_left)
      fun q hq => hq.2).congr fun q hq => Finset.sum_congr rfl fun m _ => ?_
    show pushFun (j k) 1 ((T k).turn a) q i m • pushFun (j k) 0 ((F k).form a m) q p = _
    rw [pushFun_of_mem _ _ hq.1, pushFun_of_mem _ _ hq.1]
  inner_form k i x p q := by
    unfold pushFun
    split_ifs
    exacts [(F k.1).inner_form k.2 i _ p q, by simp]
  turn_form := by
    rintro ⟨k, a⟩ ⟨l, b⟩ i q p hk hl
    obtain rfl | hkl := eq_or_ne k l
    · have h1 : (fun y => pushFun (j k) (.refl ℝ V) ((F k).turn a) y
          ((pushFun (j k) (.refl ℝ V) ((F k).turn b) y).symm p)) =ᶠ[𝓝 q]
          (fun y => (F k).turn a y (((F k).turn b y).symm p)) ∘ (j k).symm := by
        filter_upwards [(j k).open_target.mem_nhds hk.1] with y hy
        rw [pushFun_of_mem _ _ hy, pushFun_of_mem _ _ hy]
        rfl
      have h2 := (h k).symm.frameDeriv_comp hk.1 i
        ((((F k).contMDiffOn_turn a b p).contMDiffAt ((((T k).isOpen_source a).inter
          ((T k).isOpen_source b)).mem_nhds ⟨hk.2, hl.2⟩)).mdifferentiableAt (by simp))
      have h3 := congrArg (fun L : TangentSpace J q →L[ℝ] V => L (U.frame i q))
        (h1.mfderiv_eq (I := J) (I' := 𝓘(ℝ, V)))
      simp only [pushFun_of_mem _ _ hk.1]
      exact ((F k).turn_form a b i _ p hk.2 hl.2).trans (congrArg (· + _) (h3.trans h2).symm)
    · exact (disjoint_left.1 (hd hkl) hk.1 hl.1).elim

/-- Each piece is a part. -/
theorem MetricBundle.isIdentification_gather [FiniteDimensional ℝ V]
    (F : ∀ k, MetricBundle (T k) V) (k : κ) :
    (F k).IsIdentification (MetricBundle.gather h hj hd F) (j k) :=
  isIdentification_of_gauge ⟨(h k).1, (h k).2, (h k).3⟩ (fun a => ⟨k, a⟩)
    (fun a x hx ha => ⟨(j k).map_source hx, by rwa [mem_preimage, (j k).left_inv hx]⟩)
    (fun a x hx => pushFun_apply _ _ hx) fun a i x hx => pushFun_apply _ _ hx

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] {T : ∀ k, MetricFrame I (M k) 4}
  {U : MetricFrame J W 4} (h : ∀ k, (T k).IsIdentification U (j k))
  (hj : ⋃ k, (j k).target = univ) (hd : Pairwise (onFun Disjoint fun k => (j k).target))
  (S : ∀ k, SpincBundle (T k))

/-- **Spin-c structures on disjoint pieces** make up one. -/
def SpincBundle.gather : SpincBundle (MetricFrame.gather h hj) where
  plus := .gather h hj hd fun k => (S k).plus
  minus := .gather h hj hd fun k => (S k).minus
  isParallel_plus :=
    { turn := fun {k q} hk p => by
        simp only [MetricBundle.gather, pushFun_of_mem _ _ hk.1]
        exact (S k.1).isParallel_plus.turn hk.2 p
      form := fun {k q} hk i p => by
        simp only [MetricBundle.gather, pushFun_of_mem _ _ hk.1]
        exact (S k.1).isParallel_plus.form hk.2 i p }
  isParallelPairing_clifford := by
    refine MetricBundle.isParallelPairing_of_forall (fun k q hk v p => ?_) fun u v q hu hv i => ?_
    · simp only [MetricBundle.gather, pushFun_of_mem _ _ hk.1]
      exact ((S k.1).isParallelPairing_clifford.turn hk.2 v p).trans
        (congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => clifford (WithLp.toLp 2 fun a => ∑ b,
          A a b • v b) ((S k.1).plus.turn k.2 ((j k.1).symm q) p)) (pushFun_of_mem 1 _ hk.1).symm)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hj.ge (mem_univ q))
      rw [← (j k).right_inv hk] at hu hv ⊢
      exact deriv_clifford_comp
        (MetricBundle.isIdentification_gather h hj hd (fun k => (S k).plus) k)
        (MetricBundle.isIdentification_gather h hj hd (fun k => (S k).minus) k)
        ((j k).map_target hk) hu hv i

theorem SpincBundle.isIso_gather (k : κ) : (S k).IsIso (SpincBundle.gather h hj hd S) (j k) 1 :=
  .of_isIdentification (MetricBundle.isIdentification_gather h hj hd (fun k => (S k).plus) k)

end MonopoleKnot

end FurtherProofs
