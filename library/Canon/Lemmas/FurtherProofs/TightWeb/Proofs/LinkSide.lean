/-
The exterior of a link with meridians as sutures is balanced.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Lemmas.FurtherProofs.TightWeb.Exterior

/-!
# The sutured exterior of a link

The exterior of a link in a closed 3-manifold is a compact side, and the sign that changes along
two meridians of every component makes it a balanced sutured manifold.

## Main results

* `FurtherProofs.TightWeb.isCompactSide_level`
* `FurtherProofs.TightWeb.isBalanced_of_isSideCopy`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- The exterior of a link is a compact side. -/
theorem isCompactSide_level {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}
    (T : Knot.Tube L) : Canon.Chartwise.IsCompactSide (level T) where
  contMDiff := contMDiff_level T
  regular _ := mfderiv_level_ne_zero T
  isCompact := (isClosed_le continuous_const (contMDiff_level T).continuous).isCompact

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {n : ℕ} {L : Knot.Link (𝓡 3) N n} {T : Knot.Tube L} {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o}
  {e : M → N}

/-- Every component of the exterior of a link in a connected 3-manifold has boundary. -/
theorem exists_level_eq_zero [ConnectedSpace N] (hn : 0 < n) {y : N} (hy : 0 ≤ level T y) :
    (connectedComponentIn {x | 0 ≤ level T x} y ∩ {x | level T x = 0}).Nonempty := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace Space N
  have hl := (contMDiff_level T).continuous
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
  let C := connectedComponentIn {x | 0 ≤ level T x} y
  have h1 : C ⊆ {x | 0 < level T x} := fun x hx =>
    lt_of_le_of_ne (connectedComponentIn_subset {x | 0 ≤ level T x} y hx) fun h' =>
      disjoint_left.1 h hx h'.symm
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have h2 : C = connectedComponentIn {x | 0 < level T x} y :=
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hyC h1).antisymm
      (connectedComponentIn_mono y fun x (hx : 0 < level T x) => hx.le)
  have h3 : IsOpen C := h2 ▸ (isOpen_lt continuous_const hl).connectedComponentIn
  have h4 : IsClosed C := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hyC)
      (closure_minimal (connectedComponentIn_subset _ _) (isClosed_le continuous_const hl)))
  have h5 : C = univ := IsClopen.eq_univ ⟨h4, h3⟩ ⟨y, hyC⟩
  exact disjoint_left.1 h (h5.symm.subset (mem_univ (T ⟨0, hn⟩ (0, 1))))
    ((level_eq_zero_iff T _).2 ⟨_, 0, 1, norm_one, rfl⟩)

/-- **The exterior of a link with meridians as sutures is balanced.** -/
theorem isBalanced_of_isSideCopy [ConnectedSpace N] (hn : 0 < n)
    (hc : γ.IsSideCopy oN (level T) (meridianSign T) e) : γ.IsBalanced := by
  refine hc.isBalanced (fun y => exists_level_eq_zero hn) (fun y hy => ?_) ?_
  · obtain ⟨i, t, w, hw, rfl⟩ := (level_eq_zero_iff T y).1 hy
    have h1 : IsPreconnected (range fun s : ℝ => T i (s, w)) :=
      isPreconnected_range ((T.continuous i).comp (Continuous.prodMk_left w))
    refine ⟨T i (0, w), h1.subset_connectedComponentIn ⟨t, rfl⟩ ?_ ⟨0, rfl⟩, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact (level_eq_zero_iff T _).2 ⟨i, s, w, hw, rfl⟩
    · simp [meridianSign_apply T i 0 hw]
  · let Φ (x : Fin n × Circle × Circle) : N := T x.1 (Complex.arg x.2.1, x.2.2)
    have hΦ : Topology.IsEmbedding Φ := by
      refine (Continuous.isClosedEmbedding (continuous_prod_of_discrete_left.2 fun i => ?_)
        fun x y h => ?_).isEmbedding
      · have h := (T.continuous_apply_int_mul_arg i 1).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
            Continuous fun x : Circle × Circle => (x.1, (x.2 : ℂ)))
        simp only [Int.cast_one, one_mul] at h
        exact h
      · obtain ⟨h1, h2, k, hk⟩ := T.injective h
        refine Prod.ext h1 (Prod.ext ?_ (Circle.ext h2))
        rw [← Circle.exp_arg x.2.1, ← Circle.exp_arg y.2.1]
        exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    have h1 (P : Set ℝ) : Φ '' {x | 2 * (x.2.1 : ℂ).im ∈ P} =
        {y | level T y = 0 ∧ meridianSign T y ∈ P} := by
      have h2 (x : Fin n × Circle × Circle) : meridianSign T (Φ x) = 2 * (x.2.1 : ℂ).im := by
        rw [meridianSign_apply T _ _ (Circle.norm_coe _), Complex.sin_arg, Circle.norm_coe, div_one]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(level_eq_zero_iff T _).2 ⟨_, _, _, Circle.norm_coe _, rfl⟩, by rwa [h2]⟩
      · rintro ⟨hy, hs⟩
        obtain ⟨i, t, w, hw, rfl⟩ := (level_eq_zero_iff T y).1 hy
        have h3 : Φ (i, Circle.exp t, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩) = T i (t, w) :=
          T.apply_arg_exp i t w
        exact ⟨_, by rwa [← h3, h2] at hs, h3⟩
    have h2 := Canon.eulerCharacteristic_eq_of_homotopyEquiv
      ((((hΦ.homeomorphImage _).trans (.setCongr (h1 (Ici 0)))).symm.trans
        (((Homeomorph.refl (Fin n)).prodCongr ((Homeomorph.inv Circle).prodCongr
          (.refl Circle))).subtype fun x => ?_)).trans
            ((hΦ.homeomorphImage _).trans (.setCongr (h1 (Iic 0))))).toHomotopyEquiv
    · exact h2
    · simp

end FurtherProofs.TightWeb
