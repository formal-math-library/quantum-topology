/-
The fundamental cycle of a 2-handlebody near the cocores.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.BoxMap
import Canon.Lemmas.Manifold.SupportedCocycle
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Discs
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.HandleSign
import Canon.Lemmas.FurtherNotions.SpinSurface.HandleParts
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# Boxes in the handles

A cocycle of a 2-handlebody which vanishes off the cocores of the handles and near the boundary has
on a fundamental cycle the same value as on the boxes of the handles, up to the sign of these.

## Main results

* `FurtherNotions.QuadraticCorrection.linearCombination_eq_neg_sum_boxChain`.
-/

open Set Metric AlgebraicTopology
open FloerTheory.NegativeDefinite.TraceSquare
open Manifold.FlatTorus (cubeCentre)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

/-- The bidisc in complex coordinates. -/
def toBidisc : C(↥fullHandle, closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) where
  toFun q := (⟨Complex.orthonormalBasisOneI.repr.symm q.1.1, by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 q.2.1⟩,
    ⟨Complex.orthonormalBasisOneI.repr.symm q.1.2, by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 q.2.2⟩)
  continuous_toFun := by fun_prop

theorem coe_toBidisc (q : ↥fullHandle) :
    (((toBidisc q).1 : ℂ), ((toBidisc q).2 : ℂ)) = Kirby.toR4.symm (planes.symm q) := by
  refine Prod.ext ?_ ?_
  · refine (Complex.orthonormalBasisOneI_repr_symm_apply _).trans ?_
    apply Complex.ext <;> simp [Kirby.toR4_symm_apply, planes]
  · refine (Complex.orthonormalBasisOneI_repr_symm_apply _).trans ?_
    apply Complex.ext <;> simp [Kirby.toR4_symm_apply, planes]

theorem norm_toBidisc (q : ↥fullHandle) :
    ‖((toBidisc q).1 : ℂ)‖ = ‖(q : Plane × Plane).1‖ ∧
      ‖((toBidisc q).2 : ℂ)‖ = ‖(q : Plane × Plane).2‖ :=
  ⟨LinearIsometryEquiv.norm_map _ _, LinearIsometryEquiv.norm_map _ _⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W]

/-- A handle with planes as coordinates. -/
def planeHandle (φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W) (i : Fin m) : C(↥fullHandle, W) :=
  (handleMap φ i).comp toBidisc

variable [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

theorem planeHandle_apply (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m)
    (q : ↥fullHandle) : planeHandle φ i q = η i (Kirby.toR4.symm (planes.symm q)) := by
  rw [← coe_toBidisc]
  exact (hW.2.1 i (toBidisc q)).symm

theorem toR4_symm_mem (q : ↥fullHandle) :
    Kirby.toR4.symm (planes.symm q) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
  rw [← coe_toBidisc]
  exact ⟨(toBidisc q).1.2, (toBidisc q).2.2⟩

theorem norm_toR4_symm (q : ↥fullHandle) :
    ‖(Kirby.toR4.symm (planes.symm q)).1‖ = ‖(q : Plane × Plane).1‖ ∧
      ‖(Kirby.toR4.symm (planes.symm q)).2‖ = ‖(q : Plane × Plane).2‖ := by
  rw [← coe_toBidisc]
  exact norm_toBidisc q

theorem planeHandle_injective (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m) :
    Function.Injective (planeHandle φ i) := fun q q' e => by
  rw [planeHandle_apply hW, planeHandle_apply hW] at e
  exact Subtype.ext (planes.symm.injective (Kirby.toR4.symm.injective
    ((SpinSurface.isHandleMaps hW).injOn_handle i (toR4_symm_mem q) (toR4_symm_mem q') e)))

/-- A point of a handle lies on a cocore exactly if its first coordinate vanishes. -/
theorem planeHandle_mem_cocores_iff (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m)
    (q : ↥fullHandle) : planeHandle φ i q ∈ SpinSurface.cocores η ↔ (q : Plane × Plane).1 = 0 := by
  rw [planeHandle_apply hW, SpinSurface.handle_mem_cocores_iff hW (toR4_symm_mem q),
    ← norm_eq_zero, (norm_toR4_symm q).1, norm_eq_zero]

/-- The points of the cocores. -/
theorem exists_planeHandle_eq (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {w : W}
    (hw : w ∈ SpinSurface.cocores η) :
    ∃ (i : Fin m) (q : ↥fullHandle), (q : Plane × Plane).1 = 0 ∧ planeHandle φ i q = w := by
  obtain ⟨i, q, ⟨h0, h1⟩, rfl⟩ := mem_iUnion.1 hw
  have h0 : q.1 = 0 := h0
  have hn := norm_toR4_symm ⟨(0, Complex.orthonormalBasisOneI.repr q.2),
    mem_closedBall_self zero_le_one, by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 h1⟩
  refine ⟨i, ⟨(0, Complex.orthonormalBasisOneI.repr q.2), mem_closedBall_self zero_le_one, by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 h1⟩, rfl, ?_⟩
  rw [planeHandle_apply hW, ← coe_toBidisc]
  refine congrArg (η i) (Prod.ext ?_ ?_)
  · exact (map_zero _).trans h0.symm
  · exact LinearIsometryEquiv.symm_apply_apply _ _

/-- Different handles are disjoint. -/
theorem planeHandle_eq_iff (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {i j : Fin m}
    {q q' : ↥fullHandle} : planeHandle φ i q = planeHandle φ j q' ↔ i = j ∧ q = q' := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have e' := e
  rw [planeHandle_apply hW, planeHandle_apply hW,
    (SpinSurface.isHandleMaps hW).handle_eq_handle_iff (toR4_symm_mem q) (toR4_symm_mem q')] at e'
  obtain ⟨rfl, -⟩ := e'
  exact ⟨rfl, planeHandle_injective hW i e⟩

theorem isInteriorPoint_planeHandle (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m)
    (q : ↥fullHandle) (hq : ‖(q : Plane × Plane).2‖ < 1) :
    (𝓡∂ 4).IsInteriorPoint (planeHandle φ i q) := by
  rw [planeHandle_apply hW]
  exact (SpinSurface.isHandleMaps hW).isInteriorPoint_handle i
    (mem_closedBall_zero_iff.1 (toR4_symm_mem q).1) (by rwa [(norm_toR4_symm q).2])

/-- The open handles are open. -/
theorem isOpen_image_planeHandle (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m)
    {U : Set (Plane × Plane)} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1 ×ˢ ball 0 1) :
    IsOpen (planeHandle φ i '' (Subtype.val ⁻¹' U)) := by
  have e : planeHandle φ i '' (Subtype.val ⁻¹' U) =
      η i '' ((closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩
        (fun q => planes (Kirby.toR4 q)) ⁻¹' U) := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨toR4_symm_mem q, by simpa using hq⟩, (planeHandle_apply hW i q).symm⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      refine ⟨⟨planes (Kirby.toR4 q), prod_mono ball_subset_closedBall ball_subset_closedBall
        (hU1 hq)⟩, hq, ?_⟩
      rw [planeHandle_apply hW]
      simp
  rw [e]
  refine SpinSurface.isOpen_image_handle (SpinSurface.isHandleMaps hW) i
    (hU.preimage (planes.continuous.comp Kirby.toR4.continuous)) fun q hq => ?_
  have h := (norm_toR4_symm ⟨planes (Kirby.toR4 q), prod_mono ball_subset_closedBall
    ball_subset_closedBall (hU1 hq)⟩).1
  rw [planes.symm_apply_apply, Kirby.toR4.symm_apply_apply] at h
  rw [h]
  exact mem_ball_zero_iff.1 (hU1 hq).1

/-- A box lies in every set which contains the image of its map. -/
private theorem boxChain_mem_singularChainsIn {Y : Type} [TopologicalSpace Y]
    (g : C(EuclideanSpace ℝ (Fin 4), Y)) {S : Set Y} (hg : ∀ q, g q ∈ S) :
    boxChain g ∈ singularChainsIn Y S 4 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
    (single_mem_singularChainsIn_of_forall_mem _ (fun _ => by
      rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
      exact hg _) _)

/-- **The fundamental cycle near the cocores.**  A cocycle which vanishes off the cocores and on an
open set `O` that contains the boundary and the outer parts of the handles has on a fundamental
cycle its value on the boxes of the handles, with the sign reversed. -/
theorem linearCombination_eq_neg_sum_boxChain
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {z : singularChain W (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oW z) {O : Set W} (hO : IsOpen O)
    (hbO : (𝓡∂ 4).boundary W ⊆ O) {r : ℝ} (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    (hrO : ∀ i (q : ↥fullHandle), r ≤ ‖(q : Plane × Plane).2‖ → planeHandle φ i q ∈ O) :
    (∀ i, singularChainBoundary W 4 (boxChain ((planeHandle φ i).comp (boxMap hr))) ∈
        singularChainsIn W (SpinSurface.cocores η)ᶜ 3 ⊔ singularChainsIn W O 3) ∧
      ∀ {R A : Type} [CommRing R] [AddCommGroup A] [Module R A],
        ∀ χ ∈ relativeCocycles R W A ((SpinSurface.cocores η)ᶜ ∪ O) 4,
          Finsupp.linearCombination ℤ χ z =
            -∑ i, Finsupp.linearCombination ℤ χ
              (boxChain ((planeHandle φ i).comp (boxMap hr))) := by
  classical
  have h := SpinSurface.isHandleMaps hW
  have := h.compactSpace
  have := h.t2Space
  set C := SpinSurface.cocores η
  have hC : IsOpen Cᶜ := (SpinSurface.isClosed_cocores hW).isOpen_compl
  set c : Fin m → singularChain W 4 := fun i => boxChain ((planeHandle φ i).comp (boxMap hr))
  choose Ω hΩ hΩc hΩh hcentre hmid hbd using fun i =>
    exists_boxRegion hr (planeHandle_injective hW i)
      (fun U hU hU1 => isOpen_image_planeHandle hW i hU hU1) (Z := Cᶜ) (O := O)
      (fun q hq hn => hq ((planeHandle_mem_cocores_iff hW i q).1 hn)) (hrO i)
  have hΩi : ∀ i, ∀ w ∈ Ω i, (𝓡∂ 4).IsInteriorPoint w := fun i w hw => by
    obtain ⟨q, hq, rfl⟩ := hΩh i hw
    exact isInteriorPoint_planeHandle hW i q (mem_ball_zero_iff.1 hq.2)
  refine ⟨fun i => sup_le_sup (singularChainsIn_mono inter_subset_left _)
    (singularChainsIn_mono inter_subset_left _) (hbd i), fun {R A} _ _ _ χ hχ => ?_⟩
  obtain ⟨hχV, hχd⟩ := hχ
  have hbdΩ : ∀ i, singularChainBoundary W 4 (c i) ∈ singularChainsIn W (Ω i)ᶜ 3 := fun i =>
    sup_le (singularChainsIn_mono inter_subset_right _) (singularChainsIn_mono inter_subset_right _)
      (hbd i)
  set K : Set W := (Cᶜ ∪ O)ᶜ
  have hKi : ∀ w ∈ K, (𝓡∂ 4).IsInteriorPoint w := fun w hw' =>
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb => hw' (Or.inr (hbO hb))
  have hKΩ : ∀ w ∈ K, ∃ i, w ∈ Ω i := fun w hw' => by
    obtain ⟨i, q, hq, rfl⟩ := exists_planeHandle_eq hW (not_not.1 fun hn => hw' (Or.inl hn))
    exact ⟨i, hmid i q hq (not_le.1 fun hle => hw' (Or.inr (hrO i q hle)))⟩
  have hoff : ∀ i, ∀ w ∈ Ω i, ∀ j, j ≠ i → c j ∈ singularChainsIn W {w}ᶜ 4 :=
    fun i w hw j hj => boxChain_mem_singularChainsIn _ fun q hq => by
      obtain ⟨q', -, e⟩ := hΩh i hw
      exact hj ((planeHandle_eq_iff hW).1 (hq.trans e.symm)).1
  have hloc : ∀ i, ∀ w ∈ Ω i, Manifold.IsLocalCycleAt oW (-c i) w := fun i w hw => by
    refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin (hΩ i) (hΩc i)
      (hΩi i) (by rw [map_neg]; exact Submodule.neg_mem _ (hbdΩ i)) (hcentre i) hw ?_
    have := isLocalCycleAt_boxChain_boxMap (o := oW) hr (planeHandle_injective hW i)
      (G := fun x => η i (Kirby.toR4.symm x)) (fun q => (planeHandle_apply hW i q).symm)
      fun x hx => hasLocalSign_handle hT hW i (y := x) (by
        have hn := norm_toR4_symm
          ⟨planes x, prod_mono ball_subset_closedBall ball_subset_closedBall hx⟩
        rw [planes.symm_apply_apply] at hn
        exact ⟨mem_ball_zero_iff.2 (hn.1 ▸ mem_ball_zero_iff.1 hx.1),
          mem_ball_zero_iff.2 (hn.2 ▸ mem_ball_zero_iff.1 hx.2)⟩)
    rwa [neg_one_zsmul] at this
  have key := Manifold.linearCombination_eq_of_forall_isLocalCycleAt (R := R) (o := oW)
    finrank_euclideanSpace_fin (hC.union hO).isClosed_compl.isCompact hKi (z := z)
    (z' := -∑ i, c i) (Φ := χ)
    (singularChainsIn_mono (fun w hw' hn => hn (Or.inr (hbO hw'))) _ hz.2.1) ?_
    (fun w hw' => hz.2.2 w (hKi w hw')) (fun w hw' => ?_) hχd (by
      rw [compl_compl]
      exact mem_relativeCochains_iff_isVanishingOn.1 hχV)
  · rw [key, map_neg, map_sum]
  · rw [map_neg, map_sum]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    rw [compl_compl]
    exact sup_le (singularChainsIn_mono (inter_subset_left.trans subset_union_left) _)
      (singularChainsIn_mono (inter_subset_left.trans subset_union_right) _) (hbd i)
  · obtain ⟨i, hi⟩ := hKΩ w hw'
    refine (hloc i w hi).of_homologousRel ?_
    have hrest : -∑ j ∈ Finset.univ.erase i, c j ∈ singularChainsIn W {w}ᶜ 4 :=
      Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => hoff i w hi j (Finset.mem_erase.1 hj).1)
    have := (HomologousRel.refl {w}ᶜ (-c i)).add (HomologousRel.of_mem hrest).symm
    rwa [add_zero, ← neg_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this

end FurtherNotions.QuadraticCorrection

end
