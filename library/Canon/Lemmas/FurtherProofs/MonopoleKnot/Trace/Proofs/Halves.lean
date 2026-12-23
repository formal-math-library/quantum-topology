/-
The past of the trace of a crosswise gluing is the future of the trace of the new manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Shift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Isomorphism

/-!
# The halves of traces

A closed three-manifold is cut and glued crosswise.  If the new manifold is cut and glued in the
same way, the old one arises again.  The half of the trace with negative times is the half of the
new trace with positive times.

## Main result

* `FurtherProofs.MonopoleKnot.Trace.IsPast.exists_isDiffeomorphism`: the halves are the same.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

/-- The complement of the middles of collars is dense. -/
private theorem dense_compl_middle {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {u : S × ℝ → Y} (hu : IsOpenEmbedding u) : Dense (range fun p => u (p, 0))ᶜ := fun y => by
  by_cases hy : y ∈ range fun p => u (p, 0)
  · obtain ⟨p, rfl⟩ := hy
    refine mem_closure_of_tendsto (f := fun x => u (p, x)) (b := 𝓝[>] (0 : ℝ))
      (((hu.continuous.comp (by fun_prop)).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rintro ⟨p', e⟩
    exact (ne_of_gt hx) (congrArg Prod.snd (hu.injective e)).symm
  · exact subset_closure hy

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}

/-- **The past of the trace is the future of that of the new manifold.** -/
theorem Trace.IsPast.exists_isDiffeomorphism [CompactSpace S] [T2Space Y]
    (hΨ : IsCrossing oS o o' u v Ψ) {m n : ℕ} {N : Fin m → FramedSlice} {N' : Fin n → FramedSlice}
    {a : ∀ i, (N i).Slice → Y} {a' : ∀ i, (N' i).Slice → Y'} {J : Trace o o' u Ψ}
    {J' : Trace o' o v Ψ.symm} {W W₁ : Bordism N N'} (hW : J.IsPast a a' W)
    (hW₁ : J'.IsFuture a' a W₁) : ∃ f, W.IsDiffeomorphism W₁ f := by
  have hfar : 0 < far := Real.exp_pos _
  obtain ⟨f, hf⟩ := hW
  obtain ⟨f₁, hf₁⟩ := hW₁
  obtain ⟨τ, hτ, him, hτ1, r, hr, hr1, hr2⟩ := exists_halfClock (far + 2)
  obtain ⟨D, hD, hD', hDs, hDs', hDo, hDl⟩ :=
    J.isCylinderJoin.exists_shift hΨ J'.isCylinderJoin hτ him hτ1
  have h1 := hf.trans (J.isOriented.isPositive J'.isOriented hDs hDs' fun z hz => (hDo z hz).1)
    hD.ge
  rw [← hD, D.image_source_eq_target, hD'] at h1
  have h2 {t : ℝ} (ht : 1 < |t|) (y : Y) : (t, y) ∈ J.left.source :=
    J.isCylinderJoin.source_left.ge fun h => ht.not_ge (mem_slits_collarTube_iff.1 h).1
  have h2' {t : ℝ} (ht : 1 < |t|) (y : Y') : (t, y) ∈ J'.left.source :=
    J'.isCylinderJoin.source_left.ge fun h => ht.not_ge (mem_slits_collarTube_iff.1 h).1
  have h3 {t : ℝ} (ht : |t| < 1) (y : Y') : (t, y) ∈ J.neck.source :=
    J.source_neck.ge ⟨abs_lt.1 ht, mem_univ y⟩
  have h3' {t : ℝ} (ht : |t| < 1) (y : Y) : (t, y) ∈ J'.neck.source :=
    J'.source_neck.ge ⟨abs_lt.1 ht, mem_univ y⟩
  refine ⟨_, h1.isDiffeomorphism hf₁ (fun i => ⟨r, hr, fun p hp => ?_⟩)
    fun i => ⟨r, hr, fun p hp => ?_⟩⟩
  · have h4 : 1 < |p.1 - far - 2| := lt_abs.2 (.inr (by linarith))
    have h5 := inv_lt_one_of_one_lt₀ (show 1 < 1 - p.1 by linarith)
    have h6 := inv_pos.2 (show 0 < 1 - p.1 by linarith)
    have h7 : |(1 - p.1)⁻¹ / 2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine congrFun (Continuous.ext_on (dense_compl_middle hΨ.isReglued.isOpenEmbedding_source)
      (D.continuousOn.comp_continuous (J.left.continuousOn.comp_continuous (by fun_prop) (h2 h4))
        fun y => ?_) (J'.neck.continuousOn.comp_continuous (by fun_prop) (h3' h7))
        fun y hy => ?_) _
    · rw [hD]
      exact (J.isCylinderJoin.time_left _ (h2 h4 y)).trans_lt (by linarith)
    · have h8 := J'.neck_apply _ (Ψ y) h7 (mt (hΨ.isReglued.apply_mem_iff y).1 hy)
      rw [Ψ.symm_apply_apply] at h8
      refine (hDl _ y (by linarith) hy).trans (Eq.trans ?_ h8.symm)
      rw [← hr1 p.1 hp, sub_sub]
  · have h4 : 1 < |p.1 + far + 2| := lt_abs.2 (.inl (by linarith))
    have h5 := inv_lt_one_of_one_lt₀ (show 1 < 1 + p.1 by linarith)
    have h6 := inv_pos.2 (show 0 < 1 + p.1 by linarith)
    have h7 : |-(1 + p.1)⁻¹ / 2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine congrFun (Continuous.ext_on (dense_compl_middle hΨ.isReglued.isOpenEmbedding_target)
      (D.continuousOn.comp_continuous (J.neck.continuousOn.comp_continuous (by fun_prop) (h3 h7))
        fun y => ?_) (J'.left.continuousOn.comp_continuous (by fun_prop) (h2' h4))
        fun y hy => ?_) _
    · rw [hD]
      exact (J.time_neck _ (h3 h7 y)).trans_lt (by linarith)
    · obtain ⟨y, rfl⟩ := Ψ.surjective y
      have hy' := mt (hΨ.isReglued.apply_mem_iff y).2 hy
      refine (congrArg D (J.neck_apply _ y h7 hy')).trans ((hDl _ y (by linarith) hy').trans ?_)
      rw [hr2 p.1 hp, ← add_assoc]
      rfl

end FurtherProofs.MonopoleKnot
