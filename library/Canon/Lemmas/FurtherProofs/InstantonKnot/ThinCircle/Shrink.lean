/-
Sums along a circle with smaller sides, and bundles on them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Dilation

/-!
# Sums with smaller sides

The two sides of a sum along a circle overlap, so both can be made smaller.  Then the metric and the
bundle of the sum can be chosen such that they are those of the cylinder on its side, and those of
the closed four-manifold such that they are the ones of the sum.

## Main definition

* `FurtherProofs.InstantonKnot.CircleSum.shrink`: the sum with smaller sides.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.isClosed_image_outer`: closed parts of the cylinder.
* `FurtherProofs.InstantonKnot.CircleSum.shrink_shrink`: to shrink twice.
* `FurtherProofs.InstantonKnot.CircleSum.exists_isIdentification_outer`,
  `FurtherProofs.InstantonKnot.CircleSum.exists_isIdentification_inner`: metrics and bundles.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.CircleSum

private theorem restrOpen_restrOpen {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (e : OpenPartialHomeomorph X M) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hBA : B ⊆ A) :
    (e.restrOpen A hA).restrOpen B hB = e.restrOpen B hB :=
  OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (Subset.antisymm
    (fun _ hq => ⟨hq.1.1, hq.2⟩) fun _ hq => ⟨⟨hq.1, hBA hq.2⟩, hq.2⟩)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Type*} [TopologicalSpace L] {M : Type*} [TopologicalSpace M]
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} (S : CircleSum Y L M u ℓ)

/-- **Closed parts of the cylinder** are closed in the sum. -/
theorem isClosed_image_outer [T2Space M] {A : Set (ℝ × Y)} (hA : IsClosed A)
    (hAS : A ⊆ S.outer.source) : IsClosed (S.outer '' A) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_cases hxt : x ∈ S.outer.target
  · obtain ⟨q, hq, rfl⟩ := S.outer.image_source_eq_target.symm ▸ hxt
    by_contra h
    have h1 : q ∉ A := fun hqA => h (mem_image_of_mem _ hqA)
    obtain ⟨y, ⟨p, hp, hpy⟩, p', hp', hpy'⟩ := mem_closure_iff.1 hx _
      (S.outer.isOpen_image_source_inter hA.isOpen_compl) ⟨q, ⟨hq, h1⟩, rfl⟩
    exact hp.2 (S.outer.injOn hp.1 (hAS hp') (hpy.trans hpy'.symm) ▸ hp')
  · have hxi : x ∈ S.inner.target := by
      obtain ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ := S.exists_eq x
      · refine absurd (S.outer.map_source ?_) hxt
        rw [S.source_outer]
        exact fun h => hq (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _)) h)
      · refine S.inner.map_source ?_
        rw [S.source_inner]
        exact fun h => hp (image_mono (fun v hv => le_trans hv (S.strictMono_radius.monotone
          (Fin.zero_le _))) h)
    have h1 : IsClosed (S.outer '' (A ∩ tubeBox S.tube (S.size 2))) :=
      (((S.isTube.isCompact_tubeBox _).inter_left hA).image_of_continuousOn
        (S.outer.continuousOn.mono (inter_subset_left.trans hAS))).isClosed
    refine image_mono inter_subset_left (h1.closure_subset (mem_closure_iff.2 fun O hO hxO => ?_))
    obtain ⟨_, hy, q, hq, rfl⟩ := mem_closure_iff.1 hx _ (hO.inter S.inner.open_target) ⟨hxO, hxi⟩
    exact ⟨_, hy.1, q, ⟨hq, not_not.1 fun h => S.outer_notMem h hy.2⟩, rfl⟩

/-- The sum with smaller sides. -/
@[simps]
def shrink [T2Space Y] {b r : ℝ} (hb : S.size 0 ≤ b) (hb' : b < S.size 1) (hr : S.radius 0 ≤ r)
    (hr' : r < S.radius 1) (hu : IsClosed (u '' {v | ‖v.2‖ ≤ r})) : CircleSum Y L M u ℓ where
  tube := S.tube
  isTube := S.isTube
  outer := S.outer.restrOpen (tubeBox S.tube b)ᶜ (S.isTube.isClosed_tubeBox b).isOpen_compl
  inner := S.inner.restrOpen (u '' {v | ‖v.2‖ ≤ r})ᶜ hu.isOpen_compl
  size := ![b, S.size 1, S.size 2]
  strictMono_size := Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2
    ⟨hb', S.strictMono_size (by decide : (1 : Fin 3) < 2)⟩)
  size_pos := S.size_pos.trans_le hb
  radius := ![r, S.radius 1, S.radius 2]
  strictMono_radius := Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2
    ⟨hr', S.strictMono_radius (by decide : (1 : Fin 3) < 2)⟩)
  radius_pos := S.radius_pos.trans_le hr
  source_outer := by
    refine inter_eq_right.2 ?_
    rw [S.source_outer]
    exact compl_subset_compl.2 (tubeBox_mono hb)
  source_inner := by
    refine inter_eq_right.2 ?_
    rw [S.source_inner]
    exact compl_subset_compl.2 (image_mono fun v hv => le_trans hv hr)
  exists_eq := S.exists_eq
  outer_notMem hq h := S.outer_notMem hq h.1
  inner_notMem hp h := S.inner_notMem hp h.1
  exists_tube_eq hv hv' := S.exists_tube_eq (hr.trans_lt hv) hv'

theorem shrink_shrink [T2Space Y] {b b' r r' : ℝ} (hb : S.size 0 ≤ b) (h1 : b < S.size 1)
    (hr : S.radius 0 ≤ r) (h2 : r < S.radius 1) (hu : IsClosed (u '' {v | ‖v.2‖ ≤ r}))
    (hb' : b ≤ b') (h1' : b' < S.size 1) (hr' : r ≤ r') (h2' : r' < S.radius 1)
    (hu' : IsClosed (u '' {v | ‖v.2‖ ≤ r'})) :
    (S.shrink hb h1 hr h2 hu).shrink hb' h1' hr' h2' hu' =
      S.shrink (hb.trans hb') h1' (hr.trans hr') h2' hu' := by
  unfold shrink
  congr 1
  · exact restrOpen_restrOpen _ (S.isTube.isClosed_tubeBox b).isOpen_compl _
      (compl_subset_compl.2 (tubeBox_mono hb'))
  · exact restrOpen_restrOpen _ hu.isOpen_compl _
      (compl_subset_compl.2 (image_mono fun v hv => le_trans hv hr'))

/-- The points near the core of a tube are an open set. -/
private theorem isOpen_openBox (b : ℝ) :
    IsOpen {q : ℝ × Y | |q.1| < b ∧ ∃ p : Circle × ℂ, ‖p.2‖ < b ∧ S.tube p = q.2} :=
  ((isOpen_lt continuous_abs continuous_const).preimage continuous_fst).inter
    ((S.isTube.isLocalDiffeomorph.isOpenMap _ (isOpen_lt continuous_snd.norm
      continuous_const)).preimage continuous_snd)

omit S in
/-- **The side of the cylinder**: the metric and the bundle of a sum can be chosen such that they
are those of the cylinder, if the bundles are isomorphic. -/
theorem exists_isIdentification_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [T2Space Y]
    [IsManifold (𝓡 3) ∞ Y] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {T' : MetricFrame (𝓡 3) Y 3} {F' : QuaternionBundle T'} (S : CircleSum Y L M u ℓ)
    (hS : T'.cylinder.IsPositive T S.outer) {W : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, W x (p * q) = W x p * W x q)
    (hW : F'.cylinder.IsCovered F.toMetricBundle S.outer W) {b : ℝ} (hb : S.size 0 < b) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      T.IsPositive T₁ (.refl M) ∧ F.IsCovered F₁.toMetricBundle (.refl M) U ∧
        (∀ x p q, U x (p * q) = U x p * U x q) ∧
          (∀ q ∉ tubeBox S.tube b, U (S.outer q) = (W q).symm) ∧
            F'.cylinder.IsIdentification F₁.toMetricBundle
              (S.outer.restrOpen _ (S.isTube.isClosed_tubeBox b).isOpen_compl) := by
  set A : Set (ℝ × Y) := {q | |q.1| < b ∧ ∃ p : Circle × ℂ, ‖p.2‖ < b ∧ S.tube p = q.2}ᶜ
  have hA : A ⊆ S.outer.source := S.source_outer.symm ▸ compl_subset_compl.2
    fun q hq => ⟨hq.1.trans_lt hb, hq.2.imp fun p hp => hp.imp_left fun h => h.trans_lt hb⟩
  have hb' {q : ℝ × Y} (hq : q ∉ tubeBox S.tube b) : q ∈ A :=
    fun h => hq ⟨h.1.le, h.2.imp fun p hp => hp.imp_left le_of_lt⟩
  obtain ⟨T₁, F₁, U, s, hs, -, -, ⟨h1, h2, h3, h4⟩, h5, -, h6, -⟩ :=
    QuaternionBundle.exists_extension hS hmul hW
      (S.isClosed_image_outer (S.isOpen_openBox b).isClosed_compl hA)
        (image_subset_iff.2 fun q hq => S.outer.map_source (hA hq))
  have hbs {q : ℝ × Y} (hq : q ∉ tubeBox S.tube b) : q ∈ (S.outer.restrOpen s hs).source := by
    have h7 := (S.outer.restrOpen s hs).map_target (h5 (mem_image_of_mem _ (hb' hq)))
    rwa [show (S.outer.restrOpen s hs).symm (S.outer q) = q from
      S.outer.left_inv (hA (hb' hq))] at h7
  refine ⟨T₁, F₁, U, h1.symm, h2, h3, fun q hq => h4 q (hbs hq),
    MetricBundle.IsIdentification.of_eqOnSource
      (h6.restrOpen (S.isTube.isClosed_tubeBox b).isOpen_compl) ⟨?_, fun _ _ => rfl⟩⟩
  exact Subset.antisymm (fun q hq => ⟨hbs hq.2, hq.2⟩) fun q hq => ⟨hq.1.1, hq.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] S in
/-- **The side of the closed four-manifold**: its metric and bundle can be chosen such that they are
those of the sum, if the bundles are isomorphic. -/
theorem exists_isIdentification_inner [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [ChartedSpace H' L] [IsManifold I' ∞ L] [T2Space L] [SigmaCompactSpace L]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {T' : MetricFrame I' L 4}
    {F' : QuaternionBundle T'} (S : CircleSum Y L M u ℓ) (hS : T'.IsPositive T S.inner)
    {V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hV : F'.IsCovered F.toMetricBundle S.inner V) {r : ℝ} (hr : S.radius 0 < r)
    (hu : IsOpen (u '' {v | ‖v.2‖ < r})) (hu' : IsClosed (u '' {v | ‖v.2‖ ≤ r})) :
    ∃ (T₁ : MetricFrame I' L 4) (F₁ : QuaternionBundle T₁) (U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (G : T'.Stretch) (g : T'.Index → T₁.Index), (∀ x, (G.toFun x).PosDef) ∧
        (∀ k, T₁.source (g k) = T'.source k ∧ T₁.gauge (g k) = (T'.stretch G).gauge k ∧
          ∀ x p, F₁.turn (g k) x (U x p) = F'.turn k x p) ∧
        (T'.IsPositive T₁ (.refl L) ∧ F'.IsCovered F₁.toMetricBundle (.refl L) U ∧
          ∀ x p q, U x (p * q) = U x p * U x q) ∧
        (∀ x ∉ u '' {v | ‖v.2‖ ≤ r}, U x = V x) ∧
        F₁.IsIdentification F.toMetricBundle (S.inner.restrOpen _ hu'.isOpen_compl) := by
  have hC : (u '' {v | ‖v.2‖ < r})ᶜ ⊆ S.inner.symm.target := S.source_inner.ge.trans'
    (compl_subset_compl.2 (image_mono fun v hv => lt_of_le_of_lt hv hr))
  have hmul' (y : M) (p q : ℍ[ℝ]) : (V (S.inner.symm y)).symm (p * q) =
      (V (S.inner.symm y)).symm p * (V (S.inner.symm y)).symm q :=
    (V (S.inner.symm y)).injective (by simp [hmul])
  obtain ⟨T₁, F₁, U, s, hs, -, -, ⟨G, g, hG, hg⟩, ⟨h1, h2, h3, h0⟩, h4, -, h5, -⟩ :=
    QuaternionBundle.exists_extension_source hS.symm hmul'
      (MetricBundle.IsCovered.symm hV hS.contMDiffOn_symm) hu.isClosed_compl hC
  have h6 {p : L} (hp : p ∉ u '' {v | ‖v.2‖ ≤ r}) : p ∈ (S.inner.symm.restrOpen s hs).target :=
    h4 fun ⟨v, hv, hv'⟩ => hp ⟨v, le_of_lt (a := ‖v.2‖) hv, hv'⟩
  refine ⟨T₁, F₁, U, G, g, hG, hg, ⟨h1.symm, h2, h3⟩, fun p hp => ?_,
    MetricBundle.IsIdentification.of_eqOnSource (h5.symm.restrOpen hu'.isOpen_compl)
      ⟨Subset.antisymm (fun p hp => ⟨h6 hp.2, hp.2⟩) fun p hp => ⟨hp.1.1, hp.2⟩, fun _ _ => rfl⟩⟩
  have h7 := h0 _ ((S.inner.symm.restrOpen s hs).map_target (h6 hp))
  have h8 : S.inner.symm ((S.inner.symm.restrOpen s hs).symm p) = p :=
    (S.inner.symm.restrOpen s hs).right_inv (h6 hp)
  rwa [h8, LinearIsometryEquiv.symm_symm] at h7

end FurtherProofs.InstantonKnot.CircleSum
