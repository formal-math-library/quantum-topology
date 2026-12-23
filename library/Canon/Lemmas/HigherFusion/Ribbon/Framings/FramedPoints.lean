import Canon.Lemmas.HigherFusion.Ribbon.Framings.FramePaths
import Canon.Lemmas.Topology.FrameTransport

/-!
# Points of a constructible bundle with a frame

The tangent functor of a constructible bundle is defined on the points of the total space with a
frame that spans the tangent space of the stratum. Such a frame exists at every point, and it has
all other frames at the point as restrictions. It comes from frames of the unzips of the strata near
the point.

## Main results

* `HigherFusion.WalledBundle.exists_framedPoint`
* `HigherFusion.WalledBundle.TangentFrame.IsFull.existsUnique_restrict`
* `HigherFusion.WalledBundle.IsImage.exists_extension`
* `HigherFusion.WalledBundle.dense_overStratum`
-/

open Set Filter Topology
open VectInj.Framed (Inj)

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

/-- A frame that spans the tangent space has a linear left inverse, which is a right inverse on the
tangent space. -/
theorem WalledFamily.TangentFrame.exists_inverse {Q : ParameterSpace} {W : WalledFamily Q} {l : ℕ}
    (u : W.TangentFrame l) (hu : ∀ v ∈ W.tangent u.1.1, v ∈ range u.1.2) :
    ∃ L : (Fin W.dim → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l), L.comp u.1.2 = .id ℝ _ ∧
      ∀ v ∈ W.tangent u.1.1, u.1.2 (L v) = v := by
  obtain ⟨L, hL⟩ :=
    u.1.2.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 u.2.2.1)
  refine ⟨LinearMap.toContinuousLinearMap L,
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v, fun v hv => ?_⟩
  obtain ⟨b, rfl⟩ := hu v hv
  exact congrArg u.1.2 (LinearMap.congr_fun hL b)

namespace WalledBundle

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n} {j : Fin (n + 1)} {l m : ℕ}

variable (B) in
/-- Every point has a frame that spans its tangent space. -/
theorem exists_framedPoint (z : B.TangentFrame 0) :
    ∃ x : B.FramedPoint, B.frames.base x.1.2 = z := by
  obtain ⟨i, z, hz⟩ := z
  obtain ⟨d, u, hu, h⟩ := (B.isManifold i).exists_tangentFrame z.2.1
  refine ⟨⟨⟨d, i, u, hu.symm ▸ hz⟩, fun v hv => h v (hu ▸ hv)⟩, TangentFrame.ext rfl (heq_of_eq ?_)⟩
  exact Subtype.ext (Prod.ext hu (Subsingleton.elim _ _))

/-- The other frames at the point are the restrictions of such a frame. -/
theorem TangentFrame.IsFull.existsUnique_restrict {x : B.TangentFrame l} (hx : x.IsFull)
    {z : B.TangentFrame m} (h : B.frames.base (m := m) z = B.frames.base (m := l) x) :
    ∃! f : Inj m l, x.restrict f = z := by
  obtain ⟨i, x, hx'⟩ := x
  obtain ⟨i', z, hz'⟩ := z
  obtain rfl : i' = i := congrArg TangentFrame.stratum h
  have h1 : z.1.1 = x.1.1 := by
    have h2 := (TangentFrame.ext_iff.1 h).2
    exact congrArg (fun y => y.1.1) (eq_of_heq h2)
  obtain ⟨L, hL, hL'⟩ := x.exists_inverse hx
  have h2 (v : EuclideanSpace ℝ (Fin m)) : x.1.2 (L (z.1.2 v)) = z.1.2 v := hL' _ (h1 ▸ z.2.2.2 v)
  refine ⟨⟨L.comp z.1.2, fun v v' e => z.2.2.1 ?_⟩, TangentFrame.ext rfl (heq_of_eq ?_),
    fun f hf => Subtype.ext ?_⟩
  · rw [← h2 v, ← h2 v']
    exact congrArg x.1.2 e
  · exact Subtype.ext (Prod.ext h1.symm (ContinuousLinearMap.ext h2))
  · have h3 : x.1.2.comp f.1 = z.1.2 :=
      congrArg (fun y => y.1.2) (eq_of_heq (TangentFrame.ext_iff.1 hf).2)
    change f.1 = L.comp z.1.2
    rw [← h3, ← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.id_comp]

/-- A frame of an unzip extends to one with a given image, if its own image is a restriction. -/
theorem IsImage.exists_extension {x : (B.unzip j).TangentFrame m} {y : B.TangentFrame l}
    {g : Inj m l} (hx : B.IsImage x (y.restrict g)) :
    ∃ u : (B.unzip j).TangentFrame l, B.IsImage u y ∧ x.1 = (u.1.1, u.1.2.comp g.1) := by
  obtain ⟨h, hf, hp, L₀, hL₀, hA⟩ := hx
  obtain ⟨L, hL, hT⟩ := (B.isLinkMap _ j h).submersion x.1.1 x.2.1 hf
  obtain ⟨d, u, hu, hu'⟩ := (B.isManifold j).exists_tangentFrame x.2.1
  have hmem (v : EuclideanSpace ℝ (Fin d)) : u.1.2 v ∈ (B.unzip j).tangent x.1.1 := hu ▸ u.2.2.2 v
  obtain ⟨T, hT'⟩ : ∃ T : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ v, L (u.1.2 (T v)) = y.frame.1.2 v := by
    let M := L.toLinearMap ∘ₗ u.1.2.toLinearMap
    have h1 (v : EuclideanSpace ℝ (Fin l)) : y.frame.1.2 v ∈ LinearMap.range M := by
      obtain ⟨v', h1, h2⟩ := hT (hp ▸ y.frame.2.2.2 v)
      obtain ⟨b, rfl⟩ := hu' v' h1
      exact ⟨b, h2⟩
    obtain ⟨T, hT⟩ := Module.projective_lifting_property M.rangeRestrict
      (y.frame.1.2.toLinearMap.codRestrict _ h1) M.surjective_rangeRestrict
    exact ⟨LinearMap.toContinuousLinearMap T, fun v =>
      congrArg Subtype.val (LinearMap.congr_fun hT v)⟩
  obtain ⟨ρ, hρ⟩ := g.1.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 g.2)
  have hρ (v : EuclideanSpace ℝ (Fin m)) : ρ (g.1 v) = v := LinearMap.congr_fun hρ v
  let A : EuclideanSpace ℝ (Fin l) →L[ℝ] (Fin (B.unzip j).dim → ℝ) :=
    x.1.2.comp (LinearMap.toContinuousLinearMap ρ) +
      (u.1.2.comp T).comp (.id ℝ _ - g.1.comp (LinearMap.toContinuousLinearMap ρ))
  have hA' (v : EuclideanSpace ℝ (Fin l)) : A v = x.1.2 (ρ v) + u.1.2 (T (v - g.1 (ρ v))) := rfl
  have hLA (v : EuclideanSpace ℝ (Fin l)) : L (A v) = y.frame.1.2 v := by
    have h1 : L (x.1.2 (ρ v)) = y.frame.1.2 (g.1 (ρ v)) :=
      (hL.unique_on hL₀ (x.mem_tangents (ρ v)).2).trans (congrArg (· (ρ v)) hA).symm
    rw [hA', map_add, hT', h1, map_sub]
    exact add_sub_cancel _ _
  refine ⟨⟨(x.1.1, A), x.2.1, fun v v' e => y.frame.2.2.1 ?_, fun v => ?_⟩,
    ⟨h, hf, hp, L, hL, ContinuousLinearMap.ext fun v => (hLA v).symm⟩,
      Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)⟩
  · rw [← hLA v, ← hLA v']
    exact congrArg L e
  · obtain ⟨b, hb⟩ := hu' _ (x.2.2.2 (ρ v))
    change A v ∈ _
    rw [hA', ← hb, ← map_add]
    exact hmem _
  · change _ = A (g.1 v)
    rw [hA', hρ, sub_self, map_zero, map_zero, add_zero]

/-- A frame of an unzip at a point over the stratum has an image. -/
theorem exists_isImage_of_mem_overStratum (x : (B.unzip j).TangentFrame m)
    (hx : x.1.1.2 ∈ overStratum P j) : ∃ y, B.IsImage x y :=
  ⟨⟨j, x, hx⟩, isImage_self (B := B) ⟨j, x, hx⟩⟩

/-- The frames of an unzip are near frames at points over the stratum. -/
theorem dense_overStratum :
    Dense {x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} |
      x.1.1.1.2 ∈ overStratum P j} := by
  intro x
  have hW := B.isManifold j
  have hB := isClosed_overCube P j
  obtain ⟨K, hK, hxK, y, hy, hy'⟩ : ∃ K,
      (K ⊆ (B.unzip j).wall ∨ K ⊆ (B.unzip j).space \ (B.unzip j).wall) ∧ x.1.1.1 ∈ K ∧
        ∃ y : ℝ → (P.prod (cube j)).Points (B.unzip j).dim, Tendsto y (𝓝[>] 0) (𝓝 x.1.1.1) ∧
          ∀ᶠ ε in 𝓝[>] 0, y ε ∈ K ∧ (y ε).2 ∈ overStratum P j := by
    by_cases hx : x.1.1.1 ∈ (B.unzip j).wall
    · obtain ⟨y, hy, hy'⟩ := hW.walls.exists_tendsto_pos hx j
      refine ⟨_, .inl subset_rfl, hx, y, hy, hy'.mono fun ε h => ⟨h.1, fun k => ?_⟩⟩
      exact ⟨(h.2 k).1 k.2, (hW.mem_base (hW.subset h.1) k).2⟩
    · obtain ⟨y, hy, hy'⟩ := hW.exists_tendsto_pos x.1.2.1 j
      have h1 : x.1.1.1 ∉ closure (B.unzip j).wall := fun h =>
        hx ((hW.exists_part_projection hB (.inl subset_rfl) x.1.2.1 h).1 subset_rfl)
      refine ⟨_, .inr subset_rfl, ⟨x.1.2.1, hx⟩, y, hy, ?_⟩
      filter_upwards [hy', hy.eventually (isClosed_closure.isOpen_compl.mem_nhds h1)] with ε h h'
      exact ⟨⟨h.1, fun h2 => h' (subset_closure h2)⟩, fun k =>
        ⟨(h.2 k).1 k.2, (hW.mem_base h.1 k).2⟩⟩
  obtain ⟨-, p, hp, hp0, hpK⟩ := hW.exists_part_projection hB hK x.1.2.1 (subset_closure hxK)
  have hz : Tendsto (fun ε => (y ε, (p (y ε)).comp x.1.1.2)) (𝓝[>] 0) (𝓝 x.1.1) := by
    have h1 := (hp _ (mem_insert _ _)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hy, hy'.mono fun ε h => Or.inr h.1⟩)
    have h2 : Continuous fun q : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip j).dim → ℝ) =>
        q.comp x.1.1.2 := continuous_id.clm_comp continuous_const
    have h2 := hy.prodMk_nhds ((h2.tendsto _).comp h1)
    rwa [show (p x.1.1.1).comp x.1.1.2 = x.1.1.2 from
      ContinuousLinearMap.ext fun v => hp0 _ (x.1.2.2.2 v)] at h2
  have hind : IsInducing fun x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} => x.1.1 :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  refine mem_closure_iff_nhds.2 fun t ht => ?_
  rw [hind.nhds_eq_comap, mem_comap] at ht
  obtain ⟨u, hu, hut⟩ := ht
  have hinj := (((continuous_snd.tendsto _).comp hz).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds x.1.2.2.1))
  obtain ⟨ε, h1, h2, h3, h4⟩ := ((hz.eventually hu).and (hinj.and hy')).exists
  have hs : y ε ∈ (B.unzip j).space := hK.elim (fun h => hW.subset (h h3)) fun h => (h h3).1
  exact ⟨⟨⟨_, hs, h2, fun v => (hpK _ h3).1 _⟩, exists_isImage_of_mem_overStratum _ h4⟩, hut h1, h4⟩

/-- The parameters on the way to the stratum lie over the stratum. -/
theorem between_mem_overStratum {b b' : (P.prod (cube j)).Point} {τ : ℝ} (hb : b ∈ overCube P j)
    (hb' : b' ∈ overStratum P j) (hτ : τ ∈ Ioc 0 1) :
    (P.prod (cube j)).between b b' τ ∈ overStratum P j := fun k => by
  have h1 : ((P.prod (cube j)).between b b' τ).2 k = (1 - τ) * b.2 k + τ * b'.2 k := by
    change (AffineMap.lineMap (P.vec b.1, b.2) (P.vec b'.1, b'.2) τ).2 k = _
    rw [AffineMap.lineMap_apply_module]
    rfl
  have h2 := sub_nonneg.2 hτ.2
  rw [h1]
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h2 (hb k).1) (mul_pos hτ.1 (hb' k).1)
  · nlinarith [mul_le_mul_of_nonneg_left (hb k).2 h2, mul_le_mul_of_nonneg_left (hb' k).2 hτ.1.le]

end WalledBundle

end HigherFusion
