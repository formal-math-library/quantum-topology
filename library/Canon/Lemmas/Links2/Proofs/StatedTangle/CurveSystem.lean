/-
The edges of the bands over an embedded diagram are embedded curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Lemmas.Links2.Proofs.StatedTangle.EmbeddedDiagram
import Canon.Lemmas.Links2.Proofs.StatedTangle.FlatStrip
import Canon.Lemmas.Skein.RogerYang.Classical.RectStrip
import Canon.Lemmas.Skein.SameBands.EdgeReparam

/-!
# Systems of curves on a surface

The bands of an official tangle over an embedded diagram need not be given by vertical segments.
But their edges lie over embedded curves of the surface, and these depend smoothly on the bands.

## Main results

* `Published2.Links.StatedTangle.isLoopArcSystem_edge`: the curves under the edges of bands.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

section Edges

variable {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {X : Set F}

/-- The velocity of a row of a closed band, projected to the surface. -/
theorem curveVelocity_row {f : ℝ × ℝ → F × ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f)
    (t s : ℝ) : curveVelocity (𝓡∂ 2) (fun u => (f (u, s)).1) t = (loopVel f (t, s)).1 := by
  have hd : HasDerivAt (fun u : ℝ => (u, s)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have hs : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun u => f (u, s) :=
    hf.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => (u, s)).contMDiff
  have h := curveVelocity_comp_band hf hd.differentiableAt
  rw [hd.deriv, one_smul, zero_smul, add_zero] at h
  exact (curveVelocity_prodMk_fst ((contMDiff_fst.comp hs).mdifferentiableAt (by simp))
    ((contMDiff_snd.comp hs).mdifferentiableAt (by simp))).symm.trans (congrArg Prod.fst h)

/-- The velocity of a row of a band with ends, projected to the surface. -/
theorem shadowVelocity_row {f : ℝ × ℝ → F × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f bandRect) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    shadowVelocity (fun u => (f (u, s)).1) t = (bandVel f (t, s)).1 := by
  have hd : HasDerivWithinAt (fun u : ℝ => (u, s)) (1, 0) (Icc 0 1) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ s)
  have hm : MapsTo (fun u : ℝ => (u, s)) (Icc 0 1) bandRect := fun u hu => ⟨hu, hs⟩
  have hs' : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun u => f (u, s)) (Icc 0 1) :=
    hf.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => (u, s)).contMDiff.contMDiffOn hm
  have h := arcVelocity_comp hf (γ := fun u => (u, s)) (by fun_prop) hm ht
  rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), one_smul, zero_smul, add_zero] at h
  exact (arcVelocity_prodMk_fst ht
    ((contMDiff_fst.comp_contMDiffOn hs').mdifferentiableOn (by simp) t ht)
    ((contMDiff_snd.comp_contMDiffOn hs').mdifferentiableOn (by simp) t ht)).symm.trans
      (congrArg Prod.fst h)

/-- Closed bands in diagram position are immersed in the surface along their rows. -/
theorem loopVel_fst_ne_zero (h : IsDiagramPosition (𝓡∂ 2) X c a) (i : Fin n) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (loopVel (c i) (t, s)).1 ≠ 0 := by
  have hc := h.1.1.1.1 i
  have ht : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have h0 := h.2.2.2.1 (.inl i) (Int.fract t) ht
  have e : coreVelocity (𝓡∂ 2) c a (.inl i) (Int.fract t) =
      curveVelocity (𝓡∂ 2) (fun u => (c i (u, 0)).1) (Int.fract t) := by
    refine congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) (mfderivWithin_eq_mfderiv
      (uniqueDiffOn_Icc zero_lt_one _ (Ico_subset_Icc_self ht)).uniqueMDiffWithinAt ?_)
    exact (contMDiff_fst.comp (hc.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ =>
      ((u, 0) : ℝ × ℝ)).contMDiff)).mdifferentiableAt (by simp)
  have e' : loopVel (c i) (t, 0) = loopVel (c i) (Int.fract t, 0) := by
    have := mfderiv_band_add_int hc (h.1.1.1.2.1 i) ⌊t⌋ (Int.fract t, 0) (1, 0)
    rwa [Int.fract_add_floor] at this
  rwa [e, curveVelocity_row hc, ← e', ← curveVelocity_row hc,
    show (fun u => (c i (u, 0)).1) = fun u => (c i (u, s)).1 from
      funext fun u => (h.2.1 i u s hs).symm, curveVelocity_row hc] at h0

/-- Bands with ends in diagram position are immersed in the surface along their rows. -/
theorem bandVel_fst_ne_zero (h : IsDiagramPosition (𝓡∂ 2) X c a) (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : (bandVel (a j) p).1 ≠ 0 := by
  have h0 := h.2.2.2.1 (.inr j) p.1 hp.1
  have e : coreVelocity (𝓡∂ 2) c a (.inr j) p.1 = shadowVelocity (fun u => (a j (u, p.2)).1) p.1 :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) (mfderivWithin_congr
      (fun u hu => (h.2.2.1 j (u, p.2) ⟨hu, hp.2⟩).symm) (h.2.2.1 j p hp).symm)
  rwa [e, shadowVelocity_row (h.1.1.2.1 j) hp.1 hp.2] at h0

/-- A continuous change of the parameter of a circle is onto. -/
theorem surjective_of_map_add_one {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ t, φ (t + 1) = φ t + 1) : Surjective φ := fun y => by
  have hp : Periodic (fun t => φ t - t) 1 := fun t => by
    simp only [h]
    ring
  have hn := hp.int_mul ⌊y - φ 0⌋ 0
  simp only [mul_one, zero_add, sub_zero] at hn
  have h₁ := Int.floor_le (y - φ 0)
  have h₂ := Int.lt_floor_add_one (y - φ 0)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := (⌊y - φ 0⌋ : ℝ)) (b := ⌊y - φ 0⌋ + 1)
    (by linarith) hφ.continuousOn ⟨by linarith, by rw [h]; linarith⟩
  exact ⟨t, ht⟩

/-- A change of parameters of the rectangle maps the upper edge onto itself. -/
theorem image_fst_top {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectReparam Ψ) :
    (fun t => (Ψ (t, 1)).1) '' Icc 0 1 = Icc 0 1 := by
  have htop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((t, 1) : ℝ × ℝ) ∈ bandRect :=
    ⟨ht, by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : MapsTo (fun t => (Ψ (t, 1)).1) (Icc 0 1) (Icc 0 1) := fun t ht =>
    (hΨ.mapsTo (htop ht)).1
  refine hm.image_subset.antisymm ?_
  have hne : (Ψ (0, 1)).1 ≠ (Ψ (1, 1)).1 := fun e => zero_ne_one (congrArg Prod.fst (hΨ.injOn
    (htop h0) (htop h1) (Prod.ext e ((hΨ.snd_apply_top h0).trans (hΨ.snd_apply_top h1).symm))))
  have := intermediate_value_uIcc (a := 0) (b := 1) (f := fun t => (Ψ (t, 1)).1) (by
    rw [uIcc_of_le zero_le_one]
    exact continuous_fst.comp_continuousOn (hΨ.contDiffOn.continuousOn.comp (by fun_prop)
      fun t ht => htop ht))
  rcases (hΨ.end_iff _ (htop h0)).2 (.inl rfl) with e | e <;>
    rcases (hΨ.end_iff _ (htop h1)).2 (.inr rfl) with e' | e' <;> simp_all

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **The edges of bands over an embedded diagram lie over a system of curves**, which form the
diagram. -/
theorem isLoopArcSystem_edge {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : TangleDiagram.IsEmbedded T)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hset : T.1.1 = bandSystemSet c a) :
    IsLoopArcSystem (fun i t => (c i (t, -1)).1) (fun j t => (a j (t, 1)).1) ∧
      curvePoints (fun i t => (c i (t, -1)).1) (fun j t => (a j (t, 1)).1) =
        Prod.fst '' T.1.1 := by
  obtain ⟨⟨n', m', c', a', σ', hpos, hT'⟩, h0⟩ := hT
  rw [hpos.doublePoints_eq (congrArg Prod.fst hT')] at h0
  have hno (κ κ') (t) (ht : t ∈ coreDomain n' m' κ) (t') (ht' : t' ∈ coreDomain n' m' κ')
      (e : coreShadow c' a' κ t = coreShadow c' a' κ' t') : (κ, t) = (κ', t') := by
    by_contra hne
    exact eq_empty_iff_forall_notMem.1 h0 _ ⟨κ, κ', t, ht, t', ht', hne, rfl, e.symm⟩
  rw [hT'] at hset
  -- the edges in terms of bands in diagram position
  obtain ⟨π, -, hπ, -, hband, -⟩ := h.exists_bijective_band_eq hpos.1 hset.symm
  have hbs : bandSet c = bandSet c' := by
    rw [bandSet_eq_iUnion, bandSet_eq_iUnion, ← hπ.2.iUnion_comp]
    exact iUnion_congr hband
  obtain ⟨σ, hσ⟩ := h.1.1.exists_edge_eq hpos.1.1.1 hbs
  choose κ ε φ α γ δ hκ hε hφ hφ1 hα _ hedge using hσ
  obtain ⟨-, ρ, -, Ψ, -, hρ, -, hΨ, -, hΨa⟩ := h.exists_reparam hpos.1 hset.symm
  have hε' (i) : -ε i ∈ Icc (-1 : ℝ) 1 := by
    rcases hε i with h | h <;> rw [h] <;> norm_num
  have hx (i t) : (c i (t, -1)).1 = (c' (σ i) (κ i * φ i t, 0)).1 :=
    (congrArg Prod.fst (hedge i t).1).trans (hpos.2.1 (σ i) _ _ (hε' i))
  have htop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ((t, 1) : ℝ × ℝ) ∈ bandRect :=
    ⟨ht, by norm_num, le_rfl⟩
  have hy (j) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (a j (t, 1)).1 = (a' (ρ j) ((Ψ j (t, 1)).1, 0)).1 :=
    (congrArg Prod.fst (hΨa j _ (htop t ht))).symm.trans
      (hpos.2.2.1 (ρ j) _ ((hΨ j).mapsTo (htop t ht)))
  have hper (i : Fin n') (t : ℝ) : (c' i (Int.fract t, 0)).1 = (c' i (t, 0)).1 := by
    have := apply_add_int_of_periodic (hpos.1.1.1.2.1 i) ⌊t⌋ (Int.fract t) 0
    rw [Int.fract_add_floor] at this
    exact congrArg Prod.fst this.symm
  have hfr (t : ℝ) : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  refine ⟨⟨⟨fun i => ?_, fun i t => ?_, fun i t h0 => ?_, fun i j s t e => ?_, fun i t => ?_⟩,
    fun j => ?_, fun j t ht h0 => ?_, fun j t ht => ?_, fun i j s hs t ht e => ?_,
    fun j i s t ht e => ?_⟩, ?_⟩
  · exact contMDiff_fst.comp ((h.1.1.1 i).comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ =>
      ((u, -1) : ℝ × ℝ)).contMDiff)
  · exact congrArg Prod.fst (h.1.1.2.1 i t (-1))
  · refine absurd ((curveVelocity_row (h.1.1.1 i) t (-1)).symm.trans
      (DFunLike.congr_fun h0 (1 : ℝ))) ?_
    have e : loopVel (c i) (t, -1) = α i t • κ i • loopVel (c' (σ i)) (κ i * φ i t, -ε i) :=
      (hedge i t).2.1.trans (congrArg (α i t • · : Vec3 → Vec3) ((loop_apply _ _ _).trans
        (by rw [zero_smul, add_zero])))
    rw [e]
    exact smul_ne_zero (hα i t).ne' (smul_ne_zero (by rcases hκ i with h | h <;> simp [h])
      (loopVel_fst_ne_zero hpos (σ i) _ (hε' i)))
  · rw [hx, hx, ← hper, ← hper (σ j)] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hno (.inl (σ i)) (.inl (σ j)) _ (hfr _) _ (hfr _) e)
    obtain rfl := σ.injective (Sum.inl_injective e₁)
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e₂.symm
    have e' : c i (s, -1) = c i (t, -1) := by
      rw [(hedge i t).1, (hedge i s).1,
        ← apply_add_int_of_periodic (hpos.1.1.1.2.1 (σ i)) k (κ i * φ i s), ← hk]
      congr 2
      ring
    exact ⟨rfl, (h.1.1.2.2.2.1 i i s (-1) t (-1) (by norm_num) (by norm_num) e').2.2⟩
  · exact Height.mem_interior_prod_real_iff.1 (h.1.1.2.2.2.2 i t (-1) (by norm_num))
  · exact contMDiff_fst.comp_contMDiffOn ((h.1.2.1 j).comp (by fun_prop : ContDiff ℝ ∞
      fun u : ℝ => ((u, 1) : ℝ × ℝ)).contMDiff.contMDiffOn htop)
  · refine absurd ((shadowVelocity_row (h.1.2.1 j) ht ⟨by norm_num, le_rfl⟩).symm.trans
      (DFunLike.congr_fun h0 (1 : ℝ))) ?_
    have hp := htop t ht
    have hd : HasDerivWithinAt (fun u => Ψ j (u, 1)) (fderivWithin ℝ (Ψ j) bandRect (t, 1) (1, 0))
        (Icc 0 1) t := ((hΨ j).hasFDerivWithinAt hp).comp_hasDerivWithinAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℝ))).hasDerivWithinAt htop
    have h2 : (fderivWithin ℝ (Ψ j) bandRect (t, 1) (1, 0)).2 = 0 :=
      (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (hasFDerivAt_snd.comp_hasDerivWithinAt t hd)
        ((hasDerivWithinAt_const t _ (1 : ℝ)).congr (fun u hu => (hΨ j).snd_apply_top hu)
          ((hΨ j).snd_apply_top ht))
    have e : bandVel (a j) (t, 1) = (fderivWithin ℝ (Ψ j) bandRect (t, 1) (1, 0)).1 •
        bandVel (a' (ρ j)) (Ψ j (t, 1)) := by
      have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) bandRect (t, 1) =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a' (ρ j) ∘ Ψ j) bandRect (t, 1) :=
        mfderivWithin_congr (fun q hq => (hΨa j q hq).symm) (hΨa j _ hp).symm
      rw [mfderivWithin_comp _ ((hpos.1.1.2.1 (ρ j) _ ((hΨ j).mapsTo hp)).mdifferentiableWithinAt
        (by simp)) ((hΨ j).hasFDerivWithinAt hp).differentiableWithinAt.mdifferentiableWithinAt
        (hΨ j).mapsTo (uniqueDiffOn_rect _ hp).uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin]
        at hc
      have key (v : ℝ × ℝ) (hv : v.2 = 0) (A B : Vec3) : v.1 • A + v.2 • B = v.1 • A := by
        rw [hv, zero_smul, add_zero]
      exact (congrArg (fun L : ℝ × ℝ →L[ℝ] Vec3 => L (1, 0)) hc).trans ((band_apply _ _ _).trans
        (key _ h2 _ _))
    rw [e]
    refine smul_ne_zero (fun h1 => ?_) (bandVel_fst_ne_zero hpos (ρ j) ((hΨ j).mapsTo hp))
    have := (hΨ j).injective_fderivWithin _ hp ((Prod.ext h1 h2).trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst this)
  · rw [← h.1.2.2.2.2.1 j (t, 1) (htop t ht), ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  · rw [hy i s hs, hy j t ht] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hno (.inr (ρ i)) (.inr (ρ j)) _
      ((hΨ i).mapsTo (htop s hs)).1 _ ((hΨ j).mapsTo (htop t ht)).1 e)
    obtain rfl := hρ.1 (Sum.inr_injective e₁)
    exact ⟨rfl, congrArg Prod.fst ((hΨ i).injOn (htop s hs) (htop t ht) (Prod.ext e₂
      (((hΨ i).snd_apply_top hs).trans ((hΨ i).snd_apply_top ht).symm)))⟩
  · rw [hx, hy j t ht, ← hper] at e
    exact absurd (congrArg Prod.fst (hno (.inl (σ i)) (.inr (ρ j)) _ (hfr _) _
      ((hΨ j).mapsTo (htop t ht)).1 e.symm)) (by simp)
  · rw [hT']
    refine Eq.trans (congrArg₂ (· ∪ ·) ((iUnion_congr fun i => ?_).trans
      (σ.surjective.iUnion_comp fun i => range fun t => (c' i (t, 0)).1))
      ((iUnion_congr fun j => ?_).trans
        (hρ.2.iUnion_comp fun j => (fun t => (a' j (t, 0)).1) '' Icc 0 1))) ?_
    · have hκ0 : κ i ≠ 0 := by rcases hκ i with h | h <;> simp [h]
      exact (congrArg range (funext (hx i))).trans (((mul_left_surjective₀ hκ0).comp
        (surjective_of_map_add_one (hφ i) (hφ1 i))).range_comp fun t => (c' (σ i) (t, 0)).1)
    · exact (image_congr (hy j)).trans ((image_image (fun t => (a' (ρ j) (t, 0)).1)
        (fun t => (Ψ j (t, 1)).1) _).symm.trans (congrArg _ (image_fst_top (hΨ j))))
    · ext z
      constructor
      · rintro (hz | hz)
        · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
          exact ⟨_, .inl ⟨i, t, 0, by norm_num, rfl⟩, rfl⟩
        · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
          exact ⟨_, .inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num, zero_le_one⟩, rfl⟩), rfl⟩
      · rintro ⟨_, ⟨i, t, s, hs, rfl⟩ | hz, rfl⟩
        · exact .inl (mem_iUnion.2 ⟨i, t, (hpos.2.1 i t s (abs_le.1 hs)).symm⟩)
        · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hz
          exact .inr (mem_iUnion.2 ⟨j, q.1, hq.1, (hpos.2.2.1 j q hq).symm⟩)

end Edges

end Published2.Links.StatedTangle
