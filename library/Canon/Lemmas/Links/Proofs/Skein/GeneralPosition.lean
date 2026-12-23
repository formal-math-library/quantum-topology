import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.ShadowPosition
import Canon.Published.Skein.GeneralPosition

/-!
# Tangles in general position, in two forms

A tangle over a surface is in general position when its projection is immersed and crosses itself
in transverse double points, away from the boundary. The condition on the double points is written
in the library for a tangle given by framed curves, as `Canon.Skein.Tangle.HasIndependentPairs`,
and for a tangle given by bands, as `Published.Skein.HasTransverseDoublePoints`. Both look at the
underlying curves only, and are equivalent whenever the middle lines of the bands are the curves.

## Main results

* `Published.Links.TangleGeneralPosition.hasIndependentPairs_iff`: the two conditions on the double
  points are equivalent.
* `Published.Links.TangleGeneralPosition.isInGeneralPosition_iff`: bands are in general position
  exactly when the curves are immersed, have independent velocities at double points, and have no
  triple points.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Published.Links.TangleGeneralPosition

open _root_.Skein (coreDomain coreShadow coreVelocity)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The middle lines of the bands `c i` and `a j` are the loops and the arcs of the tangle `T`. -/
structure IsAlong (T : Tangle F) (c : Fin T.numLoops → ℝ × ℝ → F × ℝ)
    (a : Fin T.numArcs → ℝ × ℝ → F × ℝ) : Prop where
  loop : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i (t, 0) = (T.loop i t).proj
  arc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) = (T.arc j t).proj

/-- Every tangle has bands along it, for example those of width zero. -/
theorem isAlong_width_zero (T : Tangle F) :
    IsAlong T (fun i p => (T.loop i p.1).proj) fun j p => (T.arc j p.1).proj :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable {T : Tangle F} {c : Fin T.numLoops → ℝ × ℝ → F × ℝ} {a : Fin T.numArcs → ℝ × ℝ → F × ℝ}

/-- The parameters of the middle lines lie in the unit interval. -/
theorem coreDomain_subset_Icc {n m : ℕ} (k : Fin n ⊕ Fin m) : coreDomain n m k ⊆ Icc 0 1 := by
  cases k
  exacts [Ico_subset_Icc_self, subset_rfl]

/-- The parameters of the middle lines are times of the strands. -/
theorem coreDomain_subset_times {n m : ℕ} (k : Fin n ⊕ Fin m) : coreDomain n m k ⊆ times k := by
  cases k
  exacts [subset_univ _, subset_rfl]

/-- The shadows of the middle lines are those of the strands. -/
theorem IsAlong.coreShadow_eq (h : IsAlong T c a) (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    EqOn (coreShadow c a k) (T.strandProj k) (Icc 0 1) := fun t ht => by
  cases k with
  | inl i => exact congrArg Prod.fst (h.loop i t ht)
  | inr j => exact congrArg Prod.fst (h.arc j t ht)

/-- The velocity of the middle line of a band at an inner time is that of the strand. -/
theorem IsAlong.coreVelocity_eq (h : IsAlong T c a) {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hk : t ∈ innerTimes k) :
    coreVelocity (𝓡∂ 2) c a k t = curveVelocity (𝓡∂ 2) (T.strandProj k) t := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have h1 := mfderivWithin_eq_mfderiv hu
    ((T.contMDiffAt_strandProj hk).mdifferentiableAt (by simp))
  rw [coreVelocity, curveVelocity, mfderivWithin_congr (h.coreShadow_eq k) (h.coreShadow_eq k ht)]
  exact DFunLike.congr_fun h1 (1 : ℝ)

/-- Every point of a strand has a parameter in the domain of the middle lines, with the same
velocity of the shadow. -/
theorem exists_mem_coreDomain (T : Tangle F) {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ times k) : ∃ t' ∈ coreDomain T.numLoops T.numArcs k,
      T.strands k t' = T.strands k t ∧
        (curveVelocity (𝓡∂ 2) (T.strandProj k) t' : EuclideanSpace ℝ (Fin 2)) =
          curveVelocity (𝓡∂ 2) (T.strandProj k) t := by
  cases k with
  | inr j => exact ⟨t, ht, rfl, rfl⟩
  | inl i =>
    have hp : ∀ u, T.strands (.inl i) (u + ⌊t⌋) = T.strands (.inl i) u := fun u =>
      T.isTangle_strands.eq_of_sameTime ⟨rfl, ⌊t⌋, rfl, fun h => by simp at h⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_, ?_⟩
    · rw [← hp, Int.fract_add_floor]
    · have h1 := curveVelocity_comp (γ := T.strandProj (.inl i)) (h := fun u => u + ⌊t⌋)
        (t := Int.fract t) ((T.contMDiffAt_strandProj (mem_univ _)).mdifferentiableAt (by simp))
        (differentiableAt_id.add_const _)
      have h2 : T.strandProj (.inl i) ∘ (fun u => u + ⌊t⌋) = T.strandProj (.inl i) :=
        funext fun u => congrArg (fun p : FramedPoint F => p.proj.1) (hp u)
      rw [h2, show deriv (fun u : ℝ => u + ⌊t⌋) (Int.fract t) = 1 by simp, one_smul] at h1
      exact h1.trans (congrArg (fun r => (curveVelocity (𝓡∂ 2) (T.strandProj (.inl i)) r :
        EuclideanSpace ℝ (Fin 2))) (Int.fract_add_floor t))

/-- Each point of a tangle has only one parameter in the domain of the middle lines. -/
theorem eq_of_proj_eq (T : Tangle F) {k l : Fin T.numLoops ⊕ Fin T.numArcs} {s t : ℝ}
    (hs : s ∈ coreDomain T.numLoops T.numArcs k) (ht : t ∈ coreDomain T.numLoops T.numArcs l)
    (he : (T.strands k s).proj = (T.strands l t).proj) : (k, s) = (l, t) := by
  obtain ⟨rfl, m, rfl, hm⟩ := T.isTangle_strands.sameTime_of_proj_eq
    (coreDomain_subset_times k hs) (coreDomain_subset_times l ht) he
  refine congrArg (Prod.mk k) ?_
  cases k with
  | inr j => simp [hm rfl]
  | inl i =>
    have h := Int.fract_eq_self.2 ht
    rw [Int.fract_add_intCast] at h
    exact (Int.fract_eq_self.2 hs).symm.trans h

/-- **`Canon.Skein.Tangle.HasIndependentPairs` is `Published.Skein.HasTransverseDoublePoints`**,
for every tangle and all bands along it: different points of the tangle over the same point of the
surface lie over the interior, with independent velocities of the projections, exactly when this
holds for the middle lines of the bands. This is the condition on the double points in
`Published.Skein.IsInGeneralPosition`. -/
theorem hasIndependentPairs_iff (h : IsAlong T c a) :
    T.HasIndependentPairs ↔ Published.Skein.HasTransverseDoublePoints (𝓡∂ 2) c a := by
  have hint : ∀ {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}, t ∈ times k →
      T.strandProj k t ∉ (𝓡∂ 2).boundary F → t ∈ innerTimes k := fun ht hb =>
    T.isTangle_strands.mem_innerTimes ht
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)
  constructor
  · intro hT k l s hs t ht hne he
    have hs' := coreDomain_subset_Icc k hs
    have ht' := coreDomain_subset_Icc l ht
    rw [h.coreShadow_eq k hs', h.coreShadow_eq l ht'] at he
    obtain ⟨h1, h2⟩ := hT k l s (coreDomain_subset_times k hs) t (coreDomain_subset_times l ht)
      (fun hp => hne (eq_of_proj_eq T hs ht hp)) he
    have h1' := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 h1
    rw [h.coreShadow_eq k hs', h.coreVelocity_eq hs' (hint (coreDomain_subset_times k hs) h1'),
      h.coreVelocity_eq ht' (hint (coreDomain_subset_times l ht) (he ▸ h1'))]
    exact ⟨h1', h2⟩
  · intro hT k l s hs t ht hne he
    obtain ⟨s', hs', es, vs⟩ := exists_mem_coreDomain T hs
    obtain ⟨t', ht', et, vt⟩ := exists_mem_coreDomain T ht
    have hs1 := coreDomain_subset_Icc k hs'
    have ht1 := coreDomain_subset_Icc l ht'
    have es' : T.strandProj k s' = T.strandProj k s :=
      congrArg (fun p : FramedPoint F => p.proj.1) es
    have et' : T.strandProj l t' = T.strandProj l t :=
      congrArg (fun p : FramedPoint F => p.proj.1) et
    have hst : (k, s') ≠ (l, t') := fun e => hne <| by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact congrArg (·.proj) (es.symm.trans et)
    obtain ⟨h1, h2⟩ := hT k l s' hs' t' ht' hst
      ((h.coreShadow_eq k hs1).trans ((es'.trans (he.trans et'.symm)).trans
        (h.coreShadow_eq l ht1).symm))
    rw [h.coreShadow_eq k hs1] at h1
    have h1' : T.strandProj l t' ∉ (𝓡∂ 2).boundary F := et' ▸ he ▸ es' ▸ h1
    rw [h.coreVelocity_eq hs1 (hint (coreDomain_subset_times k hs') h1),
      h.coreVelocity_eq ht1 (hint (coreDomain_subset_times l ht') h1'), vs, vt] at h2
    exact ⟨((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 (es' ▸ h1), h2⟩

/-- The shadow of a tangle is immersed exactly when the velocities of the middle lines of bands
along it do not vanish. -/
theorem hasImmersedShadow_iff (h : IsAlong T c a) : T.HasImmersedShadow ↔
    ∀ k, ∀ t ∈ coreDomain T.numLoops T.numArcs k, coreVelocity (𝓡∂ 2) c a k t ≠ 0 := by
  have harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      coreVelocity (𝓡∂ 2) c a (.inr j) t = shadowVelocity (fun u => (T.arc j u).proj.1) t :=
    fun j t ht => by
    rw [coreVelocity, mfderivWithin_congr (h.coreShadow_eq _) (h.coreShadow_eq _ ht)]
    rfl
  constructor
  · rintro hT (i | j) t ht
    · rw [h.coreVelocity_eq (coreDomain_subset_Icc _ ht) (mem_univ _)]
      exact hT.loop i t
    · rw [harc j t ht]
      exact hT.arc j t ht
  · refine fun hT => ⟨fun i t => ?_, fun j t ht => harc j t ht ▸ hT (.inr j) t ht⟩
    obtain ⟨t', ht', -, vt⟩ := exists_mem_coreDomain T (k := .inl i) (mem_univ t)
    have h1 := hT _ t' ht'
    rw [h.coreVelocity_eq (coreDomain_subset_Icc _ ht') (mem_univ _), vt] at h1
    exact h1

/-- **General position**: bands along the tangle `T` are in general position, in the sense of
`Published.Skein.IsInGeneralPosition`, exactly when the shadow of `T` is immersed, its double
points are transverse in the sense of `Canon.Skein.Tangle.HasIndependentPairs`, and no three
different points of `T` lie over one point of the surface. -/
theorem isInGeneralPosition_iff (h : IsAlong T c a) :
    Published.Skein.IsInGeneralPosition (𝓡∂ 2) c a ↔
      T.HasImmersedShadow ∧ T.HasIndependentPairs ∧
        ∀ x ∈ T.image, ∀ y ∈ T.image, ∀ z ∈ T.image, x.1 = y.1 → x.1 = z.1 →
          x = y ∨ x = z ∨ y = z := by
  rw [hasImmersedShadow_iff h, hasIndependentPairs_iff h]
  have hs : ∀ {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ},
      t ∈ coreDomain T.numLoops T.numArcs k → coreShadow c a k t = (T.strands k t).proj.1 :=
    fun ht => h.coreShadow_eq _ (coreDomain_subset_Icc _ ht)
  refine ⟨fun hT => ⟨hT.immersion, hT.transverse, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
  · have hi : ∀ x ∈ T.image, ∃ k, ∃ t ∈ coreDomain T.numLoops T.numArcs k,
        (T.strands k t).proj = x := fun x hx => by
      obtain ⟨k, t, ht, rfl⟩ := T.mem_image_iff_strands.1 hx
      obtain ⟨t', ht', e, -⟩ := exists_mem_coreDomain T ht
      exact ⟨k, t', ht', congrArg (·.proj) e⟩
    intro x hx y hy z hz hxy hxz
    obtain ⟨k, r, hr, rfl⟩ := hi x hx
    obtain ⟨l, s, hs', rfl⟩ := hi y hy
    obtain ⟨m, t, ht, rfl⟩ := hi z hz
    refine (hT.double k l m r hr s hs' t ht ((hs hr).trans (hxy.trans (hs hs').symm))
      ((hs hr).trans (hxz.trans (hs ht).symm))).imp ?_ (Or.imp ?_ ?_) <;>
    · intro e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      rfl
  · intro k l m r hr s hs' t ht hxy hxz
    have hm : ∀ {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ},
        t ∈ coreDomain T.numLoops T.numArcs k → (T.strands k t).proj ∈ T.image := fun ht =>
      T.mem_image_iff_strands.2 ⟨_, _, coreDomain_subset_times _ ht, rfl⟩
    rw [hs hr, hs hs'] at hxy
    rw [hs hr, hs ht] at hxz
    exact (h3 _ (hm hr) _ (hm hs') _ (hm ht) hxy hxz).imp (eq_of_proj_eq T hr hs')
      (Or.imp (eq_of_proj_eq T hr ht) (eq_of_proj_eq T hs' ht))

end Published.Links.TangleGeneralPosition
