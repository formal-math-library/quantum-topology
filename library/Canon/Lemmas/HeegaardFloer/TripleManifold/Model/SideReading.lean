/-
The fields of the handlebodies of a triple, read on the product of the surface and the line.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.SideFields
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Lemmas.Manifold3.HandlebodyUnion

/-!
# Reading the fields of the handlebodies

The ends of the three handlebodies of a Heegaard triple are products of the surface and the line.
We read vector fields of the handlebodies there: those of the first one up to the time zero, and for
the first and the last parameter those of the two others after the time zero, where the time runs
backwards.

## Main definition and results

* `FloerAnalysis.TripleManifold.SideFields.read k φ r q`: the vectors.
* `FloerAnalysis.TripleManifold.IsSideFamily.continuousOn_read`: they are continuous.
* `FloerAnalysis.TripleManifold.IsSideFamily.read_ne_zero`: they are not zero.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

section End

variable {S V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace V]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] {k : S × ℝ → V}

/-- The end of a handlebody, run backwards. -/
def backEnd {S V : Type} (k : S × ℝ → V) (q : S × ℝ) : V := k (q.1, -q.2)

/-- The end run backwards is a local diffeomorphism. -/
theorem isLocalDiffeomorph_backEnd
    (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k) :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (backEnd k) := fun q =>
  (((Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph).isLocalDiffeomorph q).comp (𝓡 3) V
    (hk _)

/-- The differential of the end run backwards. -/
theorem mfderiv_backEnd (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k) (q : S × ℝ)
    (v : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) q) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (backEnd k) q v =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (q.1, -q.2) (v.1, -v.2) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Neg.neg : ℝ → ℝ) q.2 :=
    (hasDerivAt_neg q.2).differentiableAt.mdifferentiableAt
  have h2 := mfderiv_comp (g := k) (f := Prod.map id Neg.neg) q
    (hk.contMDiff.mdifferentiable (by simp) _) ((mdifferentiableAt_id (x := q.1)).prodMap h1)
  rw [mfderiv_prodMap mdifferentiableAt_id h1, mfderiv_id, mfderiv_eq_fderiv] at h2
  have h3 : fderiv ℝ (Neg.neg : ℝ → ℝ) q.2 = -ContinuousLinearMap.id ℝ ℝ :=
    (hasFDerivAt_id q.2).neg.fderiv
  refine (DFunLike.congr_fun h2 v).trans
    (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (q.1, -q.2)) (Prod.ext rfl ?_))
  exact DFunLike.congr_fun h3 v.2

end End

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  {k : ∀ i, S × ℝ → V i}

variable (k) in
open Classical in
/-- The vectors of the fields of the handlebodies on the product of the surface and the line. -/
def SideFields.read (φ : SideFields V) (r : unitInterval) (q : S × ℝ) :
    TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) q :=
  if q.2 ≤ 0 then
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 0) q).inverse (φ.fst r (k 0 q))
  else if r = 0 then
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (backEnd (k 1)) q).inverse (φ.snd (backEnd (k 1) q))
  else (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (backEnd (k 2)) q).inverse (φ.trd (backEnd (k 2) q))

/-- The differentials of the ends are invertible. -/
theorem isInvertible_mfderiv_end {V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] {k : S × ℝ → V}
    (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k) (q : S × ℝ) :
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k q).IsInvertible :=
  ⟨(hk q).mfderivToContinuousLinearEquiv (by simp), rfl⟩

variable [∀ i, IsManifold (𝓡 3) ∞ (V i)] {φ : unitInterval → SideFields V}

namespace IsSideFamily

/-- The vectors of two fields that agree on the surface. -/
private theorem inverse_eq_inverse_backEnd {V W : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] {k : S × ℝ → V} {l : S × ℝ → W}
    (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    (hl : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ l)
    {v : ∀ y : V, TangentSpace (𝓡 3) y} {w : ∀ y : W, TangentSpace (𝓡 3) y} {p : S}
    (h : ∃ (Z : TangentSpace 𝓘(ℝ, ℂ) p) (α : ℝ),
      v (k (p, 0)) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (p, 0) (Z, α) ∧
      w (l (p, 0)) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l (p, 0) (Z, -α)) :
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (p, 0)).inverse (v (k (p, 0))) =
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (backEnd l) (p, 0)).inverse (w (backEnd l (p, 0))) := by
  obtain ⟨Z, α, h1, h2⟩ := h
  have h3 (t : ℝ) (ht : t = 0) : w (l (p, t)) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l (p, t) (Z, -α) := by
    subst ht
    exact h2
  have h4 : w (backEnd l (p, 0)) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (backEnd l) (p, 0) (Z, α) :=
    (h3 _ neg_zero).trans (mfderiv_backEnd hl (p, 0) (Z, α)).symm
  rw [h1, h4]
  exact ((isInvertible_mfderiv_end hk _).inverse_apply_self _).trans
    ((isInvertible_mfderiv_end (isLocalDiffeomorph_backEnd hl) _).inverse_apply_self _).symm

/-- After the time zero the vectors for the parameter zero are those of the second handlebody. -/
theorem read_zero (h : IsSideFamily k φ)
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (s : unitInterval)
    {q : S × ℝ} (hq : 0 ≤ q.2) : (φ s).read k 0 q =
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (backEnd (k 1)) q).inverse
        ((φ s).snd (backEnd (k 1) q)) := by
  rcases hq.eq_or_lt with hq | hq
  · obtain ⟨p, t⟩ := q
    obtain rfl : 0 = t := hq
    rw [SideFields.read, if_pos le_rfl]
    exact inverse_eq_inverse_backEnd (hk 0) (hk 1) (h.exists_snd s p)
  · rw [SideFields.read, if_neg hq.not_ge, if_pos rfl]

/-- After the time zero the vectors for the parameter one are those of the third handlebody. -/
theorem read_one (h : IsSideFamily k φ)
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (s : unitInterval)
    {q : S × ℝ} (hq : 0 ≤ q.2) : (φ s).read k 1 q =
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (backEnd (k 2)) q).inverse
        ((φ s).trd (backEnd (k 2) q)) := by
  rcases hq.eq_or_lt with hq | hq
  · obtain ⟨p, t⟩ := q
    obtain rfl : 0 = t := hq
    rw [SideFields.read, if_pos le_rfl]
    exact inverse_eq_inverse_backEnd (hk 0) (hk 2) (h.exists_trd s p)
  · rw [SideFields.read, if_neg hq.not_ge, if_neg one_ne_zero]

/-- The vectors of a continuous family of fields along the points of an end up to the time zero. -/
private theorem continuousOn_inverse {V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] [IsManifold (𝓡 3) ∞ V] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {k l : S × ℝ → V} (hl : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ l) {P : Type}
    [TopologicalSpace P] {w : P → ∀ y : V, TangentSpace (𝓡 3) y}
    (hw : ContinuousOn (fun q : P × V => (⟨q.2, w q.1 q.2⟩ : TangentBundle (𝓡 3) V))
      (univ ×ˢ (k '' (univ ×ˢ Ioi 0))ᶜ)) {A : Set (P × S × ℝ)}
    (hA : ∀ q ∈ A, l q.2 ∈ (k '' (univ ×ˢ Ioi 0))ᶜ) :
    ContinuousOn (fun q : P × S × ℝ =>
      (⟨q.2, (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l q.2).inverse (w q.1 (l q.2))⟩ :
        TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (S × ℝ))) A := by
  have : IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 1 (S × ℝ) := inferInstance
  refine Manifold.continuousOn_inverse_mfderiv (σ := fun q : P × S × ℝ => w q.1 (l q.2))
    (fun q _ => (hl.contMDiff _).of_le (by simp)) (fun q _ => isInvertible_mfderiv_end hl q.2)
    _root_.continuousOn_snd (hw.comp (_root_.continuousOn_fst.prodMk
      (hl.contMDiff.continuous.comp_continuousOn _root_.continuousOn_snd))
      fun q hq => ⟨trivial, hA q hq⟩)

/-- The vectors are continuous. -/
theorem continuousOn_read [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : IsSideFamily k φ)
    (hki : ∀ i, Injective (k i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) :
    ContinuousOn (fun q : unitInterval × unitInterval × S × ℝ =>
      (⟨q.2.2, (φ q.1).read k q.2.1 q.2.2⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (S × ℝ)))
      {q | 0 < q.2.2.2 → q.2.1 = 0 ∨ q.2.1 = 1} := by
  have ht : Continuous fun q : unitInterval × unitInterval × S × ℝ => q.2.2.2 := by fun_prop
  have hr : Continuous fun q : unitInterval × unitInterval × S × ℝ => q.2.1 := by fun_prop
  have h0 := (continuousOn_inverse (k := k 0) (hk 0) (w := fun s => (φ s.1).fst s.2)
    h.continuousOn_fst
    (A := {q | q.2.2 ≤ 0}) fun q hq => (Manifold3.mem_compl_image_Ioi_iff (hki 0) _ _).2 hq).comp
    (f := fun q : unitInterval × unitInterval × S × ℝ => ((q.1, q.2.1), q.2.2))
    (s := {q | q.2.2.2 ≤ 0}) (by fun_prop) fun q hq => hq
  have h1 := (continuousOn_inverse (k := k 1) (isLocalDiffeomorph_backEnd (hk 1))
    (w := fun s => (φ s).snd) h.continuousOn_snd (A := {q | 0 ≤ q.2.2}) fun q hq =>
      (Manifold3.mem_compl_image_Ioi_iff (hki 1) _ _).2 (neg_nonpos.2 hq)).comp
    (f := fun q : unitInterval × unitInterval × S × ℝ => (q.1, q.2.2))
    (s := {q | 0 ≤ q.2.2.2 ∧ q.2.1 = 0}) (by fun_prop) fun q hq => hq.1
  have h2 := (continuousOn_inverse (k := k 2) (isLocalDiffeomorph_backEnd (hk 2))
    (w := fun s => (φ s).trd) h.continuousOn_trd (A := {q | 0 ≤ q.2.2}) fun q hq =>
      (Manifold3.mem_compl_image_Ioi_iff (hki 2) _ _).2 (neg_nonpos.2 hq)).comp
    (f := fun q : unitInterval × unitInterval × S × ℝ => (q.1, q.2.2))
    (s := {q | 0 ≤ q.2.2.2 ∧ q.2.1 = 1}) (by fun_prop) fun q hq => hq.1
  refine ((ContinuousOn.union_of_isClosed (h0.congr fun q hq => ?_)
    ((h1.congr fun q hq => ?_).union_of_isClosed (h2.congr fun q hq => ?_) ?_ ?_) ?_ ?_)).mono
      fun q hq => ?_
  · exact congrArg (Bundle.TotalSpace.mk q.2.2) (if_pos hq)
  · refine congrArg (Bundle.TotalSpace.mk q.2.2) ?_
    rw [hq.2]
    exact h.read_zero hk q.1 hq.1
  · refine congrArg (Bundle.TotalSpace.mk q.2.2) ?_
    rw [hq.2]
    exact h.read_one hk q.1 hq.1
  · exact (isClosed_le continuous_const ht).inter (isClosed_eq hr continuous_const)
  · exact (isClosed_le continuous_const ht).inter (isClosed_eq hr continuous_const)
  · exact isClosed_le ht continuous_const
  · exact ((isClosed_le continuous_const ht).inter (isClosed_eq hr continuous_const)).union
      ((isClosed_le continuous_const ht).inter (isClosed_eq hr continuous_const))
  · rcases le_or_gt q.2.2.2 0 with h3 | h3
    · exact .inl h3
    · exact .inr ((hq h3).imp (fun h4 => ⟨h3.le, h4⟩) fun h4 => ⟨h3.le, h4⟩)

/-- The vectors are not zero. -/
theorem read_ne_zero (h : IsSideFamily k φ) (hki : ∀ i, Injective (k i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (s r : unitInterval)
    (q : S × ℝ) : (φ s).read k r q ≠ 0 := by
  rw [SideFields.read]
  split_ifs with hq hr
  · exact fun h0 => h.fst_ne_zero s r _ ((Manifold3.mem_compl_image_Ioi_iff (hki 0) _ _).2 hq)
      ((isInvertible_mfderiv_end (hk 0) q).inverse.injective (h0.trans (map_zero _).symm))
  · exact fun h0 => h.snd_ne_zero s _ ((Manifold3.mem_compl_image_Ioi_iff (hki 1) _ _).2 (by
  linarith))
      ((isInvertible_mfderiv_end (isLocalDiffeomorph_backEnd (hk 1)) q).inverse.injective
        (h0.trans (map_zero _).symm))
  · exact fun h0 => h.trd_ne_zero s _ ((Manifold3.mem_compl_image_Ioi_iff (hki 2) _ _).2 (by
  linarith))
      ((isInvertible_mfderiv_end (isLocalDiffeomorph_backEnd (hk 2)) q).inverse.injective
        (h0.trans (map_zero _).symm))

end IsSideFamily

end FloerAnalysis.TripleManifold
