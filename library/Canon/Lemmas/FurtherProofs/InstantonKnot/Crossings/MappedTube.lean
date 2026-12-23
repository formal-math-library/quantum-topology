/-
Tubes of links carried by maps that are embeddings about them.
-/
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece

/-!
# Tubes carried by maps

Some of the components of a link, with their solid tori, are carried by every map which is an
injective local diffeomorphism about those solid tori; and tubes are pulled back by such maps.

## Main results

* `FurtherProofs.InstantonKnot.exists_mappedTube`: the image of a tube.
* `FurtherProofs.InstantonKnot.exists_pulledTube`: the pull-back of a tube.
-/

open scoped Manifold ContDiff
open Set Function Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **Tubes are carried along.** -/
theorem exists_mappedTube {k n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) (e : Fin k ↪ Fin n)
    {g : M → Y} (hinj : InjOn g (⋃ i, range (T (e i))))
    (hloc : ∀ i p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (T (e i) p)) :
    ∃ (L' : Link (𝓡 3) Y k) (T' : Tube L'), (∀ i t, L' i t = g (L (e i) t)) ∧
      (∀ i p, T' i p = g (T (e i) p)) ∧
      ∀ {o : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) Y},
        T.PreservesOrientation o → (∀ i p, o.PreservesAt oY g (T (e i) p)) →
          T'.PreservesOrientation oY := by
  have hmem : ∀ i p, T (e i) p ∈ ⋃ i, range (T (e i)) := fun i p => mem_iUnion.2 ⟨i, p, rfl⟩
  have hcore : ∀ i t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (L (e i) t) := fun i t =>
    T.core (e i) t ▸ hloc i _
  let L' : Link (𝓡 3) Y k :=
    { isManifold := inferInstance
      t2Space := inferInstance
      toFun := fun i t => g (L (e i) t)
      contMDiff' := fun i t => (hcore i t).contMDiffAt.comp t (L.contMDiff _ t)
      periodic' := fun i t => congrArg g (L.periodic _ t)
      mfderiv_ne_zero' := fun i t h => by
        rw [show (fun s => g (L (e i) s)) = g ∘ L (e i) from rfl,
          mfderiv_comp t ((hcore i t).mdifferentiableAt (by simp))
            ((L.contMDiff _ t).mdifferentiableAt (by simp))] at h
        refine L.mfderiv_ne_zero _ t (ContinuousLinearMap.ext fun v =>
          ((hcore i t).mfderivToContinuousLinearEquiv (by simp)).injective ?_)
        exact (DFunLike.congr_fun h v).trans (map_zero (mfderiv (𝓡 3) (𝓡 3) g (L (e i) t))).symm
      injective' := fun i j s t h => by
        have h' : g (T (e i) (s, 0)) = g (T (e j) (t, 0)) := by rw [T.core, T.core]; exact h
        obtain ⟨hij, hk⟩ := L.injective
          ((T.core _ _).symm.trans ((hinj (hmem i _) (hmem j _) h').trans (T.core _ _)))
        exact ⟨e.injective hij, hk⟩ }
  let T' : Tube L' :=
    { toFun := fun i p => g (T (e i) p)
      contMDiff' := fun i p => (hloc i p).contMDiffAt.comp p (T.contMDiff _ p)
      periodic' := fun i t w => congrArg g (T.periodic _ t w)
      mfderiv_injective' := fun i p => by
        rw [show (fun x => g (T (e i) x)) = g ∘ T (e i) from rfl,
          mfderiv_comp p ((hloc i p).mdifferentiableAt (by simp))
            ((T.contMDiff _ p).mdifferentiableAt (by simp))]
        exact ((hloc i p).mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (T.mfderiv_injective _ p)
      injective' := fun i j s t w w' h => by
        obtain ⟨hij, hk⟩ := T.injective (hinj (hmem i _) (hmem j _) h)
        exact ⟨e.injective hij, hk⟩
      core' := fun i t => congrArg g (T.core _ t) }
  exact ⟨L', T', fun _ _ => rfl, fun _ _ => rfl, fun hT hor i x =>
    Manifold.Orientation.PreservesAt.comp (f := T (e i)) (g := g) (hor i x) (hT (e i) x)
      ((hloc i x).mdifferentiableAt (by simp))
      (((T.contMDiff_self (e i)) x).mdifferentiableAt (by simp))⟩

omit [T2Space Y] in
/-- **Tubes are pulled back.** -/
theorem exists_pulledTube [T2Space M] {n : ℕ} {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) Y n}
    (T' : Tube L') {U : Set M} (hU : IsOpen U) {g : M → Y} (hinj : InjOn g U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (hL : ∀ i t, L i t ∈ U ∧ g (L i t) = L' i t) (hT' : ∀ i, range (T' i) ⊆ g '' U) :
    ∃ T : Tube L, (∀ i p, T i p ∈ U ∧ g (T i p) = T' i p) ∧
      ∀ {o : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) Y},
        T'.PreservesOrientation oY → (∀ x ∈ U, o.PreservesAt oY g x) →
          T.PreservesOrientation o := by
  rcases isEmpty_or_nonempty (Fin n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩,
      isEmptyElim, fun _ _ => isEmptyElim⟩
  have : Nonempty M := ⟨L i₀ 0⟩
  have hmem : ∀ i p, ∃ x ∈ U, g x = T' i p := fun i p => hT' i ⟨p, rfl⟩
  have hinv : ∀ x ∈ U, invFunOn g U (g x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  obtain ⟨L₁, T, hL₁, hT, hor⟩ := exists_mappedTube T' (Embedding.refl _) (g := invFunOn g U)
    (fun x hx y hy h => by
      obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, q, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨x, hx, hx'⟩ := hmem i p
      obtain ⟨y, hy, hy'⟩ := hmem j q
      simp only [Embedding.refl_apply, ← hx', ← hy', hinv x hx, hinv y hy] at h ⊢
      rw [h])
    fun i p => by
      obtain ⟨x, hx, hx'⟩ := hmem i p
      rw [Embedding.refl_apply, ← hx']
      exact Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hx (hloc x hx)
  refine ⟨T.copy L fun i t => ?_, fun i p => ?_, fun {o oY} hT'o ho i x => ?_⟩
  · rw [hL₁, Embedding.refl_apply, ← (hL i t).2, hinv _ (hL i t).1]
  · obtain ⟨x, hx, hx'⟩ := hmem i p
    rw [Tube.copy_apply, hT, Embedding.refl_apply, ← hx', hinv x hx]
    exact ⟨hx, rfl⟩
  · refine hor hT'o (fun i p => ?_) i x
    obtain ⟨x, hx, hx'⟩ := hmem i p
    rw [Embedding.refl_apply, ← hx']
    refine (ho x hx).of_comp_right ((o.preservesAt_id x).congr_of_eventuallyEq ?_)
      ((Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hx (hloc x hx)).mdifferentiableAt (by simp))
      ((hloc x hx).mdifferentiableAt (by simp))
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hinv y hy).symm

end FurtherProofs.InstantonKnot

end
