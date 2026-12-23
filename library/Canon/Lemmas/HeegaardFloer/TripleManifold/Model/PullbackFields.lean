/-
Fields of the handlebodies of a triple from fields of two closed three-manifolds.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.ClosedExtension
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.HandlebodySheet
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.SideReading
import Canon.Lemmas.Manifold.LocalFramePull

/-!
# Fields of the handlebodies from fields of the ends

The first handlebody of a Heegaard triple is a part of two closed three-manifolds, its unions with
the second and the third one.  Fields of these manifolds without zeros that agree on it give fields
of the three handlebodies that agree on the surface.  Every field of the one manifold has such a
companion on the other.

## Main definition and results

* `FloerAnalysis.TripleManifold.pullbackFields u v v' F F'`: the fields of the handlebodies.
* `FloerAnalysis.TripleManifold.isSideFamily_pullbackFields`: they agree on the surface.
* `FloerAnalysis.TripleManifold.exists_mpullback_eq`: the companion.
-/

open Set Function Topology VectorField PoleDegree FloerAnalysis.SpinClass
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3

section Union

variable {S V W M : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace V]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] [IsManifold (𝓡 3) ∞ V] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k : S × ℝ → V} {l : S × ℝ → W}
  {oV : Manifold.Orientation (𝓡 3) V} {oW : Manifold.Orientation (𝓡 3) W}
  {o : Manifold.Orientation (𝓡 3) M} {u : V → M} {v : W → M}
  {F : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The pull-back of a continuous field by a local diffeomorphism is continuous. -/
theorem continuous_mpullback (hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u)
    (hF : Continuous fun x => (⟨x, F x⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun y => (⟨y, mpullback (𝓡 3) (𝓡 3) u F y⟩ : TangentBundle (𝓡 3) V) := by
  have : IsManifold (𝓡 3) 1 V := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  exact continuousOn_univ.1 (Manifold.continuousOn_inverse_mfderiv (γ := id)
    (fun y _ => (hu.contMDiff y).of_le (by simp))
    (fun y _ => ⟨(hu y).mfderivToContinuousLinearEquiv (by simp), rfl⟩) continuousOn_id
    (hF.comp hu.contMDiff.continuous).continuousOn)

omit [IsManifold (𝓡 3) ∞ V] [IsManifold (𝓡 3) ∞ M] in
/-- The pull-back of a field without zeros has no zeros. -/
theorem mpullback_ne_zero (hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u) (hF : ∀ x, F x ≠ 0) (y : V) :
    mpullback (𝓡 3) (𝓡 3) u F y ≠ 0 := fun h => hF (u y) (by
  rw [← (hu y).mfderiv_mpullback F, h, map_zero])

/-- The vectors of a field of a union on the common surface of the two handlebodies. -/
theorem exists_mpullback_end (h : IsHandlebodyUnion k l oV oW o u v)
    (hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k)
    (hl : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ l) (p : S) :
    ∃ (Z : TangentSpace 𝓘(ℝ, ℂ) p) (α : ℝ), mpullback (𝓡 3) (𝓡 3) u F (k (p, 0)) =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (p, 0) (Z, α) ∧
      mpullback (𝓡 3) (𝓡 3) v F (l (p, 0)) =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l (p, 0) (Z, -α) := by
  have hu := h.isLocalDiffeomorph_fst
  have hv := h.isLocalDiffeomorph_snd
  obtain ⟨Z, α, h1⟩ : ∃ (Z : TangentSpace 𝓘(ℝ, ℂ) p) (α : ℝ),
      mpullback (𝓡 3) (𝓡 3) u F (k (p, 0)) =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k (p, 0) (Z, α) :=
    ⟨_, _, ((isInvertible_mfderiv_end hk (p, 0)).self_apply_inverse _).symm⟩
  refine ⟨Z, α, h1, ?_⟩
  have h2 : ∀ f : S × ℝ → M, f = u ∘ k →
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 0) (Z, α) = F (f (p, 0)) := by
    rintro _ rfl
    refine (mfderiv_comp_apply (I' := 𝓡 3) (p, (0 : ℝ))
      (hu.contMDiff.mdifferentiable (by simp) (k (p, 0)))
      (hk.contMDiff.mdifferentiable (by simp) (p, 0)) _).trans ?_
    rw [← h1]
    exact (hu _).mfderiv_mpullback _
  have h3 := (mfderiv_comp_apply (I' := 𝓡 3) (p, (0 : ℝ))
    (hv.contMDiff.mdifferentiable (by simp) (backEnd l (p, 0)))
    ((isLocalDiffeomorph_backEnd hl).contMDiff.mdifferentiable (by simp) (p, 0)) (Z, α)).symm.trans
      (h2 (v ∘ backEnd l) (funext fun q => (h.apply_end q.1 q.2).symm))
  have h4 : ∀ t, t = -(0 : ℝ) → mpullback (𝓡 3) (𝓡 3) v F (l (p, t)) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l (p, t) (Z, -α) := by
    rintro _ rfl
    refine Eq.trans ?_ (mfderiv_backEnd hl (p, 0) (Z, α))
    exact ((hv _).mfderivToContinuousLinearEquiv (by simp)).injective
      (((hv _).mfderiv_mpullback _).trans h3.symm)
  exact h4 0 neg_zero.symm

end Union

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  [∀ i, IsManifold (𝓡 3) ∞ (V i)] {k : ∀ i, S × ℝ → V i} {M N : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {u : V 0 → M} {v : V 1 → M} {u' : V 0 → N} {v' : V 2 → N}
  {F : ∀ x : M, TangentSpace (𝓡 3) x} {F' : ∀ x : N, TangentSpace (𝓡 3) x}

/-- The fields of the three handlebodies that are the pull-backs of fields of two manifolds. -/
def pullbackFields (u : V 0 → M) (v : V 1 → M) (v' : V 2 → N) (F : ∀ x : M, TangentSpace (𝓡 3) x)
    (F' : ∀ x : N, TangentSpace (𝓡 3) x) : SideFields V where
  fst _ := mpullback (𝓡 3) (𝓡 3) u F
  snd := mpullback (𝓡 3) (𝓡 3) v F
  trd := mpullback (𝓡 3) (𝓡 3) v' F'

/-- **Fields of two unions with a common handlebody**, equal there, give fields of the three
handlebodies that agree on the surface. -/
theorem isSideFamily_pullbackFields (hM : IsHandlebodyUnion (k 0) (k 1) (oV 0) (oV 1) oM u v)
    (hN : IsHandlebodyUnion (k 0) (k 2) (oV 0) (oV 2) oN u' v')
    (hki : ∀ i, Injective (k i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hF : Continuous fun x => (⟨x, F x⟩ : TangentBundle (𝓡 3) M)) (hF0 : ∀ x, F x ≠ 0)
    (hF' : Continuous fun x => (⟨x, F' x⟩ : TangentBundle (𝓡 3) N)) (hF0' : ∀ x, F' x ≠ 0)
    (h : ∀ y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ,
      mpullback (𝓡 3) (𝓡 3) u F y = mpullback (𝓡 3) (𝓡 3) u' F' y) :
    IsSideFamily k fun _ => pullbackFields u v v' F F' := by
  exact {
    continuousOn_fst :=
      ((continuous_mpullback hM.isLocalDiffeomorph_fst hF).comp continuous_snd).continuousOn
    continuousOn_snd :=
      ((continuous_mpullback hM.isLocalDiffeomorph_snd hF).comp continuous_snd).continuousOn
    continuousOn_trd :=
      ((continuous_mpullback hN.isLocalDiffeomorph_snd hF').comp continuous_snd).continuousOn
    fst_ne_zero := fun _ _ y _ => mpullback_ne_zero hM.isLocalDiffeomorph_fst hF0 y
    snd_ne_zero := fun _ y _ => mpullback_ne_zero hM.isLocalDiffeomorph_snd hF0 y
    trd_ne_zero := fun _ y _ => mpullback_ne_zero hN.isLocalDiffeomorph_snd hF0' y
    exists_snd := fun _ p => exists_mpullback_end hM (hk 0) (hk 1) p
    exists_trd := fun _ p => by
      obtain ⟨Z, α, h1, h2⟩ := exists_mpullback_end (F := F') hN (hk 0) (hk 2) p
      exact ⟨Z, α, (h _ ((mem_compl_image_Ioi_iff (hki 0) p 0).2 le_rfl)).trans h1, h2⟩ }

section Extension

open TriangleSpinClass FloerTheory.NegativeDefinite

variable {V M : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) ∞ V] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A field of a handlebody extends** to a closed three-manifold that contains it. -/
theorem exists_mpullback_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {v : V → M} (hv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ v) (hvi : Injective v) {K : Set V}
    (G : LowerFlow w g) (hG : G.below = v '' K) {F : ∀ y : V, TangentSpace (𝓡 3) y}
    (hF : Continuous fun y => (⟨y, F y⟩ : TangentBundle (𝓡 3) V)) (hF0 : ∀ y, F y ≠ 0) :
    ∃ f : M → ℝ × ℂ, Continuous f ∧ (∀ x, f x ≠ 0) ∧
      ∀ y ∈ K, mpullback (𝓡 3) (𝓡 3) v (fun x => frameVector e x (f x)) y = F y := by
  have hvo : IsOpenEmbedding v := hv.isLocalHomeomorph.isOpenEmbedding_of_injective hvi
  let n₀ : V → ℝ × ℂ := fun y => frameMap he (v y) (mfderiv (𝓡 3) (𝓡 3) v y (F y))
  have hvF : Continuous fun y => (⟨v y, mfderiv (𝓡 3) (𝓡 3) v y (F y)⟩ : TangentBundle (𝓡 3) M) :=
    (hv.contMDiff.continuous_tangentMap (by simp)).comp hF
  have hn₀ : Continuous n₀ := Continuous.comp
    (g := fun z : TangentBundle (𝓡 3) M => frameMap he z.1 z.2)
    (f := fun y => (⟨v y, mfderiv (𝓡 3) (𝓡 3) v y (F y)⟩ : TangentBundle (𝓡 3) M))
    (continuous_frameMap he) hvF
  have hi (y) := ((hv y).mfderivToContinuousLinearEquiv (by simp)).injective
  have h0 (y) : n₀ y ≠ 0 := fun h => hF0 y (hi y ((injective_frameMap he _ (h.trans
    (map_zero _).symm)).trans (map_zero _).symm))
  let N : M → ℝ × ℂ := extend v n₀ 0
  have hN (y) : N (v y) = n₀ y := hvi.extend_apply _ _ y
  have hNc : ContinuousOn N (range v) := by
    rintro _ ⟨y, rfl⟩
    refine (hvo.continuousAt_iff.1 (Continuous.continuousAt ?_)).continuousWithinAt
    exact hn₀.congr fun y => (hN y).symm
  replace hNc := hNc.mono (image_subset_range v K)
  obtain ⟨s, hs, h1⟩ := exists_lift_below G hG (n := fun a => N a)
    (continuousOn_iff_continuous_domRestrict.1 hNc) (by
      rintro ⟨_, y, -, rfl⟩
      exact (hN y).trans_ne (h0 y))
  let T : M → ℂ × ℂ := extend Subtype.val s 0
  have hT (a : v '' K) : T a = s a := Subtype.val_injective.extend_apply _ _ _
  have hTc : ContinuousOn T (v '' K) := continuousOn_iff_continuous_domRestrict.2
    (hs.congr fun a => (hT a).symm)
  obtain ⟨f, -, hf, -, hf0, -, hfK, -⟩ := exists_isSpinor_extension (hG ▸ G.isClosed_below) hNc hTc
    (by
      rintro _ ⟨y, -, rfl⟩
      exact (hN y).trans_ne (h0 y)) fun x hx => by
        have h2 := h1 ⟨x, hx⟩
        rwa [← hT] at h2
  refine ⟨f, hf, hf0, fun y hy => hi y ?_⟩
  refine (ContinuousLinearMap.IsInvertible.self_apply_inverse
    ⟨(hv y).mfderivToContinuousLinearEquiv (by simp), rfl⟩ _).trans ?_
  show frameVector e (v y) (f (v y)) = mfderiv (𝓡 3) (𝓡 3) v y (F y)
  rw [hfK ⟨y, hy, rfl⟩, hN]
  exact (congrArg _ (frameMap_apply he _ _)).trans (frameVector_frameCoord he _ _)

end Extension

end FloerAnalysis.TripleManifold
