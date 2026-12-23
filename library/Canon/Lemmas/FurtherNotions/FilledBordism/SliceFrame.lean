import Canon.Lemmas.FurtherNotions.FilledBordism.Slab

/-!
# The frames of a slab along a slice

## Main result

* `FurtherNotions.IsSlab.exists_frame_slice`: along a slice of a slab the downward unit vector followed
  by the image of a positive basis of the manifold is a frame.
-/

open Bundle Module Set HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {φ : P → OrthonormalFrameB 4 E} {G : Set (GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0)}
  {o : Manifold.Orientation (𝓡∂ 3) N} {r : ℕ} {u : N → Fin r → ℝ} {a b c : ℝ}

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- The differential of the embedding of a slice. -/
theorem mfderiv_slice (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Fin r → ℝ) ∞ u) (y : Fin 4 → ℝ) (x : N)
    (w : TangentSpace (𝓡∂ 3) x) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (fun x => (u x, y)) x w =
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin r → ℝ) u x w, (0 : Fin 4 → ℝ)) := by
  have h1 := (hu.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h2 := hasMFDerivAt_const (I := 𝓡∂ 3) (I' := 𝓘(ℝ, Fin 4 → ℝ)) y x
  exact congrArg (fun A => A w) (HasMFDerivAt.mfderiv (I := 𝓡∂ 3)
    (I' := 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))) ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩)

/-- Along a slice of a slab the downward unit vector followed by the image of a positive basis of
the manifold is a frame. -/
theorem IsSlab.exists_frame_slice (h : IsSlab (n := 3) φ G o u a b) (hc : c ∈ Ioo a b) (x : N) :
    ∃ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x),
      e.orientation = o.toFun x ∧ ∃ q : P, ∀ i,
        ((Total.toInf (u x, Pi.single 3 c, ExtSimplex.vertex 0),
          (Fin.cons (0, Pi.single 3 (-1)) fun k => extendZeroProd r 4
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))
              (fun x => (u x, (Pi.single 3 c : Fin 4 → ℝ))) x
                (e (Fin.cast finrank_euclideanSpace_fin.symm k))) : Fin 4 → _) i),
          (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ G := by
  obtain ⟨e, he, q, hq⟩ := h.exists_frame_cons hc x
  refine ⟨e.reindex (finCongr finrank_euclideanSpace_fin.symm), he, q, fun i => ?_⟩
  refine (congrArg (fun v : Fin 4 → (ℕ → ℝ) × (Fin 4 → ℝ) =>
    ((Total.toInf (u x, Pi.single 3 c, ExtSimplex.vertex 0), v i),
      (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ G)
    (congrArg (Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin 4 → ℝ)) (0, Pi.single 3 (-1)))
      (funext fun k => ?_))).mp (hq i)
  refine Eq.trans ?_ (congrArg (extendZeroProd r 4) (mfderiv_slice h.contMDiff _ x _)).symm
  exact congrArg (fun w => (extendZero r (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin r → ℝ) u x w),
    (0 : Fin 4 → ℝ))) (Basis.reindex_apply e (finCongr finrank_euclideanSpace_fin.symm)
      (Fin.cast finrank_euclideanSpace_fin.symm k)).symm

end FurtherNotions
