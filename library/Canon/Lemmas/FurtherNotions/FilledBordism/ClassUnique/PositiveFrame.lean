import Canon.Lemmas.Bordism.Higher.StructureOrientation
import Canon.Manifold.Orientation

/-!
# Positive frames of an embedded manifold

The structure of a bordism carries tangent vectors to vectors of the fibres.  A manifold embedded in
the bordism is oriented by the bases that go to frames of the classifying pair.  When an embedded
manifold is moved, this can be checked on a part of it for which it is known.

## Main definitions and results

* `FurtherNotions.HasPositiveFrameAt`: at a point a positive basis goes to a frame.
* `FurtherNotions.HasPositiveFrameAt.of_comp`: the moved manifold has positive frames if a part of it
  has.
-/

open Bundle Module Set Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {n r : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {k : Fin n → ℕ}

/-- A linear map is injective if the structure of a bordism carries the images of a basis to
linearly independent vectors. -/
theorem injective_of_mem_graphInf (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k 0)
    {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] (b : Basis ι ℝ V)
    (Λ : V →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ)) {y : TotalInf n 0} {ξ : X} {u : ι → E ξ}
    (hu : LinearIndependent ℝ u)
    (h : ∀ i, ((y, Λ (b i)), (⟨ξ, u i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf) :
    Injective Λ := by
  classical
  refine (injective_iff_map_eq_zero Λ).2 fun v hv => b.repr.map_eq_zero_iff.1 ?_
  ext i
  have e := σ.eq_sum_smul_of_mem_graphInf h h (fun k j => b.repr v k + if k = j then 1 else 0)
    (fun j => ?_) i
  · simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at e
    exact Fintype.linearIndependent_iff.1 hu _ (right_eq_add.1 e) i
  · have hs : ∑ k, b.repr v k • Λ (b k) = 0 := by
      simpa only [map_sum, map_smul, hv] using congrArg Λ (b.sum_repr v)
    simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hs, zero_add]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At the point `x` the structure `G` carries a positive basis of the tangent space, embedded by
`f`, to a frame of the pair. -/
def HasPositiveFrameAt (φ : Q → (orthonormalFrameBundle n E).TotalSpace)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n)) E n 0)) (o : Manifold.Orientation I M)
    (f : M → (Fin r → ℝ) × (Fin n → ℝ)) (x : M) : Prop :=
  ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace I x)) (q : Q),
    b.orientation = o.toFun x ∧ ∀ i, ((Total.toInf ((f x).1, (f x).2, ExtSimplex.vertex 0),
      extendZeroProd r n (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f x (b i))),
        (⟨OrthonormalFrameB.proj (φ q),
          OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ G

variable {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace} {H' : Type}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} {W : Type}
  [TopologicalSpace W] [ChartedSpace H' W] [IsManifold I' ∞ W]

/-- Let `ι` embed `M` with the structure of `σ`, and let `j` and `j'` embed `W` with those of `σ`
and `σ'`.  If `f` moves `M` so that `j` becomes `j'`, up to a diffeomorphism of `W`, then `f` embeds
`M` with the structure of `σ'`, as far as orientations are concerned. -/
theorem HasPositiveFrameAt.of_comp [NeZero n]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (σ σ' : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k 0) {o : Manifold.Orientation I M}
    {oW : Manifold.Orientation I' W} {ι f : M → (Fin r → ℝ) × (Fin n → ℝ)}
    {j j' : W → (Fin r → ℝ) × (Fin n → ℝ)} {e : W → W} {i : W → M} {w : W}
    (hι : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ι (i w))
    (hf : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f (i w))
    (hj' : MDifferentiableAt I' 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j' (e w))
    (hi : MDifferentiableAt I' I i w) (he : MDifferentiableAt I' I' e w)
    (hep : oW.PreservesAt oW e w) (hij : ι ∘ i = j) (hfi : f ∘ i = j' ∘ e)
    (h : HasPositiveFrameAt φ σ.graphInf o ι (i w)) (hw : HasPositiveFrameAt φ σ.graphInf oW j w)
    (hw' : HasPositiveFrameAt φ σ'.graphInf oW j' (e w)) :
    HasPositiveFrameAt φ σ'.graphInf o f (i w) := by
  subst hij
  obtain ⟨b, q, hb, hbq⟩ := h
  obtain ⟨b₁, q₁, hb₁, hbq₁⟩ := hw
  obtain ⟨b', q', hb', hbq'⟩ := hw'
  obtain ⟨A, hA, hAo⟩ := hep
  have hrot : ∀ q q', OrthonormalFrameB.proj (φ q) = OrthonormalFrameB.proj (φ q') →
      ∃ g : Matrix.orthogonalGroup (Fin n) ℝ, (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
        φ q' = g • φ q := by
    intro q q' hq
    obtain ⟨g, hg⟩ := hφ.1.exists_smul_eq ((hφ.2.2.2.1 q).symm.trans (hq.trans (hφ.2.2.2.1 q')))
    exact ⟨g.1, MonoidHom.mem_ker.1 g.2, by rw [← hg, hφ.2.2.2.2 g q]; rfl⟩
  let Λ : TangentSpace I (i w) →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ) := (extendZeroProd r n).comp
    (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ι (i w)).toLinearMap
  let D : TangentSpace I' w →ₗ[ℝ] TangentSpace I (i w) := (mfderiv I' I i w).toLinearMap
  have hD (v : TangentSpace I' w) : extendZeroProd r n
      (mfderiv I' 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (ι ∘ i) w v) = (Λ ∘ₗ D) v := by
    rw [mfderiv_comp w hι hi]
    rfl
  have hbq₁' (a) : ((Total.toInf ((ι (i w)).1, (ι (i w)).2, ExtSimplex.vertex 0),
      (Λ ∘ₗ D) (b₁ a)), (⟨OrthonormalFrameB.proj (φ q₁),
        OrthonormalFrameB.basis (φ q₁) (Fin.cast finrank_euclideanSpace_fin a)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := hD (b₁ a) ▸ hbq₁ a
  have hinj : Injective (Λ ∘ₗ D) := injective_of_mem_graphInf σ b₁ _
    ((OrthonormalFrameB.basis (φ q₁)).orthonormal.linearIndependent.comp _
      (Fin.cast_injective finrank_euclideanSpace_fin)) hbq₁'
  have : FiniteDimensional ℝ (TangentSpace I' w) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : FiniteDimensional ℝ (TangentSpace I (i w)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let B : TangentSpace I' w ≃ₗ[ℝ] TangentSpace I (i w) :=
    LinearMap.linearEquivOfInjective D (fun u v huv => hinj (congrArg Λ huv)) rfl
  have hB : (b₁.map B).orientation = b.orientation :=
    σ.orientation_map_eq_of_mem_graphInf hrot b₁ b B Λ hbq₁' hbq
  refine ⟨(b'.map A.symm).map B, q', ?_, fun a => ?_⟩
  · have hA' : Orientation.map _ A (oW.toFun w) = oW.toFun (e w) :=
      (DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ) (M := TangentSpace I' (e w)))
        _).symm.trans hAo
    rw [Basis.orientation_map, Basis.orientation_map, hb', ← hA', ← hb₁, ← Orientation.map_symm,
      Equiv.symm_apply_apply, ← Basis.orientation_map, hB, hb]
  · have hd (v : TangentSpace I' w) :
        (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f (i w) (B v) : (Fin r → ℝ) × (Fin n → ℝ)) =
          mfderiv I' 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j' (e w) (A v) := by
      rw [hA]
      have h₁ := DFunLike.congr_fun (mfderiv_comp w hf hi) v
      have h₂ := DFunLike.congr_fun (mfderiv_comp w hj' he) v
      exact h₁.symm.trans ((congrArg (fun g => (mfderiv I' 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) g w v :
        (Fin r → ℝ) × (Fin n → ℝ))) hfi).trans h₂)
    have hv : (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f (i w) (((b'.map A.symm).map B) a) :
        (Fin r → ℝ) × (Fin n → ℝ)) =
          mfderiv I' 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j' (e w) (b' a) := by
      rw [Basis.map_apply, Basis.map_apply, hd, LinearEquiv.apply_symm_apply]
    rw [show f (i w) = j' (e w) from congrFun hfi w]
    exact (congrArg (extendZeroProd r n) hv) ▸ hbq' a

end FurtherNotions
