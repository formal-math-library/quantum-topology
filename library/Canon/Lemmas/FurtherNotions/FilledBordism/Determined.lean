import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SignatureUniqueCorners
import Canon.Lemmas.FurtherNotions.FilledBordism.FrameRotation
import Canon.FurtherNotions.FilledBordism

/-!
# The manifolds of a filled cobordism are determined by its cell

A cell of the bordisms with coloured boundary determines its slices, its coloured boundary and the
4-manifold between two slices, with their orientations.

## Main results

* `FurtherNotions.IsFace.exists_diffeomorph`, `FurtherNotions.IsWhole.exists_diffeomorph`: two manifolds
  that are the same face, or the same whole, of a cell are diffeomorphic, by a diffeomorphism that
  keeps the orientation and commutes with the embeddings.
* `FurtherNotions.IsFace.orientation_eq_of_slice`, `FurtherNotions.IsFace.orientation_eq_of_wall`: an
  embedding as a slice, or as the coloured boundary, determines the orientation.
* `FurtherNotions.FilledSurface.filling_equiv`: the cell of a filled surface determines the filling.
* `FurtherNotions.FilledCobordism.bordism_equiv`, `FurtherNotions.FilledCobordism.signature_eq`: the cell of
  a filled cobordism determines the bordism and the signature.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- Filling up with zeros is injective. -/
theorem extend_injective {r : ℕ} : Function.Injective (extend (r := r)) :=
  extendZeroProd_injective r 4

section Derivative

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : ℕ}
  {j : M → (Fin r → ℝ) × (Fin 4 → ℝ)} {x : M}

/-- A coordinate of the differential of a map to `ℝ^r × ℝ⁴` is the differential of the
coordinate. -/
theorem apply_extend_mfderiv (f : Ambient →ₗ[ℝ] ℝ)
    (hj : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x) (v : TangentSpace I x) :
    f (extend (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v)) =
      mfderiv I 𝓘(ℝ, ℝ) (fun y => f (extend (j y))) x v := by
  let ℓ : ((Fin r → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (f.comp (extendZeroProd r 4))
  exact (DFunLike.congr_fun ((ℓ.hasMFDerivAt (x := j x)).comp x hj.hasMFDerivAt).mfderiv v).symm

variable {V' H' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ V' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {r' : ℕ}
  {j' : M' → (Fin r' → ℝ) × (Fin 4 → ℝ)} {e : M → M'}

/-- If a map commutes with two maps to `ℝ^∞ × ℝ⁴`, so does its differential. -/
theorem extend_mfderiv_comp (hj : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x)
    (hj' : MDifferentiableAt I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' (e x))
    (he : MDifferentiableAt I I' e x) (h : ∀ x, extend (j' (e x)) = extend (j x))
    (v : TangentSpace I x) :
    extend (mfderiv I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' (e x) (mfderiv I I' e x v)) =
      extend (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v) := by
  have key : ∀ f : Ambient →ₗ[ℝ] ℝ,
      f (extend (mfderiv I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' (e x) (mfderiv I I' e x v))) =
        f (extend (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v)) := fun f => by
    rw [← mfderiv_comp_apply x hj' he, apply_extend_mfderiv f hj,
      apply_extend_mfderiv f (hj'.comp x he)]
    exact congrArg (fun g : M → ℝ => mfderiv I 𝓘(ℝ, ℝ) g x v) (funext fun y => congrArg f (h y))
  exact Prod.ext (funext fun i => key ((LinearMap.proj i).comp (LinearMap.fst ℝ _ _)))
    (funext fun i => key ((LinearMap.proj i).comp (LinearMap.snd ℝ _ _)))

/-- Two compact manifolds that are embedded in `ℝ^∞ × ℝ⁴` with the same image are diffeomorphic, by
a diffeomorphism that commutes with the embeddings. -/
theorem exists_diffeomorph_of_range_extend_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    [IsManifold I ∞ M] [CompactSpace M] [IsManifold I' ∞ M'] [CompactSpace M']
    (hj : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x))
    (hj' : ContMDiff I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) ∞ j') (hinj' : Function.Injective j')
    (hd' : ∀ x, Function.Injective (mfderiv I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' x))
    (hrange : (range fun x => extend (j x)) = range fun x => extend (j' x)) :
    ∃ e : M ≃ₘ^∞⟮I, I'⟯ M', ∀ x, extend (j' (e x)) = extend (j x) := by
  let t : Ambient → TotalInf 4 0 := fun y => (y.1, y.2, ExtSimplex.vertex 0)
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0) hj hinj hd hj' hinj'
    hd' ((range_comp t _).trans ((congrArg (image t) hrange).trans (range_comp t _).symm))
  exact ⟨e, fun x => congrArg (fun y : TotalInf 4 0 => (y.1, y.2.1)) (he x)⟩

end Derivative

section Constant

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {o : Manifold.Orientation (𝓡∂ 3) N} {r : ℕ}
  {j : N → (Fin r → ℝ) × (Fin 4 → ℝ)} {A : Set Ambient} {f : Ambient →ₗ[ℝ] ℝ}

/-- The coordinate that is constant on a face vanishes on its tangent vectors. -/
theorem IsFace.apply_mfderiv_eq_zero {F : Set (Ambient × (Fin 4 → Ambient))} {g : Ambient → ℝ}
    (h : IsFace F A g o j) {a : ℝ} (ha : ∀ y ∈ A ∩ Prod.fst '' F, f y = a) (x : N)
    (v : TangentSpace (𝓡∂ 3) x) :
    f (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v)) = 0 := by
  rw [apply_extend_mfderiv f (h.1.mdifferentiableAt (by simp)),
    show (fun y => f (extend (j y))) = fun _ => a from funext fun x => ha _ (h.2.2.1 ▸ ⟨x, rfl⟩),
    mfderiv_const]
  rfl

end Constant

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {K : Fin 1 → SimplexCategory} {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {s t : ℝ}

/-- The last coordinate is constant on a slice of an object. -/
theorem exists_coord_eq (c : ((filledBord E).obj (1 : ℕ)).Obj) (t : ℝ) :
    ∃ a, ∀ w ∈ positiveFrames hφ c t t, w.1.2 3 = a :=
  ⟨_, fun _ hw => hw.1.2.antisymm hw.1.1⟩

variable {hφ}

/-- Two positive frames of a cell at one point differ by a rotation. -/
theorem exists_rotation_of_mem_positiveFrames {y : Ambient} {v v' : Fin 4 → Ambient}
    (h : (y, v) ∈ positiveFrames hφ c s t) (h' : (y, v') ∈ positiveFrames hφ c s t) :
    LinearIndependent ℝ v ∧ ∃ g : Matrix (Fin 4) (Fin 4) ℝ, g.det = 1 ∧
      ∀ i, v' i = ∑ j, g i j • v j := by
  obtain ⟨-, q, hq⟩ := h
  obtain ⟨-, q', hq'⟩ := h'
  exact exists_rotation_of_mem_graph hφ _ 0 hq hq'

section Frames

variable {V H V' H' M M' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ V' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {r r' : ℕ}
  {j : M → (Fin r → ℝ) × (Fin 4 → ℝ)} {j' : M' → (Fin r' → ℝ) × (Fin 4 → ℝ)} {e : M → M'}
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {x : M}

/-- A linear map that sends a basis to a positive frame of a cell is injective. -/
theorem injective_of_mem_positiveFrames {T : Type*} [AddCommGroup T] [Module ℝ T]
    {Λ : T →ₗ[ℝ] Ambient} {b : Basis (Fin 4) ℝ T} {y : Ambient}
    (h : (y, Λ ∘ b) ∈ positiveFrames hφ c s t) : Function.Injective Λ :=
  LinearMap.injective_of_linearIndependent b.span_eq (exists_rotation_of_mem_positiveFrames h h).1

/-- A map that sends a basis at a point to a positive frame of a cell is an immersion there. -/
theorem injective_mfderiv_of_mem_positiveFrames
    (hF : ∃ (b : Basis (Fin (finrank ℝ V)) ℝ (TangentSpace I x)) (h : finrank ℝ V = 4),
      b.orientation = o.toFun x ∧ (extend (j x), fun i => extend
        (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x (b (Fin.cast h.symm i)))) ∈
          positiveFrames hφ c s t) :
    Function.Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x) := by
  obtain ⟨b, hV, -, hF⟩ := hF
  let Λ : TangentSpace I x →ₗ[ℝ] Ambient := (extendZeroProd r 4).comp
    (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x).toLinearMap
  have hΛ : Λ ∘ b.reindex (finCongr hV) = fun i => extend
      (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x (b (Fin.cast hV.symm i))) :=
    funext fun i => congrArg Λ (b.reindex_apply _ i)
  exact .of_comp (f := extendZeroProd r 4) (injective_of_mem_positiveFrames (Λ := Λ)
    (b := b.reindex (finCongr hV)) (hΛ ▸ hF))

/-- A map that commutes with the maps to `ℝ^∞ × ℝ⁴` keeps the orientation at a point where positive
bases are positive frames of one cell. -/
theorem preservesAt_of_mem_positiveFrames
    (hj : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x)
    (hj' : MDifferentiableAt I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' (e x))
    (he : MDifferentiableAt I I' e x) (h : ∀ x, extend (j' (e x)) = extend (j x))
    (hF : ∃ (b : Basis (Fin (finrank ℝ V)) ℝ (TangentSpace I x)) (h : finrank ℝ V = 4),
      b.orientation = o.toFun x ∧ (extend (j x), fun i => extend
        (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x (b (Fin.cast h.symm i)))) ∈
          positiveFrames hφ c s t)
    (hF' : ∃ (b : Basis (Fin (finrank ℝ V')) ℝ (TangentSpace I' (e x))) (h : finrank ℝ V' = 4),
      b.orientation = o'.toFun (e x) ∧ (extend (j' (e x)), fun i => extend
        (mfderiv I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' (e x) (b (Fin.cast h.symm i)))) ∈
          positiveFrames hφ c s t) : o.PreservesAt o' e x := by
  obtain ⟨b, hV, hb, hF⟩ := hF
  obtain ⟨b', hV', hb', hF'⟩ := hF'
  let Λ : TangentSpace I x →ₗ[ℝ] Ambient := (extendZeroProd r 4).comp
    (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x).toLinearMap
  let Λ' : TangentSpace I' (e x) →ₗ[ℝ] Ambient := (extendZeroProd r' 4).comp
    (mfderiv I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' (e x)).toLinearMap
  have hb₄ : (extend (j x), Λ ∘ b.reindex (finCongr hV)) ∈ positiveFrames hφ c s t := by
    convert hF using 2
    exact funext fun i => congrArg Λ (b.reindex_apply _ i)
  have hb₄' : (extend (j x), Λ' ∘ b'.reindex (finCongr hV')) ∈ positiveFrames hφ c s t := by
    convert hF' using 2
    · exact (h x).symm
    · exact funext fun i => congrArg Λ' (b'.reindex_apply _ i)
  have hΛ' := injective_of_mem_positiveFrames hb₄'
  have hB : ∀ v, Λ' (mfderiv I I' e x v) = Λ v := extend_mfderiv_comp hj hj' he h
  have : FiniteDimensional ℝ V := finite_of_finrank_pos (hV ▸ four_pos)
  have : FiniteDimensional ℝ V' := finite_of_finrank_pos (hV' ▸ four_pos)
  have hinj : Function.Injective (mfderiv I I' e x) := fun v w hvw =>
    injective_of_mem_positiveFrames hb₄ ((hB v).symm.trans ((congrArg Λ' hvw).trans (hB w)))
  let A : V ≃ₗ[ℝ] V' := LinearEquiv.ofInjectiveOfFinrankEq
    (mfderiv I I' e x : V →L[ℝ] V').toLinearMap hinj (hV.trans hV'.symm)
  obtain ⟨-, g, hg, hgv⟩ := exists_rotation_of_mem_positiveFrames hb₄ hb₄'
  let B : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (e x) := A
  have key := orientation_eq_of_sum_smul (b := (b.map B).reindex (finCongr hV))
    (b' := b'.reindex (finCongr hV')) (hg ▸ one_pos) fun i => hΛ' (by
      rw [map_sum]
      refine (hgv i).trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_smul, Basis.reindex_apply, Basis.map_apply]
      exact congrArg (g i k • ·) ((congrArg Λ (b.reindex_apply _ k)).trans (hB _).symm))
  have h1 : Orientation.reindex ℝ (TangentSpace I' (e x)) (finCongr (hV.trans hV'.symm))
      (b.map B).orientation = b'.orientation := by
    refine (Orientation.reindex ℝ (TangentSpace I' (e x)) (finCongr hV')).injective ?_
    rw [← Basis.orientation_reindex, ← Basis.orientation_reindex, ← Basis.orientation_reindex,
      ← key]
    exact congrArg Basis.orientation (DFunLike.ext _ _ fun i => by
      rw [Basis.reindex_apply, Basis.reindex_apply, Basis.reindex_apply]
      rfl)
  refine ⟨B, fun _ => rfl, ?_⟩
  rw [← hb, ← hb', ← Basis.orientation_map]
  exact h1

end Frames

section Face

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {o : Manifold.Orientation (𝓡∂ 3) N} {r : ℕ}
  {j : N → (Fin r → ℝ) × (Fin 4 → ℝ)} {N' : Type} [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace 3) N'] [IsManifold (𝓡∂ 3) ∞ N']
  {o' : Manifold.Orientation (𝓡∂ 3) N'} {r' : ℕ} {j' : N' → (Fin r' → ℝ) × (Fin 4 → ℝ)}
  {A : Set Ambient} {f : Ambient →ₗ[ℝ] ℝ}

/-- Two faces with one tangent space at a common point have the same orientation there. -/
theorem IsFace.map_orientation (h : IsFace (positiveFrames hφ c s t) A f o j)
    (h' : IsFace (positiveFrames hφ c s t) A f o' j') {x : N} {x' : N'}
    (hx : extend (j' x') = extend (j x))
    (B : TangentSpace (𝓡∂ 3) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x')
    (hB : ∀ v, extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' x' (B v)) =
      extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v))
    (hf : ∀ v, f (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v)) = 0) :
    Orientation.map _ B (o.toFun x) = o'.toFun x' := by
  obtain ⟨b, ν, hb, hν, hF⟩ := h.2.2.2 x
  obtain ⟨b', ν', hb', hν', hF'⟩ := h'.2.2.2 x'
  rw [hx] at hF'
  obtain ⟨hli, g, hg, hgv⟩ := exists_rotation_of_mem_positiveFrames hF hF'
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3 := finCongr finrank_euclideanSpace_fin
  let Λ : TangentSpace (𝓡∂ 3) x' →ₗ[ℝ] Ambient := (extendZeroProd r' 4).comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' x').toLinearMap
  have hΛ : ∀ v, Λ (B v) = extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v) := hB
  have h1 : (fun i => Λ (((b.map B).reindex e) i)) = fun i => extend
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i))) := funext fun i => by
    rw [Basis.reindex_apply, Basis.map_apply, hΛ]
    rfl
  have h2 : (fun i => Λ ((b'.reindex e) i)) = fun i => extend
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) j' x'
        (b' (Fin.cast finrank_euclideanSpace_fin.symm i))) := funext fun i => by
    rw [Basis.reindex_apply]
    rfl
  have key := orientation_eq_of_cons (b := (b.map B).reindex e) (b' := b'.reindex e) (Λ := Λ)
    (f := f) (fun v => by
      rw [← B.apply_symm_apply v, hΛ]
      exact hf _) hν hν' (by rw [h1]; exact hli) (hg ▸ one_pos) (by rw [h1, h2]; exact hgv)
  rw [Basis.orientation_reindex, Basis.orientation_reindex] at key
  rw [← hb, ← hb', ← Basis.orientation_map]
  exact (Orientation.reindex ℝ (TangentSpace (𝓡∂ 3) x') e).injective key

/-- A face is immersed. -/
theorem IsFace.injective_mfderiv {g : Ambient → ℝ} (h : IsFace (positiveFrames hφ c s t) A g o j)
    (x : N) :
    Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x) := by
  obtain ⟨b, ν, -, -, hF⟩ := h.2.2.2 x
  let Λ := (extendZeroProd r 4).comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x).toLinearMap
  have h1 : Λ ∘ b.reindex (finCongr finrank_euclideanSpace_fin) =
      (Fin.cons ν fun i => extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i))) : Fin 4 → Ambient) ∘ Fin.succ :=
    funext fun i => congrArg Λ (b.reindex_apply _ i)
  exact .of_comp (f := extendZeroProd r 4) (LinearMap.injective_of_linearIndependent (f := Λ)
    (b.reindex (finCongr finrank_euclideanSpace_fin)).span_eq
      (h1 ▸ (exists_rotation_of_mem_positiveFrames hF hF).1.comp _ (Fin.succ_injective 3)))

/-- Two compact manifolds that are the same face of a cell are diffeomorphic, by a diffeomorphism
that keeps the orientation and commutes with the embeddings. -/
theorem IsFace.exists_diffeomorph [CompactSpace N] [CompactSpace N']
    (h : IsFace (positiveFrames hφ c s t) A f o j)
    (h' : IsFace (positiveFrames hφ c s t) A f o' j') {a : ℝ}
    (ha : ∀ y ∈ A ∩ Prod.fst '' positiveFrames hφ c s t, f y = a) :
    ∃ e : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N', o.Preserves o' e ∧ ∀ x, extend (j' (e x)) = extend (j x) := by
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_extend_eq h.1 h.2.1 h.injective_mfderiv h'.1
    h'.2.1 h'.injective_mfderiv (h.2.2.1.trans h'.2.2.1.symm)
  refine ⟨e, (Manifold.Orientation.preserves_iff _ _ _).2 fun x => ?_, he⟩
  refine ⟨(e.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv, fun _ => rfl, ?_⟩
  exact h.map_orientation h' (he x) _ (extend_mfderiv_comp (h.1.mdifferentiableAt (by simp))
    (h'.1.mdifferentiableAt (by simp)) (e.mdifferentiable (by simp) x) he)
    (h.apply_mfderiv_eq_zero ha x)

/-- An embedding as a face of a cell determines the orientation. -/
theorem IsFace.orientation_eq {o' : Manifold.Orientation (𝓡∂ 3) N}
    (h : IsFace (positiveFrames hφ c s t) A f o j) (h' : IsFace (positiveFrames hφ c s t) A f o' j)
    {a : ℝ}
    (ha : ∀ y ∈ A ∩ Prod.fst '' positiveFrames hφ c s t, f y = a) : o = o' :=
  Manifold.Orientation.ext fun x => (DFunLike.congr_fun (Orientation.map_refl _) _).symm.trans
    (h.map_orientation h' rfl (.refl ℝ _) (fun _ => rfl) (h.apply_mfderiv_eq_zero ha x))

end Face

section Orientation

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {o o' : Manifold.Orientation (𝓡∂ 3) N} {r : ℕ}
  {j : N → (Fin r → ℝ) × (Fin 4 → ℝ)} {A : Set Ambient}

/-- An embedding as the slice of an object determines the orientation. -/
theorem IsFace.orientation_eq_of_slice {c : ((filledBord E).obj (1 : ℕ)).Obj}
    (h : IsFace (positiveFrames hφ c t t) A (fun v => v.2 3) o j)
    (h' : IsFace (positiveFrames hφ c t t) A (fun v => v.2 3) o' j) : o = o' := by
  obtain ⟨a, ha⟩ := exists_coord_eq hφ c t
  refine IsFace.orientation_eq (f := (LinearMap.proj 3).comp (LinearMap.snd ℝ _ _)) h h'
    (a := a) ?_
  rintro _ ⟨-, w, hw, rfl⟩
  exact ha w hw

/-- An embedding as the coloured boundary of a bordism determines the orientation. -/
theorem IsFace.orientation_eq_of_wall
    (h : IsFace (positiveFrames hφ c s t) {y | y.1 0 = 0} (fun v => v.1 0) o j)
    (h' : IsFace (positiveFrames hφ c s t) {y | y.1 0 = 0} (fun v => v.1 0) o' j) : o = o' :=
  IsFace.orientation_eq (f := (LinearMap.proj 0).comp (LinearMap.fst ℝ _ _)) h h'
    fun _ hy => hy.1

end Orientation

section Whole

variable {W W' : Bordism.CornerPiece} {r r' : ℕ} {j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)}
  {j' : W'.carrier → (Fin r' → ℝ) × (Fin 4 → ℝ)}

/-- The 4-manifold of a cell is immersed. -/
theorem IsWhole.injective_mfderiv (h : IsWhole (positiveFrames hφ c s t) W j) (x : W.carrier) :
    Function.Injective (mfderiv W.modelWithCorners 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x) :=
  injective_mfderiv_of_mem_positiveFrames (h.2.2.2.2 x)

/-- Two 4-manifolds that are the whole of one cell are diffeomorphic, by a diffeomorphism that
keeps the orientation and commutes with the embeddings. -/
theorem IsWhole.exists_diffeomorph (h : IsWhole (positiveFrames hφ c s t) W j)
    (h' : IsWhole (positiveFrames hφ c s t) W' j') :
    ∃ e : W.carrier ≃ₘ^∞⟮W.modelWithCorners, W'.modelWithCorners⟯ W'.carrier,
      W.orientation.Preserves W'.orientation e ∧ ∀ x, extend (j' (e x)) = extend (j x) := by
  have := h.1
  have := h'.1
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_extend_eq h.2.1 h.2.2.1 h.injective_mfderiv
    h'.2.1 h'.2.2.1 h'.injective_mfderiv (h.2.2.2.1.trans h'.2.2.2.1.symm)
  exact ⟨e, fun x => preservesAt_of_mem_positiveFrames (h.2.1.mdifferentiableAt (by simp))
    (h'.2.1.mdifferentiableAt (by simp)) (e.mdifferentiable (by simp) x) he (h.2.2.2.2 x)
    (h'.2.2.2.2 (e x)), he⟩

/-- Two 4-manifolds that are the whole of one cell have the same signature. -/
theorem IsWhole.signature_eq (h : IsWhole (positiveFrames hφ c s t) W j)
    (h' : IsWhole (positiveFrames hφ c s t) W' j') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') : s = s' := by
  have := h'.1
  obtain ⟨e, he, -⟩ := h.exists_diffeomorph h'
  exact (hs.map_diffeomorph e he (hs'.finrank_eq_add.trans hs.finrank_eq_add.symm)).eq_of_corners
    hs'

end Whole

section Filled

/-- The filling of a filled surface is determined by the cell and the place of the surface. -/
theorem FilledSurface.filling_equiv (N : FilledSurface hφ)
    {W : BordismB (ClosedOrientedManifold.empty 2) N.surface} {r : ℕ}
    {j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)}
    (h : IsFace (positiveFrames hφ N.cell (1 / 2) (1 / 2)) univ (fun v => v.2 3) W.orientation j)
    (hj : ∀ x, extend (j (W.outEnd x)) = extend (N.embedding (N.filling.outEnd x))) :
    N.filling.Equiv W := by
  obtain ⟨a, ha⟩ := exists_coord_eq hφ N.cell (1 / 2)
  obtain ⟨e, he, hj'⟩ := IsFace.exists_diffeomorph
    (f := (LinearMap.proj 3).comp (LinearMap.snd ℝ _ _)) N.isFace h (a := a) (by
      rintro _ ⟨-, w, hw, rfl⟩
      exact ha w hw)
  refine equiv_of_boundary e he (fun x => isEmptyElim x) fun x => h.2.1 (extend_injective ?_)
  exact (hj' _).trans (hj x).symm

/-- The bordism of a filled cobordism is determined by the cell. -/
theorem FilledCobordism.bordism_equiv {N₀ N₁ : FilledSurface hφ} {f : N₀ ⟶ N₁}
    (W W' : FilledCobordism f) (h : W.cell = W'.cell) : W.bordism.Equiv W'.bordism := by
  have h' := W'.isFace
  rw [← h] at h'
  obtain ⟨e, he, hj⟩ := IsFace.exists_diffeomorph
    (f := (LinearMap.proj 0).comp (LinearMap.fst ℝ _ _)) W.isFace h' (a := 0) fun y hy => hy.1
  exact equiv_of_boundary e he (fun x => h'.2.1 (extend_injective ((hj _).trans
    ((W.embedding_inEnd x).trans (W'.embedding_inEnd x).symm)))) fun x => h'.2.1 (extend_injective
      ((hj _).trans ((W.embedding_outEnd x).trans (W'.embedding_outEnd x).symm)))

/-- The signature of a filled cobordism is determined by the cell. -/
theorem FilledCobordism.signature_eq {N₀ N₁ : FilledSurface hφ} {f : N₀ ⟶ N₁}
    (W W' : FilledCobordism f) (h : W.cell = W'.cell) : W.signature = W'.signature :=
  W.isWhole.signature_eq (h ▸ W'.isWhole) W.isSignature W'.isSignature

end Filled

end FurtherNotions
