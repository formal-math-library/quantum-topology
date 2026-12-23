import Canon.Lemmas.Links.Proofs.Skein.TriangularFaces
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Basic
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Preimage
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.BandsOf
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.SkeinAlgebra
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Existence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleValues
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges
import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassInvariant

/-!
# Two decompositions of stated skeins into triangles

`Canon.SurfaceGluing.IsTriangularDecomposition` and `Skein.IsTriangularDecomposition` fix a
homomorphism of stated skein algebras by its values on the stated tangles which cross the edges of
the triangles well.  In the proofs these are framed curves with an inverse image in the triangles,
officially they are bands which are vertical over the edges.  The two conditions agree when the
stated skein algebras are identified by `Published3.Links.Tangles.statedSkeinEquiv`.

## Main results

* `Published.Links.TriangularDecomposition.bijOn_lifts`: lifts to the triangles are lifts to copies
  of one triangle.
* `Published.Links.TriangularDecomposition.exists_isTriangularDecomposition_iff`: the comparison.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology TensorProduct

namespace Published.Links.TriangularDecomposition

open Canon (MarkedSurface SurfaceGluing IdealTriangulation)
open Canon.Skein (StatedSkeinAlgebra)
open Published2.Links.SurfaceGluing Published3.Links.Tangles

/-! ### Tensor products of isomorphisms -/

section Tensor

variable {R : Type*} [CommRing R] {ι ι' : Type*} {A : ι → Type*} {B : ι' → Type*}
  [∀ i, Ring (A i)] [∀ i, Algebra R (A i)] [∀ i, Ring (B i)] [∀ i, Algebra R (B i)]
  (K : ι' ≃ ι) (ψ : ∀ f, A (K f) ≃ₐ[R] B f)

/-- The linear isomorphism of tensor products given by isomorphisms of the factors. -/
def tensorLinearEquiv : (⨂[R] i, A i) ≃ₗ[R] ⨂[R] f, B f :=
  (PiTensorProduct.reindex R A K.symm).trans
    (PiTensorProduct.congr fun f => (ψ f).toLinearEquiv)

/-- The isomorphism on pure tensors. -/
theorem tensorLinearEquiv_tprod (x : ∀ i, A i) :
    tensorLinearEquiv K ψ (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun f => ψ f (x (K f)) := by
  rw [tensorLinearEquiv, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod]
  exact PiTensorProduct.congr_tprod _ _

/-- Isomorphisms of algebras give an isomorphism of their tensor products. -/
def tensorEquiv : (⨂[R] i, A i) ≃ₐ[R] ⨂[R] f, B f :=
  .ofLinearEquiv (tensorLinearEquiv K ψ)
    ((tensorLinearEquiv_tprod K ψ 1).trans (by simp; rfl))
    fun x y => by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod s y =>
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, PiTensorProduct.tprod_mul_tprod,
            tensorLinearEquiv_tprod]
          simp
          rfl
        | add y z hy hz => rw [mul_add, map_add, map_add, mul_add, hy, hz]
      | add x z hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]

/-- The isomorphism of algebras on pure tensors. -/
theorem tensorEquiv_tprod (x : ∀ i, A i) :
    tensorEquiv K ψ (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun f => ψ f (x (K f)) :=
  tensorLinearEquiv_tprod K ψ x

end Tensor

/-! ### Edges of the triangles -/

/-- A boundary edge of the model goes onto a boundary edge of each piece. -/
theorem image_connectedComponentIn {F F' : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace 2) F'] [IsManifold (𝓡∂ 2) ∞ F']
    {o : Manifold.Orientation (𝓡∂ 2) F} {o' : Manifold.Orientation (𝓡∂ 2) F'} {j : F → F'}
    {k : F' → F}
    (hj : Skein.IsMarkedEmbedding o o' ((𝓡∂ 2).boundary F) ((𝓡∂ 2).boundary F') j)
    (hk : Skein.IsMarkedEmbedding o' o ((𝓡∂ 2).boundary F') ((𝓡∂ 2).boundary F) k)
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) {x : F} (hx : x ∈ (𝓡∂ 2).boundary F) :
    j '' connectedComponentIn ((𝓡∂ 2).boundary F) x =
      connectedComponentIn ((𝓡∂ 2).boundary F') (j x) := by
  let e : F ≃ₜ F' := ⟨⟨j, k, h1, h2⟩, hj.contMDiff.continuous, hk.contMDiff.continuous⟩
  have himg : e '' (𝓡∂ 2).boundary F = (𝓡∂ 2).boundary F' := by
    refine Subset.antisymm ?_ fun z hz => ⟨k z, hk.boundary z hz, h2 z⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hj.boundary x hx
  exact himg ▸ e.image_connectedComponentIn hx

/-! ### Lifts -/

variable {S : MarkedSurface} {G : SurfaceGluing S} {Tr : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin Tr.numEdges}
  {D : Type} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o₀ : Manifold.Orientation (𝓡∂ 2) D}
  {o : ∀ k, Manifold.Orientation (𝓡∂ 2) (G.piece k).punctured} {F : Type*}
  {K : F ≃ Fin G.numPieces} {d : ∀ f, D → (G.piece (K f)).punctured}
  {e : ∀ f, (G.piece (K f)).punctured → D}
  {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured}

/-- A boundary edge of a piece that does not go to the boundary of the surface goes onto a cut. -/
theorem exists_image_eq_cut (hG : G.IsCompatible Tr Tp π) {k : Fin G.numPieces}
    {x : (G.piece k).punctured} (hx : x ∈ (𝓡∂ 2).boundary (G.piece k).punctured)
    (hx' : G.proj k x ∉ (𝓡∂ 2).boundary S.punctured) :
    ∃ c, G.proj k '' connectedComponentIn ((𝓡∂ 2).boundary (G.piece k).punctured) x =
      (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner := by
  obtain ⟨c, hc⟩ : ∃ c, (G.proj k x : S.carrier) ∈ (G.cutArc c).inner := by
    by_contra h
    exact hx' (SurfaceGluing.isBoundaryPoint_proj hx (not_exists.1 h))
  refine ⟨c, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, he, -⟩ := (Tp k).exists_boundaryEdge_of_isBoundaryPoint hx
    obtain ⟨i, hi⟩ := hG.2.2 c
    obtain rfl : π k e = i := by
      by_contra hne
      exact (Tr.edge_disjoint hne).notMem_of_mem_left ((hG.1 k e).subset ⟨x, he, rfl⟩) (hi ▸ hc)
    exact hi ▸ (hG.1 k e).subset ⟨y, (Tp k).mem_edge_of_sameBoundaryEdge hy he, rfl⟩
  · obtain ⟨x', hs, rfl⟩ := hG.exists_sameBoundaryEdge_over hx hc hy
    exact ⟨x', hs, rfl⟩

/-- **Lifts to the pieces are lifts to copies of one triangle.** -/
theorem bijOn_lifts {κ : Type*} {a b : κ → Set (Σ k, (G.piece k).punctured)}
    (hG : Published2.SurfaceGluing.IsGluing
      (fun k => Manifold.Orientation.ofOther (G.piece k).puncturedOrientation)
      (Manifold.Orientation.ofOther S.puncturedOrientation) a b fun x => G.proj x.1 x.2)
    (hd : ∀ f, Skein.IsMarkedEmbedding o₀ (o (K f)) ((𝓡∂ 2).boundary D)
      ((𝓡∂ 2).boundary (G.piece (K f)).punctured) (d f))
    (he : ∀ f, Skein.IsMarkedEmbedding (o (K f)) o₀ ((𝓡∂ 2).boundary (G.piece (K f)).punctured)
      ((𝓡∂ 2).boundary D) (e f))
    (h1 : ∀ f x, e f (d f x) = x) (h2 : ∀ f y, d f (e f y) = y) :
    BijOn (fun T₁ f => (T₁ (K f)).mapEmbedding (he f))
      (Published2.QuantumTrace.lifts hG T)
      (Skein.IsTriangularDecomposition.lifts (fun f x => G.proj (K f) (d f x)) T) := by
  refine ⟨fun T₁ hT₁ => ?_, fun T₁ _ T₂ _ h => ?_, fun T₀ hT₀ => ?_⟩
  · obtain ⟨hB, hE, hG⟩ := hT₁
    refine ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
    · rw [Skein.StatedTangle.mapEmbedding_fst_eq_preimage (he f) (h1 f) (h2 f), hB (K f)]
      rfl
    · rw [Skein.StatedTangle.mapEmbedding_snd_eq_preimage (he f) (h1 f) (h2 f)]
      exact hE (K f) l (d f p.1, p.2) hp
    · rw [Skein.StatedTangle.mapEmbedding_snd_eq_preimage (he f) (h1 f) (h2 f),
        Skein.StatedTangle.mapEmbedding_snd_eq_preimage (he g) (h1 g) (h2 g)]
      exact hG (K f) (K g) l (d f p.1, p.2) (d g q.1, q.2) hpq hh
  · refine funext (K.surjective.forall.2 fun f => ?_)
    rw [← Skein.StatedTangle.mapEmbedding_mapEmbedding (he f) (hd f) (h2 f) (T₁ (K f)),
      ← Skein.StatedTangle.mapEmbedding_mapEmbedding (he f) (hd f) (h2 f) (T₂ (K f))]
    exact congrArg (fun T => T.mapEmbedding (hd f)) (congrFun h f)
  · obtain ⟨hB, hE, hG⟩ := hT₀
    have hK := Equiv.piCongrLeft_apply_apply
      (fun k => Skein.StatedSurfaceTangle (𝓡∂ 2) (G.piece k).punctured) K
      fun f => (T₀ f).mapEmbedding (hd f)
    refine ⟨Equiv.piCongrLeft (fun k => Skein.StatedSurfaceTangle (𝓡∂ 2) (G.piece k).punctured) K
      fun f => (T₀ f).mapEmbedding (hd f), ⟨K.surjective.forall.2 fun f => ?_,
        K.surjective.forall.2 fun f l p hp => ?_, K.surjective.forall.2 fun f =>
          K.surjective.forall.2 fun g l p q hpq hh => ?_⟩, funext fun f => ?_⟩
    · rw [hK, Skein.StatedTangle.mapEmbedding_fst_eq_preimage (hd f) (h2 f) (h1 f), hB f]
      ext p
      show (G.proj (K f) (d f (e f p.1)), p.2) ∈ T.1.1 ↔ _
      rw [h2]
      rfl
    · rw [hK, Skein.StatedTangle.mapEmbedding_snd_eq_preimage (hd f) (h2 f) (h1 f)]
      have := hE f l (e f p.1, p.2) (by
        show G.proj (K f) (d f (e f p.1)) ∈ _
        rwa [h2])
      simp only [h2] at this
      exact this
    · rw [hK, hK, Skein.StatedTangle.mapEmbedding_snd_eq_preimage (hd f) (h2 f) (h1 f),
        Skein.StatedTangle.mapEmbedding_snd_eq_preimage (hd g) (h2 g) (h1 g)]
      exact hG f g l (e f p.1, p.2) (e g q.1, q.2) (by simpa only [h2] using hpq) hh
    · exact (congrArg (Skein.StatedTangle.mapEmbedding (he f)) (hK f)).trans
        (Skein.StatedTangle.mapEmbedding_mapEmbedding (hd f) (he f) (h1 f) _)

/-! ### Decompositions -/

variable {R : Type*} [CommRing R] {r : Rˣ} {E : Type*}
  {Δ : Surface.IdealTriangulation S.punctured F E}
  {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- **The values of an official decomposition** on framed curves with an inverse image in the
triangles. -/
theorem apply_mk_eq (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible Tr Tp π)
    (hd : ∀ f, Skein.IsMarkedEmbedding o₀ (.ofOther (G.piece (K f)).puncturedOrientation)
      ((𝓡∂ 2).boundary D) ((𝓡∂ 2).boundary (G.piece (K f)).punctured) (d f))
    (he : ∀ f, Skein.IsMarkedEmbedding (.ofOther (G.piece (K f)).puncturedOrientation) o₀
      ((𝓡∂ 2).boundary (G.piece (K f)).punctured) ((𝓡∂ 2).boundary D) (e f))
    (h1 : ∀ f x, e f (d f x) = x) (h2 : ∀ f y, d f (e f y) = y)
    (hΔ : Δ.IsFaceMapFamily τ fun f x => G.proj (K f) (d f x))
    (ψ : ∀ f, StatedSkeinAlgebra (R := R) (G.piece (K f)).puncturedOrientation r ≃ₐ[R]
      Skein.StatedSkein o₀ R r)
    (hψ : ∀ f α T, Represents α T → ψ f (.mk _ r α) = .mk o₀ R r (T.mapEmbedding (he f)))
    {ρ' : Skein.StatedSkein (.ofOther S.puncturedOrientation) R r →ₐ[R]
      ⨂[R] _ : F, Skein.StatedSkein o₀ R r}
    (hρ' : Skein.IsTriangularDecomposition Δ τ ρ') {α : Canon.Skein.StatedTangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β) :
    ρ' (skeinEquiv R r S.puncturedOrientation (.mk _ r α)) =
      tensorEquiv K ψ (∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation r ⟨β k, s k⟩) := by
  obtain ⟨-, -, χ, hχ, hρ'⟩ := hρ'
  obtain rfl := hχ.eq hΔ
  obtain ⟨T, hT⟩ := exists_isCutBandsOf hβ
  obtain ⟨a, b, hgl, -⟩ := exists_eq_ofIsGluing G fun k => (htri k).isPuncturedBordered (Tp k)
  obtain ⟨T₁, hT₁, -, hbij⟩ := hT.exists_bijOn hgl hβ
  rw [skeinEquiv_mk ((represents_iff S.puncturedOrientation).2 hT.isBandsOf.represents),
    hρ'.2 T ?_, ← finsum_mem_eq_of_bijOn _ ((bijOn_lifts hgl
      (o := fun k => .ofOther (G.piece k).puncturedOrientation) hd he h1 h2).comp hbij)
      fun _ _ => rfl]
  · have hs : (G.compatibleStates α β : Set (∀ k, (β k).End → ℤˣ)) =
        {s | G.IsCompatibleState α β s} := by
      ext
      simp [SurfaceGluing.compatibleStates]
    rw [map_sum, ← finsum_mem_coe_finset, hs]
    refine finsum_mem_congr rfl fun s _ => ?_
    have ht := tensorEquiv_tprod K ψ fun k =>
      StatedSkeinAlgebra.mk (R := R) (G.piece k).puncturedOrientation r ⟨β k, s k⟩
    have hv : ∀ f, ψ f (.mk (G.piece (K f)).puncturedOrientation r ⟨β (K f), s (K f)⟩) =
        .mk o₀ R r ((T₁ s (K f)).mapEmbedding (he f)) := fun f => hψ f _ _
      ((represents_iff (G.piece (K f)).puncturedOrientation).2 (hT₁ s (K f)).represents)
    rw [ht, funext hv]
    rfl
  · obtain ⟨n, m, c, a, σ, hp, hTe, h⟩ := hT.isJointlyVerticallyTransverse
    refine ⟨n, m, c, a, σ, hp, hTe, fun i => ?_⟩
    obtain ⟨l, hl⟩ := exists_image_eq_cut hG ((hd _).boundary _ i.2.1) i.2.2
    rw [← image_connectedComponentIn (hd _) (he _) (h1 _) (h2 _) i.2.1, image_image] at hl
    dsimp only
    rw [hl]
    exact h l

/-- **The two triangular decompositions agree**, for triangles read on one triangle. -/
theorem isTriangularDecomposition_iff (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible Tr Tp π)
    (hd : ∀ f, Skein.IsMarkedEmbedding o₀ (.ofOther (G.piece (K f)).puncturedOrientation)
      ((𝓡∂ 2).boundary D) ((𝓡∂ 2).boundary (G.piece (K f)).punctured) (d f))
    (he : ∀ f, Skein.IsMarkedEmbedding (.ofOther (G.piece (K f)).puncturedOrientation) o₀
      ((𝓡∂ 2).boundary (G.piece (K f)).punctured) ((𝓡∂ 2).boundary D) (e f))
    (h1 : ∀ f x, e f (d f x) = x) (h2 : ∀ f y, d f (e f y) = y)
    (hΔ : Δ.IsSmooth (𝓡∂ 2) (.ofOther S.puncturedOrientation)) (hτ : τ.IsSmooth (𝓡∂ 2) o₀)
    (hχ : Δ.IsFaceMapFamily τ fun f x => G.proj (K f) (d f x))
    (ψ : ∀ f, StatedSkeinAlgebra (R := R) (G.piece (K f)).puncturedOrientation r ≃ₐ[R]
      Skein.StatedSkein o₀ R r)
    (hψ : ∀ f α T, Represents α T → ψ f (.mk _ r α) = .mk o₀ R r (T.mapEmbedding (he f)))
    {ρ : StatedSkeinAlgebra S.puncturedOrientation r →ₐ[R]
      ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation r}
    {ρ' : Skein.StatedSkein (.ofOther S.puncturedOrientation) R r →ₐ[R]
      ⨂[R] _ : F, Skein.StatedSkein o₀ R r}
    (h : ∀ x, ρ' (skeinEquiv R r S.puncturedOrientation x) = tensorEquiv K ψ (ρ x)) :
    G.IsTriangularDecomposition r ρ ↔ Skein.IsTriangularDecomposition Δ τ ρ' := by
  constructor
  · rintro ⟨-, hρ⟩
    have := Fintype.ofEquiv _ K.symm
    obtain ⟨ρ₀, hρ₀⟩ := Skein.exists_isTriangularDecomposition_of_isSmooth R r hτ hΔ
    suffices ρ₀.comp (skeinEquiv R r S.puncturedOrientation).toAlgHom =
        ρ'.comp (skeinEquiv R r S.puncturedOrientation).toAlgHom from
      AlgHom.ext ((skeinEquiv R r S.puncturedOrientation).surjective.forall.2
        fun x => DFunLike.congr_fun this x) ▸ hρ₀
    refine SurfaceGluing.algHom_ext_of_isPreimage hG.exists_isIsotopic_isPreimage fun α β hβ => ?_
    exact (apply_mk_eq htri hG hd he h1 h2 hχ ψ hψ hρ₀ hβ).trans
      ((congrArg _ (hρ α β hβ).symm).trans (h _).symm)
  · intro hρ'
    refine ⟨htri, fun α β hβ => ?_⟩
    have h3 := apply_mk_eq htri hG hd he h1 h2 hχ ψ hψ hρ' hβ
    rw [h] at h3
    exact (EmbeddingLike.apply_eq_iff_eq _).1 h3

/-- **The two triangular decompositions agree.**  Let `G` cut the surface `S` into ideal triangles
along the edges of a triangulation, given as `Tr` on `S` and as `Δ` off the marked points, and let
`D` be a smooth ideal triangle.  Then diffeomorphisms of `D` with the triangles, by which the
projections of `G` are the characteristic maps of the faces, give isomorphisms `ψ f` of the stated
skein algebras of the triangles with that of `D`.  By these isomorphisms the homomorphisms which
decompose the stated skein algebra of `S` in the sense of the proofs are those which do so in the
official sense. -/
theorem exists_isTriangularDecomposition_iff (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible Tr Tp π) (eF : Fin Tr.numFaces ≃ F)
    (hface : ∀ f, Tr.face f = Δ.markedFace (eF f))
    (hΔ : Δ.IsSmooth (𝓡∂ 2) (.ofOther S.puncturedOrientation)) (hτ : τ.IsSmooth (𝓡∂ 2) o₀) :
    ∃ (K : F ≃ Fin G.numPieces) (d : ∀ f, D → (G.piece (K f)).punctured)
      (e : ∀ f, (G.piece (K f)).punctured → D)
      (he : ∀ f, Skein.IsMarkedEmbedding (.ofOther (G.piece (K f)).puncturedOrientation) o₀
        ((𝓡∂ 2).boundary _) ((𝓡∂ 2).boundary D) (e f))
      (ψ : ∀ f, StatedSkeinAlgebra (R := R) (G.piece (K f)).puncturedOrientation r ≃ₐ[R]
        Skein.StatedSkein o₀ R r),
      (∀ f x, e f (d f x) = x) ∧ (∀ f y, d f (e f y) = y) ∧
      (Δ.IsFaceMapFamily τ fun f x => G.proj (K f) (d f x)) ∧
      (∀ f α T, Represents α T → ψ f (.mk _ r α) = .mk o₀ R r (T.mapEmbedding (he f))) ∧
      ∀ ρ : StatedSkeinAlgebra S.puncturedOrientation r →ₐ[R]
          ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation r,
        G.IsTriangularDecomposition r ρ ↔ Skein.IsTriangularDecomposition Δ τ
          ((skeinEquiv R r S.puncturedOrientation).arrowCongr (tensorEquiv K ψ) ρ) := by
  obtain ⟨χ, hχ⟩ := Δ.exists_isFaceMapFamily τ
  obtain ⟨K, d, e, h⟩ := exists_diffeomorph_pieces htri hG eF hface hΔ hτ hχ
  have hχ' : Δ.IsFaceMapFamily τ fun f x => G.proj (K f) (d f x) := fun f x =>
    ((h f).2.2.2.2 _).trans (hχ f x)
  choose ψ hψ _ using fun f => Skein.StatedSkein.exists_algEquiv_mapEmbedding (h f).2.1 (h f).1
    (h f).2.2.2.1 (h f).2.2.1 R r
  have hψ' : ∀ f α T, Represents α T →
      ((skeinEquiv R r (G.piece (K f)).puncturedOrientation).trans (ψ f)) (.mk _ r α) =
        .mk o₀ R r (T.mapEmbedding (h f).2.1) := fun f α T hT =>
    (congrArg (ψ f) (skeinEquiv_mk hT)).trans (hψ f T)
  refine ⟨K, d, e, fun f => (h f).2.1, _, fun f => (h f).2.2.1, fun f => (h f).2.2.2.1, hχ', hψ',
    fun ρ => ?_⟩
  exact isTriangularDecomposition_iff htri hG (fun f => (h f).1) _ (fun f => (h f).2.2.1)
    (fun f => (h f).2.2.2.1) hΔ hτ hχ' _ hψ' fun x => by simp

end Published.Links.TriangularDecomposition
