/-
Disjoint unions of pieces of nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece

/-!
# Disjoint unions of pieces of nets

Finitely many pieces of a net are one piece: its solutions are the families of solutions on the
parts.

## Main result

* `FurtherProofs.PropertyP.NetPiece.exists_sum`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- Other names of the critical points. -/
theorem SliceTerm.IsNeckSystem.reindex {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
    {S : SliceTerm hf pairTwist} {V : Set N} {κ κ' : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}
    (h : S.IsNeckSystem V x m) (σ : κ' ≃ κ) :
    S.IsNeckSystem V (fun k => x (σ k)) fun k => m (σ k) where
  isQuietSystem := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.isQuietSystem
    simp only [σ.surjective.exists] at h4 h5 h6
    exact ⟨fun k => h1 _, fun k => h2 _, fun k => h3 _, h4, h5, h6⟩
  eq_of_isGaugeEquivalent hk := σ.injective (h.eq_of_isGaugeEquivalent hk)
  isSteep δ hδ := by
    obtain ⟨ε, hε, h1⟩ := h.isSteep δ hδ
    exact ⟨ε, hε, fun O B a b k l hO hab hO' hB h0 hk hl =>
      (h1 O B a b _ _ hO hab hO' hB h0 hk hl).imp_left fun h2 => ⟨σ.injective h2.1, h2.2⟩⟩
  exists_abs_function_le := h.exists_abs_function_le
  inter_connectedComponent_nonempty := h.inter_connectedComponent_nonempty

variable {ϑ N K M α : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [MulAction (Fin 2 → ℤˣ) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [CompactSpace M]
  [T2Space M] {g : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {A : M → Matrix (Fin 4) (Fin 4) ℝ}
  {c : M → ℍ[ℝ]} [Fintype ϑ] [Fintype α] [DecidableEq α] {E : α → Type} [∀ a, Fintype (E a)]
  {E' : Type} [Fintype E'] {p : ∀ a, NetPiece ϑ N (E a) K} {O : TwistedHalf g A c}
  [MeasurableSpace O.toPiece] [BorelSpace O.toPiece] {φ : ∀ a, (p a).slices → M}
  {j : ∀ a, (p a).half.toPiece → O.toPiece} {χ : E' → N → M} {ν : (Σ a, E a) ≃ E'}
  {σ : E' → ℤˣ} {T : E' → NeckTerm hf K} {V : Set N} {r : ℝ≥0} {u : α → ℝ}
  {l : List (Place O.toPiece)} {i : (Σ a, Fin (p a).places.length) ≃ Fin l.length}

/-- **The disjoint union of pieces of a net** is a piece, whose solutions are the families of
solutions on the parts. -/
theorem NetPiece.exists_sum (hO : O.IsSum (fun a => (p a).half) φ j)
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ) (ht : IsTwist g pairTwist)
    (hχ : ∀ a e y, φ a ((p a).copy e y) = χ (ν ⟨a, e⟩) y)
    (hl : ∀ a n, ((p a).places.get n).IsImage (j a) (l.get (i ⟨a, n⟩)))
    (hp : ∀ a, (p a).IsRegular r (fun e => σ (ν ⟨a, e⟩)) (fun e => T (ν ⟨a, e⟩)) V (u a)) :
    ∃ (P : Perturbation (I := 𝓡 4) O.toPiece.frame pairTwist)
      (C : Insertions O.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ)
      (k : (∀ a, (p a).solutions) → E' → K) (z : _) (ξ : _) (w : _),
      (∀ v a e, k v (ν ⟨a, e⟩) = (p a).point (v a) e) ∧
      (O.netPiece hg χ P C k z ξ w).IsRegular r σ T V (∑ a, u a) ∧
      ∀ v, ((O.netPiece hg χ P C k z ξ w).solved r v).IsSum (fun a => (p a).solved r (v a)) φ j
        i := by
  choose S X hSX hSl hSs hSf using hp
  choose ht' hSl using hSl
  obtain ⟨Q, Y, hQ, hQY, h1, h2, h3⟩ := SliceTerm.exists_isNeckSystem_union (hf := hg) (ht := ht)
    hO.isFrameEmbedding hO.bijective_slices hSl hSs
  obtain ⟨P, C, hP, hC, F⟩ := (hO.later r).exists_isSolutionFamily (S := Q) h1 h2 h3 hSf hl
  have hW : ∀ v : ∀ a, (p a).solutions, ∃ W : M → ℍ[ℝ], ∀ a y, W (φ a y) = (p a).gauge (v a) y :=
    fun v => ⟨fun y => (p _).gauge (v _) ((Equiv.ofBijective _ hO.bijective_slices).symm y).2,
      fun a y => congrArg (fun z : Σ a, (p a).slices => (p z.1).gauge (v z.1) z.2)
        ((Equiv.ofBijective _ hO.bijective_slices).symm_apply_apply ⟨a, y⟩)⟩
  choose W hW using hW
  let τ : (E' → K) ≃ ∀ a, E a → K :=
    { toFun := fun k a e => k (ν ⟨a, e⟩)
      invFun := fun k e => k (ν.symm e).1 (ν.symm e).2
      left_inv := fun k => funext fun e => congrArg k (ν.apply_symm_apply e)
      right_inv := fun k => funext₂ fun a e =>
        congrArg (fun z : Σ a, E a => k z.1 z.2) (ν.symm_apply_apply ⟨a, e⟩) }
  have h4 : ∀ k : E' → K, ∑ a, ∑ e, ((σ (ν ⟨a, e⟩) : ℤ) : ℝ) * (T (ν ⟨a, e⟩)).level (τ k a e) =
      ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e) := fun k => by
    rw [← Equiv.sum_comp ν fun e => ((σ e : ℤ) : ℝ) * (T e).level (k e), Fintype.sum_sigma]
    rfl
  have h5 : ⋃ a, φ a '' ⋃ e, (p a).copy e '' V = ⋃ e, χ e '' V := by
    ext x
    simp only [image_iUnion, mem_iUnion, mem_image, exists_exists_and_eq_and, ν.surjective.exists,
      Sigma.exists, hχ]
  have h6 := (F W hW).reindex τ
  have h7 := hQY.reindex τ
  simp only [h4, h5] at h6 h7 hQ
  refine ⟨P, C, _, _, _, W, fun v a e => congrFun (congrFun (τ.apply_symm_apply fun a =>
    (p a).point (v a)) a) e, ⟨Q, _, ⟨fun D e i y => ?_, fun D d e i y => ?_, fun k e i y => ?_⟩,
    ⟨ht, hQ⟩, h7, h6⟩, fun v => ⟨hO.later r, hP, hC, fun a n x => congrFun (congrFun
      (Piece.sigmaPair_fst hO.bijective i (fun a => (p a).value (v a)) a) n) x,
      fun a n x => Piece.sigmaElim_apply hO.bijective (fun a => (p a).limit (v a) n) a x,
      fun a n => Piece.sigmaPair_snd hO.bijective i (fun a => (p a).value (v a)) a n, hW v⟩⟩ <;>
    obtain ⟨⟨a, e⟩, rfl⟩ := ν.surjective e
  · show Q.toFun D i (χ _ y) = (T _).term.toFun (fun i y => _ • D i (χ _ y)) i y
    rw [← hχ, h1, (hSX a).toFun_eq]
    simp only [hχ]
  · show Q.deriv D d i (χ _ y) =
      (T _).term.deriv (fun i y => _ • D i (χ _ y)) (fun i y => _ • d i (χ _ y)) i y
    rw [← hχ, h2, (hSX a).deriv_eq]
    simp only [hχ]
  · show Y (τ k) i (χ _ y) = _
    rw [← hχ, h3, (hSX a).form_eq]
    rfl

end FurtherProofs.PropertyP
