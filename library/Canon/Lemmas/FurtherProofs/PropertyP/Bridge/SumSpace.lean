/-
Disjoint unions of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutSpace
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumUnion

/-!
# Disjoint unions of twisted spaces

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isSum`: finitely many twisted spaces are one.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- Disjoint unions of pieces with torus ends and complex structures. -/
private theorem exists_sigma_space {α : Type*} [Finite α] [Nonempty α]
    {P : α → Piece (Fin 2 → ℤˣ) pairTwist} {τ : ∀ a, P a → ℝ} {n : α → ℕ}
    {Φ : ∀ a, Fin (n a) → TorusEnd (P a).frame (Fin 2 → ℤˣ)} (h : ∀ a, IsEndSystem (τ a) (Φ a))
    {v : ∀ a, P a → ℍ[ℝ]} (hv : ∀ a, Piece.IsEndField (v a) (τ a)) :
    ∃ (X : TwistedSpace) (l : ∀ a, P a → X.toPiece), (∀ a, Piece.IsEmbedding (l a)) ∧
      (Bijective fun p : Σ a, P a => l p.1 p.2) ∧ (∀ a x, X.complexField (l a x) = v a x) ∧
      ∀ a x, X.time (l a x) = τ a x := by
  obtain ⟨X, j, hj, hjb⟩ := Piece.exists_sigma P
  obtain ⟨t, ht, htj⟩ := Piece.exists_sigma_function hj hjb fun a => (h a).contMDiff
  obtain ⟨w, hw, hwj⟩ := Piece.exists_sigma_function hj hjb fun a => (hv a).contMDiff
  have hX : ∀ z, ∃ a x, j a x = z := fun z => by
    obtain ⟨⟨a, x⟩, hx⟩ := hjb.2 z
    exact ⟨a, x, hx⟩
  have hends : ∀ p : Σ a, Fin (n a), ∃ Ψ : TorusEnd X.frame (Fin 2 → ℤˣ),
      ∀ q, Ψ.toFun q = j p.1 ((Φ p.1 p.2).toFun q) := fun ⟨a, m⟩ => by
    have : Nonempty (P a) := ⟨(Φ a m).toFun 0⟩
    obtain ⟨i, hi, his, -, hi'⟩ := (hj a).exists_identification
    refine ⟨(Φ a m).map hi' (fun g x _ => by rw [hi, (hj a).map_smul]) fun t x _ => ?_,
      fun q => congrFun hi _⟩
    rw [his]
    trivial
  choose Ψ hΨ using hends
  have := Fintype.ofFinite α
  let E := Fintype.equivFin (Σ a, Fin (n a))
  have hcl : ∀ R, IsCompact {z | t z ≤ R} := fun R => by
    have h1 : {z | t z ≤ R} = ⋃ a, j a '' {x | τ a x ≤ R} := by
      ext z
      simp only [mem_iUnion, mem_image, mem_ofPred_eq]
      refine ⟨fun hz => ?_, ?_⟩
      · obtain ⟨a, x, rfl⟩ := hX z
        rw [htj] at hz
        exact ⟨a, x, hz, rfl⟩
      · rintro ⟨a, x, hx, rfl⟩
        rwa [htj]
    rw [h1]
    exact isCompact_iUnion fun a => ((h a).isCompact_le R).image (hj a).contMDiff.continuous
  have hE : IsEndSystem t fun m => Ψ (E.symm m) :=
    { contMDiff := ht
      smul := fun g z => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [← (hj a).map_smul, htj, htj, (h a).smul]
      height := fun m t x ht => by rw [hΨ, htj, (h _).height _ _ _ ht]
      exists_eq := fun z hz => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [htj] at hz ⊢
        obtain ⟨m, y, hy⟩ := (h a).exists_eq x hz
        refine ⟨E ⟨a, m⟩, y, ?_⟩
        rw [E.symm_apply_apply, hΨ]
        exact congrArg (j a) hy
      disjoint := fun m n t x y ht h1 => by
        refine E.symm.injective ?_
        rw [hΨ, hΨ] at h1
        generalize E.symm m = p at h1 ⊢
        generalize E.symm n = p' at h1 ⊢
        obtain ⟨a, m⟩ := p
        obtain ⟨a', m'⟩ := p'
        have h2 := hjb.1 (a₁ := ⟨a, _⟩) (a₂ := ⟨a', _⟩) h1
        obtain rfl : a = a' := congrArg Sigma.fst h2
        exact congrArg _ ((h a).disjoint m m' t x y ht (eq_of_heq (Sigma.mk.inj h2).2))
      isCompact_le := hcl }
  have hwc : IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) w :=
    { contMDiff := hw
      mul_self := fun z => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [hwj, (hv a).mul_self]
      smul := fun g z => by
        obtain ⟨a, x, rfl⟩ := hX z
        rw [← (hj a).map_smul, hwj, hwj, (hv a).smul]
      exists_bound := by
        choose C hC using fun a => (hv a).exists_bound
        obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
        refine ⟨D, fun i z => ?_⟩
        obtain ⟨a, x, rfl⟩ := hX z
        rw [(hj a).frameDeriv_comp hw]
        simp only [hwj]
        exact (hC a i x).trans (hD ⟨a, rfl⟩)
      hasCompactSupport := by
        choose r hr using fun a => (hv a).exists_leftCommutator
        obtain ⟨D, hD⟩ := (Set.finite_range r).bddAbove
        refine .intro (hcl D) fun z hz => ?_
        obtain ⟨a, x, rfl⟩ := hX z
        have : Nonempty (P a) := ⟨x⟩
        obtain ⟨i, hi, his, -, hi'⟩ := (hj a).exists_identification
        have h1 := leftCommutator_comp (he := X.isLocalFrameOn)
          (he' := (P a).isLocalFrameOn) hi' hw
          (fun x _ => (congrArg w (congrFun hi x)).trans (hwj a x)) (x := x) (by
            rw [his]
            trivial)
        rw [hi] at h1
        rw [h1]
        rw [mem_ofPred, not_le, htj] at hz
        exact hr a x ((hD ⟨a, rfl⟩).trans_lt hz) }
  exact ⟨{
    carrier := X
    frame := X.frame
    isLocalFrameOn := X.isLocalFrameOn
    isTwist := X.isTwist
    time := t
    card := _
    ends := fun m => Ψ (E.symm m)
    isEndSystem := hE
    complexField := w
    isComplexField := hwc }, j, hj, hjb, hwj, htj⟩

/-- **Finite disjoint unions of twisted spaces.** -/
theorem TwistedSpace.exists_isSum {α : Type*} [Finite α] [Nonempty α] (Y : α → TwistedSpace) :
    ∃ (X : TwistedSpace) (l : ∀ a, (Y a).toPiece → X.toPiece), X.IsSum Y l ∧
      ∀ a x, X.time (l a x) = (Y a).time x := by
  obtain ⟨X, l, hl, hlb, hlv, hlt⟩ := exists_sigma_space (P := fun a => (Y a).toPiece)
    (Φ := fun a => (Y a).ends) (fun a => (Y a).isEndSystem) fun a => (Y a).isEndField
  exact ⟨X, l, ⟨hl, hlb, hlv⟩, hlt⟩

end FurtherProofs.PropertyP
