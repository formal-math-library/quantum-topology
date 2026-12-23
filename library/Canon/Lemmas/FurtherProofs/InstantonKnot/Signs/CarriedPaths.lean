/-
Automorphisms of the sections over a slice act on slow paths and carry their borders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSpaces

/-!
# Slow paths which are carried along

A linear map of the sections over a slice which acts on slow paths acts on the faster ones among
them, too.  So automorphisms carry the borders of the operators on faster paths along.

## Main results

* `FurtherProofs.InstantonKnot.IsSlowSpace.exists_fasterPart`: linear maps act on faster paths.
* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.carried_conj`: **the sign of a border** which is
  carried along by automorphisms in other coordinates.
-/

open FarTopology.InstantonClosed.Cylinder (IsBddFieldPath weightExponent weightExponent_add)
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)

namespace FurtherProofs.InstantonKnot

section Faster

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T}

/-- A further weight. -/
private theorem smul_mem_weightedPaths_iff {a b c d : ℝ} {p : ℝ → S} :
    (fun t => Real.exp (weightExponent a b t) • p t) ∈ weightedPaths hT c d ↔
      p ∈ weightedPaths hT (c + a) (d + b) := by
  show IsBddFieldPath hT _ ↔ IsBddFieldPath hT _
  simp only [smul_smul, ← Real.exp_add, weightExponent_add]

/-- **Linear maps act on the faster paths** if they act on all slow paths. -/
theorem IsSlowSpace.exists_fasterPart {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → S} (h : IsSlowSpace hT Φ 0) {δ : ℝ} {A : S →ₗ[ℝ] S}
    {τ : X → X} (hτ : ∀ u : U, ∃ v : U, v = τ u ∧ ∀ t, Φ v t = A (Φ u t))
    (u : fasterPart hT Φ δ) : ∃ v : fasterPart hT Φ δ, v = τ u ∧
      ∀ t, fasterPaths hT Φ δ v t = A (fasterPaths hT Φ δ u t) := by
  obtain ⟨_, u, rfl, r, hr, hu⟩ := u
  obtain ⟨v, hv, hv'⟩ := hτ u
  obtain ⟨s, hδs, hsr⟩ := exists_between hr
  -- the path with a part of its rate taken away
  obtain ⟨w, hw⟩ := (h.mem_range_iff fun t => Real.exp (weightExponent 0 s t) • Φ u t).2
    ⟨⟨r - s, sub_pos.2 hsr⟩, fun j => smul_mem_weightedPaths_iff.2 (by simpa using hu j j.2)⟩
  obtain ⟨w', -, hw'⟩ := hτ w
  obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨w', rfl⟩
  refine ⟨⟨v, v, rfl, i + s, hδs.trans (lt_add_of_pos_left s i.2), fun ε hε => ?_⟩, hv, hv'⟩
  have h1 := hi ⟨ε, hε⟩
  rw [funext hw', hw] at h1
  simp only [map_smul, ← hv'] at h1
  simpa using smul_mem_weightedPaths_iff.1 h1

end Faster

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {α : G ≃L[ℝ] E} {A : G ≃L[ℝ] G}

/-- An automorphism in other coordinates. -/
private theorem conj_apply (α : G ≃L[ℝ] E) (A : G ≃L[ℝ] G) (x : G) :
    α.symm.trans (A.trans α) (α x) = α (A x) :=
  congrArg (fun x => α (A x)) (α.symm_apply_apply x)

/-- What an automorphism is after the map `S` is the map `C`, in other coordinates, too. -/
theorem forall_conj {Z : Type*} {S : E → Z} {C : Z → Z} (h : ∀ x, S (α (A x)) = C (S (α x)))
    (y : E) : S (α.symm.trans (A.trans α) y) = C (S y) := by
  obtain ⟨x, rfl⟩ := α.surjective y
  rw [conj_apply, h]

/-- **The sign of a border** which is carried along by automorphisms in other coordinates. -/
theorem WeakSpaces.HasSign.carried_conj {X F H : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Submodule ℝ X} {W : WeakSpaces U E F} {L L' : E →L[ℝ] F} {K K' : G →L[ℝ] H}
    {β : H ≃L[ℝ] F} {B : H ≃L[ℝ] H} {σ σ' : BorderFunction G H} {f : Border X X} {s : ℤ}
    (hf : W.HasSign L (σ.carried α β) f s) {τ τ' : X → X}
    (h : W.IsCarried W τ τ' (α.symm.trans (A.trans α)) (β.symm.trans (B.trans β)))
    (hL : ∀ x, L (α x) = β (K x)) (hL' : ∀ x, L' (α x) = β (K' x)) (hK : ∀ x, K' (A x) = B (K x))
    {𝒟 : Set (G →L[ℝ] H)} (hK𝒟 : K ∈ 𝒟) (hσ : IsMultiple 1 𝒟 σ (σ'.carried A.symm B.symm)) :
    W.HasSign L' (σ'.carried α β) (f.transport τ τ') s := by
  refine hf.carried_of_isMultiple h (fun x => ?_) (conj_apply α A) (conj_apply β B) hσ ?_
  · obtain ⟨x, rfl⟩ := α.surjective x
    rw [conj_apply, hL', hK, hL, conj_apply]
  · convert hK𝒟
    ext x
    simp [hL]

end FurtherProofs.InstantonKnot
