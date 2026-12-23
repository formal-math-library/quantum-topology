/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.ConfigurationMaps
import Canon.OblomkovRozansky.Convolution

/-!
# The projections between the spaces `𝒳_ℓ`

Every projection `𝒳_(ℓ+1) → 𝒳_ℓ` is one of the projections of Oblomkov and Rozansky that forget a
copy of `G × 𝔫`, followed by an automorphism of `𝒳_ℓ`, and its fibre is `G × 𝔫`.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_eq_forgetCopy`: the projection.
* `FurtherNotions.OblomkovRozansky.exists_fibre_equiv_copyFibre`: the fibre.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

/-- The sections of a regular function on a product in the direction of the first factor are
regular. -/
theorem section_fst_mem_of_mem_prodRing {Z Y : Type*} {R : Subalgebra ℂ (Z → ℂ)}
    {R' : Subalgebra ℂ (Y → ℂ)} {f : Z × Y → ℂ} (hf : f ∈ prodRing R R') (y : Y) :
    (fun z => f (z, y)) ∈ R := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
    · exact ha
    · exact R.algebraMap_mem (b y)
  | algebraMap c => exact R.algebraMap_mem c
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy

section General

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}

/-- Two projections with a common preimage of points have the same fibre: the same points, the same
regular functions, and the same action of the elements that fix the point. -/
theorem exists_fibre_equiv (P P' : S'.Projection S) {x x' : S.Point}
    (h : ∀ z, (P.equiv z).1 = x ↔ (P'.equiv z).1 = x') :
    ∃ e : P.fibre.Point ≃ P'.fibre.Point,
      (∀ a, a ∈ P'.fibre.ring ↔ (fun y => a (e y)) ∈ P.fibre.ring) ∧
      ∀ (s : EquivGroup G n (ℓ + 1)) (y : P.fibre.Point),
        restrictHom G n (Fin.succAboveOrderEmb P.copy) s • x = x → e (s • y) = s • e y := by
  have h₁ : ∀ y, P'.equiv (P.equiv.symm (x, y)) = (x', (P'.equiv (P.equiv.symm (x, y))).2) :=
    fun y => Prod.ext ((h _).1 (by simp)) rfl
  have h₂ : ∀ y, P.equiv (P'.equiv.symm (x', y)) = (x, (P.equiv (P'.equiv.symm (x', y))).2) :=
    fun y => Prod.ext ((h _).2 (by simp)) rfl
  have hr : ∀ (P P' : S'.Projection S) (x : S.Point) (a : P'.fibre.Point → ℂ),
      a ∈ P'.fibre.ring → (fun y => a (P'.equiv (P.equiv.symm (x, y))).2) ∈ P.fibre.ring :=
    fun P P' x a ha => section_mem_of_mem_prodRing ((P.ring_iff _).1
      (P'.mem_ring_of_mem_prodRing (snd_mem_prodRing ha))) x
  let e : P.fibre.Point ≃ P'.fibre.Point :=
    { toFun := fun y => (P'.equiv (P.equiv.symm (x, y))).2
      invFun := fun y => (P.equiv (P'.equiv.symm (x', y))).2
      left_inv := fun y => by
        dsimp only
        rw [← h₁, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      right_inv := fun y => by
        dsimp only
        rw [← h₂, Equiv.symm_apply_apply, Equiv.apply_symm_apply] }
  refine ⟨e, fun a => ⟨hr P P' x a, fun ha => ?_⟩, fun s y hs => ?_⟩
  · have := hr P' P x' _ ha
    convert this using 1
    funext y
    exact congrArg a (e.apply_symm_apply y).symm
  · show (P'.equiv (P.equiv.symm (x, s • y))).2 = s • (P'.equiv (P.equiv.symm (x, y))).2
    rw [show P.equiv.symm (x, s • y) = s • P.equiv.symm (x, y) by
      rw [P.equiv_symm_smul, hs], P'.equiv_smul]

end General

variable {n ℓ : ℕ}

/-- The point over a point of `𝒳_ℓ` whose copy `k` of `G × 𝔫` is `(1, 0)`. -/
def unitLift (k : Fin (ℓ + 1)) (w : ConfigPoint n ℓ) : ConfigPoint n (ℓ + 1) :=
  (splitCopy k).symm (w, ⟨⟨0, 1, 0, fun _ _ _ _ => rfl⟩, rfl⟩)

theorem splitCopy_unitLift (k : Fin (ℓ + 1)) (w : ConfigPoint n ℓ) :
    (splitCopy k (unitLift k w)).1 = w := by
  rw [unitLift, Equiv.apply_symm_apply]

/-- Every projection `𝒳_(ℓ+1) → 𝒳_ℓ` is the one that forgets a copy of `G × 𝔫`, followed by an
automorphism of `𝒳_ℓ`. -/
theorem exists_eq_forgetCopy
    (P : (configurationSpace n (ℓ + 1)).Projection (configurationSpace n ℓ)) :
    ∃ θ θ' : (configurationSpace n ℓ).Morphism (configurationSpace n ℓ),
      (∀ w, θ.toFun (θ'.toFun w) = w) ∧ (∀ w, θ'.toFun (θ.toFun w) = w) ∧
        ∀ z, P.toFun z = θ.toFun ((forgetCopy n ℓ P.copy).toFun z) := by
  let φ := P.toMorphism
  let z₀ : ConfigPoint n (ℓ + 1) := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  let y₀ : P.fibre.Point := (P.equiv z₀).2
  have hy₀ : ∀ w, φ.toFun (P.equiv.symm (w, y₀)) = w := fun w => by
    show (P.equiv (P.equiv.symm (w, y₀))).1 = w
    rw [Equiv.apply_symm_apply]
  have hker : ∀ z z' : ConfigPoint n (ℓ + 1), φ.toFun z = φ.toFun z' ↔
      (splitCopy P.copy z).1 = (splitCopy P.copy z').1 := fun z z' => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hX, hg, hY⟩ := copies_eq_of_toFun_eq φ (fun w => ⟨_, hy₀ w⟩) h
      exact ConfigPoint.ext hX (funext hg) (funext hY)
    · exact toFun_eq_of_copies φ
        (congrArg ConfigPoint.X h : (splitCopy P.copy z).1.X = (splitCopy P.copy z').1.X)
        (congrFun (congrArg ConfigPoint.g h : (splitCopy P.copy z).1.g = (splitCopy P.copy z').1.g))
        (congrFun (congrArg ConfigPoint.Y h : (splitCopy P.copy z).1.Y = (splitCopy P.copy z').1.Y))
  have hsplit : ∀ (h : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) (z : ConfigPoint n (ℓ + 1)),
      (splitCopy P.copy (h • z)).1 =
        restrictHom _ n (Fin.succAboveOrderEmb P.copy) h • (splitCopy P.copy z).1 := fun _ _ => rfl
  have hsmul : ∀ (h : EquivGroup (GL (Fin n) ℂ) n ℓ) (w : ConfigPoint n ℓ),
      φ.toFun (unitLift P.copy (h • w)) = h • φ.toFun (unitLift P.copy w) := fun h w => by
    have e : restrictHom _ n (Fin.succAboveOrderEmb P.copy) (extendHom _ n P.copy h) = h :=
      restrictHom_extendHom P.copy h
    have h₁ := (hker (unitLift P.copy (h • w)) (extendHom _ n P.copy h • unitLift P.copy w)).2 (by
      rw [hsplit, e, splitCopy_unitLift, splitCopy_unitLift])
    have h₂ := φ.map_smul (extendHom _ n P.copy h) (unitLift P.copy w)
    rw [show φ.copies = Fin.succAboveOrderEmb P.copy from rfl, e] at h₂
    exact h₁.trans h₂
  let θ : (configurationSpace n ℓ).Morphism (configurationSpace n ℓ) :=
    { toFun := fun w => φ.toFun (unitLift P.copy w)
      copies := RelEmbedding.refl _
      regular := fun a ha =>
        section_fst_mem_of_mem_prodRing (splitCopy_symm_mem P.copy (φ.regular a ha)) _
      map_smul := hsmul }
  have hθ : ∀ z : ConfigPoint n (ℓ + 1), φ.toFun z = θ.toFun (splitCopy P.copy z).1 := fun z =>
    (hker _ _).2 (splitCopy_unitLift P.copy _).symm
  let ρ : ConfigPoint n ℓ → ConfigPoint n ℓ := fun w => (splitCopy P.copy (P.equiv.symm (w, y₀))).1
  have hθρ : ∀ w, θ.toFun (ρ w) = w := fun w => (hθ _).symm.trans (hy₀ w)
  have hρθ : ∀ w, ρ (θ.toFun w) = w := fun w =>
    ((hker _ _).1 (hy₀ (θ.toFun w))).trans (splitCopy_unitLift P.copy w)
  let θ' : (configurationSpace n ℓ).Morphism (configurationSpace n ℓ) :=
    { toFun := ρ
      copies := RelEmbedding.refl _
      regular := fun a ha => section_fst_mem_of_mem_prodRing
        ((P.ring_iff _).1 ((forgetCopy n ℓ P.copy).toMorphism.regular a ha)) y₀
      map_smul := fun h w => by
        have h₁ : θ.toFun ((h • ρ w : ConfigPoint n ℓ)) = h • w :=
          (hsmul h (ρ w)).trans (congrArg (h • ·) (hθρ w))
        exact (congrArg ρ h₁.symm).trans (hρθ (h • ρ w : ConfigPoint n ℓ)) }
  exact ⟨θ, θ', hθρ, hρθ, fun z => (P.toFun_eq z).trans (hθ z)⟩

/-- The fibre of a projection `𝒳_(ℓ+1) → 𝒳_ℓ` is the forgotten copy of `G × 𝔫`, with the same
regular functions and the same action of the forgotten copy of the Borel subgroup and of `T_sc`. -/
theorem exists_fibre_equiv_copyFibre
    (P : (configurationSpace n (ℓ + 1)).Projection (configurationSpace n ℓ)) :
    ∃ e : P.fibre.Point ≃ (copyFibre n ℓ P.copy).Point,
      (∀ a, a ∈ (copyFibre n ℓ P.copy).ring ↔ (fun y => a (e y)) ∈ P.fibre.ring) ∧
      ∀ (b : borelSubgroup n) (t : ℂˣ × ℂˣ) (y : P.fibre.Point),
        e (((1, Function.update 1 P.copy b, t) : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) • y) =
          ((1, Function.update 1 P.copy b, t) : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) • e y := by
  obtain ⟨θ, θ', -, hθ, h⟩ := exists_eq_forgetCopy P
  let w : ConfigPoint n ℓ := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he, hsmul⟩ := exists_fibre_equiv P (forgetCopy n ℓ P.copy) (x := θ.toFun w) (x' := w)
    fun z => by
      rw [← P.toFun_eq, h, ← (forgetCopy n ℓ P.copy).toFun_eq]
      exact (Function.LeftInverse.injective hθ).eq_iff
  refine ⟨e, he, fun b t y => hsmul _ y ?_⟩
  have hs : restrictHom (GL (Fin n) ℂ) n (Fin.succAboveOrderEmb P.copy)
      (1, Function.update 1 P.copy b, t) = (1, 1, t) :=
    Prod.ext rfl (Prod.ext (funext fun j => by simp) rfl)
  have hw : ((1, 1, t) : EquivGroup (GL (Fin n) ℂ) n ℓ) • w = w := by
    refine ConfigPoint.ext ?_ (funext fun j => ?_) (funext fun j => ?_)
    · simp [smul_X, w]
    · simp [smul_g, w]
    · simp [smul_Y, w]
  rw [hs]
  exact (θ.map_smul (1, 1, t) w).symm.trans (congrArg θ.toFun hw)

end FurtherNotions.OblomkovRozansky
