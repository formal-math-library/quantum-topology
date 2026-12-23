/-
Maps of simplicial sets with a strict transport over the simplices of the base.
-/
import Canon.CobordismProgram.Descent.Proofs.Sharp

/-!
# Transport over simplices

Let `q : X ⟶ B` be a map of simplicial sets such that the simplices of `X` over a simplex of `B` can
be moved to all other simplices of this simplex, compatibly with simplicial operators. Then `q` is
sharp. If moving twice is moving once and the fibres are Kan complexes, `q` is a Kan fibration.

## Main results

* `CobordismProgram.Descent.isSharp_of_transport`
* `CobordismProgram.Descent.fibration_of_transport`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex)

namespace CobordismProgram.Descent

open HigherCat

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The retraction to a fibre that a transport over a simplex gives. -/
theorem exists_retraction {n : ℕ} {σ : Δ[n] ⟶ B}
    {H : (baseChange.complex σ q : SSet.{u}) ⊗ Δ[n] ⟶ baseChange.complex σ q}
    (hH : H ≫ toBase σ q = snd _ _) (hH' : lift (𝟙 _) (toBase σ q) ≫ H = 𝟙 _)
    (v : Δ[0] ⟶ Δ[n]) :
    ∃ r : (baseChange.complex σ q : SSet.{u}) ⟶ baseChange.complex (v ≫ σ) q,
      r ≫ reindex v rfl q = lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ v) ≫ H ∧
        reindex v rfl q ≫ r = 𝟙 _ := by
  have sq := isPullback_reindex v rfl q (a := σ)
  refine ⟨sq.lift (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ v) ≫ H)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [Category.assoc, hH, lift_snd]),
    sq.lift_fst _ _ _, sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have h : reindex v rfl q ≫ SSet.stdSimplex.isTerminalObj₀.from _ ≫ v =
      reindex v rfl q ≫ toBase σ q := by
    rw [sq.w, ← Category.assoc]
    exact congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, sq.lift_fst, Category.id_comp, comp_lift_assoc, h, ← comp_lift_assoc, hH',
    Category.comp_id]

/-- A map with a transport over the simplices of the base is sharp. -/
theorem isSharp_of_transport (h : ∀ ⦃n : ℕ⦄ (σ : Δ[n] ⟶ B),
    ∃ H : (baseChange.complex σ q : SSet.{u}) ⊗ Δ[n] ⟶ baseChange.complex σ q,
      H ≫ toBase σ q = snd _ _ ∧ lift (𝟙 _) (toBase σ q) ≫ H = 𝟙 _) : IsSharp q := fun n σ v => by
  obtain ⟨H, hH, hH'⟩ := h σ
  obtain ⟨r, hr, hr'⟩ := exists_retraction hH hH' v
  have hfst : IsWeakEquivalence (fst (baseChange.complex σ q : SSet.{u}) Δ[n]) := by
    rw [show fst _ Δ[n] = (baseChange.complex σ q : SSet.{u}) ◁
      SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ fst _ Δ[0] from rfl]
    exact (isWeakEquivalence_stdSimplex_from.tensor_left _).comp
      (isWeakEquivalence_of_bijective _ fun l => ⟨fun a b h => Prod.ext h
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)), fun y =>
          ⟨(y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)), rfl⟩⟩)
  have key (c : (baseChange.complex σ q : SSet.{u}) ⟶ Δ[n]) : IsWeakEquivalence (lift (𝟙 _) c) :=
    hfst.of_comp_right (by rw [lift_fst]; exact isWeakEquivalence_id _)
  refine IsWeakEquivalence.of_retractArrow (f' := r ≫ reindex v rfl q)
    { i := Arrow.homMk (reindex v rfl q) (𝟙 _) (by simp [reassoc_of% hr'])
      r := Arrow.homMk r (𝟙 _) (by simp)
      retract := Arrow.hom_ext _ _ hr' (Category.comp_id _) } ?_
  rw [hr]
  exact (key _).comp ((key (toBase σ q)).of_comp_left (by rw [hH']; exact isWeakEquivalence_id _))

/-- A map with a strict transport over the simplices of the base and fibres that are Kan complexes
is a Kan fibration. -/
theorem fibration_of_transport (h : ∀ ⦃n : ℕ⦄ (σ : Δ[n] ⟶ B),
    ∃ H : (baseChange.complex σ q : SSet.{u}) ⊗ Δ[n] ⟶ baseChange.complex σ q,
      H ≫ toBase σ q = snd _ _ ∧ lift (𝟙 _) (toBase σ q) ≫ H = 𝟙 _ ∧
        H ▷ Δ[n] ≫ H = fst _ _ ▷ Δ[n] ≫ H)
    (hq : ∀ b : Δ[0] ⟶ B, SSet.KanComplex (baseChange.complex b q : SSet.{u})) : Fibration q := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {a σ} w => ?_⟩
  obtain ⟨H, hH, hH', hH''⟩ := h σ
  let v : Δ[0] ⟶ (Δ[n + 1] : SSet.{u}) := SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨r, hr, -⟩ := exists_retraction hH hH' v
  have := hq (v ≫ σ)
  let a' := (isPullback σ q).lift a Λ[n + 1, k].ι w.w
  obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling (a' ≫ r)
  have ha : a' ≫ toSource σ q = a := (isPullback σ q).lift_fst _ _ _
  have ha' : a' ≫ toBase σ q = Λ[n + 1, k].ι := (isPullback σ q).lift_snd _ _ _
  have hl : Λ[n + 1, k].ι ≫ lift (g ≫ reindex v rfl q) (𝟙 _) ≫ H = a' := by
    rw [comp_lift_assoc, ← Category.assoc, ← hg, Category.comp_id, Category.assoc, hr, ← ha',
      ← comp_lift_assoc]
    have e := congrArg (lift (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ v))
      (toBase σ q) ≫ ·) hH''
    simp only [lift_whiskerRight_assoc, lift_fst] at e
    rw [e, hH', Category.comp_id]
  refine ⟨⟨⟨lift (g ≫ reindex v rfl q) (𝟙 _) ≫ H ≫ toSource σ q, ?_, ?_⟩⟩⟩
  · rw [← ha, ← Category.assoc (lift _ _), ← Category.assoc, hl]
  · rw [Category.assoc, Category.assoc, (isPullback σ q).w, reassoc_of% hH, lift_snd_assoc,
      Category.id_comp]

end CobordismProgram.Descent
