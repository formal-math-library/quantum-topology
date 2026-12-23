/-
Covered readings of objects that split off from covered ones.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorBiequivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.CoverRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingModule

/-!
# Readings of objects split off by an adjunction

Let an object with a covered reading have a 1-morphism to `X` with a right adjoint, the counit
having a section. The monad of the adjunction is one on the reading. It splits in the target, and
this gives a covered reading of `X`.

## Main results

* `FurtherProofs.EmergentFermions.Reading.exists_covered_of_adjunction`: the reading of `X`.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory Limits

noncomputable section

namespace FurtherProofs.EmergentFermions.Reading

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D} {P : Reading K}

theorem isSeparableMonad_image {A : P ⟶ P} [MonObj A] (h : IsSeparableMonad A) :
    IsSeparableMonad (Hom.image A) := by
  obtain ⟨c, h₁, h₂, h₃⟩ := h
  exact ⟨Cell.image c, congrArg Cell.image h₁, congrArg Cell.image h₂, congrArg Cell.image h₃⟩

/-- A separable monad on the object that is read is one on the reading. -/
theorem exists_monObj [((source K).mapFunctor P P).Full] [((source K).mapFunctor P P).Faithful]
    {A : P ⟶ P} [m : MonObj (Hom.map A)] (h : IsSeparableMonad (Hom.map A)) :
    ∃ _ : MonObj A, IsSeparableMonad A ∧ monObjMap A = m := by
  obtain ⟨m', h', hm⟩ := HigherFusion.Reduction.exists_monad_preimage (source K) A h
  exact ⟨m', h', MonObj.ext _ _ ((Category.id_comp _).symm.trans hm)⟩

variable (k : Type w) [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [LocallyLinear k D] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M] [IsLocallyAdditive M] [IsLocallyAdditive D]
  (c : ObjectCover (ofObject K) P) (hc : c.Splits (source K)) (hc' : c.Splits (target K))
  (hK : ∀ i j, (K.map i j).Additive) (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))

include k hc hc' hK hD

/-- The identity of the reading of `X` is a retract of a composite through `P`. -/
theorem exists_retract_id {A : P ⟶ P} [MonObj A] (Δ : SeparabilitySection A) {X : M}
    {x : P.obj ⟶ X} {y : X ⟶ P.obj} (S : MonadSplitting (Hom.map A) x y) {s : 𝟙 X ⟶ y ≫ x}
    (hs : s ≫ S.adj.counit = 𝟙 _) {T : D} {N' : MonadLMod T (Hom.image A)}
    (hN' : N'.IsEilenbergMoore) :
    ∃ (Q : Reading K) (p : P ⟶ Q) (q : Q ⟶ P), Q.obj = X ∧ Nonempty (Retract (𝟙 Q) (q ≫ p)) := by
  let N := SplitAlgebra.rightModule S
  let L := splitProjections N hN'
  have : (N.compFunctor L.reading.obj).Faithful := S.faithful_compFunctor hs
  have : (N.compFunctor L.reading.obj).Full := S.full_compFunctor hs
  have := faithful_projModule N hN' L.reading
  have := full_projModule N hN' L.reading
  obtain ⟨p, hp⟩ := exists_hom k c hc' hc
    (L.additive_reading fun _ => additive_point k c hc' hK) hD x
  let φ₀ : (N.compFunctor P.obj).obj (Hom.map p) ≅ MonadLMod.free (Hom.map A) (𝟙 P.obj) :=
    (N.compFunctor P.obj).mapIso (eqToIso hp ≪≫ (λ_ x).symm) ≪≫ S.freeIso (𝟙 P.obj)
  obtain ⟨u, hu⟩ := exists_cell_map_eq k c hc' (f := p ≫ L.proj ()) (g := 𝟙 P ≫ A) φ₀.hom.hom
  obtain ⟨v, hv⟩ := exists_cell_map_eq k c hc' (g := p ≫ L.proj ()) (f := 𝟙 P ≫ A) φ₀.inv.hom
  let φ : ((projModule N hN').compFunctor P).obj p ≅ MonadLMod.free A (𝟙 P) :=
    MonadLMod.isoMk
      ⟨u, v, cell_ext k c hc' ((congrArg₂ (· ≫ ·) hu hv).trans
          (congrArg MonadLMod.Hom.hom φ₀.hom_inv_id)),
        cell_ext k c hc' ((congrArg₂ (· ≫ ·) hv hu).trans
          (congrArg MonadLMod.Hom.hom φ₀.inv_hom_id))⟩
      (cell_ext k c hc' (by
        have h := φ₀.hom.comm
        rw [← hu] at h
        exact h))
  exact ⟨L.reading, p, L.proj (), rfl, (projModule N hN').exists_retract_id Δ φ⟩

/-- **Objects split off by an adjunction have covered readings.** -/
theorem exists_covered_of_adjunction (hs' : SeparableMonadsSplit D) {X : M} {x : P.obj ⟶ X}
    {y : X ⟶ P.obj} (adj : Bicategory.Adjunction x y) {s : 𝟙 X ⟶ y ≫ x}
    (hs : s ≫ adj.counit = 𝟙 _) : ∃ Q : Reading K, Q.IsCovered ∧ Q.obj = X := by
  have : ((source K).mapFunctor P P).Full := ⟨exists_cell_map_eq k c hc'⟩
  have : ((source K).mapFunctor P P).Faithful := ⟨cell_ext k c hc'⟩
  obtain ⟨A, hA⟩ := exists_hom k c hc' hc (additive_point k c hc' hK) hD (x ≫ y)
  have h := MonadSplitting.exists_of_adjunction adj hs
  rw [← hA] at h
  obtain ⟨m, S, rfl, h⟩ := h
  obtain ⟨_, hA', rfl⟩ := exists_monObj h
  obtain ⟨T, l, r, S', ⟨⟨s', hs''⟩⟩⟩ := hs' P.image (Hom.image A) (isSeparableMonad_image hA')
  obtain ⟨t, h₁, h₂, h₃⟩ := hA'
  obtain ⟨Q, p, q, hQ, ⟨ρ⟩⟩ := exists_retract_id k c hc hc' hK hD ⟨t, h₃, h₁, h₂⟩ S hs
    (S'.isEilenbergMoore_rightModule hs'' fun c => hD c T)
  exact ⟨Q, ⟨c.ofRetract ρ, c.splits_ofRetract ρ k hc, c.splits_ofRetract ρ k hc'⟩, hQ⟩

end FurtherProofs.EmergentFermions.Reading

end
