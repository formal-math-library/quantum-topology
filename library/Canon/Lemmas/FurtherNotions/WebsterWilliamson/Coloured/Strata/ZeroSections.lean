import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.CoordinateEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedPullback

/-!
# Zero sections of affine bundles

Let a closed substack of the source of a map of quotient stacks be equivalent to the target. Then
the functions on its part of every fibre are those on the target. So the closed substack of an
affine bundle has the same cohomology as the target.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsEquivalence.bijective_quotient`: the functions.
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.bijective_mapExactFunctor_comp`: the
  cohomology.
-/

universe w w'

open CategoryTheory Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

section

variable {k : Type} [CommRing k] {S T : QuotientStack k}

/-- Without equations, the closed substack is the whole stack. -/
instance : Bot (Equations S) where
  bot := {
    ideal _ := ⊥
    map_ideal _ _ := Ideal.map_bot
    ideal_smul_le _ _ := le_rfl }

variable {φ : Map S T} {E : Equations S}

/-- If a closed substack is equivalent to the target of a map, then the functions on its fibres are
those on the target. -/
theorem Map.IsEquivalence.bijective_quotient (hE : (φ.comp E.inclusion).IsEquivalence) {A B : Type}
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {y : T.Points A} {x : S.Points B} {h : T.Group B} (hx : φ.IsUniversal y x h) :
    Function.Bijective (algebraMap A (B ⧸ E.ideal x)) := by
  obtain ⟨s, g, hs : g • φ.onPoints s.1 = y⟩ := (hE A).2 y
  obtain ⟨⟨σ, c⟩, ⟨h₁, h₂, -⟩, -⟩ := hx.existsUnique (AlgHom.id k A) s.1 g
    (hs.trans (mapPoint_id y).symm)
  have hσ (b : B) (hb : b ∈ E.ideal x) : σ b = 0 := by
    have hb := Ideal.mem_map_of_mem σ hb
    rwa [E.map_ideal, ← h₂, E.ideal_smul, s.2] at hb
  let π : B →ₐ[k] B ⧸ E.ideal x := Ideal.Quotient.mkₐ k _
  let j : A →ₐ[k] B ⧸ E.ideal x := IsScalarTower.toAlgHom k A _
  have hj (τ : B →ₐ[k] B ⧸ E.ideal x) (hτ : τ.comp (IsScalarTower.toAlgHom k A B) = j) :
      mapGroup τ h • φ.onPoints (mapPoint τ x) = mapPoint j y := by
    rw [φ.onPoints_mapPoint, ← mapPoint_smul, hx.smul_onPoints, ← mapPoint_comp, hτ]
  have e : (j.comp σ).comp (IsScalarTower.toAlgHom k A B) = j := by
    rw [AlgHom.comp_assoc, h₁, AlgHom.comp_id]
  have hI : E.ideal (mapPoint (j.comp σ) x) = ⊥ := by
    rw [← E.map_ideal]
    exact (Ideal.map_eq_bot_iff_le_ker _).2 fun b hb ↦ (congrArg j (hσ b hb)).trans (map_zero j)
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := (hE (B ⧸ E.ideal x)).1 (E.closedPoint x) ⟨_, hI⟩
    ((mapGroup (j.comp σ) h)⁻¹ * mapGroup π h) (by
      rw [mul_smul, inv_smul_eq_iff]
      exact (hj π rfl).trans (hj _ e).symm)
  have key := (hx.existsUnique j (mapPoint π x) (mapGroup π h) (hj π rfl)).unique
    (y₁ := (π, 1)) (y₂ := (j.comp σ, u)) ⟨rfl, one_smul _ _, by rw [map_one, mul_one]⟩
    ⟨e, congrArg Subtype.val hu, by
      rw [mul_eq_of_eq_inv_mul]
      exact hu'⟩
  refine ⟨fun a a' ha ↦ ?_, fun b ↦ ?_⟩
  · have h₀ : algebraMap A B (a - a') ∈ E.ideal x := by
      rw [map_sub]
      exact Ideal.Quotient.eq.1 ha
    exact sub_eq_zero.1 (congr($h₁ (a - a')).symm.trans (hσ _ h₀))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨σ b, congr($(key).1 b).symm⟩

end

section Cohomology

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {φ : Map S T}
  {E : Equations S}

/-- **Zero sections of affine bundles.** A closed substack of an affine bundle that is equivalent to
the target has the same cohomology as the target. -/
theorem Map.IsAffineBundle.bijective_mapExactFunctor_comp {ι : Type} [Finite ι]
    (hφ : φ.IsAffineBundle ι) (hE : (φ.comp E.inclusion).IsEquivalence)
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))] (b : ℤ)
    {Y : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {s : constantSheaf F ℓ ∅ b ⟶ Y}
    (hs : IsOpenQuotient (openSubstack_of_hom F E.openPart) s)
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X (constantSheaf F ℓ ∅ b) n ↦
      (x.mapExactFunctor (inverseImage hφ.isSmooth ℤ_[ℓ])).comp
        (Ext.mk₀ ((constantIso F hφ.isSmooth ℓ b).hom ≫ s)) (add_zero n) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  choose x g h using fun q : Chart T F ↦ hφ q.ring q.point
  refine Equations.bijective_mapExactFunctor_comp_of_isUniversal hφ.isSmooth (E := ⊥) b
    (.of_isIso (fun q hq ↦ ?_) (𝟙 _)) hs
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; rfl) h (fun _ ↦ bot_le) (J := J)
      (fun q hq ↦ ?_) X n
  · have h : (⊥ : Ideal q.ring) = ⊤ := hq
    exact fun P ↦ (P.2.ne_top (top_le_iff.1 (h.ge.trans bot_le))).elim
  · have key := hE.bijective_quotient (h q)
    refine FlasqueComplex.isTorsionEquiv_algEquiv (.ofBijective (Ideal.quotientMapₐ _ _ hq)
      ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun a ↦ ?_⟩)
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [key.1 (ha.trans (map_zero _).symm), map_zero]
    · obtain ⟨a, rfl⟩ := key.2 a
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩

end Cohomology


end WebsterWilliamson.QuotientStack
