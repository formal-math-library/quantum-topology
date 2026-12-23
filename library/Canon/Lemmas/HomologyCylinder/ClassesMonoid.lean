/-
The monoid of homology cylinders and the homomorphism from the mapping class group.
-/
import Canon.Lemmas.HomologyCylinder.Unit

/-!
# The monoid of homology cylinders

## Main results

* `HomologyCylinder.exists_monoid_classes`: the classes form a monoid under the product, with
  the trivial cylinder as unit, and the mapping cylinder is a homomorphism into it from the mapping
  class group.
-/

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- **The monoid of homology cylinders and the homomorphism `c`.** -/
theorem exists_monoid_classes (S : Surface.OneBoundary g) :
    ∃ inst : Monoid (Classes S),
      letI := inst
      ∃ c : S.MappingClassGroup →* Classes S,
        (∀ M N P : HomologyCylinder S, IsProduct N M P →
          (⟦M⟧ : Classes S) * ⟦N⟧ = (⟦P⟧ : Classes S)) ∧
        (∀ M : HomologyCylinder S, IsMappingCylinder 1 M → (⟦M⟧ : Classes S) = 1) ∧
        ∀ (φ : S.homeoGroup) (M : HomologyCylinder S), IsMappingCylinder φ M →
          c (QuotientGroup.mk φ) = (⟦M⟧ : Classes S) := by
  choose p hp using exists_isProduct (S := S)
  choose cyl hcyl using exists_isMappingCylinder (S := S)
  let mulC : Classes S → Classes S → Classes S :=
    Quotient.lift₂ (fun M N => ⟦p M N⟧) fun M N M' N' hM hN =>
      Quotient.sound ((hp M N).equivalent (hp M' N') hM hN)
  let inst : Monoid (Classes S) :=
    { mul := mulC
      one := ⟦cyl 1⟧
      mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun M N Q =>
        Quotient.sound ((hp M N).assoc (hp (p M N) Q) (hp N Q) (hp M (p N Q)))
      one_mul := fun a => Quotient.inductionOn a fun M =>
        Quotient.sound ((hp (cyl 1) M).equivalent ((hcyl 1).isProduct_bottom M)
          (Equivalent.refl _) (Equivalent.refl _))
      mul_one := fun a => Quotient.inductionOn a fun M =>
        Quotient.sound ((hp M (cyl 1)).equivalent ((hcyl 1).isProduct_top M)
          (Equivalent.refl _) (Equivalent.refl _)) }
  refine ⟨inst, ?_⟩
  let := inst
  have hmul : ∀ M N P : HomologyCylinder S, IsProduct N M P →
      (⟦M⟧ : Classes S) * ⟦N⟧ = (⟦P⟧ : Classes S) := fun M N P h =>
    Quotient.sound ((hp M N).equivalent h (Equivalent.refl _) (Equivalent.refl _))
  have hsame : ∀ (φ : S.homeoGroup) (M : HomologyCylinder S), IsMappingCylinder φ M →
      (⟦cyl φ⟧ : Classes S) = ⟦M⟧ := fun φ M hM =>
    Quotient.sound ((hcyl φ).equivalent hM (Homeomorph.IsotopicThrough.refl φ.2))
  let c₀ : S.homeoGroup →* Classes S :=
    { toFun := fun φ => ⟦cyl φ⟧
      map_one' := rfl
      map_mul' := fun φ ψ =>
        (hsame (φ * ψ) _ ((hp (cyl φ) (cyl ψ)).isMappingCylinder (hcyl φ) (hcyl ψ))).trans
          (hmul _ _ _ (hp (cyl φ) (cyl ψ))).symm }
  refine ⟨QuotientGroup.lift (Homeomorph.isotopicToOne S.homeoGroup) c₀ fun φ hφ => ?_, hmul,
    fun M hM => (hsame 1 M hM).symm, fun φ M hM => hsame φ M hM⟩
  exact Quotient.sound ((hcyl φ).equivalent (hcyl 1) hφ)

end HomologyCylinder
