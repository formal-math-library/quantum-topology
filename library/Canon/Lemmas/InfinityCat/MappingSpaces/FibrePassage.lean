import Canon.InfinityCat.Cofinal
import Canon.Lemmas.SSet.KanHomotopy

/-!
# From homotopies over a base to homotopy equivalences of fibres

A map over `S` with an inverse up to homotopies over `S` induces homotopy equivalences of base
changes, as soon as these base changes are Kan complexes. The homotopies may be given as a zigzag
of length two on the target.

## Main results

* `InfinityCat.exists_restrict_homotopy`: a homotopy over the base restricts to base changes.
* `InfinityCat.isHomotopyEquivalence_of_over`: the criterion for a map of base changes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {S P A B A₀ B₀ : SSet.{u}} {a : P ⟶ S}

/-- A simplicial homotopy given by its cylinder and the values at the two ends. -/
noncomputable def homotopyOfCylinder {X Y : SSet.{u}} {f g : X ⟶ Y} (k : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ k = f) (h₁ : ι₁ ≫ k = g) : Homotopy f g where
  h := k
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- A homotopy over the base restricts to a homotopy between any two maps of base changes lying
over its ends. -/
theorem exists_restrict_homotopy {π : A ⟶ S} {ρ : B ⟶ S} {i : A₀ ⟶ A} {pA : A₀ ⟶ P}
    {j : B₀ ⟶ B} {pB : B₀ ⟶ P} (hA : i ≫ π = pA ≫ a) (hB : IsPullback j pB ρ a)
    (H : A ⊗ Δ[1] ⟶ B) (hH : H ≫ ρ = fst _ _ ≫ π) {u v : A₀ ⟶ B₀}
    (hu : u ≫ pB = pA) (hv : v ≫ pB = pA) (hu' : u ≫ j = i ≫ ι₀ ≫ H)
    (hv' : v ≫ j = i ≫ ι₁ ≫ H) : Nonempty (Homotopy u v) := by
  let k : A₀ ⊗ Δ[1] ⟶ B₀ := hB.lift (i ▷ Δ[1] ≫ H) (fst _ _ ≫ pA)
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, hA, Category.assoc])
  refine ⟨homotopyOfCylinder k ?_ ?_⟩
  · apply hB.hom_ext
    · rw [Category.assoc, hB.lift_fst, ι₀_comp_assoc, hu']
    · rw [Category.assoc, hB.lift_snd, ι₀_fst_assoc, hu]
  · apply hB.hom_ext
    · rw [Category.assoc, hB.lift_fst, ι₁_comp_assoc, hv']
    · rw [Category.assoc, hB.lift_snd, ι₁_fst_assoc, hv]

/-- A map `f` over `S` with `g` over `S` such that `f ≫ g` is homotopic over `S` to the identity
and `g ≫ f` and the identity are homotopic over `S` to one map induces a homotopy equivalence
between base changes that are Kan complexes. -/
theorem isHomotopyEquivalence_of_over {π : A ⟶ S} {ρ : B ⟶ S} {i : A₀ ⟶ A} {pA : A₀ ⟶ P}
    {j : B₀ ⟶ B} {pB : B₀ ⟶ P} (hA : IsPullback i pA π a) (hB : IsPullback j pB ρ a)
    [KanComplex B₀] (f : A ⟶ B) (g : B ⟶ A) (hg : g ≫ π = ρ)
    (H₀ : A ⊗ Δ[1] ⟶ A) (hH₀ : H₀ ≫ π = fst _ _ ≫ π) (h₀₀ : ι₀ ≫ H₀ = f ≫ g)
    (h₀₁ : ι₁ ≫ H₀ = 𝟙 A)
    (H₁ H₂ : B ⊗ Δ[1] ⟶ B) (hH₁ : H₁ ≫ ρ = fst _ _ ≫ ρ) (hH₂ : H₂ ≫ ρ = fst _ _ ≫ ρ)
    (h₁₀ : ι₀ ≫ H₁ = g ≫ f) (h₂₀ : ι₀ ≫ H₂ = 𝟙 B) (h₁₂ : ι₁ ≫ H₁ = ι₁ ≫ H₂)
    (φ : A₀ ⟶ B₀) (hφ : φ ≫ j = i ≫ f) (hφ' : φ ≫ pB = pA) :
    IsHomotopyEquivalence φ := by
  let ψ : B₀ ⟶ A₀ := hA.lift (j ≫ g) pB (by rw [Category.assoc, hg, hB.w])
  have hψ : ψ ≫ i = j ≫ g := hA.lift_fst _ _ _
  have hψ' : ψ ≫ pA = pB := hA.lift_snd _ _ _
  let d : B₀ ⟶ B₀ := hB.lift (j ≫ ι₁ ≫ H₁) pB
    (by rw [Category.assoc, Category.assoc, hH₁, ι₁_fst_assoc, hB.w])
  have hd : d ≫ j = j ≫ ι₁ ≫ H₁ := hB.lift_fst _ _ _
  have hd' : d ≫ pB = pB := hB.lift_snd _ _ _
  refine ⟨ψ, ?_, ?_⟩
  · exact exists_restrict_homotopy hA.w hA H₀ hH₀ (by rw [Category.assoc, hψ', hφ'])
      (Category.id_comp _) (by rw [Category.assoc, hψ, reassoc_of% hφ, h₀₀])
      (by rw [h₀₁, Category.id_comp, Category.comp_id])
  · refine KanHomotopy.homotopy_trans
      (exists_restrict_homotopy hB.w hB H₁ hH₁ (by rw [Category.assoc, hφ', hψ']) hd'
        (by rw [Category.assoc, hφ, reassoc_of% hψ, h₁₀]) hd)
      (KanHomotopy.homotopy_symm
        (exists_restrict_homotopy hB.w hB H₂ hH₂ (Category.id_comp _) hd'
          (by rw [h₂₀, Category.id_comp, Category.comp_id]) (by rw [hd, h₁₂])))

end InfinityCat
