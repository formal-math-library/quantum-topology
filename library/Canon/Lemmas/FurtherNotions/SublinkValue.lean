/-
Homology with one strand on a sublink and the Kirby colour elsewhere as a sum over parities.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value

/-!
# One strand on a sublink and the Kirby colour elsewhere

A functor that is additive in each variable takes a tuple of direct sums to the sum of its values
over all choices of summands.  The Kirby colour is the sum of its two halves, so the homology of a
link with one strand on the components of a sublink and the Kirby colour on the others is the sum,
over the parities that are odd on the sublink, of its homologies coloured by one strand and halves.

## Main results

* `FurtherNotions.KirbyColour.nonempty_iso_pi_of_sums`: a functor additive in each variable.
* `FurtherNotions.KirbyColour.nonempty_sublinkValue_equiv`: the sum over parities.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat FoamCat.KirbyColour

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FurtherNotions.KirbyColour

variable {n : ℕ} {k : Type} [Field k]

/-- **A functor additive in each variable takes a tuple of direct sums to the sum over all choices
of summands.** -/
theorem nonempty_iso_pi_of_sums {C : Type*} [Category C] [Preadditive C]
    {F : (Fin n → C) ⥤ ModuleCat.{0} k} (hF : AdditiveInEach F) {α : Fin n → Type}
    [∀ l, Fintype (α l)] {W : Fin n → C} {V : ∀ l, α l → C} (i : ∀ l b, V l b ⟶ W l)
    (r : ∀ l b, W l ⟶ V l b) (hir : ∀ l b, i l b ≫ r l b = 𝟙 _)
    (h0 : ∀ l b c, b ≠ c → i l b ≫ r l c = 0) (hsum : ∀ l, ∑ b, r l b ≫ i l b = 𝟙 _) :
    Nonempty (F.obj W ≅ ModuleCat.of k (∀ a : ∀ l, α l, F.obj fun l => V l (a l))) := by
  classical
  let f : (∀ l, α l) → ModuleCat.{0} k := fun a => F.obj fun l => V l (a l)
  let B : Bicone f :=
    { pt := F.obj W
      π := fun a => F.map fun l => r l (a l)
      ι := fun a => F.map fun l => i l (a l)
      ι_π := fun a b => by
        split_ifs with h
        · subst h
          rw [eqToHom_refl]
          exact (F.map_comp _ _).symm.trans ((congrArg F.map
            (funext fun l => hir l (a l) : _ = 𝟙 fun l => V l (a l))).trans (F.map_id _))
        · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
          rw [← F.map_comp]
          exact hF.map_eq_zero _ l (h0 l _ _ hl) }
  have hB : ∑ a, B.π a ≫ B.ι a = 𝟙 B.pt := by
    simp only [B, ← F.map_comp]
    refine (hF.map_sum (A := W) (B := W) fun l b => r l b ≫ i l b).symm.trans ?_
    exact (congrArg F.map (funext hsum)).trans (F.map_id _)
  exact ⟨biproduct.uniqueUpToIso f (isBilimitOfTotal B hB) ≪≫ ModuleCat.biproductIsoPi f⟩

variable [CharZero k] {Φ : MultilinearFunctor k n}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- The parities allowed on the component `l`: the odd one on the sublink. -/
private abbrev Parity (L₁ : Finset (Fin n)) (l : Fin n) : Type := {b : Fin 2 // l ∈ L₁ → b = 1}

omit [CharZero k] in
/-- The colour `W` of a component of the sublink, the strand `c`, or of another one, a sum of
objects `H b`, is the sum over the allowed parities. -/
private theorem exists_sum {c U W : AnnularColour k} {L₁ : Finset (Fin n)} {l : Fin n}
    {V : Parity L₁ l → AnnularColour k} {H : Fin 2 → AnnularColour k}
    (i₀ : ∀ b, H b ⟶ U) (r₀ : ∀ b, U ⟶ H b) (hir : ∀ b, i₀ b ≫ r₀ b = 𝟙 _)
    (h0 : ∀ b c, b ≠ c → i₀ b ≫ r₀ c = 0) (hsum : ∑ b, r₀ b ≫ i₀ b = 𝟙 _)
    (hc : l ∈ L₁ → W = c ∧ ∀ b, V b = c) (hU : l ∉ L₁ → W = U ∧ ∀ b, V b = H b.1) :
    ∃ (i : ∀ b, V b ⟶ W) (r : ∀ b, W ⟶ V b),
      (∀ b, i b ≫ r b = 𝟙 _) ∧ (∀ b c, b ≠ c → i b ≫ r c = 0) ∧ ∑ b, r b ≫ i b = 𝟙 _ := by
  by_cases hl : l ∈ L₁
  · obtain ⟨rfl, hV⟩ := hc hl
    obtain rfl : V = fun _ => W := funext hV
    let : Unique (Parity L₁ l) := ⟨⟨⟨1, fun _ => rfl⟩⟩, fun b => Subtype.ext (b.2 hl)⟩
    refine ⟨fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => Category.comp_id _,
      fun b c h => absurd (Subsingleton.elim b c) h, ?_⟩
    rw [Fintype.sum_unique, Category.comp_id]
  · obtain ⟨rfl, hV⟩ := hU hl
    obtain rfl : V = fun b => H b.1 := funext hV
    let e : Fin 2 ≃ Parity L₁ l := ⟨fun b => ⟨b, fun h => absurd h hl⟩, fun b => b.1,
      fun _ => rfl, fun _ => rfl⟩
    exact ⟨fun b => i₀ b.1, fun b => r₀ b.1, fun b => hir b.1,
      fun b c h => h0 _ _ fun h' => h (Subtype.ext h'),
      (e.sum_comp fun b => r₀ b.1 ≫ i₀ b.1).symm.trans hsum⟩

/-- **One strand on the sublink `L₁` and the Kirby colour elsewhere**: in each bidegree the value of
the extension to colours is the sum, over the parities that are odd on `L₁`, of the values at one
strand on `L₁` and the halves of these parities elsewhere. -/
theorem nonempty_sublinkValue_equiv (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ)
    (L₁ : Finset (Fin n)) :
    Nonempty (Ψ.obj (fun l => if l ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1)
        else kirbyColour k) p ≃ₗ[k]
      ((a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a}) → Ψ.obj (sublinkLabels k L₁ a.1) p)) := by
  let c : (∀ l, Parity L₁ l) ≃ {a : Fin n → Fin 2 // IsSublinkParity L₁ a} :=
    ⟨fun a => ⟨fun l => (a l).1, fun l hl => (a l).2 hl⟩, fun a l => ⟨a.1 l, fun hl => a.2 l hl⟩,
      fun _ => rfl, fun _ => rfl⟩
  have key := fun l => exists_sum (L₁ := L₁) (l := l)
    (W := if l ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k)
    (V := fun b => sublinkLabels k L₁ (fun _ => b.1) l) (H := half k)
    halfIncl halfProj halfIncl_halfProj (fun _ _ h => halfIncl_halfProj_ne h) sum_halfProj_halfIncl
    (fun h => ⟨if_pos h, fun b => Finset.piecewise_eq_of_mem _ _ _ h⟩)
    (fun h => ⟨if_neg h, fun b => Finset.piecewise_eq_of_notMem _ _ _ h⟩)
  choose i r hir h0 hsum using key
  obtain ⟨E⟩ := nonempty_iso_pi_of_sums (additiveInEach_value hΨ p) i r hir h0 hsum
  let e := LinearEquiv.piCongrLeft k (fun a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a} =>
    (Ψ ⋙ GradedObject.eval p).obj (sublinkLabels k L₁ a.1)) c
  exact ⟨E.toLinearEquiv.trans e⟩

end FurtherNotions.KirbyColour

end
