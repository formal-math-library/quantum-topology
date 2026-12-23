import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.RelativeExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived

/-!
# Objects without higher extensions

Let `G` be a left exact functor, and let `Φ` be a class of objects. Suppose that `G` takes the maps
through which all maps from the objects in `Φ` factor to epimorphisms. Then the derived functor of
`G` can be computed with the objects that have no higher extensions of the objects in `Φ`. If `G` is
a right adjoint, it is enough that the left adjoint takes a cover of every object into `Φ`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.extAcyclic Φ`: the objects without higher extensions.

## Main results

* `FurtherNotions.WebsterWilliamson.isAcyclicClass_extAcyclic`
* `FurtherNotions.WebsterWilliamson.epi_map_of_adjunction`
-/

universe w

open CategoryTheory Abelian Limits

namespace FurtherNotions.WebsterWilliamson

variable {C D : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [Category* D] [Abelian D]
  {Φ : ObjectProperty C}

variable (Φ) in
/-- The objects that have no higher extensions of the objects in `Φ`. -/
def extAcyclic : ObjectProperty C := fun Y ↦
  ∀ ⦃F : C⦄, Φ F → ∀ (n : ℕ) (x : Ext F Y (n + 1)), x = 0

theorem exists_comp_eq_of_extAcyclic {S : ShortComplex C} (hS : S.ShortExact)
    (h : extAcyclic Φ S.X₁) {F : C} (hF : Φ F) (f : F ⟶ S.X₃) : ∃ g : F ⟶ S.X₂, g ≫ S.g = f := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ F hS (Ext.mk₀ f) (zero_add 1) (h hF 0 _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  exact ⟨g, (Ext.mk₀_bijective _ _).1 (by rw [← hy, Ext.mk₀_comp_mk₀])⟩

/-- The objects without higher extensions of the objects in `Φ` are adapted to a functor, if it
takes the maps through which the maps from the objects in `Φ` factor to epimorphisms. -/
theorem isAcyclicClass_extAcyclic {G : C ⥤ D} [G.Additive]
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      (∀ F : C, Φ F → ∀ a : F ⟶ Y, ∃ b : F ⟶ X, b ≫ f = a) → Epi (G.map f)) :
    G.IsAcyclicClass (extAcyclic Φ) where
  of_isZero {X} hX F _ n x := by
    rw [← Ext.comp_mk₀_id x, hX.eq_of_src (𝟙 X) 0, Ext.mk₀_zero, Ext.comp_zero]
  of_injective X _ F _ n x := Ext.eq_zero_of_injective x
  of_iso {X Y} e h F hF n x := by
    have := h hF n (x.comp (Ext.mk₀ e.inv) (add_zero _))
    rw [← Ext.comp_mk₀_id x, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero, this, Ext.zero_comp]
  biprod {X Y} hX hY F hF n x := by
    rw [← Ext.comp_mk₀_id x, ← biprod.total, Ext.mk₀_add, Ext.comp_add, ← Ext.mk₀_comp_mk₀,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_third_deg_zero,
      hX hF n (x.comp _ _), hY hF n (x.comp _ _), Ext.zero_comp, Ext.zero_comp, add_zero]
  epi_map {S} hS h := hG S.g fun _ hF f ↦ exists_comp_eq_of_extAcyclic hS h hF f
  of_shortExact {S} hS h₁ h₂ F hF n x := by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ F hS x rfl (h₁ hF (n + 1) _)
    rw [h₂ hF n y, Ext.zero_comp]

omit [Abelian C] [HasExt.{w} C] [Abelian D] in
/-- A right adjoint takes a map through which the maps from the objects in `Φ` factor to an
epimorphism, if the left adjoint takes a cover of every object into `Φ`. -/
theorem epi_map_of_adjunction {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G)
    (h : ∀ Y : D, ∃ (Q : D) (q : Q ⟶ Y), Epi q ∧ Φ (L.obj Q)) ⦃X Y : C⦄ (f : X ⟶ Y)
    (hf : ∀ F : C, Φ F → ∀ a : F ⟶ Y, ∃ b : F ⟶ X, b ≫ f = a) : Epi (G.map f) := by
  obtain ⟨Q, q, hq, hQ⟩ := h (G.obj Y)
  obtain ⟨b, hb⟩ := hf _ hQ ((adj.homEquiv _ _).symm q)
  refine epi_of_epi_fac (f := adj.homEquiv _ _ b) (h := q) ?_
  rw [← adj.homEquiv_naturality_right, hb, Equiv.apply_symm_apply]

end FurtherNotions.WebsterWilliamson
