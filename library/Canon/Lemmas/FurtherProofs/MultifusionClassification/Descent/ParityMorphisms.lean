import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Local
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Turn

/-!
# Even and odd 1-morphisms of coherent sections

The 1-morphisms of coherent sections over a category with an involution are the sums of even ones,
which come from the orbits, and odd ones, if there is an odd invertible 1-morphism.

* `TwoDiagram.exists_hom_of_orbits`: the statement.
-/

universe w u v

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.CoherentSections

open TwoDiagram MultifusionClassification

section

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [IsIdempotentComplete C]

/-- The eigenobjects of an involution. -/
theorem exists_eigenobject (h2 : (2 : k) ≠ 0) {X : C} {θ : X ⟶ X} (hθ : θ ≫ θ = 𝟙 X) {c : k}
    (hc : c * c = 1) : ∃ (Y : C) (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ i ≫ θ = c • i ∧
      r ≫ i = (2⁻¹ : k) • (𝟙 X + c • θ) := by
  let e : X ⟶ X := (2⁻¹ : k) • (𝟙 X + c • θ)
  have h₁ : e ≫ θ = c • e := by
    simp only [e, Linear.smul_comp, Preadditive.add_comp, Category.id_comp, hθ, smul_smul,
      smul_add, mul_comm c, mul_assoc, hc, mul_one, add_comm]
  have h₂ : e ≫ e = e := by
    have h : e ≫ e = (2⁻¹ : k) • (e + c • e ≫ θ) := by
      simp only [e, Linear.comp_smul, Preadditive.comp_add, Category.comp_id]
    rw [h, h₁, smul_smul, hc, one_smul, ← two_smul k e, smul_smul, inv_mul_cancel₀ h2, one_smul]
  obtain ⟨Y, i, r, h, h'⟩ := IsIdempotentComplete.idempotents_split X e h₂
  refine ⟨Y, i, r, h, ?_, h'⟩
  have h₃ : i ≫ e = i := by rw [← h', reassoc_of% h]
  rw [← h₃, Category.assoc, h₁, Linear.comp_smul]

end

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P]

section

variable {Q : Type u} [SmallCategory Q] {D : TwoDiagram.{w, u} k Q} {r : P ⥤ Q} {x y z : D.Section}
  {τ : IdInvolution P} (hr : ∀ p, r.map (τ.app p) = r.map (𝟙 p))

/-- The action on an eigenobject. -/
theorem turn_eq_smul {f g : (D.pull r).push x ⟶ (D.pull r).push y} {i : g ⟶ f} {j : f ⟶ g}
    (h : i ≫ j = 𝟙 g) {c : k} (hc : i ≫ turn f hr = c • i) : turn g hr = c • 𝟙 g := by
  rw [← Category.comp_id (turn g hr), ← h, ← Category.assoc, turn_naturality, hc, Linear.smul_comp,
    h]

/-- The action on the composite of two odd 1-morphisms is trivial. -/
theorem turn_comp_eq_id {f : (D.pull r).push x ⟶ (D.pull r).push y}
    {g : (D.pull r).push y ⟶ (D.pull r).push z} (hf : turn f hr = (-1 : k) • 𝟙 f)
    (hg : turn g hr = (-1 : k) • 𝟙 g) : turn (f ≫ g) hr = 𝟙 (f ≫ g) := by
  rw [turn_comp, hf, hg]
  refine Section.hom₂_ext fun p => ?_
  change ((-1 : k) • 𝟙 (f.app p)) ▷ g.app p ≫ f.app p ◁ ((-1 : k) • 𝟙 (g.app p)) =
    𝟙 (f.app p ≫ g.app p)
  rw [LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, id_whiskerRight,
    whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, neg_one_mul,
    neg_neg, one_smul]

end

variable {τ : IdInvolution P} (D : TwoDiagram.{w, u} k (Orbits τ))

/-- **Every 1-morphism over `P` is the sum of one over the orbits and an odd one.** -/
theorem TwoDiagram.exists_hom_of_orbits (h2 : (2 : k) ≠ 0) (x y : D.Section)
    (h : ∀ p, IsIdempotentComplete (x.obj p ⟶ y.obj p))
    {N : (D.pull (Orbits.proj τ)).push y ⟶ (D.pull (Orbits.proj τ)).push y}
    (hN : turn N proj_map_parity = (-1 : k) • 𝟙 N) (hN' : Nonempty (N ≫ N ≅ 𝟙 _))
    (f : (D.pull (Orbits.proj τ)).push x ⟶ (D.pull (Orbits.proj τ)).push y) :
    ∃ g g' : x ⟶ y, ∀ p, ∃ (s : f.app p ⟶ g.app ((Orbits.proj τ).obj p))
      (r : g.app ((Orbits.proj τ).obj p) ⟶ f.app p)
      (s' : f.app p ⟶ g'.app ((Orbits.proj τ).obj p) ≫ N.app p)
      (r' : g'.app ((Orbits.proj τ).obj p) ≫ N.app p ⟶ f.app p), s ≫ r + s' ≫ r' = 𝟙 _ := by
  have := Section.isIdempotentComplete _ ((D.pull (Orbits.proj τ)).push x)
    ((D.pull (Orbits.proj τ)).push y) fun p => h ((Orbits.proj τ).obj p)
  obtain ⟨a, i, r, h₁, h₂, h₃⟩ := exists_eigenobject h2 (turn_comp_turn f proj_map_parity)
    (c := 1) (mul_one 1)
  obtain ⟨b, i', r', h₁', h₂', h₃'⟩ := exists_eigenobject h2 (turn_comp_turn f proj_map_parity)
    (c := -1) (by ring)
  have hb := turn_eq_smul proj_map_parity h₁' h₂'
  obtain ⟨g, hg⟩ := exists_hom_of_turn a
    ((turn_eq_smul proj_map_parity h₁ h₂).trans (one_smul k _))
  obtain ⟨g', hg'⟩ := exists_hom_of_turn (b ≫ N) (turn_comp_eq_id proj_map_parity hb hN)
  obtain ⟨ν⟩ := hN'
  let ε : (b ≫ N) ≫ N ≅ b := α_ _ _ _ ≪≫ whiskerLeftIso b ν ≪≫ ρ_ b
  have e : r ≫ i + r' ≫ i' = 𝟙 f := by
    have h (θ : f ⟶ f) : 𝟙 f + (1 : k) • θ + (𝟙 f + (-1 : k) • θ) = (2 : k) • 𝟙 f := by module
    rw [h₃, h₃', ← smul_add, h, smul_smul, inv_mul_cancel₀ h2, one_smul]
  refine ⟨g, g', fun p => ?_⟩
  rw [hg, hg']
  refine ⟨r.app p, i.app p, r'.app p ≫ ε.inv.app p, ε.hom.app p ≫ i'.app p, ?_⟩
  have e' : r ≫ i + (r' ≫ ε.inv) ≫ ε.hom ≫ i' = 𝟙 f := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, e]
  exact congrArg (fun t => Section.Hom₂.app t p) e'

end FurtherProofs.CoherentSections
