import Canon.InfinityCat.Simplices
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Cylinders relative to a subobject of the base

For a monomorphism `i : T₀ ⟶ T`, the union of the two ends of `Δ[1] × T` with `Δ[1] × T₀` is
the simplicial subset along which cylinders on `T` are extended. A map out of it is given by
its three parts.

## Main definitions and results

* `InfinityCat.endIncl`: the inclusion of an end of a cylinder.
* `InfinityCat.endsUnion`: the simplicial subset.
* `InfinityCat.endsUnion.exists_desc`, `InfinityCat.endsUnion.hom_ext`: maps out of it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {T T₀ Z : SSet.{u}}

/-- The inclusion of `T` as the end `ε` of the cylinder `Δ[1] ⊗ T`. -/
abbrev endIncl (ε : Fin 2) (T : SSet.{u}) : T ⟶ Δ[1] ⊗ T :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 T)

/-- An end of a cylinder is natural in the base. -/
theorem endIncl_naturality (ε : Fin 2) (f : T₀ ⟶ T) :
    f ≫ endIncl ε T = endIncl ε T₀ ≫ Δ[1] ◁ f := by
  rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]

/-- An end of a cylinder is natural in the base. -/
theorem endIncl_naturality_assoc (ε : Fin 2) (f : T₀ ⟶ T) {W : SSet.{u}} (g : Δ[1] ⊗ T ⟶ W) :
    f ≫ endIncl ε T ≫ g = endIncl ε T₀ ≫ Δ[1] ◁ f ≫ g := by
  rw [← Category.assoc, endIncl_naturality, Category.assoc]

instance mono_endIncl (ε : Fin 2) (T : SSet.{u}) : Mono (endIncl ε T) :=
  mono_of_mono_fac (lift_snd _ _ : endIncl ε T ≫ snd _ _ = 𝟙 T)

instance mono_whiskerLeft_Δ (i : T₀ ⟶ T) [Mono i] : Mono ((Δ[1] : SSet.{u}) ◁ i) :=
  (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun _ _ h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (i.app d)).1 inferInstance (congrArg Prod.snd h :))

/-- The union of the two ends of the cylinder on `T` with the cylinder on `T₀`. -/
def endsUnion (i : T₀ ⟶ T) : (Δ[1] ⊗ T : SSet.{u}).Subcomplex :=
  Subcomplex.range (endIncl 0 T) ⊔ Subcomplex.range (endIncl 1 T) ⊔
    Subcomplex.range ((Δ[1] : SSet.{u}) ◁ i)

namespace endsUnion

variable (i : T₀ ⟶ T)

/-- The end `ε` inside the union. -/
def ofEnd (ε : Fin 2) : T ⟶ (endsUnion i : SSet.{u}) :=
  Subcomplex.lift (endIncl ε T) (by
    match ε with
    | 0 => exact le_sup_of_le_left le_sup_left
    | 1 => exact le_sup_of_le_left le_sup_right)

/-- The cylinder on `T₀` inside the union. -/
def ofCylinder : Δ[1] ⊗ T₀ ⟶ (endsUnion i : SSet.{u}) :=
  Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ i) le_sup_right

/-- The inclusion of an end in the union, followed by the inclusion of the union. -/
@[simp]
theorem ofEnd_ι (ε : Fin 2) : ofEnd i ε ≫ (endsUnion i).ι = endIncl ε T := rfl

/-- The inclusion of the cylinder in the union, followed by the inclusion of the union. -/
@[simp]
theorem ofCylinder_ι : ofCylinder i ≫ (endsUnion i).ι = (Δ[1] : SSet.{u}) ◁ i := rfl

/-- A simplex of the union lies in one of the three parts. -/
theorem cases {d : SimplexCategoryᵒᵖ} (z : (endsUnion i : SSet.{u}).obj d) :
    (∃ a, (ofEnd i 0).app d a = z) ∨ (∃ a, (ofEnd i 1).app d a = z) ∨
      ∃ a, (ofCylinder i).app d a = z := by
  obtain ⟨z, (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩⟩ := z
  exacts [Or.inl ⟨a, rfl⟩, Or.inr (Or.inl ⟨a, rfl⟩), Or.inr (Or.inr ⟨a, rfl⟩)]

/-- Two maps out of the union are equal when they agree on the three parts. -/
theorem hom_ext {f g : (endsUnion i : SSet.{u}) ⟶ Z} (h : ∀ ε, ofEnd i ε ≫ f = ofEnd i ε ≫ g)
    (h' : ofCylinder i ≫ f = ofCylinder i ≫ g) : f = g := by
  ext d z
  rcases cases i z with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h 0) d) a
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h 1) d) a
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h' d) a

/-- A vertex of the union is a vertex of one of the three parts. -/
theorem vertex_cases {k : (endsUnion i : SSet.{u}) _⦋0⦌} :
    (∃ ε a, (ofEnd i ε).app _ a = k) ∨ ∃ a, (ofCylinder i).app _ a = k := by
  rcases cases i k with h | h | h
  exacts [Or.inl ⟨0, h⟩, Or.inl ⟨1, h⟩, Or.inr h]

/-- The end inclusions at different vertices have disjoint images. -/
theorem end_eq {ε ε' : Fin 2} {d : SimplexCategoryᵒᵖ} {a a' : T.obj d}
    (h : (endIncl ε T).app d a = (endIncl ε' T).app d a') : ε = ε' ∧ a = a' :=
  ⟨congrArg (fun z : (Δ[1] ⊗ T : SSet.{u}).obj d => stdSimplex.asOrderHom z.1 0) h,
    congrArg Prod.snd h⟩

/-- A map out of the union is given by maps on the two ends and on the cylinder that agree. -/
theorem exists_desc [Mono i] (u : Fin 2 → (T ⟶ Z)) (c : Δ[1] ⊗ T₀ ⟶ Z)
    (h : ∀ ε, endIncl ε T₀ ≫ c = i ≫ u ε) :
    ∃ w : (endsUnion i : SSet.{u}) ⟶ Z,
      (∀ ε, ofEnd i ε ≫ w = u ε) ∧ ofCylinder i ≫ w = c := by
  let R : ∀ d, (endsUnion i : SSet.{u}).obj d → Z.obj d → Prop := fun d z y =>
    (∃ ε a, (ofEnd i ε).app d a = z ∧ (u ε).app d a = y) ∨
      ∃ a, (ofCylinder i).app d a = z ∧ c.app d a = y
  have hex : ∀ d z, ∃ y, R d z y := fun d z => by
    rcases cases i z with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    exacts [⟨_, Or.inl ⟨0, a, ha, rfl⟩⟩, ⟨_, Or.inl ⟨1, a, ha, rfl⟩⟩, ⟨_, Or.inr ⟨a, ha, rfl⟩⟩]
  have hmix : ∀ d ε a b, (ofEnd i ε).app d a = (ofCylinder i).app d b →
      (u ε).app d a = c.app d b := fun d ε a b hab => by
    have hab' : (endIncl ε T).app d a = ((Δ[1] : SSet.{u}) ◁ i).app d b := congrArg Subtype.val hab
    obtain rfl : a = i.app d b.2 := congrArg Prod.snd hab'
    have hb : b = (endIncl ε T₀).app d b.2 :=
      Prod.ext (congrArg (Prod.fst : (Δ[1] ⊗ T : SSet.{u}).obj d → _) hab').symm rfl
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (h ε) d) b.2).symm.trans
      (congrArg (c.app d) hb.symm)
  have huniq : ∀ d z y y', R d z y → R d z y' → y = y' := by
    rintro d z y y' (⟨ε, a, ha, rfl⟩ | ⟨a, ha, rfl⟩) (⟨ε', b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := end_eq (congrArg Subtype.val (ha.trans hb.symm))
      rfl
    · exact hmix d ε a b (ha.trans hb.symm)
    · exact (hmix d ε' b a (hb.trans ha.symm)).symm
    · rw [(mono_iff_injective _).1 (inferInstance : Mono (((Δ[1] : SSet.{u}) ◁ i).app d))
        (congrArg Subtype.val (ha.trans hb.symm))]
  choose g hg using hex
  refine ⟨{ app := fun d => ↾(g d), naturality := fun d d' φ => ?_ }, fun ε => ?_, ?_⟩
  · ext z
    refine huniq d' _ _ _ (hg d' _) ?_
    rcases hg d z with ⟨ε, a, ha, hy⟩ | ⟨a, ha, hy⟩
    · refine Or.inl ⟨ε, T.map φ a, ?_, ?_⟩
      · rw [NatTrans.naturality_apply, ha]
        rfl
      · exact (NatTrans.naturality_apply (u ε) φ a).trans (congrArg (Z.map φ) hy)
    · refine Or.inr ⟨(Δ[1] ⊗ T₀ : SSet.{u}).map φ a, ?_, ?_⟩
      · rw [NatTrans.naturality_apply, ha]
        rfl
      · exact (NatTrans.naturality_apply c φ a).trans (congrArg (Z.map φ) hy)
  · ext d a
    exact huniq d _ _ _ (hg d _) (Or.inl ⟨ε, a, rfl, rfl⟩)
  · ext d a
    exact huniq d _ _ _ (hg d _) (Or.inr ⟨a, rfl, rfl⟩)

end endsUnion

end InfinityCat
