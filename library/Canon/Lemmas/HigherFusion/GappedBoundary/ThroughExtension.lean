/-
Functors into the objects through one object, compared with functors into modules.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ThroughObject
import Canon.TensorCat.Basic

/-!
# From module-valued functors to functors into a finitely cocomplete category

Let `P` be a linear category whose objects pass through one object `t`, and `L` a linear
category with finite colimits.

* `HigherFusion.throughLift`: a functor into `L` with values through `Y`, as a functor into
  modules over `(End Y)ᵐᵒᵖ`.
* `HigherFusion.exists_lift_of_essImage`: a linear functor from `P` to those modules whose value
  at `t` comes from an object through `Y` comes from a linear functor to `L`.
* `HigherFusion.through_of_forall_simple`: in a finite semisimple category in which every simple
  object is a retract of `t`, every object passes through `t`.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits

universe w v u u'

attribute [local instance] ModuleCat.Algebra.instLinear

variable {k : Type w} [Field k]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
variable {P : Type u'} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A functor with values through `Y`, followed by `Hom(Y, -)`. -/
def throughLift {Y : L} {X : Type*} [Category X] (F : X ⥤ L) (hF : ∀ x, through Y (F.obj x)) :
    X ⥤ ModuleCat.{v} (End Y)ᵐᵒᵖ :=
  (through Y).lift F hF ⋙ throughHom Y

instance throughLift_additive {Y : L} (F : P ⥤ L) [F.Additive] (hF : ∀ p, through Y (F.obj p)) :
    (throughLift F hF).Additive where
  map_add {p q f g} := by
    refine Eq.trans (congrArg (throughHom Y).map ?_) ((throughHom Y).map_add ..)
    exact ObjectProperty.hom_ext _ F.map_add

instance throughLift_linear {Y : L} (F : P ⥤ L) [F.Additive] [F.Linear k]
    (hF : ∀ p, through Y (F.obj p)) : (throughLift F hF).Linear k where
  map_smul {p q} f c := by
    have := throughHom_linear (k := k) Y
    refine Eq.trans (congrArg (throughHom Y).map ?_) ((throughHom Y).map_smul ..)
    exact ObjectProperty.hom_ext _ (F.map_smul ..)

/-- A linear functor to modules whose value at `t` comes from an object through `Y` comes from a
linear functor with values through `Y`, when every object passes through `t` and `L` has finite
colimits. -/
theorem exists_lift_of_essImage [HasFiniteColimits L] {Y : L} {t : P}
    (ht : ∀ p : P, through t p) (G' : P ⥤ ModuleCat.{v} (End Y)ᵐᵒᵖ) [G'.Additive] [G'.Linear k]
    (hG' : (throughHom Y).essImage (G'.obj t)) :
    ∃ (G : P ⥤ L) (hG : ∀ p, through Y (G.obj p)),
      G.Additive ∧ G.Linear k ∧ Nonempty (throughLift G hG ≅ G') := by
  have : HasFiniteBiproducts L := HasFiniteBiproducts.of_hasFiniteCoproducts
  have hlin := throughHom_linear (k := k) Y
  -- every value of `G'` comes from an object through `Y`
  have himg : ∀ p, (throughHom Y).essImage (G'.obj p) := by
    intro p
    obtain ⟨q, ⟨φ⟩⟩ := hG'
    obtain ⟨n, a, b, hab⟩ := through.map (ht p) G'
    let Q : Through Y := ⟨⨁ fun _ : Fin n => q.obj,
      through.trans (Y := q.obj) ⟨n, fun s => biproduct.π (fun _ : Fin n => q.obj) s,
        fun s => biproduct.ι (fun _ : Fin n => q.obj) s, biproduct.total⟩ q.2⟩
    let ι : Fin n → (q ⟶ Q) := fun s =>
      ObjectProperty.homMk (biproduct.ι (fun _ : Fin n => q.obj) s)
    let π : Fin n → (Q ⟶ q) := fun s =>
      ObjectProperty.homMk (biproduct.π (fun _ : Fin n => q.obj) s)
    refine throughHom_essImage_of_retract ⟨Q, ⟨Iso.refl _⟩⟩
      { i := ∑ s, a s ≫ φ.inv ≫ (throughHom Y).map (ι s)
        r := ∑ s, (throughHom Y).map (π s) ≫ φ.hom ≫ b s
        retract := ?_ }
    rw [Preadditive.sum_comp, ← hab]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single s]
    · have h : ι s ≫ π s = 𝟙 q := ObjectProperty.hom_ext _ (biproduct.ι_π_self _ s)
      rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, h,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
    · intro r _ hr
      have h : ι s ≫ π r = 0 := ObjectProperty.hom_ext _ (biproduct.ι_π_ne _ hr.symm)
      rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, h, Functor.map_zero,
        zero_comp, comp_zero, comp_zero]
    · simp
  let X : P → Through Y := fun p => (himg p).witness
  let φ : ∀ p, (throughHom Y).obj (X p) ≅ G'.obj p := fun p => (himg p).getIso
  let H : P ⥤ Through Y :=
    { obj := X
      map := fun {p q} f => (throughHom Y).preimage ((φ p).hom ≫ G'.map f ≫ (φ q).inv)
      map_id := fun p => (throughHom Y).map_injective (by simp)
      map_comp := fun f g => (throughHom Y).map_injective (by simp) }
  have e : H ⋙ throughHom Y ≅ G' := NatIso.ofComponents φ (fun f => by simp [H, X])
  have hadd : H.Additive :=
    ⟨fun {p q f g} => (throughHom Y).map_injective (by simp [H, Functor.map_add])⟩
  have hHlin : H.Linear k :=
    ⟨fun {p q} f c => (throughHom Y).map_injective (by simp [H, Functor.map_smul])⟩
  exact ⟨H ⋙ (through Y).ι, fun p => (X p).2, inferInstance, inferInstance,
    ⟨NatIso.ofComponents (fun p => e.app p) fun f => e.hom.naturality f⟩⟩

/-- In a finite semisimple category in which every simple object is a retract of `t`, every object
passes through `t`. -/
theorem through_of_forall_simple [TensorCat.IsSemisimple P] {t : P}
    (h : ∀ S : P, Simple S → Nonempty (Retract S t)) (p : P) : through t p := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject p
  let r := fun s => (h (S s) (hS s)).some
  refine ⟨n, fun s => e.hom ≫ b.π s ≫ (r s).i, fun s => (r s).r ≫ b.ι s ≫ e.inv, ?_⟩
  have htot : ∑ s, b.π s ≫ b.ι s = 𝟙 b.pt := IsBilimit.total hb
  calc ∑ s, (e.hom ≫ b.π s ≫ (r s).i) ≫ (r s).r ≫ b.ι s ≫ e.inv
      = e.hom ≫ (∑ s, b.π s ≫ b.ι s) ≫ e.inv := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 p := by simp [htot]

end HigherFusion
