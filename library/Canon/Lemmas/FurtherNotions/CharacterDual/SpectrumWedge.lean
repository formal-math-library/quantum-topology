/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction

/-!
# Wedges of spectra of simplicial sets

The wedge of a family of spectra of pointed simplicial sets is taken level by level.  Families of
coherent maps out of it are the families of families out of the summands.

## Main definitions

* `FurtherNotions.CharacterDual.wedge`: the wedge of spectra.
* `FurtherNotions.CharacterDual.wedge.ι`: the inclusion of a summand.
* `FurtherNotions.CharacterDual.wedge.family`: a coherent family given on the summands.
* `FurtherNotions.CharacterDual.wedge.desc`: a map of spectra given on the summands.
* `FurtherNotions.CharacterDual.wedge.keep`: the map that keeps some of the summands.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram CobordismProgram.CoherentSpectrumMap

noncomputable section

namespace FurtherNotions.CharacterDual

variable {J : Type u} (E : J → SSet.Spectrum.{u})

namespace wedge

/-- The base points of the summands are one point. -/
inductive Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Option (Σ j, ((E j).X n).obj k) → Option (Σ j, ((E j).X n).obj k) → Prop where
  /-- The base point of a summand is the common one. -/
  | base (j : J) : Rel n k (some ⟨j, baseAt (E j) n k⟩) none

/-- The simplices of a level of the wedge. -/
abbrev Simplex (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u := Quot (Rel E n k)

variable {E} {n : ℕ} {k : SimplexCategoryᵒᵖ} {T : Type*}

/-- The common base point. -/
def pt : Simplex E n k := Quot.mk _ none

/-- The simplex of the wedge of a simplex of a summand. -/
def inc (j : J) (x : ((E j).X n).obj k) : Simplex E n k := Quot.mk _ (some ⟨j, x⟩)

/-- The base point of a summand in the wedge. -/
theorem inc_base (j : J) : inc j (baseAt (E j) n k) = pt := Quot.sound (Rel.base j)

/-- A function on the wedge given on the summands. -/
def lift (t : T) (f : ∀ j, ((E j).X n).obj k → T) (h : ∀ j, f j (baseAt (E j) n k) = t) :
    Simplex E n k → T :=
  Quot.lift (fun o => o.elim t fun p => f p.1 p.2) fun _ _ r => by
    obtain ⟨j⟩ := r
    exact h j

/-- A simplex of the wedge is the base point or one of a summand. -/
theorem ind {P : Simplex E n k → Prop} (h : P pt) (h' : ∀ j x, P (inc j x)) (q : Simplex E n k) :
    P q :=
  Quot.ind (fun o => match o with
    | none => h
    | some p => h' p.1 p.2) q

/-- The suspended point of a summand is natural. -/
theorem map_σ (F : SSet.Spectrum.{u}) {l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (x : (F.X n).obj k)
    (e : (Δ[1] : SSet.{u}).obj k) : (F.X (n + 1)).map θ ((F.σ n).app k (x, e)) =
      (F.σ n).app l ((F.X n).map θ x, (Δ[1] : SSet.{u}).map θ e) :=
  (NatTrans.naturality_apply (F.σ n) θ ((x, e) : (F.X n ⊗ Δ[1]).obj k)).symm

/-- Base points are natural. -/
theorem map_baseAt (F : SSet.Spectrum.{u}) (n : ℕ) {l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (F.X n).map θ (baseAt F n k) = baseAt F n l :=
  (NatTrans.naturality_apply (F.base n) θ PUnit.unit).symm

end wedge

open wedge

/-- A level of the wedge of spectra. -/
def wedge.level (n : ℕ) : SSet.{u} where
  obj k := Simplex E n k
  map {k l} θ := ↾lift pt (fun j x => inc j (((E j).X n).map θ x)) fun j =>
    (congrArg (inc j) (map_baseAt (E j) n θ)).trans (inc_base j)
  map_id k := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using ind with
    | h => rfl
    | h' j x => exact congrArg (inc j) (((E j).X n).map_id_apply k x)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using ind with
    | h => rfl
    | h' j x => exact congrArg (inc j) (((E j).X n).map_comp_apply θ θ' x)

/-- **The wedge of spectra** of pointed simplicial sets, level by level. -/
def wedge : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (level E)
    (fun n => { app := fun k => ↾fun _ => (pt : Simplex E n k) })
    (fun n =>
      { app := fun k => ↾fun p => lift (pt : Simplex E (n + 1) k)
          (fun j x => inc j (((E j).σ n).app k (x, p.2)))
          (fun j => (congrArg (inc j) (σ_base_apply (E j) n k p.2)).trans (inc_base j)) p.1
        naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun p => by
          obtain ⟨q, e⟩ := p
          induction q using ind with
          | h => rfl
          | h' j x => exact congrArg (inc j) (map_σ (E j) θ x e).symm })
    (fun n => rfl)
    (fun n => by
      ext k ⟨q, e⟩
      induction q using ind with
      | h => rfl
      | h' j x => exact (congrArg (inc j) (σ_boundary_apply (E j) n k x e.2)).trans (inc_base j))

namespace wedge

variable {E} {F : SSet.Spectrum.{u}} {K : SSet.{u}}

/-- The inclusion of a summand. -/
def ι (j : J) : E j ⟶ wedge E :=
  SSet.Spectrum.Hom.mk (fun n => { app := fun k => ↾fun x => (inc j x : Simplex E n k) })
    (fun n => by ext k _; exact inc_base j) fun _ => rfl

/-- Coherent families out of the wedge that agree on the summands are equal. -/
theorem family_ext {a b : CoherentSpectrumMap (wedge E) F K}
    (h : ∀ j, source (ι j) a = source (ι j) b) : a = b := by
  refine ext_apply (fun n k q κ => ?_) fun n k q κ e t => ?_
  · induction q using ind with
    | h => exact (app_base_apply a n k κ).trans (app_base_apply b n k κ).symm
    | h' j x =>
      exact congrArg (fun c : CoherentSpectrumMap (E j) F K => (c.app n).app k (x, κ)) (h j)
  · induction q using ind with
    | h => exact (homotopy_base_apply a n k κ e t).trans (homotopy_base_apply b n k κ e t).symm
    | h' j x =>
      exact congrArg (fun c : CoherentSpectrumMap (E j) F K =>
        (c.homotopy n).app k (((x, κ), e), t)) (h j)

/-- **A coherent family out of the wedge** given on the summands. -/
def family (c : ∀ j, CoherentSpectrumMap (E j) F K) : CoherentSpectrumMap (wedge E) F K :=
  ofApply
    (fun n =>
      { app := fun k => ↾fun p => lift (E := E) (baseAt F n k)
          (fun j x => ((c j).app n).app k (x, p.2)) (fun j => app_base_apply (c j) n k p.2) p.1
        naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun p => by
          obtain ⟨q, κ⟩ := p
          induction q using ind with
          | h => exact (map_baseAt F n θ).symm
          | h' j x =>
            exact NatTrans.naturality_apply ((c j).app n) θ ((x, κ) : ((E j).X n ⊗ K).obj k) })
    (fun n =>
      { app := fun k => ↾fun p => lift (E := E) (baseAt F (n + 1) k)
          (fun j x => ((c j).homotopy n).app k (((x, p.1.1.2), p.1.2), p.2))
          (fun j => homotopy_base_apply (c j) n k p.1.1.2 p.1.2 p.2) p.1.1.1
        naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun p => by
          obtain ⟨⟨⟨q, κ⟩, e⟩, t⟩ := p
          induction q using ind with
          | h => exact (map_baseAt F (n + 1) θ).symm
          | h' j x =>
            exact NatTrans.naturality_apply ((c j).homotopy n) θ
              ((((x, κ), e), t) : ((((E j).X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k) })
    (fun _ _ _ => rfl)
    (fun n k q κ e => by
      induction q using ind with
      | h => rfl
      | h' j x => exact homotopy_zero_apply (c j) n k x κ e)
    (fun n k q κ e => by
      induction q using ind with
      | h => exact (σ_base_apply F n k e).symm
      | h' j x => exact homotopy_one_apply (c j) n k x κ e)
    (fun _ _ _ _ _ => rfl)
    fun n k q κ e t he => by
      induction q using ind with
      | h => rfl
      | h' j x => exact homotopy_boundary_apply (c j) n k x κ he t

/-- The family on a summand. -/
theorem source_family (c : ∀ j, CoherentSpectrumMap (E j) F K) (j : J) :
    source (ι j) (family c) = c j :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- **A map of spectra out of the wedge** given on the summands. -/
def desc (f : ∀ j, E j ⟶ F) : wedge E ⟶ F :=
  SSet.Spectrum.Hom.mk
    (fun n =>
      { app := fun k => ↾fun q => lift (E := E) (baseAt F n k) (fun j x => ((f j).app n).app k x)
          (fun j => hom_base_apply (f j) n k) q
        naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun q => by
          induction q using ind with
          | h => exact (map_baseAt F n θ).symm
          | h' j x => exact NatTrans.naturality_apply ((f j).app n) θ x })
    (fun n => rfl)
    fun n => by
      ext k ⟨q, e⟩
      induction q using ind with
      | h => exact (σ_base_apply F n k e).symm
      | h' j x => exact hom_σ_apply (f j) n k x e

/-- The map on a summand. -/
theorem ι_desc (f : ∀ j, E j ⟶ F) (j : J) : ι j ≫ desc f = f j := rfl

/-- The map of spectra that takes only the base points. -/
def zero (E F : SSet.Spectrum.{u}) : E ⟶ F :=
  SSet.Spectrum.Hom.mk (fun n => toUnit (E.X n) ≫ F.base n) (fun n => rfl) fun n => by
    ext k ⟨x, e⟩
    exact (σ_base_apply F n k e).symm

open scoped Classical in
variable (E) in
/-- **The map that keeps the summands of a set** and collapses the others. -/
def keep (s : Set J) : wedge E ⟶ wedge E :=
  desc fun j => if j ∈ s then ι j else zero (E j) (wedge E)

/-- A summand of the set is kept. -/
theorem ι_keep_of_mem {s : Set J} {j : J} (h : j ∈ s) : ι j ≫ keep E s = ι j :=
  (ι_desc _ j).trans (if_pos h)

/-- A summand outside the set is collapsed. -/
theorem ι_keep_of_notMem {s : Set J} {j : J} (h : j ∉ s) :
    ι j ≫ keep E s = zero (E j) (wedge E) :=
  (ι_desc _ j).trans (if_neg h)

end wedge

end FurtherNotions.CharacterDual
