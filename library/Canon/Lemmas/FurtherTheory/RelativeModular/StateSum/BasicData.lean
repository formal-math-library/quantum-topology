/-
The basic data as the proof of the invariance of the state sum uses them.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives

/-!
# The basic data as the proof uses them

The labels of a degree are its representatives outside `X`, none in `X`, as a finite set. The
other files read a system of representatives, the states and the multiplicative law of a weight
through the labels only, and the semisimplicity of the generic degrees through
`SpineCalculus.exists_simple_splitting`.

## Main definitions

* `SpineCalculus.degreeLabels`: the labels of a degree.
* `SpineCalculus.IsRepresentingFamily`: pairwise non-isomorphic objects that meet every simple
  class of a degree.

## Main results

* `SpineCalculus.isRepresentingFamily_degreeLabels`, `SpineCalculus.exists_dual_label`: the laws
  of the labels.
* `SpineCalculus.mem_states_iff_degreeLabels`: the states in terms of labels.
* `SpineCalculus.weight_eq_sum_degreeLabels`: the multiplicative law of a weight.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TuraevViro

universe w₁ w v u

namespace SpineCalculus

open RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- The objects `S j` are simple of degree `g`, two of them are not isomorphic and every simple
object of degree `g` is isomorphic to one of them. -/
def IsRepresentingFamily (k : Type w) [Field k] [Linear k C] (𝒞 : G → ObjectProperty C) (g : G)
    {ν : Type*} (S : ν → C) : Prop :=
  (∀ j, 𝒞 g (S j) ∧ ModifiedTrace.IsSimple k (S j)) ∧
    (Pairwise fun j j' => IsEmpty (S j ≅ S j')) ∧
      ∀ V, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃ j, Nonempty (V ≅ S j)

open Classical in
/-- The labels of a degree: the representatives outside `X`, none in `X`. -/
noncomputable def degreeLabels (A : RepresentativeSystem k 𝒞 X) (g : G) : Finset C :=
  if hg : g ∉ X then (A.finite g hg).toFinset else ∅

/-- The labels of a degree outside `X` are its representatives. -/
theorem mem_degreeLabels {A : RepresentativeSystem k 𝒞 X} {g : G} {x : C} :
    x ∈ degreeLabels A g ↔ g ∉ X ∧ x ∈ A.reps g := by
  by_cases hg : g ∈ X <;> simp [degreeLabels, hg]

variable {A : RepresentativeSystem k 𝒞 X} {g : G} {x : C}

/-- A degree with a label is generic. -/
theorem notMem_of_mem_degreeLabels (hx : x ∈ degreeLabels A g) : g ∉ X :=
  (mem_degreeLabels.1 hx).1

/-- A label has its degree. -/
theorem degree_of_mem (hx : x ∈ degreeLabels A g) : 𝒞 g x :=
  (A.mem g x (mem_degreeLabels.1 hx).2).1

/-- A label is generic simple. -/
theorem isGenericSimple_of_mem (hx : x ∈ degreeLabels A g) : IsGenericSimple k 𝒞 X x :=
  ⟨(A.mem g x (mem_degreeLabels.1 hx).2).2, g, notMem_of_mem_degreeLabels hx, degree_of_mem hx⟩

/-- Isomorphic labels of one degree are equal. -/
theorem eq_of_iso_label {y : C} (hx : x ∈ degreeLabels A g) (hy : y ∈ degreeLabels A g)
    (e : x ≅ y) : x = y :=
  A.eq_of_iso g x (mem_degreeLabels.1 hx).2 y (mem_degreeLabels.1 hy).2 e

variable (A) in
/-- Every simple object of a generic degree is isomorphic to a label of that degree. -/
theorem exists_label_iso (hg : g ∉ X) {V : C} (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) :
    ∃ y ∈ degreeLabels A g, Nonempty (V ≅ y) :=
  let ⟨W, hW, e⟩ := A.exists_iso g hg V hV hs
  ⟨W, mem_degreeLabels.2 ⟨hg, hW⟩, e⟩

/-- The dual of a label is isomorphic to a label of the opposite degree, if that is generic. -/
theorem exists_dual_label (hx : x ∈ degreeLabels A g) (hg : -g ∉ X) :
    ∃ y ∈ degreeLabels A (-g), Nonempty ((xᘁ : C) ≅ y) :=
  let ⟨W, hW, e⟩ := A.exists_dual g x (mem_degreeLabels.1 hx).2
  ⟨W, mem_degreeLabels.2 ⟨hg, hW⟩, e⟩

variable (A) in
/-- The labels of a degree outside `X` form a representing family. -/
theorem isRepresentingFamily_degreeLabels (hg : g ∉ X) :
    IsRepresentingFamily k 𝒞 g (fun x : ↥(degreeLabels A g) => (x : C)) :=
  ⟨fun x => ⟨degree_of_mem x.2, (isGenericSimple_of_mem x.2).1⟩,
    fun x y h => ⟨fun e => h (Subtype.ext (eq_of_iso_label x.2 y.2 e))⟩,
    fun _ hV hs =>
      let ⟨W, hW, e⟩ := exists_label_iso A hg hV hs
      ⟨⟨W, hW⟩, e⟩⟩

/-- The states of an admissible colouring are the labellings by labels. -/
theorem mem_states_iff_degreeLabels {M : Type*} [TopologicalSpace M] {L : Set M}
    {H : HTriangulation M L} {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) {ε : H.EdgeDirection}
    {c : H.tri.Edge → C} :
    c ∈ H.states Φ ε A ↔ ∀ t a b (h : a ≠ b), ε.forward t a b = true →
      c (H.edgeBetween t a b h) ∈ degreeLabels A (Φ.value t a b) :=
  ⟨fun hc t a b h hf => mem_degreeLabels.2 ⟨hΦ t a b h, hc t a b h hf⟩,
    fun hc t a b h hf => (mem_degreeLabels.1 (hc t a b h hf)).2⟩

/-- The multiplicative law of a weight, over the labels. -/
theorem weight_eq_sum_degreeLabels {b : C → k} (hb : IsStateSumWeight k 𝒞 X b) {g₁ g₂ : G}
    (h₁ : g₁ ∉ X) (h₂ : g₂ ∉ X) {V : C} (hV : V ∈ degreeLabels A (g₁ + g₂)) :
    b V = ∑ V₁ ∈ degreeLabels A g₁, ∑ V₂ ∈ degreeLabels A g₂,
      b V₁ * b V₂ * (Module.finrank k (V ⟶ V₁ ⊗ V₂) : k) := by
  rw [hb.fusion A g₁ g₂ h₁ h₂ (notMem_of_mem_degreeLabels hV) V (mem_degreeLabels.1 hV).2]
  simp [degreeLabels, h₁, h₂]

/-- An object of generic degree splits into simple objects of that degree. -/
theorem exists_simple_splitting (hC : IsRelativeSpherical k 𝒞 X d) (hg : g ∉ X) {P : C}
    (hP : 𝒞 g P) :
    ∃ (n : ℕ) (W : Fin n → C) (p : ∀ t, P ⟶ W t) (i : ∀ t, W t ⟶ P),
      (∀ t, 𝒞 g (W t) ∧ ModifiedTrace.IsSimple k (W t)) ∧ ∑ t, p t ≫ i t = 𝟙 P := by
  obtain ⟨n, W, b, rfl, ⟨hb⟩, hW⟩ := hC.generic_semisimple g hg P hP
  exact ⟨n, W, b.π, b.ι, hW, IsBilimit.total hb⟩

end SpineCalculus
