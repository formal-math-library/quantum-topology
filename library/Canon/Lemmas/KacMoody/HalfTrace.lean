/-
Traces on Rouquier's monoidal category of quiver Hecke algebras and on its shifted objects.
-/
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KLR.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces on the category `B`

Two lemmas on classes of images of idempotents in a split Grothendieck category
(`KacMoody.classOf_eq_add_of_factor` and its graded version), and five traces on the
2-categories presented with the generators of Rouquier's category `B`, which tell classes in
the split Grothendieck rings apart:

* `KacMoody.wordTrace`: the constant term on the endomorphisms of a word on which the constant
  term kills the relations.
* `KacMoody.shiftTrace`: the constant term on the endomorphisms of the unit object with a given
  grading shift.
* `KacMoody.shiftedWordTrace`: the constant term on the endomorphisms of a word with any
  grading shift; it gives `KacMoody.classOfShiftedIdem_ne_of_word_ne`: the class of that word
  is not the class of another word, whatever the shifts.
* `KacMoody.twoTrace`: for one colour, the trace of the two-strand model on the endomorphisms
  of the words of length two.
* `KacMoody.twoShiftTrace`: for one colour, the graded trace of the two-strand model on the
  endomorphisms of the words of length two with a grading shift; it gives
  `KacMoody.classOfShiftedIdem_two_eq_add`: if `E E` with the shift `t` has the class of the
  sum of two images of `b_2` with the shifts `a` and `b`, then `{a, b} = {t, t + c}`, where `c`
  is the degree of the dot.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

section Split

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

/-- If the complement `𝟙 - e` of an idempotent `e` of a 1-morphism `f` factors as `η ≫ θ`
through a 1-morphism `g` on which `θ ≫ η` is an idempotent `e'`, then the class of `f` is the
sum of the classes of the images of `e` and of `e'`. -/
theorem classOf_eq_add_of_factor {a b : B} {f g : a ⟶ b} {e : f ⟶ f} {e' : g ⟶ g}
    (he : e ≫ e = e) (he' : e' ≫ e' = e') (η : f ⟶ g) (θ : g ⟶ f) (h₁ : η ≫ θ = 𝟙 f - e)
    (h₂ : θ ≫ η = e') :
    SplitGrothendieck.classOf f =
      SplitGrothendieck.classOfIdem f e he + SplitGrothendieck.classOfIdem g e' he' := by
  have hc : (𝟙 f - e) ≫ (𝟙 f - e) = 𝟙 f - e := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, he, Category.id_comp,
      Category.id_comp, Category.comp_id, sub_self, sub_zero]
  have h₁₂ : e ≫ (𝟙 f - e) = 0 := by
    rw [Preadditive.comp_sub, he, Category.comp_id, sub_self]
  have h₂₁ : (𝟙 f - e) ≫ e = 0 := by
    rw [Preadditive.sub_comp, he, Category.id_comp, sub_self]
  have hs := SplitGrothendieck.classOfIdem_add f e (𝟙 f - e) he hc h₁₂ h₂₁
  rw [← SplitGrothendieck.classOfIdem_eq_of_factor hc he' η θ h₁ h₂, ← hs]
  exact SplitGrothendieck.classOfIdem_congr f (by abel) _ _

end Split

section GradedSplit

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The class of a shifted 1-morphism with an idempotent only depends on the shift and on the
idempotent. -/
theorem classOfShiftedIdem_congr {a b : B} (f : a ⟶ b) {t t' : ℤ} {e e' : f ⟶ f} (ht : t = t')
    (h : e = e') (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ Grading.deg f f 0) :
    SplitGrothendieck.classOfShiftedIdem f t e he hdeg =
      SplitGrothendieck.classOfShiftedIdem f t' e' he' hdeg' := by
  subst ht
  subst h
  rfl

/-- If the complement `𝟙 - e` of an idempotent `e` of degree zero of a 1-morphism `f` factors
as `η ≫ θ` through a 1-morphism `g`, with `η` of degree `t - t'` and `θ` of degree `t' - t`,
and `θ ≫ η` is an idempotent `e'`, then the class of `f` shifted by `t` is the sum of the
classes of the image of `e` shifted by `t` and of the image of `e'` shifted by `t'`. -/
theorem classOfShiftedIdem_eq_add_of_factor {a b : B} {f g : a ⟶ b} (t t' : ℤ) {e : f ⟶ f}
    {e' : g ⟶ g} (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ Grading.deg g g 0) (η : f ⟶ g) (θ : g ⟶ f)
    (hη : η ∈ Grading.deg f g (t - t')) (hθ : θ ∈ Grading.deg g f (t' - t))
    (h₁ : η ≫ θ = 𝟙 f - e) (h₂ : θ ≫ η = e') :
    SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem f t e he hdeg +
        SplitGrothendieck.classOfShiftedIdem g t' e' he' hdeg' :=
  classOf_eq_add_of_factor (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
    (f := (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (g := (Shifted.Hom.mk g t' : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (e := ⟨e, Grading.mem_of_eq (sub_self t).symm hdeg⟩)
    (e' := ⟨e', Grading.mem_of_eq (sub_self t').symm hdeg'⟩) (Subtype.ext he) (Subtype.ext he')
    ⟨η, hη⟩ ⟨θ, hθ⟩ (Subtype.ext h₁) (Subtype.ext h₂)

end GradedSplit

section WordTrace

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}

open Classical in
/-- The constant-term trace at a word `w` on which the constant term kills the relations: on
the endomorphisms of `w` it is the constant term of a span of diagrams, and it is zero on the
endomorphisms of the other words. -/
noncomputable def wordTrace (w : List I)
    (hw : ∀ m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod R () w w, constForm k m = 0)
    (X : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk ()) : (X ⟶ X) →+
          k :=
  if h : X.1 = w then
    (Hom₂.lift (constForm k).toLinearMap (x := X.1) (y := X.1) (fun m hm => by
      rw [h] at hm
      exact hw m hm)).toAddMonoidHom
  else 0

variable {w : List I}
  (hw : ∀ m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
    HalfGen.cod R () w w, constForm k m = 0)

/-- The value of the constant-term trace at `w` on the class of a span of diagrams from `w` to
itself. -/
theorem wordTrace_cell
    {X : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk ()}
    (h : X.1 = w) {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () X.1 X.1) :
    wordTrace w hw X (cell X X m hm) = constForm k m := by
  rw [wordTrace, dif_pos h]
  rfl

/-- The constant-term trace at `w` vanishes on the endomorphisms of the other words. -/
theorem wordTrace_of_ne
    {X : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk ()}
    (h : X.1 ≠ w) (η : X ⟶ X) : wordTrace w hw X η = 0 := by
  rw [wordTrace, dif_neg h]
  rfl

/-- The constant-term trace at a word is a trace. -/
theorem wordTrace_comm
    {X Y : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk ()}
    (f : X ⟶ Y) (g : Y ⟶ X) : wordTrace w hw X (f ≫ g) = wordTrace w hw Y (g ≫ f) := by
  obtain ⟨m, hm, rfl⟩ := exists_cell f
  obtain ⟨n, hn, rfl⟩ := exists_cell g
  rw [cell_comp_cell, cell_comp_cell]
  by_cases hX : X.1 = w
  · by_cases hY : Y.1 = w
    · rw [wordTrace_cell hw hX, wordTrace_cell hw hY, map_mul, map_mul, mul_comm]
    · rw [wordTrace_cell hw hX, wordTrace_of_ne hw hY, map_mul,
        constForm_eq_zero_of_mem_cells_of_ne (by rw [hX]; exact Ne.symm hY) hm, zero_mul]
  · by_cases hY : Y.1 = w
    · rw [wordTrace_cell hw hY, wordTrace_of_ne hw hX, map_mul,
        constForm_eq_zero_of_mem_cells_of_ne (by rw [hY]; exact hX) hm, mul_zero]
    · rw [wordTrace_of_ne hw hX, wordTrace_of_ne hw hY]

end WordTrace

section ShiftTrace

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}

/-- A span of diagrams from the empty word to itself is a scalar multiple of the empty
diagram. -/
theorem exists_eq_algebraMap_of_mem_cells_nil {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () [] []) : ∃ c : k, m = algebraMap k _ c := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    cases d with
    | nil => exact ⟨1, by simp⟩
    | cons l d =>
      obtain ⟨-, -, h3, -⟩ := hd
      rcases l with ⟨u, ⟨s, (_ | t)⟩, v⟩ <;> simp [HalfGen.dom] at h3
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨c, rfl⟩ := ih
    obtain ⟨c', rfl⟩ := ih'
    exact ⟨c + c', by simp⟩
  | smul a _ _ ih =>
    obtain ⟨c, rfl⟩ := ih
    exact ⟨a * c, by simp [Algebra.smul_def]⟩

variable (gdeg : HalfGen I → ℤ)
  (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k (fun (_ : I) (a : Unit) => a)
    (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)

/-- In a grading by degrees of the generators, a 2-morphism of nonzero degree between
1-morphisms with empty words is zero. -/
theorem eq_zero_of_mem_deg_of_nil
    {X Y : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk ()}
    (hX : X.1 = []) (hY : Y.1 = []) {n : ℤ} (hn : n ≠ 0) {η : X ⟶ Y}
    (hη : η ∈ (PresentedBicategory.grading gdeg hR).deg X Y n) : η = 0 := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  have hm' := hm
  rw [hX, hY] at hm'
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_mem_cells_nil hm'
  have h0 : cell X Y (algebraMap k _ c) hm ∈ (PresentedBicategory.grading gdeg hR).deg X Y 0 :=
    mk_mem_grading_deg gdeg hR hm (algebraMap_mem_homogeneousPart c)
  have hind := ((PresentedBicategory.grading gdeg hR).isInternal X Y).addSubgroup_iSupIndep
  exact AddSubgroup.disjoint_def.1 (hind.pairwiseDisjoint hn) hη h0

variable (h0 : ∀ m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
    HalfGen.cod R () [] [], constForm k m = 0)

open Classical in
/-- The constant-term trace at the unit object with grading shift `t`, on the category of
shifted 1-morphisms of a graded presented 2-category on the generators of `B`: the constant
term on the endomorphisms of the empty word with shift `t`, and zero elsewhere. -/
noncomputable def shiftTrace (t : ℤ) :
    letI := PresentedBicategory.grading gdeg hR
    ∀ X : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R)) ⟶ Shifted.mk (PresentedBicategory.mk
          ()), (X ⟶ X) →+ k :=
  letI := PresentedBicategory.grading gdeg hR
  fun X => if X.shift = t then
    (wordTrace [] h0 X.hom).comp (AddSubgroup.subtype (Grading.deg X.hom X.hom (X.shift - X.shift)))
  else 0

/-- The constant-term trace at the unit object with shift `t` is a trace. -/
theorem shiftTrace_comm (t : ℤ) :
    letI := PresentedBicategory.grading gdeg hR
    ∀ {X Y : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit)
        => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R)) ⟶ Shifted.mk (PresentedBicategory.mk
          ())}
      (f : X ⟶ Y) (g : Y ⟶ X),
      shiftTrace gdeg hR h0 t X (f ≫ g) = shiftTrace gdeg hR h0 t Y (g ≫ f) := by
  let _ := PresentedBicategory.grading gdeg hR
  intro X Y f g
  have key : ∀ {X Y : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a
      : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R)) ⟶ Shifted.mk (PresentedBicategory.mk
          ())}
      (f : X ⟶ Y) (g : Y ⟶ X), X.shift ≠ Y.shift → wordTrace [] h0 X.hom (f.1 ≫ g.1) = 0 := by
    intro X Y f g hne
    by_cases hX : X.hom.1 = []
    · by_cases hY : Y.hom.1 = []
      · rw [eq_zero_of_mem_deg_of_nil gdeg hR hX hY (sub_ne_zero.2 hne) f.2, Limits.zero_comp,
          map_zero]
      · rw [wordTrace_comm h0 f.1 g.1, wordTrace_of_ne h0 hY]
    · exact wordTrace_of_ne h0 hX _
  by_cases hX : X.shift = t
  · by_cases hY : Y.shift = t
    · rw [shiftTrace, if_pos hX, shiftTrace, if_pos hY]
      exact wordTrace_comm h0 f.1 g.1
    · rw [shiftTrace, if_pos hX, shiftTrace, if_neg hY]
      exact key f g (by rw [hX]; exact Ne.symm hY)
  · by_cases hY : Y.shift = t
    · rw [shiftTrace, if_neg hX, shiftTrace, if_pos hY]
      exact (key g f (by rw [hY]; exact Ne.symm hX)).symm
    · rw [shiftTrace, if_neg hX, shiftTrace, if_neg hY]
      rfl

/-- The constant-term trace at the unit object with shift `t` takes the value `1` on the
identity of the unit object with shift `t`. -/
theorem shiftTrace_id (t : ℤ) :
    letI := PresentedBicategory.grading gdeg hR
    shiftTrace gdeg hR h0 t (Shifted.Hom.mk (𝟙 _) t :
      Shifted.Hom (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R))
        (Shifted.mk (PresentedBicategory.mk ()))) (𝟙 _) = 1 := by
  let _ := PresentedBicategory.grading gdeg hR
  rw [shiftTrace, if_pos rfl]
  refine (wordTrace_cell h0 (X := 𝟙 (PresentedBicategory.mk () : PresentedBicategory k
    (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R)) rfl
    (one_mem_cells _ _)).trans ?_
  exact map_one _

/-- The constant-term trace at the unit object with shift `t` vanishes on the endomorphisms of
the 1-morphisms with another shift. -/
theorem shiftTrace_of_ne {t : ℤ} :
    letI := PresentedBicategory.grading gdeg hR
    ∀ {X : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R)) ⟶ Shifted.mk (PresentedBicategory.mk
          ())},
      X.shift ≠ t → ∀ η : X ⟶ X, shiftTrace gdeg hR h0 t X η = 0 := by
  let _ := PresentedBicategory.grading gdeg hR
  intro X h η
  rw [shiftTrace, if_neg h]
  rfl

end ShiftTrace

section ShiftedWordTrace

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}
  (gdeg : HalfGen I → ℤ)
  (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k (fun (_ : I) (a : Unit) => a)
    (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
  {w : List I}
  (hw : ∀ m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
    HalfGen.cod R () w w, constForm k m = 0)

/-- The constant-term trace at a word `w` on the category of shifted 1-morphisms of a graded
presented 2-category on the generators of `B`: the constant term on the endomorphisms of `w`
with any grading shift, and zero on the endomorphisms of the other words. -/
noncomputable def shiftedWordTrace :
    letI := PresentedBicategory.grading gdeg hR
    ∀ X : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R)) ⟶ Shifted.mk (PresentedBicategory.mk
          ()), (X ⟶ X) →+ k :=
  letI := PresentedBicategory.grading gdeg hR
  fun X =>
    (wordTrace w hw X.hom).comp (AddSubgroup.subtype (Grading.deg X.hom X.hom (X.shift - X.shift)))

/-- The constant-term trace at a word on the shifted 1-morphisms is a trace. -/
theorem shiftedWordTrace_comm :
    letI := PresentedBicategory.grading gdeg hR
    ∀ {X Y : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit)
        => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R)) ⟶ Shifted.mk (PresentedBicategory.mk
          ())}
      (f : X ⟶ Y) (g : Y ⟶ X),
      shiftedWordTrace gdeg hR hw X (f ≫ g) = shiftedWordTrace gdeg hR hw Y (g ≫ f) := by
  let _ := PresentedBicategory.grading gdeg hR
  intro X Y f g
  exact wordTrace_comm hw f.1 g.1

/-- In the split Grothendieck category of the shifted 1-morphisms, the class of a word `w` on
which the constant term kills the relations, with any grading shift, is not the class of
another word with any grading shift. -/
theorem classOfShiftedIdem_ne_of_word_ne [Nontrivial k]
    (hw : ∀ m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod R () w w, constForm k m = 0)
    {X Y : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk ()}
    (hX : X.1 = w) (hY : Y.1 ≠ w) (s t : ℤ) :
    letI := PresentedBicategory.grading gdeg hR
    SplitGrothendieck.classOfShiftedIdem X s (𝟙 X) (Category.id_comp _) (Grading.id_mem _) ≠
      SplitGrothendieck.classOfShiftedIdem Y t (𝟙 Y) (Category.id_comp _) (Grading.id_mem _) := by
  let _ := PresentedBicategory.grading gdeg hR
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (B := Shifted (PresentedBicategory k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R))
    (a := Shifted.mk (PresentedBicategory.mk ())) (b := Shifted.mk (PresentedBicategory.mk ()))
    (shiftedWordTrace gdeg hR hw) (fun f g => shiftedWordTrace_comm gdeg hR hw f g)
  intro h
  have h1 := (hχ (Shifted.Hom.mk X s : Shifted.Hom (Shifted.mk (PresentedBicategory.mk ()))
      (Shifted.mk (PresentedBicategory.mk ()))) (𝟙 _) (Category.id_comp _)).trans
    ((wordTrace_cell hw (X := X) hX (one_mem_cells _ _)).trans (map_one _))
  have h2 := (hχ (Shifted.Hom.mk Y t : Shifted.Hom (Shifted.mk (PresentedBicategory.mk ()))
      (Shifted.mk (PresentedBicategory.mk ()))) (𝟙 _) (Category.id_comp _)).trans
    (wordTrace_of_ne hw (X := Y) hY _)
  have h3 := congrArg χ h
  exact one_ne_zero (α := k) (h1.symm.trans (h3.trans h2))

end ShiftedWordTrace

section TwoTrace

variable (k : Type w) [CommRing k]

/-- The trace of the two-strand model, as a linear form on the spans of diagrams. -/
noncomputable def twoTraceForm : PreCell k Unit (HalfGen Unit) →ₗ[k] k :=
  (Matrix.traceLinearMap (Fin 2) k k).comp (twoStrand k).toLinearMap

variable {k} (Q : Unit → Unit → MvPolynomial (Fin 2) k)

open Classical in
/-- The trace of the two-strand model on the endomorphisms of a word of one colour: the trace
of the matrix of a span of diagrams for words of length two, and zero for the other words. -/
noncomputable def twoTrace
    (X : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit) (a : Unit) => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶
          PresentedBicategory.mk ()) :
    (X ⟶ X) →+ k :=
  if h : X.1.length = 2 then
    (Hom₂.lift (twoTraceForm k) (x := X.1) (y := X.1) (fun m hm => by
      rw [twoTraceForm, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        twoStrand_eq_zero_of_mem_ideal Q h hm, map_zero])).toAddMonoidHom
  else 0

/-- The value of the two-strand trace on the class of a span of diagrams between words of
length two. -/
theorem twoTrace_cell
    {X : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit) (a : Unit) => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶
          PresentedBicategory.mk ()}
    (h : X.1.length = 2) {m : PreCell k Unit (HalfGen Unit)}
    (hm : m ∈ cells k (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ())
      HalfGen.dom HalfGen.cod () X.1 X.1) :
    twoTrace Q X (cell X X m hm) = Matrix.trace (twoStrand k m) := by
  rw [twoTrace, dif_pos h]
  rfl

/-- The two-strand trace is a trace. -/
theorem twoTrace_comm
    {X Y : (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit) (a : Unit) => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶
          PresentedBicategory.mk ()}
    (f : X ⟶ Y) (g : Y ⟶ X) : twoTrace Q X (f ≫ g) = twoTrace Q Y (g ≫ f) := by
  obtain ⟨m, hm, rfl⟩ := exists_cell f
  obtain ⟨n, hn, rfl⟩ := exists_cell g
  by_cases hX : X.1.length = 2
  · by_cases hY : Y.1.length = 2
    · rw [cell_comp_cell, cell_comp_cell, twoTrace_cell Q hX, twoTrace_cell Q hY, map_mul,
        map_mul, Matrix.trace_mul_comm]
    · have h0 : m = 0 := eq_zero_of_mem_cells_of_length_ne (by rw [hX]; exact Ne.symm hY) hm
      subst h0
      rw [cell_comp_cell, cell_comp_cell, twoTrace_cell Q hX, zero_mul, map_zero,
        Matrix.trace_zero, twoTrace, dif_neg hY]
      rfl
  · by_cases hY : Y.1.length = 2
    · have h0 : m = 0 := eq_zero_of_mem_cells_of_length_ne (by rw [hY]; exact hX) hm
      subst h0
      rw [cell_comp_cell, cell_comp_cell, twoTrace_cell Q hY, mul_zero, map_zero,
        Matrix.trace_zero, twoTrace, dif_neg hX]
      rfl
    · rw [twoTrace, dif_neg hX, twoTrace, dif_neg hY]
      rfl

end TwoTrace

section TwoShiftTrace

variable {k : Type w} [CommRing k]

/-- In the two-strand model, the matrix of a layer of degree `n`, for the dot of degree `c` and
the crossing of degree `-c`, has its entry `(i, j)` zero unless `(j - i) c = n`. -/
theorem twoStrandLayer_apply_eq_zero (p : Unit → Unit → ℤ) (l : Layer Unit (HalfGen Unit))
    (i j : Fin 2) (hij : ((j : ℤ) - (i : ℤ)) * p () () ≠ halfDeg p l.2.1) :
    twoStrandLayer k l i j = 0 := by
  obtain ⟨u, g, v⟩ := l
  rcases g with ⟨s, (_ | t)⟩
  · simp only [twoStrandLayer]
    split_ifs
    · fin_cases i <;> fin_cases j <;> simp [twoX, halfDeg] at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp [twoX, halfDeg] at hij ⊢
    · rfl
  · simp only [twoStrandLayer]
    split_ifs
    · fin_cases i <;> fin_cases j <;> simp [twoT, halfDeg] at hij ⊢
    · rfl

/-- In the two-strand model with the dot of degree `c` and the crossing of degree `-c`, the
matrix of a homogeneous span of diagrams of degree `n` has its entry `(i, j)` zero unless
`(j - i) c = n`. -/
theorem twoStrand_apply_eq_zero (p : Unit → Unit → ℤ) {m : PreCell k Unit (HalfGen Unit)} {n : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k (halfDeg p) n) :
    ∀ i j : Fin 2, ((j : ℤ) - (i : ℤ)) * p () () ≠ n → twoStrand k m i j = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    induction d with
    | nil =>
      intro i j hij
      rw [List.map_nil, List.prod_nil, map_one, Matrix.one_apply_ne]
      rintro rfl
      simp at hij
    | cons l d ih =>
      intro i j hij
      rw [List.map_cons, List.prod_cons, map_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : ((r : ℤ) - (i : ℤ)) * p () () = halfDeg p l.2.1
      · rw [ih r j (fun h2 => hij (by rw [layersDeg_cons, ← h1, ← h2]; ring)), mul_zero]
      · have h3 : twoStrand k (FreeAlgebra.ι k l) i r = 0 := by
          rw [twoStrand, FreeAlgebra.lift_ι_apply]
          exact twoStrandLayer_apply_eq_zero p l i r h1
        rw [h3, zero_mul]
  | zero => intro i j _; rw [map_zero]; rfl
  | add m m' _ _ ih ih' =>
    intro i j hij
    rw [map_add, Matrix.add_apply, ih i j hij, ih' i j hij, add_zero]
  | smul c m _ ih =>
    intro i j hij
    rw [map_smul, Matrix.smul_apply, ih i j hij, smul_zero]

variable (k)

/-- The graded trace form of the two-strand model, for the dot of degree `c`, at the grading
shift `t` with the parameter `c₀`: the sum of the diagonal entries `i` of the two-strand matrix
with `t = c₀ - i c`. -/
def twoShiftForm (c c₀ t : ℤ) : PreCell k Unit (HalfGen Unit) →ₗ[k] k where
  toFun m := ∑ i : Fin 2, if t = c₀ - (i : ℤ) * c then twoStrand k m i i else 0
  map_add' m m' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [map_add, Matrix.add_apply]
    · rw [add_zero]
  map_smul' a m := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [map_smul, Matrix.smul_apply, RingHom.id_apply]
    · rw [smul_zero]

variable {k}

/-- The graded trace form of the two-strand model kills the relations of `B` between words of
length two. -/
theorem twoShiftForm_eq_zero_of_mem_ideal (Q : Unit → Unit → MvPolynomial (Fin 2) k)
    (c c₀ t : ℤ) {x y : List Unit} (hx : x.length = 2) {m : PreCell k Unit (HalfGen Unit)}
    (hm : m ∈ ideal k (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom
      HalfGen.cod (fun _ x y => halfRel k Q x y) () x y) : twoShiftForm k c c₀ t m = 0 := by
  change ∑ i : Fin 2, (if t = c₀ - (i : ℤ) * c then twoStrand k m i i else 0) = 0
  rw [twoStrand_eq_zero_of_mem_ideal Q hx hm]
  simp

/-- The graded trace form of the two-strand model is a graded trace: on the product of a
homogeneous element of degree `s - t` and a homogeneous element of degree `t - s`, its value at
the shift `s` is its value on the product in the other order at the shift `t`. -/
theorem twoShiftForm_mul_comm (p : Unit → Unit → ℤ) (c₀ : ℤ) {s t : ℤ}
    {m m' : PreCell k Unit (HalfGen Unit)}
    (hm : m ∈ PreCell.homogeneousPart k (halfDeg p) (s - t)) :
    twoShiftForm k (p () ()) c₀ s (m * m') = twoShiftForm k (p () ()) c₀ t (m' * m) := by
  have push : ∀ (P : Prop) [Decidable P] (f : Fin 2 → k),
      (if P then ∑ j, f j else 0) = ∑ j, if P then f j else 0 := by
    intro P _ f
    split_ifs <;> simp
  change ∑ i : Fin 2, (if s = c₀ - (i : ℤ) * p () () then twoStrand k (m * m') i i else 0) =
    ∑ j : Fin 2, (if t = c₀ - (j : ℤ) * p () () then twoStrand k (m' * m) j j else 0)
  simp only [map_mul, Matrix.mul_apply, push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ((j : ℤ) - (i : ℤ)) * p () () = s - t
  · have e : s = c₀ - (i : ℤ) * p () () ↔ t = c₀ - (j : ℤ) * p () () :=
      ⟨fun h' => by linear_combination h' + h, fun h' => by linear_combination h' - h⟩
    rw [if_congr e rfl rfl, mul_comm (twoStrand k m i j)]
  · rw [twoStrand_apply_eq_zero p hm i j h, zero_mul, mul_zero, ite_self, ite_self]

section Trace

variable (Q : Unit → Unit → MvPolynomial (Fin 2) k) (p : Unit → Unit → ℤ)
  (hR : ∀ a x y ρ, ρ ∈ halfRel k Q x y → ρ ∈ cells k (fun (_ : Unit) (a : Unit) => a)
    (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (halfDeg p) n)

open Classical in
/-- The graded trace of the two-strand model with the parameter `c₀`, on the category of
shifted 1-morphisms of the graded category `B` for one colour: on the endomorphisms of a word
of length two with the grading shift `t` it is the sum of the diagonal entries `i` of the
two-strand matrix with `t = c₀ - i c`, where `c` is the degree of the dot, and it is zero on the
endomorphisms of the other words. -/
noncomputable def twoShiftTrace (c₀ : ℤ) :
    letI := PresentedBicategory.grading (halfDeg p) hR
    ∀ X : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit) (a : Unit)
        => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y)) ⟶
        Shifted.mk (PresentedBicategory.mk ()), (X ⟶ X) →+ k :=
  letI := PresentedBicategory.grading (halfDeg p) hR
  fun X => if h : X.hom.1.length = 2 then
    (Hom₂.lift (twoShiftForm k (p () ()) c₀ X.shift) (x := X.hom.1) (y := X.hom.1)
      (fun _ hm => twoShiftForm_eq_zero_of_mem_ideal Q _ _ _ h hm)).toAddMonoidHom.comp
      (AddSubgroup.subtype (Grading.deg X.hom X.hom (X.shift - X.shift)))
  else 0

/-- The value of the graded two-strand trace on the class of a span of diagrams between words
of length two. -/
theorem twoShiftTrace_cell (c₀ : ℤ) :
    letI := PresentedBicategory.grading (halfDeg p) hR
    ∀ {X : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit) (a : Unit)
        => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y)) ⟶
        Shifted.mk (PresentedBicategory.mk ())} (_ : X.hom.1.length = 2) (η : X ⟶ X)
      {m : PreCell k Unit (HalfGen Unit)}
      (hm : m ∈ cells k (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ())
        HalfGen.dom HalfGen.cod () X.hom.1 X.hom.1) (_ : η.1 = cell X.hom X.hom m hm),
      twoShiftTrace Q p hR c₀ X η = twoShiftForm k (p () ()) c₀ X.shift m := by
  let _ := PresentedBicategory.grading (halfDeg p) hR
  intro X h η m hm hη
  obtain ⟨η, hdeg⟩ := η
  subst hη
  rw [twoShiftTrace, dif_pos h]
  rfl

/-- The graded two-strand trace is a trace. -/
theorem twoShiftTrace_comm (c₀ : ℤ) :
    letI := PresentedBicategory.grading (halfDeg p) hR
    ∀ {X Y : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit) (a :
        Unit) => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y)) ⟶
        Shifted.mk (PresentedBicategory.mk ())} (f : X ⟶ Y) (g : Y ⟶ X),
      twoShiftTrace Q p hR c₀ X (f ≫ g) = twoShiftTrace Q p hR c₀ Y (g ≫ f) := by
  let _ := PresentedBicategory.grading (halfDeg p) hR
  intro X Y f g
  obtain ⟨m, hm, hmn, hf⟩ := (mem_grading_deg_iff (halfDeg p) hR).1 f.2
  obtain ⟨m', hm', -, hg⟩ := (mem_grading_deg_iff (halfDeg p) hR).1 g.2
  have hfg : (f ≫ g).1 = cell X.hom X.hom (m * m') (mul_mem_cells hm hm') := by
    change f.1 ≫ g.1 = _
    rw [← hf, ← hg]
    exact cell_comp_cell hm hm'
  have hgf : (g ≫ f).1 = cell Y.hom Y.hom (m' * m) (mul_mem_cells hm' hm) := by
    change g.1 ≫ f.1 = _
    rw [← hf, ← hg]
    exact cell_comp_cell hm' hm
  by_cases hX : X.hom.1.length = 2
  · by_cases hY : Y.hom.1.length = 2
    · rw [twoShiftTrace_cell Q p hR c₀ hX _ _ hfg, twoShiftTrace_cell Q p hR c₀ hY _ _ hgf]
      exact twoShiftForm_mul_comm p c₀ hmn
    · have h0 : m = 0 := eq_zero_of_mem_cells_of_length_ne (by rw [hX]; exact Ne.symm hY) hm
      subst h0
      rw [twoShiftTrace_cell Q p hR c₀ hX _ _ hfg, zero_mul, map_zero, twoShiftTrace,
        dif_neg hY]
      rfl
  · by_cases hY : Y.hom.1.length = 2
    · have h0 : m = 0 := eq_zero_of_mem_cells_of_length_ne (by rw [hY]; exact hX) hm
      subst h0
      rw [twoShiftTrace_cell Q p hR c₀ hY _ _ hgf, mul_zero, map_zero, twoShiftTrace,
        dif_neg hX]
      rfl
    · rw [twoShiftTrace, dif_neg hX, twoShiftTrace, dif_neg hY]
      rfl

/-- The graded two-strand trace of the identity of a word of length two with the grading shift
`t` is the number of `i` among `0`, `1` with `t = c₀ - i c`. -/
theorem twoShiftTrace_id (c₀ : ℤ) :
    letI := PresentedBicategory.grading (halfDeg p) hR
    ∀ {X : (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit) (a : Unit)
        => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y)) ⟶
        Shifted.mk (PresentedBicategory.mk ())} (_ : X.hom.1.length = 2),
      twoShiftTrace Q p hR c₀ X (𝟙 X) =
        (if X.shift = c₀ then 1 else 0) + if X.shift = c₀ - p () () then 1 else 0 := by
  let _ := PresentedBicategory.grading (halfDeg p) hR
  intro X h
  rw [twoShiftTrace_cell Q p hR c₀ h (𝟙 X) (one_mem_cells _ _) rfl]
  change ∑ i : Fin 2, (if X.shift = c₀ - (i : ℤ) * p () () then
    twoStrand k (1 : PreCell k Unit (HalfGen Unit)) i i else 0) = _
  rw [Fin.sum_univ_two]
  simp

/-- The graded two-strand trace of `b_2` on `E E` with the grading shift `t` is `1` if `t = c₀`
and `0` otherwise. -/
theorem twoShiftTrace_divCell (c₀ t : ℤ) :
    letI := PresentedBicategory.grading (halfDeg p) hR
    ∀ hdeg : (halfDivCell () 2 : (halfWord (List.replicate 2 ()) : (PresentedBicategory.mk () :
        PresentedBicategory k
        (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
        fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ⟶ halfWord (List.replicate 2 ()))
            ∈
        Grading.deg (halfWord (List.replicate 2 ())) (halfWord (List.replicate 2 ())) (t - t),
      twoShiftTrace Q p hR c₀ (Shifted.Hom.mk (halfWord (List.replicate 2 ())) t :
        Shifted.Hom (Shifted.mk (PresentedBicategory.mk () : PresentedBicategory k (fun (_ : Unit)
            (a : Unit) => a)
          (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y))
          (Shifted.mk (PresentedBicategory.mk ()))) ⟨halfDivCell () 2, hdeg⟩ = if t = c₀ then 1 else
              0 := by
  let _ := PresentedBicategory.grading (halfDeg p) hR
  intro hdeg
  rw [twoShiftTrace_cell Q p hR c₀ (X := Shifted.Hom.mk (halfWord (List.replicate 2 ())) t)
    rfl _ (mul_mem_cells (halfStair_mem_cells () 2) (halfLong_mem_cells () 2)) rfl]
  change ∑ i : Fin 2, (if t = c₀ - (i : ℤ) * p () () then
    twoStrand k (halfStair k () 2 * halfLong k () 2) i i else 0) = _
  simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, twoX, twoT,
    List.range_succ, Fin.sum_univ_two]

/-- For one colour over a nontrivial ring, with the dot of nonzero degree `c`: if the class of
`E E` with the grading shift `t` is the sum of the classes of the image of `b_2` with the
grading shifts `a` and `b`, then `a = t` and `b = t + c`, or `a = t + c` and `b = t`. -/
theorem classOfShiftedIdem_two_eq_add [Nontrivial k] (hc : p () () ≠ 0) (a b t : ℤ) :
    letI := PresentedBicategory.grading (halfDeg p) hR
    ∀ (he : (halfDivCell () 2 : (halfWord (List.replicate 2 ()) : (PresentedBicategory.mk () :
        PresentedBicategory k
        (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
        fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ⟶ halfWord (List.replicate 2 ()))
            ≫
        halfDivCell () 2 = halfDivCell () 2)
      (hdeg : (halfDivCell () 2 : (halfWord (List.replicate 2 ()) : (PresentedBicategory.mk () :
        PresentedBicategory k (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ())
        HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) ⟶
        halfWord (List.replicate 2 ())) ∈
        Grading.deg (halfWord (List.replicate 2 ())) (halfWord (List.replicate 2 ())) 0),
      SplitGrothendieck.classOfShiftedIdem (halfWord (List.replicate 2 ()) : (PresentedBicategory.mk
          () :
          PresentedBicategory k (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ())
          HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶ PresentedBicategory.mk ()) t (𝟙 _)
          (Category.id_comp _) (Grading.id_mem _) =
        SplitGrothendieck.classOfShiftedIdem (halfWord (List.replicate 2 ())) a
            (halfDivCell () 2) he hdeg +
          SplitGrothendieck.classOfShiftedIdem (halfWord (List.replicate 2 ())) b
            (halfDivCell () 2) he hdeg →
      (a = t ∧ b = t + p () ()) ∨ (a = t + p () () ∧ b = t) := by
  let _ := PresentedBicategory.grading (halfDeg p) hR
  intro he hdeg h
  have key : ∀ c₀ : ℤ, ((if t = c₀ then 1 else 0) + if t = c₀ - p () () then 1 else 0 : k) =
      (if a = c₀ then 1 else 0) + if b = c₀ then 1 else 0 := by
    intro c₀
    obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
      (B := Shifted (PresentedBicategory k (fun (_ : Unit) (a : Unit) => a)
        (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y))
      (a := Shifted.mk (PresentedBicategory.mk ())) (b := Shifted.mk (PresentedBicategory.mk ()))
          (twoShiftTrace Q p hR c₀)
      (fun f g => twoShiftTrace_comm Q p hR c₀ f g)
    have h0 := (hχ (Shifted.Hom.mk (halfWord (List.replicate 2 ())) t) (𝟙 _)
      (Category.id_comp _)).trans
      (twoShiftTrace_id Q p hR c₀ (X := Shifted.Hom.mk (halfWord (List.replicate 2 ())) t) rfl)
    have h1 := (hχ (Shifted.Hom.mk (halfWord (List.replicate 2 ())) a) ⟨halfDivCell () 2,
      Grading.mem_of_eq (sub_self a).symm hdeg⟩ (Subtype.ext he)).trans
      (twoShiftTrace_divCell Q p hR c₀ a _)
    have h2 := (hχ (Shifted.Hom.mk (halfWord (List.replicate 2 ())) b) ⟨halfDivCell () 2,
      Grading.mem_of_eq (sub_self b).symm hdeg⟩ (Subtype.ext he)).trans
      (twoShiftTrace_divCell Q p hR c₀ b _)
    have h3 := congrArg χ h
    rw [map_add] at h3
    exact h0.symm.trans (h3.trans (congrArg₂ (· + ·) h1 h2))
  have h1 := key t
  have h2 := key (t + p () ())
  rw [if_pos rfl, if_neg (fun e => hc (by linarith)), add_zero] at h1
  rw [if_neg (fun e => hc (by linarith)), if_pos (by ring), zero_add] at h2
  by_cases ha : a = t
  · left
    refine ⟨ha, ?_⟩
    by_contra hb
    have ha' : a ≠ t + p () () := fun e => hc (by linarith)
    rw [if_neg ha', if_neg hb, add_zero] at h2
    exact one_ne_zero h2
  · right
    have hb : b = t := by
      by_contra hb
      rw [if_neg ha, if_neg hb, add_zero] at h1
      exact one_ne_zero h1
    refine ⟨?_, hb⟩
    by_contra ha'
    have hb' : b ≠ t + p () () := fun e => hc (by linarith)
    rw [if_neg ha', if_neg hb', add_zero] at h2
    exact one_ne_zero h2

end Trace

end TwoShiftTrace

end KacMoody
