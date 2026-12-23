/-
Paths in the graph of labels of a tensor category and their idempotents in a power tower.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Chain

/-!
# Paths of labels in a power tower

Let objects `L x` of a tensor category be indexed by the vertices of a graph, simple and without
morphisms between different ones, such that the product of `L x` with an object `X` is the sum of
the objects of the neighbours of `x`. A path of length `n` that starts at the label of the unit
object is a summand of the `n`-th power of `X`, and its idempotent in a power tower of `X` is split
by the idempotents of the paths that go on.

* `TubaWenzl.IsGraphLabelling`: the hypothesis on the objects.
* `TubaWenzl.GraphPath`: the paths from a vertex.
* `TubaWenzl.Tower.OnGraph`: a power tower of `X` over such a graph.
* `TubaWenzl.Tower.OnGraph.idem`, `TubaWenzl.Tower.OnGraph.isSplitting`: the idempotents of the
  paths and their splitting.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl

/-- Simple objects `L x` without morphisms between different ones; the product of each with `X` is
the sum of the objects of the neighbours. -/
structure IsGraphLabelling {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    {ι : Type z} (nb : ι → Finset ι) (L : ι → C) (X : C) : Prop where
  simple : ∀ x, Simple (L x)
  hom_eq_zero : ∀ {x y}, x ≠ y → ∀ f : L x ⟶ L y, f = 0
  /-- The neighbours are the summands of the product with `X`. -/
  exists_retracts : ∀ x, ∃ s : ∀ y : nb x, Retract (L y) (L x ⊗ X),
    ∑ y, (s y).r ≫ (s y).i = 𝟙 (L x ⊗ X)

/-- The paths of length `n` from `o` to `x` in a graph given by the neighbours of its vertices. -/
inductive GraphPath {ι : Type z} (nb : ι → Finset ι) (o : ι) : ℕ → ι → Type z
  | nil : GraphPath nb o 0 o
  | cons {n : ℕ} {x : ι} (p : GraphPath nb o n x) (y : nb x) : GraphPath nb o (n + 1) y

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {ι : Type z} {nb : ι → Finset ι} {L : ι → C} {X : C}

namespace IsGraphLabelling

/-- The summand of a neighbour in the product with `X`. -/
noncomputable def step (h : IsGraphLabelling nb L X) (x : ι) (y : nb x) :
    Retract (L y) (L x ⊗ X) :=
  (h.exists_retracts x).choose y

/-- The summands of the neighbours add up to the product. -/
theorem sum_step (h : IsGraphLabelling nb L X) (x : ι) :
    ∑ y, (h.step x y).r ≫ (h.step x y).i = 𝟙 (L x ⊗ X) :=
  (h.exists_retracts x).choose_spec

/-- A vertex that is no neighbour does not occur in the product with `X`. -/
theorem hom_step_eq_zero (h : IsGraphLabelling nb L X) {x y : ι} (hy : y ∉ nb x) :
    (∀ f : L y ⟶ L x ⊗ X, f = 0) ∧ ∀ f : L x ⊗ X ⟶ L y, f = 0 := by
  constructor <;> intro f
  · calc f = ∑ z, (f ≫ (h.step x z).r) ≫ (h.step x z).i := by
          simp only [Category.assoc]
          rw [← Preadditive.comp_sum, h.sum_step, Category.comp_id]
      _ = 0 := Finset.sum_eq_zero fun z _ => by
          rw [h.hom_eq_zero (x := y) (y := z) (fun e => hy (e ▸ z.2)) (f ≫ (h.step x z).r),
            zero_comp]
  · calc f = ∑ z, (h.step x z).r ≫ (h.step x z).i ≫ f := by
          simp only [← Category.assoc]
          rw [← Preadditive.sum_comp, h.sum_step, Category.id_comp]
      _ = 0 := Finset.sum_eq_zero fun z _ => by
          rw [h.hom_eq_zero (x := z) (y := y) (fun e => hy (e ▸ z.2)) ((h.step x z).i ≫ f),
            comp_zero]

end IsGraphLabelling

namespace Tower

variable [BraidedCategory C] {P : Param k}

/-- A power tower of `X`, where `X` and its products have the summands of a graph, `o` being the
vertex of the unit object. -/
structure OnGraph (T : Tower P fun n => End (lpow X n)) (p : ExactPairing X X) (γ : k)
    (nb : ι → Finset ι) (L : ι → C) (o : ι) : Prop where
  labelling : IsGraphLabelling nb L X
  unit : Nonempty (L o ≅ 𝟙_ C)
  card_nb : (nb o).card = 1
  symm : ∀ {x y}, y ∈ nb x → x ∈ nb y
  power : T.IsPowerTower p γ

variable {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k} {o : ι}

namespace OnGraph

/-- The object at the end of a path as a summand of the tensor power. -/
noncomputable def retract (c : T.OnGraph p γ nb L o) :
    ∀ {n : ℕ} {x : ι}, GraphPath nb o n x → Retract (L x) (lpow X n)
  | _, _, .nil => Retract.ofIso c.unit.some
  | _, _, .cons a y => pushRetract (c.retract a) (c.labelling.step _ y)

variable (c : T.OnGraph p γ nb L o)

/-- The idempotent of a path. -/
noncomputable def idem {n : ℕ} {x : ι} (a : GraphPath nb o n x) : End (lpow X n) :=
  (c.retract a).idem

/-- The idempotent of the empty path is one. -/
theorem idem_nil : c.idem .nil = 1 := by
  simp only [idem, retract, Retract.idem, End.one_def]
  exact Iso.inv_hom_id _

/-- Idempotents of paths with different ends are not linked. -/
theorem idem_mul_mul_idem {n : ℕ} {x y : ι} (a : GraphPath nb o n x) (b : GraphPath nb o n y)
    (h : x ≠ y) (t : End (lpow X n)) : c.idem a * t * c.idem b = 0 :=
  Tower.idem_mul_mul_idem (Y := fun _ => X) _ _ (c.labelling.hom_eq_zero h.symm) t

variable [IsAlgClosed k] [IsTensor k C]

/-- The idempotent of a path has a line as corner. -/
theorem isLine {n : ℕ} {x : ι} (a : GraphPath nb o n x) : IsLineIdempotent k (c.idem a) where
  idem := (c.retract a).idem_mul_idem
  ne_zero h0 := by
    have := c.labelling.simple x
    refine id_nonzero (L x) ?_
    calc 𝟙 (L x) = (c.retract a).i ≫ (c.retract a).idem ≫ (c.retract a).r := by
          simp [Retract.idem]
      _ = 0 := by
          rw [show (c.retract a).idem = 0 from h0]
          exact (congrArg ((c.retract a).i ≫ ·) zero_comp).trans comp_zero
  corner t := by
    have := c.labelling.simple x
    have := IsLocallyFinite.hasKernels k C
    have := IsLocallyFinite.finite_hom (k := k) (L x) (L x)
    obtain ⟨l, hl⟩ := endomorphism_simple_eq_smul_id k ((c.retract a).i ≫ t ≫ (c.retract a).r)
    refine ⟨l, ?_⟩
    simp only [idem, Retract.idem, End.mul_def, Category.assoc]
    rw [← reassoc_of% hl, Linear.smul_comp, Category.id_comp]
    exact Linear.comp_smul ..

/-- The paths that go on split the idempotent of a path. -/
theorem isSplitting {n : ℕ} {x : ι} (a : GraphPath nb o n x) :
    T.IsSplitting (c.idem a) fun y : nb x => c.idem (a.cons y) where
  line y := c.isLine _
  sum := by
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    rw [c.power.incl_eq]
    simp only [idem, retract, Retract.idem, pushRetract, Category.assoc]
    calc ∑ y : nb x, (c.retract a).r ▷ X ≫ (c.labelling.step x y).r ≫
          (c.labelling.step x y).i ≫ (c.retract a).i ▷ X
        = (c.retract a).r ▷ X ≫ (∑ y : nb x, (c.labelling.step x y).r ≫
            (c.labelling.step x y).i) ≫ (c.retract a).i ▷ X := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = ((c.retract a).r ≫ (c.retract a).i) ▷ X := by
          rw [c.labelling.sum_step, Category.id_comp, comp_whiskerRight]
  ortho y y' h t := c.idem_mul_mul_idem _ _ (fun e => h (Subtype.ext e)) t

omit [IsAlgClosed k] [IsTensor k C] in
/-- Vertices that are no neighbours are not linked across one strand. -/
theorem incl_idem_mul_eq_zero {n : ℕ} {x y : ι} (a : GraphPath nb o n x)
    (b : GraphPath nb o (n + 1) y) (h : y ∉ nb x) (t : End (lpow X (n + 1))) :
    T.incl n (c.idem a) * t * c.idem b = 0 ∧ c.idem b * t * T.incl n (c.idem a) = 0 := by
  obtain ⟨h1, h2⟩ := c.labelling.hom_step_eq_zero h
  let r : Retract (L x ⊗ X) (lpow X (n + 1)) := pushRetract (c.retract a) (Retract.refl _)
  have e : T.incl n (c.idem a) = r.idem := by
    simp [c.power.incl_eq, idem, Retract.idem, r, pushRetract]
  exact ⟨e ▸ Tower.idem_mul_mul_idem (Y := fun _ => X) _ _ h1 t,
    e ▸ Tower.idem_mul_mul_idem (Y := fun _ => X) _ _ h2 t⟩

omit [IsAlgClosed k] [IsTensor k C] in
/-- Above a path the cup over a cap does not reach a path with another end. -/
theorem e_mul_mul_idem_eq_zero {n : ℕ} {x y : ι} (a : GraphPath nb o n x)
    (b : GraphPath nb o (n + 2) y) (h : x ≠ y) (t : End (lpow X (n + 2))) :
    T.e n * T.incl (n + 1) (T.incl n (c.idem a)) * t * c.idem b = 0 ∧
      c.idem b * t * (T.e n * T.incl (n + 1) (T.incl n (c.idem a))) = 0 := by
  obtain ⟨f, g, hfg⟩ := exists_e_mul_factor (Y := fun _ => X) c.power (c.retract a)
  rw [show T.e n * T.incl (n + 1) (T.incl n (c.idem a)) = End.of (f ≫ g) from hfg]
  simp only [idem, Retract.idem, End.mul_def, End.of, Category.assoc]
  refine ⟨?_, ?_⟩
  · rw [← Category.assoc t f g, ← Category.assoc (c.retract b).i,
      c.labelling.hom_eq_zero h.symm ((c.retract b).i ≫ t ≫ f), zero_comp, comp_zero]
  · rw [← Category.assoc t, ← Category.assoc g,
      c.labelling.hom_eq_zero h (g ≫ t ≫ (c.retract b).r), zero_comp, comp_zero]

end OnGraph

end Tower

end TubaWenzl
