/-
Functions with the skein relations on framed tangles with vertical strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersKinks
import Canon.Lemmas.FurtherTheorems.SLnInjective.VertexCrossing

/-!
# The skein relations between vertical strands

A function on framed tangles that satisfies the skein relations has given values for crossings,
kinks and circles between vertical strands.

## Main results

* `FurtherTheorems.SLnInjective.IsSkeinFunctional.crossing_put`,
  `FurtherTheorems.SLnInjective.IsSkeinFunctional.curl_put`,
  `FurtherTheorems.SLnInjective.IsSkeinFunctional.circle_put`: the relations between vertical strands.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

attribute [local instance] FT.strandPairing FT.strandPairing'

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] {p : Rˣ} {ζ κ δ : R} {x : Bool}
  {a b d e m r s t : List Bool}

namespace IsSkeinFunctional

variable {l : (FT.of s ⟶ FT.of r) → Q}

/-- Arguments between vertical strands, after another tangle. -/
theorem comp_put {X X' : FT} [ExactPairing X X'] [ExactPairing X' X]
    (h : IsSkeinFunctional X X' p ζ κ δ l) (k : FT.of s ⟶ FT.of m) (hm : m = a ++ d ++ b)
    (ht : t = a ++ e ++ b) (g : FT.of t ⟶ FT.of r) :
    IsSkeinFunctional X X' p ζ κ δ
      fun f : FT.of d ⟶ FT.of e => l (k ≫ SLnInjective.put f a b hm ht ≫ g) := by
  simpa using (h.comp k (𝟙 _)).put a b hm ht g

/-- The crossing relation between vertical strands. -/
theorem crossing_put (h : IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l)
    (k : FT.of s ⟶ FT.of m) (hm : m = a ++ [x, x] ++ b) (f : FT.of m ⟶ FT.of r) :
    (p : R) • l (k ≫ SLnInjective.put (front [x] [x]) a b hm hm ≫ f) -
      ((p⁻¹ : Rˣ) : R) • l (k ≫ SLnInjective.put (back [x] [x]) a b hm hm ≫ f) =
        ζ • l (k ≫ f) := by
  have h₁ := (h.comp_put k hm hm f).crossing_id
  have h₂ : SLnInjective.put (𝟙 (FT.of [x, x])) a b hm hm = 𝟙 (FT.of m) := put_id a b hm hm
  refine h₁.trans (congrArg (fun t => _ • l (k ≫ t ≫ f)) h₂ |>.trans ?_)
  rw [Category.id_comp]

/-- The value of a kink between vertical strands. -/
theorem curl_put (h : IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l)
    (k : FT.of s ⟶ FT.of m) (hm : m = a ++ [x] ++ b) (f : FT.of m ⟶ FT.of r) :
    l (k ≫ SLnInjective.put (curl x) a b hm hm ≫ f) = κ • l (k ≫ f) := by
  have h₁ := (h.comp_put k hm hm f).kink_id
  have h₂ : SLnInjective.put (𝟙 (FT.of [x])) a b hm hm = 𝟙 (FT.of m) := put_id a b hm hm
  rw [← rightPartialTrace_eq_curl]
  refine h₁.trans ?_
  rw [h₂, Category.id_comp]

/-- The value of a circle between vertical strands. -/
theorem circle_put (h : IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l)
    (k : FT.of s ⟶ FT.of m) (hm : m = a ++ [] ++ b) (he : e = a ++ [x, !x] ++ b)
    (f : FT.of m ⟶ FT.of r) :
    l (k ≫ SLnInjective.put (cupOf x) a b hm he ≫ SLnInjective.put (capOf x) a b he hm ≫ f) =
      δ • l (k ≫ f) := by
  have h₁ := (h.comp_put k hm hm f).circle_id
  have h₂ : SLnInjective.put (𝟙 (FT.of [])) a b hm hm = 𝟙 (FT.of m) := put_id a b hm hm
  have h₃ : cupOf x ≫ capOf x = Pivotal.rightTrace (FT.of [x]) (FT.of [!x]) (𝟙 (FT.of [x])) := by
    rw [Pivotal.rightTrace, id_whiskerRight, Category.id_comp]
    rfl
  rw [← Category.assoc (SLnInjective.put (cupOf x) a b hm he), put_comp, h₃]
  refine h₁.trans (congrArg (fun t => _ • l (k ≫ t ≫ f)) h₂ |>.trans ?_)
  rw [Category.id_comp]

/-- If two strands without a crossing have a value in a submodule, then one of their crossings has
if and only if the other one has. -/
theorem front_mem_iff (h : IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l)
    (k : FT.of s ⟶ FT.of m) (hm : m = a ++ [x, x] ++ b) (f : FT.of m ⟶ FT.of r) {V : Submodule R Q}
    (hV : l (k ≫ f) ∈ V) : l (k ≫ SLnInjective.put (front [x] [x]) a b hm hm ≫ f) ∈ V ↔
      l (k ≫ SLnInjective.put (back [x] [x]) a b hm hm ≫ f) ∈ V := by
  have h := sub_eq_iff_eq_add'.mp (h.crossing_put k hm f)
  have h₁ (u : Rˣ) (q : Q) : (u : R) • q ∈ V ↔ q ∈ V := V.smul_mem_iff' u
  rw [← h₁ p, h, V.add_mem_iff_left (V.smul_mem ζ hV), h₁]

end IsSkeinFunctional

end FurtherTheorems.SLnInjective
