/-
The generators of the dotted Temperley-Lieb category as dotted surfaces.
-/
import Canon.FoamCategories.Kirby.DottedTemperleyLieb
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Dots
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Interchange

/-!
# The generators as dotted surfaces

The dot, the cup and the cap among vertical strands revolve to dotted surfaces between concentric
circles in the annulus.

## Main definitions

* `FurtherNotions.AnnularCobordism.genPicture`: the picture of a generator among vertical strands.
* `FurtherNotions.AnnularCobordism.genSurface`: its dotted surface.
-/

open Set FoamCat
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open Block

/-- The piece of a generator: a vertical strand for the dot. -/
def genBlock : DottedTLGen → Block
  | .dot => strand
  | .cup => cup
  | .cap => cap

/-- The piece of a generator has as many lower ends as the generator. -/
theorem dom_genBlock (g : DottedTLGen) : (genBlock g).dom = g.dom := by
  rcases g with _ | _ | _ <;> rfl

/-- The piece of a generator has as many upper ends as the generator. -/
theorem cod_genBlock (g : DottedTLGen) : (genBlock g).cod = g.cod := by
  rcases g with _ | _ | _ <;> rfl

/-- The picture of a generator with `a` vertical strands on its left and `b` on its right. -/
def genPicture (g : DottedTLGen) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) : Picture n m :=
  picture (layer a (genBlock g) b) 0 (by rw [dom_layer, dom_genBlock, hn])
    (by rw [cod_layer, cod_genBlock, hm])

/-- The strand of the dot. -/
theorem mem_genPicture_dot (a b : ℕ) {n m : ℕ} (hn : a + DottedTLGen.dot.dom + b = n)
    (hm : a + DottedTLGen.dot.cod + b = m) (t : ℝ) :
    (((a + 1 : ℝ) : ℂ), t) ∈ (genPicture .dot a b hn hm).surface.carrier := by
  show ‖((a + 1 : ℝ) : ℂ)‖ - 1 / 2 ∈ slice (layer a strand b) 0 t
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), layer, mem_slice_append,
    totalWidth_replicate_strand]
  refine Or.inr (Or.inl ?_)
  show ((a : ℝ) + 1 - 1 / 2 - a) - 1 / 2 = 0
  ring

/-- The dotted surface of a generator with `a` vertical strands on its left and `b` on its
right. -/
def genSurface : (g : DottedTLGen) → (a b : ℕ) → {n m : ℕ} → a + g.dom + b = n →
    a + g.cod + b = m → DottedSurface (roundCurve n) (roundCurve m)
  | .dot, a, b, _, _, hn, hm => (genPicture .dot a b hn hm).surface.addDot ((a + 1 : ℝ), 1 / 2)
      ⟨mem_genPicture_dot a b hn hm _, mem_univ _, by norm_num, by norm_num⟩
  | .cup, a, b, _, _, hn, hm => (genPicture .cup a b hn hm).surface
  | .cap, a, b, _, _, hn, hm => (genPicture .cap a b hn hm).surface

end FurtherNotions.AnnularCobordism
