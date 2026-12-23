/-
The classes of Kirby tangles without dotted unknots.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.HasClass
import Canon.Lemmas.Kirby.EmbeddedTangle.Plain
import Canon.Lemmas.FurtherNotions.KirbyHandles.Interpretation
import Canon.Lemmas.FurtherNotions.KirbyHandles.Undirected

/-!
# Diagrams without dotted unknots

A Kirby tangle without dotted unknots is in the class of every diagram without dotted unknots that
gives the undotted tangle by which it is drawn.

## Main definitions

* `Kirby.KirbyDiagram.IsUndotted`: diagrams without dotted unknots.

## Main results

* `Kirby.CubeTangle.IsPlain.hasClass`: the class of a Kirby tangle without dotted unknots.
* `Kirby.CubeTangle.HasClass.of_undot_eq`: diagrams of one undotted tangle.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted
open CategoryTheory.PROB (Word)

noncomputable section

namespace Kirby

namespace KirbyDiagram

variable {a b c d : ℕ}

/-- The diagram `D` has no dotted unknots. -/
def IsUndotted (D : KirbyDiagram a b) : Prop :=
  ∃ w : Word Turn a b, diagram w = D

theorem isUndotted_id (a : ℕ) : (KirbyDiagram.id a).IsUndotted :=
  ⟨.id a, rfl⟩

theorem IsUndotted.comp {f : KirbyDiagram a b} {g : KirbyDiagram b c} (hf : f.IsUndotted)
    (hg : g.IsUndotted) : (f.comp g).IsUndotted := by
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨w, rfl⟩ := hg
  exact ⟨v.comp w, rfl⟩

theorem IsUndotted.tensor {f : KirbyDiagram a b} {g : KirbyDiagram c d} (hf : f.IsUndotted)
    (hg : g.IsUndotted) : (f.tensor g).IsUndotted := by
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨w, rfl⟩ := hg
  exact ⟨v.tensor w, rfl⟩

theorem isUndotted_strands (h : a = b) : (strands h).IsUndotted := by
  subst h
  exact isUndotted_id a

theorem isUndotted_cup : cup.IsUndotted :=
  ⟨.op .cup, rfl⟩

theorem isUndotted_cap : cap.IsUndotted :=
  ⟨.op .cap, rfl⟩

theorem isUndotted_bundleCrossing (i : Bool) (a b : ℕ) : (bundleCrossing i a b).IsUndotted := by
  cases i
  exacts [⟨.braidInv b a, rfl⟩, ⟨.braid a b, rfl⟩]

theorem isUndotted_nestedCup : ∀ n, (nestedCup n).IsUndotted
  | 0 => isUndotted_id 0
  | n + 1 => ((isUndotted_nestedCup n).comp (((isUndotted_id n).tensor isUndotted_cup).tensor
      (isUndotted_id n))).comp (isUndotted_strands _)

theorem isUndotted_nestedCap : ∀ n, (nestedCap n).IsUndotted
  | 0 => isUndotted_id 0
  | n + 1 => (isUndotted_strands _).comp ((((isUndotted_id n).tensor isUndotted_cap).tensor
      (isUndotted_id n)).comp (isUndotted_nestedCap n))

theorem isUndotted_bundleKink (i : Bool) (n : ℕ) : (bundleKink i n).IsUndotted :=
  (((isUndotted_id n).tensor (isUndotted_nestedCup n)).comp (isUndotted_strands _)).comp
    (((isUndotted_bundleCrossing i n n).tensor (isUndotted_id n)).comp
      ((isUndotted_strands _).comp ((isUndotted_id n).tensor (isUndotted_nestedCap n))))

/-- The undotted tangle of nested minima. -/
theorem undot_nestedCup (n : ℕ) : undot (nestedCup n) = minima n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nestedCup, undot, undot_strands, ih, tensorHom_id, id_tensorHom]
    rw [minima, Category.assoc]

/-- The undotted tangle of nested maxima. -/
theorem undot_nestedCap (n : ℕ) : undot (nestedCap n) = maxima n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nestedCap, undot, undot_strands, ih, tensorHom_id, id_tensorHom]
    rw [maxima, innerCap, Category.assoc]

/-- The undotted tangle of a curl of a bundle. -/
theorem undot_bundleKink (i : Bool) (n : ℕ) :
    undot (bundleKink i n) = if i then curl n else curlInv n := by
  simp only [bundleKink, undot, undot_strands, undot_nestedCup, undot_nestedCap, tensorHom_id,
    id_tensorHom]
  cases i
  · rw [if_neg Bool.false_ne_true, curlInv, @Handled.curl_strict (reverseBraiding Undotted)]
    simp only [Category.assoc]
    rfl
  · rw [if_pos rfl, curl, Handled.curl_strict]
    simp only [Category.assoc]
    rfl

end KirbyDiagram

namespace CubeTangle

variable {a b : ℕ} {X Y : Finset ℝ} {K : CubeTangle X Y} {D E : KirbyDiagram a b}

/-- **The class of a Kirby tangle without dotted unknots.** -/
theorem IsPlain.hasClass (h : K.IsPlain (undot D)) (hD : D.IsUndotted) : HasClass D K := by
  obtain ⟨w, rfl⟩ := hD
  exact hasClass_of_isPlain (undot_diagram w ▸ h)

/-- **Diagrams of one undotted tangle** have the same class. -/
theorem HasClass.of_undot_eq (h : HasClass D K) (hD : D.IsUndotted) (hE : E.IsUndotted)
    (e : undot D = undot E) : HasClass E K := by
  obtain ⟨hX, hY⟩ := h.card_eq
  have h1 : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1 := fun x hx => K.fst_mem_Ioo ((K.mem_source_iff x).1 hx)
  have h2 : ∀ x ∈ Y, x ∈ Ioo (0 : ℝ) 1 := fun x hx => K.fst_mem_Ioo ((K.mem_target_iff x).1 hx)
  obtain ⟨K₀, hK₀⟩ := exists_isPlain (undot D) hX hY h1 h2
  exact ((e ▸ hK₀).hasClass hE).of_twoEquivalent ((hK₀.hasClass hD).twoEquivalent h)

theorem related_of_undot_eq (hD : D.IsUndotted) (hE : E.IsUndotted) (e : undot D = undot E) :
    Related D E :=
  related_of_forall fun h => h.of_undot_eq hD hE e

end CubeTangle

end Kirby

end
