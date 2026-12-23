import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.MapSlide
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkOperations

/-!
# Partial maps that are constructible bundles

A framed map from an open part of a family of manifolds with walls to another family can be a fibre
bundle over the walls and over their complement.  Restrictions keep this property, and so does the
slide of a map to the last stratum of a constructible bundle.

## Main definitions

* `HigherFusion.FramedFamily.PartialMap.IsConstructibleOver`: the property, over a set of
  parameters.
* `HigherFusion.FibredBundle.IsConstructibleMap`: the property for maps to the last stratum.

## Main results

* `HigherFusion.FibredBundle.IsConstructibleMap.slideMap`
-/

open Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth isSmooth_fst isSmooth_snd)
open Region (face Progress toVertex toVertex_pos)

variable {P Q R : ParameterSpace} {n : ℕ}

namespace FramedFamily.PartialMap

variable {W W' : FramedFamily Q} {B C D : Set Q.Point} {f : PartialMap W W' C}

/-- Over the parameters in the set `B` the map is a fibre bundle over the walls and over their
complement. -/
def IsConstructibleOver (f : PartialMap W W' C) (B : Set Q.Point) : Prop :=
  (W.inter f.U).IsConstructibleMap W' id B f.map

/-- The property is natural in the parameters. -/
theorem IsConstructibleOver.pull (h : f.IsConstructibleOver B) (hW : W.wall ⊆ W.space)
    {q : R.Point → Q.Point} (hq : IsSmooth q) {B' : Set R.Point} (hB : MapsTo q B' B) :
    (f.pull hW q hq).IsConstructibleOver B' := by
  have hG : IsSmooth (P := (cube W'.dim).prod R) (Q := (cube W'.dim).prod Q) (Prod.map id q) :=
    (isSmooth_fst (Q := R)).prodMk (hq.comp isSmooth_snd)
  exact ⟨h.1.pullOn hG (fun z hz => ⟨hz.1, hB hz.2⟩) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl,
    h.2.pullOn hG (fun z hz => ⟨hz.1, hB hz.2⟩) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl⟩

/-- Restrictions to preimages of open parts have the property. -/
theorem IsConstructibleOver.cut (h : f.IsConstructibleOver B) (hW : W.wall ⊆ W.space)
    (hW' : W'.wall ⊆ W'.space) (hD : D ⊆ C) {V : Set (Q.Points W'.dim)}
    (hV : ∃ O, IsOpen O ∧ V = O ∩ {w ∈ W'.space | w.2 ∈ D}) :
    (f.cut hW hW' hD hV).IsConstructibleOver B := by
  have key {T : Set (Q.Points W.dim)} {S : Set (Q.Points W'.dim)}
      {w : ((cube W'.dim).prod Q).Points W.dim} (hw : (w.2.1, w.2.2) ∈ S ∩ V) :
      ((w.1, w.2.2) ∈ T ∩ (f.cut hW hW' hD hV).U ∧
        (f.cut hW hW' hD hV).map (w.1, w.2.2) = w.2.1) ↔
          (w.1, w.2.2) ∈ T ∩ f.U ∧ f.map (w.1, w.2.2) = w.2.1 := by
    refine ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, (f.cut_of_mem hW hW' hD hV h.1.2).1.symm.trans h.2⟩,
      fun h => ?_⟩
    have h' : (w.1, w.2.2) ∈ (f.cut hW hW' hD hV).U := ⟨h.1.2, h.2.symm ▸ hw.2⟩
    exact ⟨⟨h.1.1, h'⟩, (f.cut_of_mem hW hW' hD hV h').1.trans h.2⟩
  have hid : IsSmooth (P := (cube W'.dim).prod Q) id := ParameterSpace.contDiff_vec_retract _
  exact ⟨h.1.pullOn hid (fun z hz => ⟨hz.1.1, hz.2⟩) (fun w hw => key hw.1) fun w hw => key hw.1,
    h.2.pullOn hid (fun z hz => ⟨⟨hz.1.1.1, fun h => hz.1.2 ⟨h, hz.1.1.2⟩⟩, hz.2⟩)
      (fun w hw => key hw.1.1) fun w hw => key hw.1.1⟩

/-- The property does not depend on the frames. -/
theorem IsConstructibleOver.congr (h : f.IsConstructibleOver B) (hW : W.wall ⊆ W.space) (hC : C = D)
    {S T : Set (Q.Points W'.dim)} {A : Q.Points W'.dim → Matrix (Fin 3) (Fin W'.dim) ℝ}
    (hS : W'.space = S) (hT : W'.wall = T) (hA : ∀ z ∈ S, W'.frame z = A z) :
    (f.congr hW hC hS hT hA).IsConstructibleOver B := by
  subst hS hT
  exact h

end FramedFamily.PartialMap

namespace FibredBundle

open FramedFamily.PartialMap (IsConstructibleOver)

variable {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D} {E : FramedFamily P}
  {g : b.LastMap E}

/-- A map to the last stratum is a constructible bundle: over every open face of the cube it is a
fibre bundle over the walls and over their complement. -/
def IsConstructibleMap (g : b.LastMap E) : Prop :=
  ∀ (p : P.Point) (Z : Set (Fin n)),
    IsConstructibleOver g {s | s.1 = p ∧ s.2 ∈ face n n ∧ ∀ k, s.2 k = 0 ↔ k ∈ Z}

variable (hE : E.wall ⊆ E.space) (hD : (D (Fin.last n)).wall ⊆ (D (Fin.last n)).space)

/-- The slide keeps the property. -/
theorem IsConstructibleMap.slideMap (h : IsConstructibleMap g) (κ : Progress P) :
    IsConstructibleMap (slideMap hE hD g κ) := by
  intro p Z
  by_cases hκ : κ.time p = 0
  · refine (((h p Z).pull _ _ fun s hs => ?_).cut _ _ _ _).congr _ _ _ _ _
    have e : toVertex κ.time s = s := Prod.ext rfl (funext fun k => by simp [toVertex, hs.1, hκ])
    exact e.symm ▸ hs
  · refine (((h p ∅).pull _ _ fun s hs => ?_).cut _ _ _ _).congr _ _ _ _ _
    have H := toVertex_pos (fun s => (κ.mem s).1) (fun s => (κ.mem s).2) hs.2.1.1
      fun h => absurd (hs.1 ▸ h) hκ
    exact ⟨hs.1, ⟨fun k => Ioc_subset_Icc_self (H k), fun h => absurd h (lt_irrefl _)⟩,
      fun k => iff_of_false (H k).1.ne' (notMem_empty k)⟩

/-- Maps that are the same over the whole cube have the property. -/
theorem isConstructibleMap_constMap {f : E.PartialMap (D (Fin.last n)) univ}
    (h : ∀ p, f.IsConstructibleOver {p}) : IsConstructibleMap (constMap (b := b) hE hD f) := by
  intro p Z
  refine ((h p).pull _ _ fun s hs => hs.1).cut _ _ _ _

/-- The value at the last vertex has the property. -/
theorem IsConstructibleMap.cornerMap (h : IsConstructibleMap g) (p : P.Point) :
    (cornerMap hE hD g).IsConstructibleOver {p} := by
  refine ((h p ∅).pull _ _ fun s hs => ?_).congr _ _ _ _ _
  exact ⟨hs, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun h => absurd h (lt_irrefl _)⟩,
    fun k => iff_of_false one_ne_zero (notMem_empty k)⟩

end FibredBundle

end HigherFusion

end
