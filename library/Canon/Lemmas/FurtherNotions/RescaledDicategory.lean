/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CochainDicategory

/-!
# Dicategory data with changed operations

The cells of a labelled dicategory satisfy all laws of a dicategory strictly. Now change each value
of each operation by an integer. The structure isomorphisms get labels: the integers of their target
minus those of their source.
-/

namespace FurtherNotions.CochainDicategory

/-- An integer for each value of each operation on 1-cells and 2-cells. -/
structure Scaling (G : Type) where
  /-- The sum of two 1-cells. -/
  hcomp : G → G → ℤ := 0
  /-- The identity 2-cell of a 1-cell. -/
  id : G → ℤ := 0
  /-- The upper left identity of a 1-cell. -/
  leftId : G → ℤ := 0
  /-- The upper right identity of a 1-cell. -/
  rightId : G → ℤ := 0
  /-- The vertical composite of two 2-cells. -/
  vcomp : Cell G → Cell G → ℤ := 0
  /-- A 2-cell with a 1-cell on its right. -/
  whR : Cell G → G → ℤ := 0
  /-- A 2-cell with a 1-cell on its left. -/
  whL : G → Cell G → ℤ := 0

/-- The labels after the change of the operations: for each structure isomorphism the integers of
the operations in its target minus those of the operations in its source. -/
abbrev Scaling.labels {G : Type} [AddSemigroup G] [Zero G] (x : Scaling G) : Labels G where
  topId h := -(x.id h.source + x.vcomp (.id h.source) h)
  bottomId h := -(x.id h.target + x.vcomp h (.id h.target))
  vassoc h k l := x.vcomp k l + x.vcomp h (k.comp l) - (x.vcomp h k + x.vcomp (h.comp k) l)
  expandR D E := x.id (D + E) - (x.id D + x.whR (.id D) E)
  expandL D E := x.id (D + E) - (x.id E + x.whL D (.id E))
  dewhiskerR h k E := x.whR h E + x.whR k E + x.vcomp (h.whR E) (k.whR E) -
    (x.vcomp h k + x.whR (h.comp k) E)
  dewhiskerL D h k := x.whL D h + x.whL D k + x.vcomp (h.whL D) (k.whL D) -
    (x.vcomp h k + x.whL D (h.comp k))
  switch h k := x.whL h.source k + x.whR h k.target + x.vcomp (k.whL h.source) (h.whR k.target) -
    (x.whR h k.source + x.whL h.target k + x.vcomp (h.whR k.source) (k.whL h.target))
  whiskerAssocR h E F := x.whR h (E + F) - (x.whR h E + x.whR (h.whR E) F)
  whiskerAssocL D E k := x.whL E k + x.whL D (k.whL E) - x.whL (D + E) k
  whiskerAssocM D h F := x.whR h F + x.whL D (h.whR F) - (x.whL D h + x.whR (h.whL D) F)
  hassoc D E F := x.hcomp E F + x.hcomp D (E + F) - (x.hcomp D E + x.hcomp (D + E) F)
  passL h := x.leftId h.source + x.vcomp (.leftId h.source) h -
    (x.whL 0 h + x.leftId h.target + x.vcomp (h.whL 0) (.leftId h.target))
  passR h := x.rightId h.source + x.vcomp (.rightId h.source) h -
    (x.whR h 0 + x.rightId h.target + x.vcomp (h.whR 0) (.rightId h.target))
  swap := x.rightId 0 - x.leftId 0
  idExpandL D E := x.leftId (D + E) - (x.leftId D + x.whR (.leftId D) E)
  idExpandR D E := x.rightId (D + E) - (x.rightId E + x.whL D (.rightId E))
  flip D E := x.leftId E + x.whL D (.leftId E) - (x.rightId D + x.whR (.rightId D) E)

end FurtherNotions.CochainDicategory
