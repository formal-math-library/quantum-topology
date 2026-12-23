/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.Bun

/-!
# The trivial bundle over the base

## Main definitions

* `ClassicalLanglands.Bun.trivialPoint C G`: the point of `Bun_G` given by the trivial bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} (C G : Over B) [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The trivial bundle on `C`, as a point of `Bun_G` over the base. -/
def trivialPoint : Bun C G :=
  ⟨𝟙_ _, .trivial G (C ⊗ 𝟙_ _)⟩

/-- The trivial bundle lies over the base itself. -/
instance isIso_hom_trivialPoint : IsIso (toBase.obj (trivialPoint C G)).hom :=
  inferInstanceAs (IsIso (𝟙 B))

end ClassicalLanglands.Bun

end
