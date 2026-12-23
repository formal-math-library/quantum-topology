/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.SegalRow.Basic
import Canon.Published2.InfinityCat.FullSuboperad

/-!
# Infinity-categories in which all idempotents split

The infinity-categories in which all idempotents split, with their products, are a full part of the
symmetric monoidal infinity-category of infinity-categories.

## Main definitions

* `InfinityCat.SplitsIdempotents C`
* `InfinityCat.CatInftyTimes.splitFamilies`: the families of such infinity-categories.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- All idempotents of the infinity-category split. -/
def SplitsIdempotents (C : CatObj.{u}) : Prop :=
  HigherFusion.IsCondensationComplete (classifying.obj C).obj

/-- The families of infinity-categories in which all idempotents split. -/
abbrev CatInftyTimes.splitFamilies : CatInftyTimes.{u}.Subcomplex :=
  Published2.fullSuboperad proj
    {c | SplitsIdempotents (CatInfty.obj (product.app (op ⦋0⦌) c.1))}

end InfinityCat

end
