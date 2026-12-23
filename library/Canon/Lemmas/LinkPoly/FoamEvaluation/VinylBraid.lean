/-
The decompositions behind the braid rule and the doubling rule.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylElementary

/-!
# The braid decomposition

The bimodule of the letters `ij, jl, ij` is the sum of a common part with that of `jl, ij, jl` and
a copy of the bimodule of the letter `ij`, and that of two equal letters is twice that of one.

* `GlFoam.Vinyl.bigonSplit`, `GlFoam.Vinyl.bigonMerge`: the maps of the extra summand.
* `GlFoam.Vinyl.braidTraceEquiv`: the braid rule for trace quotients.
* `GlFoam.Vinyl.doubleTraceEquiv`: the doubling rule.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ} (i j l m : Fin k) (M : Bimodule k)

/-- A letter splits and a thick edge appears in between. -/
noncomputable def bigonSplit (hij : i ≠ j) (hlm : l ≠ m) :
    thick i j M →ₗ[Sides k] thick i j (thick l m (thick i j M)) :=
  (thickMap i j (unitMap l m (thick i j M) hlm)).comp (splitMap i j M hij)

/-- The thick edge in between disappears and the letters merge. -/
noncomputable def bigonMerge (hij : i ≠ j) (hlm : l ≠ m) :
    thick i j (thick l m (thick i j M)) →ₗ[Sides k] thick i j M :=
  (mergeMap i j M hij).comp (thickMap i j (counitMap l m (thick i j M) hlm))

variable {i j l m M}

/-- Every element over three letters is given by eight components. -/
theorem exists_mk₃ {i' j' i'' j'' : Fin k}
    (z : thick i j (thick i' j' (thick i'' j'' M))) :
    ∃ a b c d e f g h, mk₃ a b c d e f g h = z :=
  ⟨thick.fst (thick.fst (thick.fst z)), thick.snd (thick.fst (thick.fst z)),
    thick.fst (thick.snd (thick.fst z)), thick.snd (thick.snd (thick.fst z)),
    thick.fst (thick.fst (thick.snd z)), thick.snd (thick.fst (thick.snd z)),
    thick.fst (thick.snd (thick.snd z)), thick.snd (thick.snd (thick.snd z)), by simp [mk₃]⟩

/-- The braid map in the eight components. -/
theorem braidMap_mk₃ (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (a b c d e f g h : M) :
    braidMap i j l M hij hjl hil (mk₃ a b c d e f g h) =
      mk₃ (a - (X (.inl l) : Sides k) • b + (X (.inl l) : Sides k) • c)
        (-((X (.inl i) : Sides k) • f))
        (b + e + (X (.inl i) : Sides k) • f - (X (.inl l) : Sides k) • f +
          (X (.inl l) : Sides k) • g) f b
        (-((X (.inl i) : Sides k) • h)) (d + f + (X (.inl i) : Sides k) • h) h := by
  simp [braidMap, mk₃]

/-- The backward braid map in the eight components. -/
theorem braidMapBack_mk₃ (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (a b c d e f g h : M) :
    braidMapBack i j l M hij hjl hil (mk₃ a b c d e f g h) =
      mk₃ a e e (g + f - d) (c + b - e) d d h := by
  simp [braidMapBack, mk₃]

/-- The splitting of the letter `ij` in components. -/
theorem bigonSplit_low_mk (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (u v : M) :
    bigonSplit i j j l M hij hjl (thick.mk i j M (u, v)) =
      mk₃ (-((X (.inl l) : Sides k) • u)) 0 u 0 (-((X (.inl l) : Sides k) • v)) 0 v 0 := by
  simp [bigonSplit, mk₃, splitMap, unitMap, thick.variable_left_of_ne hil.symm hjl.symm,
    ← map_neg]

/-- The splitting of the letter `jl` in components. -/
theorem bigonSplit_high_mk (hij : i ≠ j) (hjl : j ≠ l) (u v : M) :
    bigonSplit j l i j M hjl hij (thick.mk j l M (u, v)) =
      mk₃ 0 (-u) u 0 0 (-v) v 0 := by
  simp [bigonSplit, mk₃, splitMap, unitMap, thick.variable_left_self, ← map_neg]

/-- The merging onto the letter `ij` in components. -/
theorem bigonMerge_low_mk₃ (hij : i ≠ j) (hjl : j ≠ l) (a b c d e f g h : M) :
    bigonMerge i j j l M hij hjl (mk₃ a b c d e f g h) = thick.mk i j M (b - c, f - g) := by
  refine thick.ext ?_ ?_ <;>
    simp [bigonMerge, mk₃, mergeMap, counitMap, thick.variable_left_other hij, sub_eq_add_neg]

/-- The merging onto the letter `jl` in components. -/
theorem bigonMerge_high_mk₃ (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (a b c d e f g h : M) :
    bigonMerge j l i j M hjl hij (mk₃ a b c d e f g h) =
      thick.mk j l M (b + (X (.inl i) : Sides k) • d, f + (X (.inl i) : Sides k) • h) := by
  refine thick.ext ?_ ?_ <;>
    simp [bigonMerge, mk₃, mergeMap, counitMap, thick.variable_left_of_ne hij hil]

/-- The common part and the extra copy of the letter `ij` make up `ij, jl, ij`. -/
theorem braidMapBack_braidMap (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (z : thick i j (thick j l (thick i j M))) :
    braidMapBack i j l M hij hjl hil (braidMap i j l M hij hjl hil z) -
      bigonSplit i j j l M hij hjl (bigonMerge i j j l M hij hjl z) = z := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := exists_mk₃ z
  rw [braidMap_mk₃, braidMapBack_mk₃, bigonMerge_low_mk₃ hij hjl,
    bigonSplit_low_mk hij hjl hil]
  simp only [mk₃, ← map_sub, Prod.mk_sub_mk]
  refine thick.ext (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_))
    (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_)) <;>
  simp only [thick.fst_mk, thick.snd_mk] <;> module

/-- The common part and the extra copy of the letter `jl` make up `jl, ij, jl`. -/
theorem braidMap_braidMapBack (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (z : thick j l (thick i j (thick j l M))) :
    braidMap i j l M hij hjl hil (braidMapBack i j l M hij hjl hil z) -
      bigonSplit j l i j M hjl hij (bigonMerge j l i j M hjl hij z) = z := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := exists_mk₃ z
  rw [braidMapBack_mk₃, braidMap_mk₃, bigonMerge_high_mk₃ hij hjl hil,
    bigonSplit_high_mk hij hjl]
  simp only [mk₃, ← map_sub, Prod.mk_sub_mk]
  refine thick.ext (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_))
    (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_)) <;>
  simp only [thick.fst_mk, thick.snd_mk] <;> module

/-- The braid map kills the split copy of the letter `ij`. -/
theorem braidMap_bigonSplit (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (z : thick i j M) :
    braidMap i j l M hij hjl hil (bigonSplit i j j l M hij hjl z) = 0 := by
  rw [← thick.mk_fst_snd z, bigonSplit_low_mk hij hjl hil, braidMap_mk₃]
  refine thick.ext (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_))
    (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_)) <;>
  simp [mk₃]

/-- The backward braid map kills the split copy of the letter `jl`. -/
theorem braidMapBack_bigonSplit (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (z : thick j l M) :
    braidMapBack i j l M hij hjl hil (bigonSplit j l i j M hjl hij z) = 0 := by
  rw [← thick.mk_fst_snd z, bigonSplit_high_mk hij hjl, braidMapBack_mk₃]
  refine thick.ext (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_))
    (thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_)) <;>
  simp [mk₃]

/-- Merging after splitting is `-1` on the letter `ij`. -/
theorem bigonMerge_bigonSplit_low (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (z : thick i j M) :
    bigonMerge i j j l M hij hjl (bigonSplit i j j l M hij hjl z) = -z := by
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ u, thick.mk i j M u = z := ⟨_, thick.mk_fst_snd z⟩
  rw [bigonSplit_low_mk hij hjl hil, bigonMerge_low_mk₃ hij hjl, ← map_neg]
  simp

/-- Merging after splitting is `-1` on the letter `jl`. -/
theorem bigonMerge_bigonSplit_high (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (z : thick j l M) :
    bigonMerge j l i j M hjl hij (bigonSplit j l i j M hjl hij z) = -z := by
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ u, thick.mk j l M u = z := ⟨_, thick.mk_fst_snd z⟩
  rw [bigonSplit_high_mk hij hjl, bigonMerge_high_mk₃ hij hjl hil, ← map_neg]
  simp

/-- Merging onto `jl` kills the image of the braid map. -/
theorem bigonMerge_braidMap (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (z : thick i j (thick j l (thick i j M))) :
    bigonMerge j l i j M hjl hij (braidMap i j l M hij hjl hil z) = 0 := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := exists_mk₃ z
  rw [braidMap_mk₃, bigonMerge_high_mk₃ hij hjl hil]
  refine thick.ext ?_ ?_ <;> simp

/-- Merging onto `ij` kills the image of the backward braid map. -/
theorem bigonMerge_braidMapBack (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (z : thick j l (thick i j (thick j l M))) :
    bigonMerge i j j l M hij hjl (braidMapBack i j l M hij hjl hil z) = 0 := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := exists_mk₃ z
  rw [braidMapBack_mk₃, bigonMerge_low_mk₃ hij hjl]
  refine thick.ext ?_ ?_ <;> simp

/-- The trace quotients of `ij, jl, ij` and `jl` together are those of `jl, ij, jl` and `ij`. -/
noncomputable def braidTraceEquiv (N : ℕ) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    (traceQuotient N (thick i j (thick j l (thick i j M))) × traceQuotient N (thick j l M))
      ≃ₗ[Sides k]
      traceQuotient N (thick j l (thick i j (thick j l M))) × traceQuotient N (thick i j M) :=
  LinearEquiv.ofLinearMap
    (((traceMap N (braidMap i j l M hij hjl hil)).coprod
        (traceMap N (bigonSplit j l i j M hjl hij))).prod
      ((traceMap N (bigonMerge i j j l M hij hjl)).comp (LinearMap.fst (Sides k) _ _)))
    (((traceMap N (braidMapBack i j l M hij hjl hil)).coprod
        (-traceMap N (bigonSplit i j j l M hij hjl))).prod
      (-(traceMap N (bigonMerge j l i j M hjl hij)).comp (LinearMap.fst (Sides k) _ _)))
    (LinearMap.ext fun ⟨x, y⟩ => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.prod_apply, LinearMap.id_coe,
        id_eq]
      refine Prod.ext ?_ ?_ <;>
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_) <;>
        simp [braidMap_bigonSplit, bigonMerge_braidMapBack, bigonMerge_bigonSplit_low hij hjl hil,
          ← sub_eq_add_neg, braidMap_braidMapBack hij hjl hil])
    (LinearMap.ext fun ⟨x, y⟩ => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.prod_apply, LinearMap.id_coe,
        id_eq]
      refine Prod.ext ?_ ?_ <;>
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_) <;>
        simp [braidMapBack_bigonSplit, bigonMerge_braidMap,
          bigonMerge_bigonSplit_high hij hjl hil, ← sub_eq_add_neg,
          braidMapBack_braidMap hij hjl hil])

/-- The trace quotient of two equal letters is twice that of one: the first copy is reached by
the splitting, the second by the splitting followed by the lower variable. -/
noncomputable def doubleTraceEquiv (N : ℕ) (hij : i ≠ j) :
    traceQuotient N (thick i j (thick i j M)) ≃ₗ[Sides k]
      traceQuotient N (thick i j M) × traceQuotient N (thick i j M) :=
  traceQuotientEquivProd N
    ((mergeMap i j M hij).comp (thickMap i j
      ((X (.inl i) : Sides k) • LinearMap.id -
        sumLeft i j • LinearMap.id : thick i j M →ₗ[Sides k] thick i j M)))
    (mergeMap i j M hij) (splitMap i j M hij)
    ((thickMap i j ((X (.inl i) : Sides k) • LinearMap.id :
      thick i j M →ₗ[Sides k] thick i j M)).comp
      (splitMap i j M hij))
    (fun z => by
      refine thick.ext ?_ ?_ <;>
        simp [mergeMap, splitMap, thick.variable_left_self, thick.sumLeft_smul hij])
    (fun z => by
      refine thick.ext ?_ ?_ <;> simp [mergeMap, splitMap, thick.variable_left_self])
    (fun z => by
      refine thick.ext ?_ ?_ <;>
        simp [mergeMap, splitMap, thick.variable_left_self, thick.sumLeft_smul hij])
    (fun z => by
      refine thick.ext ?_ ?_ <;> simp [mergeMap, splitMap])
    (fun z => by
      obtain ⟨⟨u, v⟩, rfl⟩ : ∃ u, thick.mk i j _ u = z := ⟨_, thick.mk_fst_snd z⟩
      refine thick.ext (thick.ext ?_ ?_) (thick.ext ?_ ?_) <;>
        simp [mergeMap, splitMap, thick.variable_left_self, thick.sumLeft_smul hij])

end Vinyl

end GlFoam
