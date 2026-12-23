/-
The deformations and obstructions of a fixed stable map that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ConifoldFibres
import Canon.Lemmas.GromovWitten.FixedMaps.FixedClasses
import Canon.Lemmas.GromovWitten.FixedMaps.FixedPart
import Canon.Lemmas.GromovWitten.FixedMaps.FixedSections

/-!
# The virtual tangent space of a fixed map in weight zero

Let `f : C → X` be a stable map to the resolved conifold that a torus fixes.  The tangent space `T¹`
and the obstruction space `T²` of the space of stable maps at `f` are given by the exact sequence
`0 → Aut C → H⁰(C, f^*TX) → T¹ → Def C → H¹(C, f^*TX) → T² → 0`.

In weight `0` the map of `Aut C` is bijective.  So `T¹ - T²` is the sum of the deformations of the
curves at the vertices of the graph of `f`, minus the obstructions that the torus fixes.  The former
are the tangent space of the space `F` of fixed maps.  So the virtual class of `F` is the Euler class
of the latter.  For generic weights there are none, and the virtual class is the fundamental class.

## Main results

* `GromovWitten.FixedMaps.AssembledMap.virtualTangent_weight_zero`
* `GromovWitten.FixedMaps.FixedSpace.virtualClass_eq_one`
-/

open FurtherTheory Function Set GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {t : ℂ} {α : Fin 3 → ℂ}

/-- For generic weights the torus fixes no obstruction. -/
theorem weight_conifoldObstructions_ne_zero (ht : t ≠ 0) (hα : ∀ i ≠ 0, ∀ q : ℚ, α i ≠ q * t)
    (i : (conifoldObstructions Γ m t α).index) : (conifoldObstructions Γ m t α).weight i ≠ 0 := by
  have h1 {w : ℂ} (hw : ∀ q : ℚ, w ≠ q * t) (b : Bool) : frameWeight t w (-1) b ≠ 0 := by
    rw [frameWeight]
    split_ifs
    · exact sub_ne_zero.2 (by exact_mod_cast hw (-1 : ℤ))
    · simpa using hw 0
  have h2 {w : ℂ} (hw : ∀ q : ℚ, w ≠ q * t) (i : (obstructionBundle Γ m t w (-1)).index) :
      (obstructionBundle Γ m t w (-1)).weight i ≠ 0 := by
    obtain ⟨_ | _, i⟩ := i
    · exact h1 hw _
    · obtain ⟨_ | _, i⟩ := i
      · exact h1 hw _
      · obtain ⟨k, r, _⟩ := i
        refine fun h => hw (-(r : ℤ) / (Γ.degree k : ℕ)) ?_
        replace h : w + (r : ℤ) * (t / (Γ.degree k : ℕ)) = 0 := h
        push_cast
        linear_combination h
  obtain ⟨_ | _, i⟩ := i
  · exact frameWeight_two_ne_zero ht _
  · obtain ⟨_ | _, i⟩ := i
    exacts [h2 (hα 1 (by decide)) i, h2 (hα 2 (by decide)) i]

namespace AssembledMap

variable (A : AssembledMap Γ m)

/-- The **differential** of a stable map `f : C → X` to the sphere in the resolved conifold, from the
infinitesimal automorphisms of `C` to the sections of `f^*TX`. -/
def differential (t : ℂ) (α : Fin 3 → ℂ) : (NaturalRepresentation.automorphisms Γ m t).space A →ₗ[ℂ]
    (NaturalRepresentation.tangentSections Γ m t α).space A :=
  LinearMap.single ℂ (fun i => lineSections A.map.curve.node A.map.toFun (lineDegree i)) 0 ∘ₗ
    mapDifferential A.map.mdifferentiable (branches_subset_specialSet A.map.curve)

/-- **The virtual tangent space at a fixed stable map** `f : C → X` of positive degree, in weight `0`:
the differential of `f` is bijective from the part of `Aut C` to that of `H⁰(C, f^*TX)`, the part of
`Def C` is the sum of the deformations of the curves at the vertices, and that of `H¹(C, f^*TX)` is
zero for generic weights `α`. -/
theorem virtualTangent_weight_zero (hd : 0 < d) (ht : t ≠ 0) (h0 : α 0 = t) :
    BijOn (A.differential t α)
      (LinearMap.ker ((NaturalRepresentation.automorphisms Γ m t).action A))
      (LinearMap.ker ((NaturalRepresentation.tangentSections Γ m t α).action A)) ∧
    BijOn (IsPart.gluedDeformations A.isAssembly.isPart) univ
      (LinearMap.ker (deformationAction ⟨A.torusField t, (A.isRotation t).mem⟩)) ∧
    ((∀ i ≠ 0, ∀ q : ℚ, α i ≠ q * t) →
      LinearMap.ker ((NaturalRepresentation.tangentObstructions Γ m t α).action A) = ⊥) := by
  subst h0
  refine ⟨?_, ?_, fun hα => ?_⟩
  · obtain ⟨k, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Γ.degree_sum.trans_ne hd.ne')
    have h0 (i : Fin 3) (hi : i ≠ 0)
        (σ : lineSections A.map.curve.node A.map.toFun (lineDegree i)) : σ = 0 :=
      Subtype.ext ((Submodule.eq_bot_iff _).1 (A.isAssembly.lineSections_eq_bot
        (by revert hi; fin_cases i <;> decide) k) _ σ.2)
    obtain ⟨h1, h2, h3⟩ := A.isAssembly.bijOn_mapDifferential ht (A.isTorusField _) (A.isRotation _)
    refine ⟨fun v hv => funext fun i => ?_, fun v hv w hw h => h2 hv hw (congrFun h 0),
      fun σ hσ => ?_⟩
    · obtain rfl | hi := eq_or_ne i 0
      exacts [h1 hv, h0 i hi _]
    · obtain ⟨v, hv, h⟩ := h3 (congrFun hσ 0)
      refine ⟨v, hv, funext fun i => ?_⟩
      obtain rfl | hi := eq_or_ne i 0
      exacts [h, (h0 i hi _).trans (h0 i hi _).symm]
  · let E := A.isAssembly.fixedEquiv (A.isRotation _) ht
    exact ⟨fun x _ => (E x).2, fun x _ y _ h => E.injective (Subtype.ext h), fun y hy =>
      ⟨E.symm ⟨y, hy⟩, mem_univ _, congrArg Subtype.val (E.apply_symm_apply ⟨y, hy⟩)⟩⟩
  · obtain ⟨ε, hε, -⟩ := hasFibres_conifoldObstructions Γ m (α := α) rfl
    refine (Submodule.eq_bot_iff _).2 fun φ hφ => (ε A).injective (funext fun i => ?_)
    have h1 := congrFun (hε A φ) i
    rw [LinearMap.mem_ker.1 hφ, map_zero] at h1
    rw [map_zero]
    exact (smul_eq_zero.1 h1.symm).resolve_left (weight_conifoldObstructions_ne_zero ht hα i)

end AssembledMap

/-- **For generic weights the virtual class of the space of fixed maps is its fundamental class.** -/
theorem FixedSpace.virtualClass_eq_one (ht : t ≠ 0) (hα : ∀ i ≠ 0, ∀ q : ℚ, α i ≠ q * t) :
    (virtualClass t α : ComplexCohomology (FixedSpace g h n d)) = 1 := by
  classical
  refine ext_pullback fun Γ => ?_
  rw [pullback_glue_virtualClass, map_one, FixedMaps.virtualClass, TorusBundle.eulerClass_restrict]
  exact congrArg Subtype.val (Finset.prod_eq_one fun i _ =>
    if_neg (weight_conifoldObstructions_ne_zero ht hα i))

end GromovWitten.FixedMaps
