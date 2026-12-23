/-
The class of a point of the projective line.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.Coordinates
import Canon.Lemmas.FurtherNotions.ChernClass.InfinityProduct
import Canon.Lemmas.RelativeCohomology.Forget

/-!
# The class of a point of the projective line

The class of the divisor at infinity of `P(ℂ ⊕ ℂ)` is the class of a point.  It is not zero, and its
integral over the projective line, for the complex orientation, is one.

## Main results

* `FurtherNotions.ChernClass.exists_pointClass`, `FurtherNotions.ChernClass.pointClass_ne_zero`.
* `FurtherNotions.ChernClass.exists_countsPoint_pointClass`: the integral.
-/

open Set AlgebraicTopology StableMappingClass.Moduli OpenCochains GromovWitten
  ModuliIntersectionData CategoryTheory Simplicial

noncomputable section

namespace FurtherNotions.ChernClass

/-- A coordinate of the line `ℂ` is linear. -/
theorem id_smul (_ : Fin 1) (a x : ℂ) : ContinuousMap.id ℂ (a • x) = a * ContinuousMap.id ℂ x :=
  rfl

/-- It is zero at the zero vector alone. -/
theorem zero_smul_eq_of_id (x : ℂ) (hx : ∀ _ : Fin 1, ContinuousMap.id ℂ x = 0) :
    (0 : ℂ) • x = x :=
  (zero_smul ℂ x).trans (hx 0).symm

/-- **The class of a point of the projective line.** -/
theorem exists_pointClass :
    ∃ ω : ComplexCohomology (ProjectiveCompletion ℂ), ProjectiveCompletion.IsInfinityClass ω :=
  ⟨_, isInfinityClass_hyperplaneClass (coneFrame id_smul zero_smul_eq_of_id)⟩

/-- The class of a point of the projective line is not zero. -/
theorem pointClass_ne_zero {ω : ComplexCohomology (ProjectiveCompletion ℂ)}
    (hω : ProjectiveCompletion.IsInfinityClass ω) : ω ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := isInfinityClass_iff.1 hω
  have := ((isHomeomorph_finiteLine ℂ).homeomorph _).symm.contractibleSpace
  have (n : ℕ) :
      Subsingleton (singularCohomologyB ℂ ↥(ProjectiveCompletion.finitePart ℂ) ℂ (n + 1)) :=
    subsingleton_singularCohomology_of_contractibleSpace ℂ _ ℂ n.succ_ne_zero
  intro h
  have h0 : c = 0 := (relativeCohomology.forget_bijective_of_subsingleton ℂ ℂ (n := 1)).1
    ((DirectSum.of_injective _ (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero 1
  refine zero_ne_one ((mk_eq_complexClass_iff (φ := 0) hp (s := SingularSimplex.ofMap
    ⟨fun t => SingularSimplex.affine p t 0, by fun_prop⟩) fun t => ?_).1 ?_)
  · rw [SingularSimplex.toMap_ofMap]
    rfl
  · rw [← hc ⟨1, by simp⟩, h0, map_zero]
    rfl

/-- A class of the projective line relative to the finite part is that of a point when it is so on
the disc of the vector one. -/
theorem isInfinityClass_of_map_infinityDisc {c : relativeCohomology ℂ _ ℂ
    (ProjectiveCompletion.finitePart ℂ) 2} (h : relativeCohomology.map ℂ ℂ 2
      (infinityDisc ⟨1, by simp⟩) (mapsTo_infinityDisc _) c = complexClass ℂ) :
    ProjectiveCompletion.IsInfinityClass
      (ComplexCohomology.of 2 (relativeCohomology.forget ℂ _ ℂ _ 2 c)) := by
  refine isInfinityClass_iff.2 ⟨c, fun ⟨x, hx⟩ => ?_, rfl⟩
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, smul_zero])
  have key (f : C(ℂ, ProjectiveCompletion ℂ)) (hf)
      (h' : f = (infinityDisc ⟨1, by simp⟩).comp (scalarMap x⁻¹)) :
      relativeCohomology.map ℂ ℂ 2 f hf c = complexClass ℂ := by
    subst h'
    rw [← map_mul_complexClass ℂ (inv_ne_zero hx0), ← h]
    exact (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ _).symm
  exact key _ _ (ContinuousMap.ext fun t => CompletionCone.toCompletion_eq_iff.2
    ⟨fun _ => (Units.mk0 x hx0)⁻¹, Subtype.ext (Prod.ext (inv_mul_cancel₀ hx0) rfl)⟩)

/-- **The integral over the projective line** of the class of a point is one. -/
theorem exists_countsPoint_pointClass {ω : ComplexCohomology (ProjectiveCompletion ℂ)}
    (hω : ProjectiveCompletion.IsInfinityClass ω) :
    ∃ I : ComplexCohomology (ProjectiveCompletion ℂ) →ₗ[ℂ] ℂ,
      CountsPoint (d := 1) (fun t => .mk (1 : ℂ) (t.1 0) (Or.inl (by simp))) 1 I ∧ I ω = 1 := by
  obtain ⟨I, hI⟩ : ∃ I : ComplexCohomology (ProjectiveCompletion ℂ) →ₗ[ℂ] ℂ, I ω = 1 := by
    obtain ⟨I, hI⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ ω).1
      (pointClass_ne_zero hω))
    exact ⟨(I ω)⁻¹ • I, inv_mul_cancel₀ hI⟩
  refine ⟨I, fun p hp s hs u hu => ?_, hI⟩
  obtain ⟨η, hη, h0, h1⟩ := id hω
  have hu' : u.1 ∈ relativeCochains ℂ _ ℂ (ProjectiveCompletion.finitePart ℂ) 2 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => mem_relativeCochains_iff_forall.1 hu σ
      fun t ht => CompletionCone.toCompletion_mem_finitePart_iff.1 (ht ▸ hσ t) rfl
  let L := (ComplexCohomology.of 2).comp ((relativeCohomology.forget ℂ _ ℂ
    (ProjectiveCompletion.finitePart ℂ) 2).comp (Submodule.mkQ _))
  let v := (⟨u.1, hu', u.2⟩ : relativeCocycles ℂ _ ℂ _ 2) + (1 - u.1 s) • ⟨η.1, h0, η.2⟩
  have hv : v.1 s = 1 := by
    change u.1 s + (1 - u.1 s) * η.1 s = 1
    rw [h1 1 (by simp) p s hp hs]
    ring
  let s' : (TopCat.toSSet.obj (TopCat.of ℂ)) _⦋2⦌ :=
    SingularSimplex.ofMap ⟨fun t => SingularSimplex.affine p t 0, by fun_prop⟩
  have hs' : ∀ t, SingularSimplex.toMap s' t = SingularSimplex.affine p t 0 := fun t => by
    rw [SingularSimplex.toMap_ofMap]
    rfl
  have h2 : L v = ω := by
    refine isInfinityClass_unique (isOpen_ne_fun (continuous_const_smul _) continuous_id)
      (vectorFrame id_smul zero_smul_eq_of_id) (isInfinityClass_of_map_infinityDisc
        (c := Submodule.Quotient.mk v) ?_) hω
    refine (mk_eq_complexClass_iff hp hs').2 (Eq.trans (congrArg v.1
      (SingularSimplex.ext_toMap fun t => ?_)) hv)
    exact (congrArg (infinityDisc _) ((hs' t).trans
      (congrFun (affine_eq_sum_complex p t) 0))).trans (hs t (sum_complex_mem_ball hp.1 t)).symm
  have h3 := congrArg I h2
  rw [map_add, map_smul, map_add, map_smul, show L ⟨η.1, h0, η.2⟩ = ω from hη, hI,
    smul_eq_mul] at h3
  rw [Nat.cast_one, mul_one]
  change I (L ⟨u.1, hu', u.2⟩) = u.1 s
  linear_combination h3

end FurtherNotions.ChernClass
