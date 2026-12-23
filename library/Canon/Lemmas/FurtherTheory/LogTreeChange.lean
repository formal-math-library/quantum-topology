/-
The two logarithms of the Kontsevich integral of a tangle determine each other.
-/
import Canon.Kontsevich.IntegralTreePart
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Kontsevich.Milnor.LogTreeCongruence
import Canon.Lemmas.Kontsevich.StringLinkTerms
import Canon.Lemmas.RingTheory.GradedCompletionLogCongr
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The change of logarithm of the tree part

The symmetrization map `χ` identifies the series of diagrams with coloured legs with the series of
diagrams on strands, and each side has its own product: disjoint union and stacking. The series
`x` of coloured diagrams goes to the logarithm for disjoint union of `χ⁻¹ (exp (χ x))`, where the
exponential is that of stacking. This change of logarithm does not involve a tangle.

* `FurtherTheory.LogTree.seriesSymm`: the symmetrization map of series, a linear isomorphism.
* `FurtherTheory.LogTree.changeLog`: the change of logarithm.
* `FurtherTheory.LogTree.forall_symmEquiv_sub_mem_iff_changeLog`: it carries one logarithm to the
  other.
-/

namespace FurtherTheory

namespace LogTree

open GradedCompletion Jacobi Jacobi.TangleSpace Kontsevich

/-- The symmetrization map of all `m` colours, a linear isomorphism from the diagrams with
coloured legs onto the diagrams on `m` strands. -/
noncomputable def symmEquiv (m : ℕ) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk) ≃ₗ[ℂ]
      TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  symmetrizationEquiv ℂ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
    (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ e => by cases e)

variable {m : ℕ}

/-- The isomorphism is the symmetrization map. -/
theorem symmEquiv_apply (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    symmEquiv m x = symmetrization ℂ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
      (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) x :=
  rfl

/-- The isomorphism keeps the degree. -/
theorem symmEquiv_mem_degreePart (d : ℕ)
    (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk))
    (hx : x ∈ degreePart ℂ (fun _ : Fin m => SiteKind.asterisk) d) :
    (symmEquiv m).toLinearMap x ∈ degreePart ℂ (fun _ : Fin m => SiteKind.interval) d :=
  symmetrization_mem_degreePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) hx

/-- The inverse of the isomorphism keeps the degree. -/
theorem symmEquiv_symm_mem_degreePart (d : ℕ)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    (hy : y ∈ degreePart ℂ (fun _ : Fin m => SiteKind.interval) d) :
    (symmEquiv m).symm.toLinearMap y ∈ degreePart ℂ (fun _ : Fin m => SiteKind.asterisk) d :=
  mem_degreePart_of_map_mem (symmEquiv m).toLinearMap symmEquiv_mem_degreePart
    (symmEquiv m).injective (by
      rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact hy)

/-- The isomorphism and its inverse respect the combinations of diagrams with a cycle. -/
theorem symmEquiv_mem_cyclePart_iff {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)} :
    symmEquiv m x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) ↔
      x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) :=
  symmetrization_mem_cyclePart_iff (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ e => by cases e)

variable (m) in
/-- The symmetrization map of series: a linear isomorphism from the series of diagrams with
coloured legs onto the series of diagrams on strands, term by term. -/
noncomputable def seriesSymm :
    GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)) ≃ₗ[ℂ]
      GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval)) :=
  LinearEquiv.ofLinearMap (mapL (symmEquiv m).toLinearMap symmEquiv_mem_degreePart)
    (mapL (symmEquiv m).symm.toLinearMap symmEquiv_symm_mem_degreePart)
    (LinearMap.ext fun x => GradedCompletion.ext fun d => by
      rw [LinearMap.comp_apply, component_mapL, component_mapL]
      exact (symmEquiv m).apply_symm_apply _)
    (LinearMap.ext fun x => GradedCompletion.ext fun d => by
      rw [LinearMap.comp_apply, component_mapL, component_mapL]
      exact (symmEquiv m).symm_apply_apply _)

/-- The terms of the image of a series. -/
theorem component_seriesSymm (d : ℕ)
    (x : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))) :
    component _ d (seriesSymm m x) = symmEquiv m (component _ d x) :=
  component_mapL _ symmEquiv_mem_degreePart d x

/-- The terms of the preimage of a series. -/
theorem component_seriesSymm_symm (d : ℕ)
    (y : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval))) :
    component _ d ((seriesSymm m).symm y) = (symmEquiv m).symm (component _ d y) :=
  component_mapL _ symmEquiv_symm_mem_degreePart d y

/-- The symmetrization map sends the empty diagram to the empty diagram. -/
theorem symmEquiv_one : symmEquiv m 1 = 1 :=
  symmetrization_of_of_numLegs_le_one ℂ _ _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (TangleDiagram.empty (Fin m))
    fun _ _ => Nat.zero_le 1

/-- The inverse of the symmetrization map sends the empty diagram to the empty diagram. -/
theorem symmEquiv_symm_one : (symmEquiv m).symm 1 = 1 :=
  (LinearEquiv.symm_apply_eq _).mpr symmEquiv_one.symm

variable (m) in
/-- The change of logarithm: the series `x` of diagrams with coloured legs goes to the logarithm
for disjoint union of `χ⁻¹ (exp (χ x))`, where `exp` is the exponential for stacking. -/
noncomputable def changeLog
    (x : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))) :
    GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)) :=
  log ((seriesSymm m).symm (exp (seriesSymm m x)))

/-- The change of logarithm is a bijection of the series without a term of degree `0`. -/
theorem bijOn_changeLog :
    Set.BijOn (changeLog m) {x | component _ 0 x = 0} {x | component _ 0 x = 0} := by
  have hx0 : ∀ {x : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))},
      component _ 0 x = 0 → component _ 0 (seriesSymm m x) = 0 := fun h => by
    rw [component_seriesSymm, h, map_zero]
  have h1 : ∀ x : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval)),
      component _ 0 ((seriesSymm m).symm (exp x)) = 1 := fun x => by
    rw [component_seriesSymm_symm, component_zero_exp, symmEquiv_symm_one]
  refine ⟨fun x _ => component_zero_log _, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · have h2 := congrArg exp h
    rw [changeLog, changeLog, exp_log (h1 _), exp_log (h1 _)] at h2
    have h3 := congrArg log ((seriesSymm m).symm.injective h2)
    rw [log_exp (hx0 hx), log_exp (hx0 hy)] at h3
    exact (seriesSymm m).injective h3
  · have h2 : component _ 0 (seriesSymm m (exp y)) = 1 := by
      rw [component_seriesSymm, component_zero_exp, symmEquiv_one]
    refine ⟨(seriesSymm m).symm (log (seriesSymm m (exp y))), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, component_seriesSymm_symm, component_zero_log, map_zero]
    · rw [changeLog, LinearEquiv.apply_symm_apply, exp_log h2, LinearEquiv.symm_apply_apply,
        log_exp hy]

/-- Disjoint union with any diagram keeps the combinations of diagrams with a cycle. -/
theorem colour_mul_mem_cyclePart (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk))
    (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk))
    (hx : x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    y * x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) :=
  stack_mem_cyclePart_right (forall_asterisk_free m) y hx

/-- Disjoint union with any diagram keeps the combinations of diagrams with a cycle. -/
theorem colour_mem_cyclePart_mul (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk))
    (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk))
    (hx : x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    x * y ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  rw [show x * y = y * x from colouredOpenAlgebra.mul_comm ℂ m x y]
  exact colour_mul_mem_cyclePart y x hx

/-- The change of logarithm adds to the term of degree `d` an expression in the terms of lower
degree, modulo the diagrams with a cycle: it is the same for two series whose terms of lower
degree are congruent. -/
theorem component_changeLog_sub_sub_mem
    {b b' : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hb : component _ 0 b = 0) (hb' : component _ 0 b' = 0) {d : ℕ}
    (h : ∀ n < d, component _ n b - component _ n b' ∈
      cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    component _ d (changeLog m b) - component _ d b -
        (component _ d (changeLog m b') - component _ d b') ∈
      cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [changeLog, changeLog, component_zero_log, component_zero_log, hb, hb', sub_self]
    exact Submodule.zero_mem _
  have hx0 : ∀ {x : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))},
      component _ 0 x = 0 → component _ 0 (seriesSymm m x) = 0 := fun h => by
    rw [component_seriesSymm, h, map_zero]
  have hE : ∀ n < d, component _ n (exp (seriesSymm m b)) - component _ n (exp (seriesSymm m b')) ∈
      cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
    intro n hn
    refine (forall_component_log_sub_mem_iff (fun y _ hx => mul_mem_cyclePart y hx)
      (fun y _ hx => cyclePart_mul_mem hx y) (component_zero_exp _) (component_zero_exp _)
      (k := n)).mp (fun i hi => ?_) n le_rfl
    rw [log_exp (hx0 hb), log_exp (hx0 hb'), component_seriesSymm, component_seriesSymm, ← map_sub,
      symmEquiv_mem_cyclePart_iff]
    exact h i (by omega)
  have h1 := component_log_sub_component_sub_mem (fun y _ hx => mul_mem_cyclePart y hx)
    (fun y _ hx => cyclePart_mul_mem hx y) (component_zero_exp (seriesSymm m b))
    (component_zero_exp (seriesSymm m b')) hE
  have hone : ∀ x : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval)),
      component _ 0 ((seriesSymm m).symm (exp x)) = 1 := fun x => by
    rw [component_seriesSymm_symm, component_zero_exp, symmEquiv_symm_one]
  have h2 := component_log_sub_component_sub_mem colour_mul_mem_cyclePart colour_mem_cyclePart_mul
    (hone (seriesSymm m b)) (hone (seriesSymm m b')) (d := d) fun n hn => by
      rw [component_seriesSymm_symm, component_seriesSymm_symm, ← map_sub,
        ← symmEquiv_mem_cyclePart_iff, LinearEquiv.apply_symm_apply]
      exact hE n hn
  rw [log_exp (hx0 hb), log_exp (hx0 hb'), component_seriesSymm, component_seriesSymm,
    ← (symmEquiv m).apply_symm_apply (component _ d (exp (seriesSymm m b))),
    ← (symmEquiv m).apply_symm_apply (component _ d (exp (seriesSymm m b'))), ← map_sub,
    ← map_sub, ← map_sub, symmEquiv_mem_cyclePart_iff, ← component_seriesSymm_symm,
    ← component_seriesSymm_symm] at h1
  have h3 := Submodule.sub_mem _ h2 h1
  rwa [sub_sub_sub_comm, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h3

/-- **The two logarithms determine each other.** Let the series `z` of diagrams with coloured legs
represent `χ⁻¹ G` modulo the diagrams with a cycle, for a series `G` on strands with the constant
term `1`. A series `b` without a term of degree `0` represents `χ⁻¹ (log G)` up to degree `k`
exactly when the change of logarithm carries it, modulo these diagrams, to the logarithm of `z` for
disjoint union up to degree `k`. -/
theorem forall_symmEquiv_sub_mem_iff_changeLog
    {G : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval))}
    {b z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hG : component _ 0 G = 1) (hb : component _ 0 b = 0) (hz0 : component _ 0 z = 1)
    (hz : ∀ n, symmEquiv m (component _ n z) - component _ n G ∈ cyclePart ℂ _) (k : ℕ) :
    (∀ n ≤ k, symmEquiv m (component _ n b) - component _ n (log G) ∈ cyclePart ℂ _) ↔
      ∀ n ≤ k, component _ n (changeLog m b) - component _ n (log z) ∈ cyclePart ℂ _ := by
  have hx0 : component _ 0 (seriesSymm m b) = 0 := by rw [component_seriesSymm, hb, map_zero]
  have h1 : (∀ n ≤ k, symmEquiv m (component _ n b) - component _ n (log G) ∈ cyclePart ℂ _) ↔
      ∀ n ≤ k, component _ n (log (exp (seriesSymm m b))) - component _ n (log G) ∈
        cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
    rw [log_exp hx0]
    exact forall₂_congr fun n _ => by rw [component_seriesSymm]
  rw [h1, forall_component_log_sub_mem_iff (fun y _ hx => mul_mem_cyclePart y hx)
    (fun y _ hx => cyclePart_mul_mem hx y) (component_zero_exp _) hG, changeLog,
    forall_component_log_sub_mem_iff colour_mul_mem_cyclePart colour_mem_cyclePart_mul (by
      rw [component_seriesSymm_symm, component_zero_exp, symmEquiv_symm_one]) hz0]
  refine forall₂_congr fun n _ => ?_
  rw [component_seriesSymm_symm, ← symmEquiv_mem_cyclePart_iff, map_sub,
    LinearEquiv.apply_symm_apply, ← Submodule.sub_mem_iff_left _ (hz n), sub_sub, add_sub_cancel]

end LogTree

end FurtherTheory
