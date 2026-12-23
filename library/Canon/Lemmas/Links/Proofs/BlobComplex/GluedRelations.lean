import Canon.BlobComplex.LocalRelations
import Canon.Lemmas.StatementNotions.PLSkeinModule.Classes

/-!
# Gluing local relations

## Main results

* `Published.Links.BlobSkein.mem_rel_of_mem_iSup`: a combination of fields with one boundary value
  that is a sum of relations is a relation with this boundary value.
* `Published.Links.BlobSkein.glueLinear_withField`: gluing a combination term by term.
* `Published.Links.BlobSkein.mapDomain_mem_relations`: combinations of fields on a piecewise-linear
  manifold that are relations on an embedded ball and do not change outside.
-/

open Function

universe w

noncomputable section

namespace Published.Links.BlobSkein

section Topological

open BlobComplex

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]

/-- If a combination of fields with boundary value `b` is a sum of local relations with arbitrary
boundary values, then it is a local relation. -/
theorem mem_rel_of_mem_iSup (U : S.LocalRelations K) {B : Manifold (n + 1)} (hB : B.IsBall)
    {b : S.Field B.boundary} {u : S.LinearFields K B} (hu : u ∈ ⨆ b', U.rel B hB b')
    (hb : ∀ x ∈ u.support, S.bd x = b) : u ∈ U.rel B hB b := by
  classical
  let F : S.LinearFields K B →ₗ[K] S.LinearFields K B :=
    { toFun := Finsupp.filter (fun x => S.bd x = b)
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have h : ⨆ b', U.rel B hB b' ≤ (U.rel B hB b).comap F := iSup_le fun b' v hv => by
    have hv' : ∀ x ∈ v.support, S.bd x = b' := fun x hx =>
      (Finsupp.mem_supported K v).1 (U.rel_le B hB b' hv) hx
    by_cases hbb : b' = b
    · subst hbb
      have : F v = v := (Finsupp.filter_eq_self_iff _ _).2 fun x hx =>
        hv' x (Finsupp.mem_support_iff.2 hx)
      rwa [Submodule.mem_comap, this]
    · have : F v = 0 := (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => by_contra fun h0 =>
        hbb ((hv' x (Finsupp.mem_support_iff.2 h0)).symm.trans hx)
      rw [Submodule.mem_comap, this]
      exact zero_mem _
  exact ((Finsupp.filter_eq_self_iff _ _).2 fun x hx => hb x (Finsupp.mem_support_iff.2 hx)) ▸ h hu

/-- Gluing a field `r` to the terms of a combination, where the glued fields are known. -/
theorem glueLinear_withField_mapDomain {N k : ℕ} {S : SystemOfFields N} {P R W : Manifold k}
    (h : GluingSequence (P.sum R) W) (r : S.Field R) {α : Type*} {v : α →₀ K} {p : α → S.Field P}
    {w : α → S.Field W}
    (hw : ∀ a ∈ v.support, S.glueAlong h (S.sumEquiv P R (p a, r)) = some (w a)) :
    S.glueLinear K h (S.withField K r (v.mapDomain p)) = v.mapDomain w := by
  refine (Finsupp.linearCombination_mapDomain K _ _).trans
    ((Finsupp.linearCombination_mapDomain K _ _).trans ?_)
  rw [Finsupp.linearCombination_apply, Finsupp.mapDomain]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [comp_apply, comp_apply, hw a ha]
  exact Finsupp.smul_single_one _ _

theorem glueLinear_withField {N k : ℕ} {S : SystemOfFields N} {P R W : Manifold k}
    (h : GluingSequence (P.sum R) W) (r : S.Field R) {u : S.LinearFields K P}
    {w : S.Field P → S.Field W}
    (hw : ∀ p ∈ u.support, S.glueAlong h (S.sumEquiv P R (p, r)) = some (w p)) :
    S.glueLinear K h (S.withField K r u) = u.mapDomain w :=
  (congrArg (fun u => S.glueLinear K h (S.withField K r u)) Finsupp.mapDomain_id).symm.trans
    (glueLinear_withField_mapDomain h r hw)

end Topological

open PLBlob PLTopology

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X M M' : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) {c : S.Field X.boundary}

/-- **Relations on an embedded ball**: let the terms of a combination of fields on `X` restrict to
one field outside of a ball, and to the terms of a local relation on the ball.  Then the combination
is a local relation on `X`. -/
theorem mapDomain_mem_relations {N : Manifold n} {a : M → X} {b : M' → X} {s : N → M.boundary}
    {s' : N → M'.boundary} (hab : IsCover a b s s') (hM : M.IsBall) {α : Type*} {v : α →₀ K}
    {w : α → {x : S.Field X // S.bd x = c}} {y : α → S.Field M} {r : S.Field M'}
    {d : S.Field M.boundary} (hv : v.mapDomain y ∈ U.rel M hM d)
    (h : ∀ p ∈ v.support, S.Restricts a (w p).1 (y p) ∧ S.Restricts b (w p).1 r) :
    v.mapDomain w ∈ U.relations c := by
  classical
  obtain hv0 | ⟨p₀, hp₀⟩ := v.support.eq_empty_or_nonempty
  · rw [Finsupp.support_eq_empty.1 hv0, Finsupp.mapDomain_zero]
    exact zero_mem _
  let glued (z : S.Field M) : {x : S.Field X // S.bd x = c} :=
    if hz : ∃ p ∈ v.support, y p = z then w hz.choose else w p₀
  have hglued {p} (hp : p ∈ v.support) : glued (y p) = w p := by
    have hz : ∃ q ∈ v.support, y q = y p := ⟨p, hp, rfl⟩
    obtain ⟨hq, hqp⟩ := hz.choose_spec
    have hq' := (h _ hq).1
    rw [hqp] at hq'
    exact (dif_pos hz).trans (Subtype.ext (SystemOfFields.eq_of_restricts₂ hab.mem_or_mem hq'
      (h _ hq).2 (h p hp).1 (h p hp).2))
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M M'
  have hi : (gluingOfCover hij hab).proj ∘ i = a := funext (gluingOfCover_proj_left hij hab)
  have hj : (gluingOfCover hij hab).proj ∘ j = b := funext (gluingOfCover_proj_right hij hab)
  refine Submodule.subset_span ⟨M, M', Z, i, j, gluingOfCover hij hab, hM, d, _, r, glued, hij,
    hi.symm ▸ hab.injective_left, hj.symm ▸ hab.injective_right, hv, fun z hz => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
    rw [hi, hj, hglued hp]
    exact h p hp
  · rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun p hp => hglued hp

end Published.Links.BlobSkein

end
