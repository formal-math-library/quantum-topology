/-
The label of a string, read at its end.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathViolation

/-!
# The label of a string, read at its end

If all edges at the end of a string are empty but one, then the label of this edge is that of the
string. An open string leaves such configurations at both of its ends.

## Main results

* `FurtherNotions.BoundaryStrings.eq_dartLabel_of_config`: the label at the end of a string.
* `FurtherNotions.BoundaryStrings.StringPath.exists_config_op_source` and
  `FurtherNotions.BoundaryStrings.StringPath.exists_config_op_target`: the configurations that an open
  string leaves.
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang FurtherTheorems.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F Q : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}}

namespace FurtherNotions.BoundaryStrings

/-- The fusion rule at a vertex may be read from the next edge. -/
theorem nonempty_V_rotate (B : T.Braiding) {x y z : M}
    (h : Nonempty (T.V z y (T.dual x))) : Nonempty (T.V y x (T.dual z)) := by
  rw [← Fintype.card_pos_iff] at h ⊢
  rwa [T.card_V_dual_left, B.card_V_comm, T.card_V_dual_left, T.dual_dual, B.card_V_comm] at h

/-- The fusion rule at an admissible vertex, read from any of its edges. -/
theorem nonempty_V_of_isAdmissibleAt (B : T.Braiding) (hΓ : Γ.IsTrivalent)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D} (hc : T.IsAdmissibleAt Γ b.1 c (Γ.vert d)) :
    Nonempty (T.V (T.dartLabel Γ c d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
      (T.dual (T.dartLabel Γ c (Γ.rot d)))) := by
  obtain ⟨r, ⟨hr, hroot⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert d)
  obtain ⟨⟨x, y, z, ψ⟩, hx, -⟩ := hc r hr (Or.inl hroot)
  have h : Nonempty (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
      (T.dual (T.dartLabel Γ c r))) := by
    unfold stateLabels at hx
    split_ifs at hx <;> simp only [Prod.mk.injEq] at hx <;> obtain ⟨rfl, rfl, rfl⟩ := hx
    · have h := Fintype.card_pos_iff.2 ⟨ψ⟩
      rw [T.card_V_dual_left, T.dual_dual] at h
      exact nonempty_V_rotate B (nonempty_V_rotate B (Fintype.card_pos_iff.1 h))
    · exact ⟨ψ⟩
  obtain rfl | rfl | rfl := hΓ.eq_or_eq_or_eq_of_vert_eq hr.symm
  · exact nonempty_V_rotate B (nonempty_V_rotate B h)
  · rw [hΓ.rot_rot_rot]
    exact nonempty_V_rotate B h
  · simpa only [hΓ.rot_rot_rot] using h

/-- **The label at the end of a string.** Let a configuration come from one that is admissible at a
vertex by fusing a string into one of the edges there that are no loops. If all edges at the vertex
are empty but one, then the label of this edge is that of the string. -/
theorem eq_dartLabel_of_config (B : T.Braiding) (hΓ : Γ.IsTrivalent) {s : M}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D}
    (h : ∃ e c₀, Γ.vert e = Γ.vert d ∧ Γ.vert (Γ.flip e) ≠ Γ.vert d ∧
      T.IsAdmissibleAt Γ b.1 c₀ (Γ.vert d) ∧ (∀ x, x ≠ Sum.inl (Γ.edge e) → c x = c₀ x) ∧
        Nonempty (T.V s (T.dartLabel Γ c₀ e) (T.dartLabel Γ c e)))
    (hc : ∀ d', Γ.vert d' = Γ.vert d → d' ≠ d → T.dartLabel Γ c d' = T.one) :
    s = T.dartLabel Γ c d := by
  obtain ⟨e, c₀, he, he', h₀, h, ⟨ψ⟩⟩ := h
  have hlab {d'} (hv : Γ.vert d' = Γ.vert d) (hne : d' ≠ e) :
      T.dartLabel Γ c₀ d' = T.dartLabel Γ c d' := by
    rw [FusionTheory.dartLabel, FusionTheory.dartLabel, h]
    intro h
    rcases (Γ.edge_eq_iff _ _).1 (Sum.inl.inj h).symm with rfl | rfl
    exacts [hne rfl, he' hv]
  have h₁ := Γ.vert_rot_apply d
  have h₂ := (Γ.vert_rot_apply (Γ.rot d)).trans h₁
  obtain ⟨φ⟩ := nonempty_V_of_isAdmissibleAt B hΓ h₀
  by_cases hd : e = d
  · subst hd
    rw [hlab h₁ (hΓ.rot_ne e), hlab h₂ (hΓ.rot_rot_ne e), hc _ h₁ (hΓ.rot_ne e),
      hc _ h₂ (hΓ.rot_rot_ne e), dual_vacuum] at φ
    rw [T.vacuum_right _ _ φ] at ψ
    exact T.vacuum_right _ _ ψ
  · rw [hc e he hd] at ψ
    rw [FusionTheory.eq_dual_of_V_one_left T ψ, ← hlab rfl (Ne.symm hd)]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq he with rfl | rfl | rfl
    · exact absurd rfl hd
    · rw [hlab h₂ (hΓ.rot_rot_ne_rot d), hc _ h₂ (hΓ.rot_rot_ne d)] at φ
      exact (T.vacuum_right _ _ φ).symm
    · rw [hlab h₁ (hΓ.rot_rot_ne_rot d).symm, hc _ h₁ (hΓ.rot_ne d), dual_vacuum] at φ
      exact (FusionTheory.eq_dual_of_V_one_left T φ).symm

namespace StringPath

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {B : T.Braiding}
  {K : PlaquetteCurves Γ Q} {s : M} (C : StringPath K) (hC : C.stop ≠ C.start)
  (hne : C.source ≠ C.target) (hs : s ≠ T.one)
  {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : ∀ v, T.vertexProj Γ b v Ω = Ω)
include hC hne hs hΩ

/-- A string leaves a configuration in which all edges at its source are empty but the one that it
runs along, if the part of the state with an empty source does not vanish. -/
theorem exists_config_op_source (h : emptyPart Γ T C.source Ω ≠ 0) : ∃ c, C.op T B b s Ω c ≠ 0 ∧
    ∀ d, Γ.vert d = C.source → d ≠ Γ.flip C.start.1 → T.dartLabel Γ c d = T.one := by
  obtain ⟨c₀, hc₀, hv⟩ := exists_forall_dartLabel_eq_one (b := b) h
  obtain ⟨c, hc, hoff, -⟩ := exists_op_apply_ne_zero_source (B := B) hC hs hne
    (fun c hc v => not_not.1 fun h => vertexProj_apply_ne hc h (hΩ v)) hc₀ hv
  have hsrc := (ends_notMem_vertices hC).1
  rw [← C.source_eq] at hsrc
  rw [C.target_eq] at hne
  exact ⟨c, hc, fun d hd hd' => dartLabel_dir_eq_one_iff.1 ((hoff.1 _ fun x =>
    C.edge_ne (hd ▸ hsrc) hd' fun h => hne (by rw [← hd, h])).trans (hv d hd))⟩

/-- It leaves a configuration in which all edges at its target are empty but the one that it runs
along, if the part of the state with an empty target does not vanish. -/
theorem exists_config_op_target (h : emptyPart Γ T C.target Ω ≠ 0) : ∃ c, C.op T B b s Ω c ≠ 0 ∧
    ∀ d, Γ.vert d = C.target → d ≠ C.stop.1 → T.dartLabel Γ c d = T.one := by
  obtain ⟨c₀, hc₀, hv⟩ := exists_forall_dartLabel_eq_one (b := b) h
  obtain ⟨c, hc, hoff, -⟩ := exists_op_apply_ne_zero_target (B := B) hC hs hne
    (fun c hc v => not_not.1 fun h => vertexProj_apply_ne hc h (hΩ v)) hc₀ hv
  have htgt := (ends_notMem_vertices hC).2
  rw [← C.target_eq] at htgt
  rw [C.source_eq] at hne
  exact ⟨c, hc, fun d hd hd' => dartLabel_dir_eq_one_iff.1 ((hoff.1 _ fun x =>
    C.edge_ne (hd ▸ htgt) (fun h => hne (by rw [← hd, h])) hd').trans (hv d hd))⟩

end FurtherNotions.BoundaryStrings.StringPath
