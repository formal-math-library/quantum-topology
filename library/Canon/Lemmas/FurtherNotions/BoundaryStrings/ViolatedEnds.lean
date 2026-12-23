/-
The ends of strings in Walker–Wang models.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringEnds
import Canon.Lemmas.FurtherNotions.BoundaryStrings.VertexTerms
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# The ends of strings

A string violates no vertices but its two ends, and these only if it is open and its label is not
the unit. If it runs just above the surface, then its ends lie there.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.ends_of_vertexProj_op_ne`
* `FurtherNotions.BoundaryStrings.SurfacePath.exists_mem_outside`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F Q : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : FusionTheory M} {B : T.Braiding}
  {Γ : CombinatorialMapB D V E F} {K : PlaquetteCurves Γ Q} (C : StringPath K)
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M} {u v : V}
  {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}

/-- A string leaves no violated vertex on its path. -/
theorem vertexProj_op_of_mem_vertices (hv : v ∈ C.vertices)
    (Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    T.vertexProj Γ b v (C.op T B b s Ω) = C.op T B b s Ω := by
  have hend ψ' ψ : T.vertexProj Γ b v * C.endOp T B b s ψ' ψ = C.endOp T B b s ψ' ψ := by
    refine (map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) _ _).symm.trans (congrArg _ ?_)
    ext c' c
    rw [Matrix.diagonal_mul]
    refine mul_left_eq_self₀.2 (or_iff_not_imp_right.2 fun h => if_pos ?_)
    obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ite_ne_right_iff.1 h).2
    obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (isAdmissibleAt_iff_exists_stateConfig b.2 K.trivalent _ _).2
      ⟨_, (forall_isStateAt_iff.1 (ite_ne_right_iff.1 h).1).1 ⟨v, hv⟩⟩
  have h : T.vertexProj Γ b v * C.op T B b s = C.op T B b s := by
    rw [op]
    split_ifs <;> simp only [Finset.mul_sum, hend]
  exact DFunLike.congr_fun h Ω

/-- **A string violates its ends only.** If it violates two vertices of an admissible state, then it
is open, they are its ends, and its label is not the unit. -/
theorem ends_of_vertexProj_op_ne (hΩ : ∀ w, T.vertexProj Γ b w Ω = Ω) (huv : u ≠ v)
    (h : ∀ w, w = u ∨ w = v → T.vertexProj Γ b w (C.op T B b s Ω) ≠ C.op T B b s Ω) :
    C.stop ≠ C.start ∧ C.source ≠ C.target ∧ s(u, v) = s(C.source, C.target) ∧ s ≠ T.one := by
  have hw w (hw : w = u ∨ w = v) : w = C.source ∨ w = C.target := by
    by_contra! hw'
    have h' := DFunLike.congr_fun (C.commute_op_vertexProj T B b s hw'.1 hw'.2).eq Ω
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hΩ] at h'
    exact h w hw h'.symm
  have he : s(u, v) = s(C.source, C.target) := by
    obtain h₁ | h₁ := hw u (.inl rfl) <;> obtain h₂ | h₂ := hw v (.inr rfl)
    exacts [absurd (h₁.trans h₂.symm) huv, by rw [h₁, h₂], by rw [h₁, h₂, Sym2.eq_swap],
      absurd (h₁.trans h₂.symm) huv]
  have hC : C.stop ≠ C.start := by
    intro hC
    refine h C.target (Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_right _ _))
      (C.vertexProj_op_of_mem_vertices ?_ Ω)
    rw [C.target_eq, hC]
    exact vert_mem_vertices List.mem_cons_self
  have hne : C.source ≠ C.target := fun hne =>
    huv (Sym2.mk_isDiag_iff.1 (he ▸ Sym2.mk_isDiag_iff.2 hne))
  refine ⟨hC, hne, he, ?_⟩
  rintro rfl
  refine h C.source (Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left _ _))
    (vertexProj_eq_self_of_forall fun c hc => ?_)
  obtain ⟨d, c₀, -, -, hadm, hcc, ⟨ψ⟩⟩ := (C.exists_config_of_op_apply_ne_zero hC hne hΩ hc).1
  rwa [eq_of_dartLabel_eq hcc (T.vacuum_left _ _ ψ).symm]

end FurtherNotions.BoundaryStrings.StringPath

/-- The ends of a string just above the surface lie on pieces that face the outside. -/
theorem FurtherNotions.BoundaryStrings.SurfacePath.exists_mem_outside {D V E F P Q X : Type*}
    [Fintype D] [DecidableEq D] [DecidableEq V] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F}
    {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {S : LatticeIn L X} {i : P → Q} {q : Q}
    (C : SurfacePath S K i q) {v : V} (hv : v = C.source ∨ v = C.target) :
    ∃ g : L.Gap, Γ.vert g.1 = v ∧ Quot.mk L.AreAdjacent g ∈ S.outside := by
  obtain ⟨f, -, hf⟩ := C.isAbove
  obtain rfl | rfl := hv
  · obtain ⟨g, -, hg⟩ := hf C.start List.mem_cons_self
    refine ⟨L.joinGap ⟨C.start.1, C.start.2.1, C.start.2.2.1, g⟩, ?_,
      Quot.sound (r := L.AreAdjacent) (Or.inl rfl) ▸ hg⟩
    have key (a : L.Gap) (ha : a.2.1 = false) : (L.joinGap a).1 = Γ.flip a.1 := by
      obtain ⟨d, c, top, j⟩ := a
      obtain rfl : c = false := ha
      rfl
    rw [C.source_eq, key _ C.ends_mid.1]
  · obtain ⟨g, -, hg⟩ := hf C.stop (by simp)
    exact ⟨_, C.target_eq.symm, hg⟩
