/-
Closed normal paths of triangulations by glued tetrahedra as closed paths in the space.
-/
import Canon.Lemmas.Checks.Triangulation.NormalLoops
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.FurtherNotions.ShapedTriangulation

/-!
# Normal paths in the triangulated space

The records of passages that `FurtherNotions.IsNormalPath` singles out are those of the closed paths in
the triangulated space that meet no vertex and no edge and cross every triangle which they meet from
one side to the other.

## Main results

* `FurtherNotions.isNormalPath_iff_exists_loop`
-/

open Set TuraevViro Checks.OrderedGluing

namespace FurtherNotions

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}

/-- A point inside a side is glued only to itself and to a point inside the neighbouring side. -/
theorem eq_or_eq_neighbourSide {P Q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)} {i i' : Fin 4}
    (hP : ∀ j, (P.2 : Fin 4 → ℝ) j = 0 ↔ j = i) (hQ : ∀ j, (Q.2 : Fin 4 → ℝ) j = 0 ↔ j = i')
    (h : (Quot.mk _ P : GluedSpace T.side T.perm T.ideal) = Quot.mk _ Q) :
    (Q.1, i') = (P.1, i) ∨ (Q.1, i') = T.neighbourSide P.1 i := by
  let S : (Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) → Prop := fun R =>
    ∃ l, (∀ j, (R.2 : Fin 4 → ℝ) j = 0 ↔ j = l) ∧
      ((R.1, l) = (P.1, i) ∨ (R.1, l) = T.neighbourSide P.1 i)
  have hstep : ∀ A B, GlueStep T.side T.perm T.ideal A B → (S A ↔ S B) := by
    rintro A B ⟨f, hA, hA0, hB, hAB⟩
    have hz : ∀ j, (B.2 : Fin 4 → ℝ) j = 0 ↔ (A.2 : Fin 4 → ℝ) ((T.perm f).symm j) = 0 := by
      simp [hAB]
    have hswap : ∀ x y : T.Tet × Fin 4, T.neighbourSide x.1 x.2 = y →
        ((x = (P.1, i) ∨ x = T.neighbourSide P.1 i) ↔
          (y = (P.1, i) ∨ y = T.neighbourSide P.1 i)) := by
      rintro x y rfl
      constructor
      · rintro (rfl | rfl)
        · exact .inr rfl
        · exact .inl (T.neighbourSide_neighbourSide _ _)
      · rintro (hx | hx)
        · right
          have := T.neighbourSide_neighbourSide x.1 x.2
          rw [hx] at this
          exact this.symm
        · left
          have := T.neighbourSide_neighbourSide x.1 x.2
          rw [hx, T.neighbourSide_neighbourSide] at this
          exact this.symm
    have hsides := hswap _ _ (T.neighbourSide_side_false f)
    have e₁ : (A.1, (T.side (f, false)).2) = T.side (f, false) := by rw [hA]
    have e₂ : (B.1, (T.side (f, true)).2) = T.side (f, true) := by rw [hB]
    constructor
    · rintro ⟨l, hl, hp⟩
      obtain rfl : (T.side (f, false)).2 = l := (hl _).1 hA0
      refine ⟨(T.side (f, true)).2, fun j => ?_, ?_⟩
      · rw [hz, hl, Equiv.symm_apply_eq, T.perm_apex]
      · rw [e₁] at hp
        rw [e₂]
        exact hsides.1 hp
    · rintro ⟨l, hl, hp⟩
      obtain rfl : (T.side (f, true)).2 = l := by
        refine (hl _).1 ?_
        rw [hz, ← T.perm_apex, Equiv.symm_apply_apply, hA0]
      refine ⟨(T.side (f, false)).2, fun j => ?_, ?_⟩
      · have := (hz (T.perm f j)).symm.trans (hl _)
        rw [Equiv.symm_apply_apply, ← T.perm_apex, (T.perm f).apply_eq_iff_eq] at this
        exact this
      · rw [e₂] at hp
        rw [e₁]
        exact hsides.2 hp
  have hS : S P = S Q := congrArg (Quot.lift S fun A B hAB => propext (hstep A B hAB)) h
  obtain ⟨l, hl, hp⟩ := hS.mp ⟨i, hP, .inl rfl⟩
  obtain rfl : l = i' := (hQ l).1 ((hl l).2 rfl)
  exact hp

/-- The centres of two neighbouring sides are one point of the glued space. -/
theorem mk_eq_mk_of_centre {P Q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)} {i i' : Fin 4}
    (h : (Q.1, i') = T.neighbourSide P.1 i)
    (hP : ∀ l, (P.2 : Fin 4 → ℝ) l = if l = i then 0 else 1 / 3)
    (hQ : ∀ l, (Q.2 : Fin 4 → ℝ) l = if l = i' then 0 else 1 / 3) :
    (Quot.mk _ P : GluedSpace T.side T.perm T.ideal) = Quot.mk _ Q := by
  obtain ⟨f, b, hf⟩ := T.exists_side_eq (P.1, i)
  obtain ⟨hf₁, rfl⟩ := Prod.ext_iff.1 hf
  replace hf₁ : P.1 = (T.side (f, b)).1 := hf₁.symm
  rw [hf₁] at h
  cases b
  · rw [T.neighbourSide_side_false] at h
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
    refine Quot.sound ⟨f, hf₁, by simp [hP], h₁, funext fun l => ?_⟩
    rw [hQ, Function.comp_apply, hP]
    simp only [Equiv.symm_apply_eq, T.perm_apex]
  · rw [T.neighbourSide_side_true] at h
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
    refine (Quot.sound ⟨f, h₁, by simp [hQ], hf₁, funext fun l => ?_⟩).symm
    rw [hP, Function.comp_apply, hQ]
    simp only [Equiv.symm_apply_eq, T.perm_apex]

/-- The closed path `p` in the triangulated space is a normal path with the passages `γ`: it runs
through the tetrahedra of `γ` one after the other, each time from inside the entry triangle to
inside the exit triangle, and comes out on the other side of this triangle. So it meets no vertex
and no edge, and crosses every triangle that it meets. -/
def IsNormalLoop (T : GluedTetrahedra N) {m : ℕ}
    (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)) (p : C(AddCircle ((m + 1 : ℕ) : ℝ), N)) : Prop :=
  ∀ k : Fin (m + 1), (∃ c, IsPassage ((γ k).2 2) ((γ k).2 3) c ∧
      ∃ hc : ∀ s, (c s : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal (γ k).1),
        ∀ s : unitInterval, p ((((k : ℕ) : ℝ) + s : ℝ) : AddCircle ((m + 1 : ℕ) : ℝ)) =
          T.homeo (Quot.mk _ ⟨(γ k).1, c s, hc s⟩)) ∧
    ((γ (k + 1)).1, (γ (k + 1)).2 2) ≠ ((γ k).1, (γ k).2 3)

/-- **Normal paths.** A record of passages is a closed normal path exactly when it is the record of
a closed path in the triangulated space that meets no vertex and no edge and crosses every triangle
that it meets. -/
theorem isNormalPath_iff_exists_loop {m : ℕ} (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)) :
    IsNormalPath T γ ↔ ∃ p, IsNormalLoop T γ p := by
  constructor
  · intro h
    choose c hc h₀ h₁ hle using fun k => exists_isPassage_le ((γ k).2 2) ((γ k).2 3)
    have hcT : ∀ k s, (c k s : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal (γ k).1) := fun k s =>
      ⟨(c k s).2, fun a _ => (hle k s a).trans (by norm_num)⟩
    have hj : ∀ k, (Quot.mk _ ⟨(γ k).1, c k 1, hcT k 1⟩ : GluedSpace T.side T.perm T.ideal) =
        Quot.mk _ ⟨(γ (k + 1)).1, c (k + 1) 0, hcT (k + 1) 0⟩ := fun k =>
      mk_eq_mk_of_centre (h k) (h₁ k) (h₀ (k + 1))
    obtain ⟨p, hp⟩ := exists_loop (m := m + 1) (fun k => ⟨fun s => T.homeo
      (Quot.mk _ ⟨(γ k).1, c k s, hcT k s⟩), T.homeo.continuous.comp (continuous_quot_mk.comp
        (continuous_sigmaMk.comp (Continuous.subtype_mk (continuous_subtype_val.comp
          (c k).continuous) _)))⟩) fun k => congrArg T.homeo (hj k)
    exact ⟨p, fun k => ⟨⟨c k, hc k, hcT k, hp k⟩, fun e =>
      T.neighbourSide_ne _ _ ((h k).symm.trans e)⟩⟩
  · rintro ⟨p, hp⟩ k
    obtain ⟨⟨c, hc, hcT, hpc⟩, hne⟩ := hp k
    obtain ⟨⟨c', hc', hcT', hpc'⟩, -⟩ := hp (k + 1)
    refine (eq_or_eq_neighbourSide (P := ⟨(γ k).1, c 1, hcT 1⟩) (Q := ⟨(γ (k + 1)).1, c' 0, hcT' 0⟩)
      hc.finish hc'.start (T.homeo.injective ?_)).resolve_left hne
    rw [← hpc, ← hpc', coe_add_one_eq]

end FurtherNotions
