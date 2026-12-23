/-
The homomorphism from the surface group of genus m + 1 to the one of genus two.
-/
import Canon.Lemmas.Links2.Proofs.CharacterVariety.SurfaceGroup
import Canon.Lemmas.Links2.SurfaceGroup.CyclicCover
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.CyclicCover

/-!
# The cyclic coverings of the surface of genus two

The proofs reduce the conjugacy problem in the surface group of genus `m + 1` to the one in genus
two, with a homomorphism between these groups.  It is the homomorphism of the official cyclic
covering of degree `m`.  Among the handles of the covering surface, the proofs put the one that is
unwound last, and the official definition puts it first.

## Main result

* `Published2.Links.SurfaceGroup.exists_toGenusTwo_eq_cyclicCover`
-/

open Canon.CharacterVariety NormalSurfaces.Conjugacy Published2.SurfaceGroup
open scoped commutatorElement

namespace Published2.Links.SurfaceGroup

/-- The surface group has an automorphism that sends the generators of each handle to those of the
next one, and the generators of the last handle to those of the first. -/
private theorem exists_rotation (m : ℕ) : ∃ r : SurfaceGroup (m + 1) ≃* SurfaceGroup (m + 1),
    ∀ i, r (gen (.inl i)) = gen (.inl (i + 1)) ∧ r (gen (.inr i)) = gen (.inr (i + 1)) := by
  have h1 (u : Fin (m + 1) ⊕ Fin (m + 1) → SurfaceGroup (m + 1)) :
      FreeGroup.lift u (SurfaceGroup.relator (m + 1)) =
        (List.ofFn fun i => ⁅u (.inl i), u (.inr i)⁆).prod := by
    rw [lift_relator_succ, List.ofFn_succ, List.prod_cons]
  have h2 : (List.ofFn fun i => ⁅gen (n := m + 1) (.inl i), gen (.inr i)⁆).prod = 1 := by
    simpa [List.ofFn_succ] using relation_succ m
  have h3 (i : Fin m) : i.succ - 1 = i.castSucc := sub_eq_of_eq_add Fin.coeSucc_eq_succ.symm
  have h4 : -1 = Fin.last m := neg_eq_of_add_eq_zero_left (Fin.last_add_one m)
  refine ⟨MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := fun x => gen (x.map (· + 1) (· + 1))) ?_)
    (PresentedGroup.toGroup (f := fun x => gen (x.map (· - 1) (· - 1))) ?_)
    (PresentedGroup.ext fun x => ?_) (PresentedGroup.ext fun x => ?_), fun i => ⟨?_, ?_⟩⟩
  · rintro _ rfl
    rw [h1, List.ofFn_succ', List.prod_concat, mul_eq_one_comm]
    simpa [List.ofFn_succ] using h2
  · rintro _ rfl
    rw [h1, List.ofFn_succ, List.prod_cons, mul_eq_one_comm]
    rw [List.ofFn_succ', List.prod_concat] at h2
    simpa [h3, h4] using h2
  · cases x <;> simp
  · cases x <;> simp
  · simp
  · simp

/-- **The cyclic coverings of the surface of genus two.**  For every `m`, isomorphisms of the
surface groups of the proofs with the official ones take the homomorphism from genus `m + 1` to
genus two to that of the official cyclic covering of degree `m`.  The isomorphism in genus two
keeps the standard generators.  The one in genus `m + 1` sends those of each handle to those of the
next one, and those of the last handle, which the covering unwinds, to those of the first. -/
theorem exists_toGenusTwo_eq_cyclicCover (m : ℕ) :
    ∃ (e : CharacterRigidity.SurfaceGroup (m + 1) ≃* SurfaceGroup (m * 1 + 1))
      (f : CharacterRigidity.SurfaceGroup 2 ≃* SurfaceGroup (1 + 1)),
      (∀ i, e (.of (i, 0)) = gen (.inl (i.cast (by simp) + 1)) ∧
        e (.of (i, 1)) = gen (.inr (i.cast (by simp) + 1))) ∧
      (∀ i, f (.of (i, 0)) = gen (.inl i) ∧ f (.of (i, 1)) = gen (.inr i)) ∧
      ∀ x, f (toGenusTwo m x) = cyclicCover m 1 (e x) := by
  have h (n : ℕ) (hn : m + 1 = n + 1) :
      ∃ e : CharacterRigidity.SurfaceGroup (m + 1) ≃* SurfaceGroup (n + 1),
        ∀ i, e (.of (i, 0)) = gen (.inl (i.cast hn + 1)) ∧
          e (.of (i, 1)) = gen (.inr (i.cast hn + 1)) := by
    obtain rfl : m = n := by omega
    obtain ⟨e, he, -⟩ := CharacterVariety.existsUnique_surfaceGroup_equiv (m + 1)
    obtain ⟨r, hr⟩ := exists_rotation m
    exact ⟨e.trans r, fun i => ⟨congr(r $((he i).1)).trans (hr i).1,
      congr(r $((he i).2)).trans (hr i).2⟩⟩
  obtain ⟨e, he⟩ := h (m * 1) (by simp)
  obtain ⟨f, hf⟩ : ∃ f : CharacterRigidity.SurfaceGroup 2 ≃* SurfaceGroup (1 + 1),
      ∀ i, f (.of (i, 0)) = gen (.inl i) ∧ f (.of (i, 1)) = gen (.inr i) :=
    (CharacterVariety.existsUnique_surfaceGroup_equiv 2).exists
  refine ⟨e, f, he, hf, DFunLike.congr_fun (f := f.toMonoidHom.comp (toGenusTwo m))
    (g := (cyclicCover m 1).comp e.toMonoidHom) (PresentedGroup.ext fun ⟨i, j⟩ => ?_)⟩
  refine congr(f $(PresentedGroup.toGroup.of (lift_coverGen m))).trans ?_
  show _ = cyclicCover m 1 (e (.of (i, j)))
  induction i using Fin.lastCases with
  | last => fin_cases j <;> simp [he, hf, coverGen]
  | cast i =>
    have hi : (i.cast (mul_one m).symm).modNat = 0 := Subsingleton.elim _ _
    fin_cases j <;> simp [he, hf, coverGen, i.2.ne, hi, map_pow f, -map_pow]

end Published2.Links.SurfaceGroup
