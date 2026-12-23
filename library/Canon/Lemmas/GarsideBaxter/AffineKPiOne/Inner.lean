import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Pieces
import Canon.Lemmas.GarsideBaxter.Artin.Affine.EllipticSubspace
import Canon.Lemmas.GarsideBaxter.NonCrossing.ParabolicInterval

/-!
# The elements below a spherical parabolic Coxeter element

For irreducible affine type the spherical sets of generators are the proper ones, so an element of
`[1, c]` lies below some spherical `c_T` exactly when it lies below some `c_s`, that is, when one of
the window reflections `t_s` is below its left complement.

* `GarsideBaxter.mem_sphericalTypes_iff_ne_univ`: the spherical types.
* `GarsideBaxter.exists_mem_belowParabolic_iff`: the criterion by the left complement.
-/

open Module CoxeterMatrix

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- In irreducible affine type the spherical types are the proper sets of generators. -/
theorem mem_sphericalTypes_iff_ne_univ (hM : M.IsIrreducibleAffine) {T : Set B} :
    T ∈ sphericalTypes M ↔ T ≠ Set.univ := by
  refine ⟨?_, finite_parabolicSubgroup hM⟩
  rintro h rfl
  have htop : M.toCoxeterSystem.parabolicSubgroup (Set.univ : Set B) = ⊤ := by
    rw [CoxeterSystem.parabolicSubgroup, Set.image_univ,
      M.toCoxeterSystem.subgroup_closure_range_simple]
  have h' : Finite (M.toCoxeterSystem.parabolicSubgroup (Set.univ : Set B)) := h
  rw [htop] at h'
  exact not_finite_group hM (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)

variable {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hM : M.IsIrreducibleAffine)

include hl hmem hM in
/-- **The criterion.**  An element of the interval is below some spherical parabolic Coxeter
element exactly when some window reflection is below its left complement. -/
theorem exists_mem_belowParabolic_iff {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    (∃ T ∈ sphericalTypes M, u ∈ belowParabolic M l T) ↔
      ∃ s, IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l * u⁻¹)
        (windowReflection M l s) := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  have hiff : ∀ s, u ∈ belowParabolic M l {s}ᶜ ↔
      IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l * u⁻¹)
        (windowReflection M l s) := fun s => by
    rw [← le_wordProd_erase_iff hl hmem hker hu s, ← parabolicCoxeter_compl_singleton hl s]
    rfl
  constructor
  · rintro ⟨T, hT, huT⟩
    obtain ⟨s, hs⟩ := (Set.ne_univ_iff_exists_notMem T).1
      ((mem_sphericalTypes_iff_ne_univ hM).1 hT)
    exact ⟨s, (hiff s).1
      (belowParabolic_mono hl (fun b hb (hbs : b = s) => hs (hbs ▸ hb)) huT)⟩
  · rintro ⟨s, hs⟩
    exact ⟨{s}ᶜ, (mem_sphericalTypes_iff_ne_univ hM).2 ((Set.ne_univ_iff_exists_notMem _).2
      ⟨s, by simp⟩), (hiff s).2 hs⟩

end GarsideBaxter
