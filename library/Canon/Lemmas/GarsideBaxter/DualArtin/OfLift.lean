import Canon.Lemmas.GarsideBaxter.DualArtin.ToDual

/-!
# Isomorphism from a lift of the reflections

If the reflections of `[1, w]` lift to the Artin group so that all reduced factorisations of `w`
have lifts with the same product and each simple reflection lifts to its standard generator, then
the Artin group is the dual Artin group.

* `GarsideBaxter.DualArtinGroup.exists_equiv_of_lift`: the criterion.
-/

namespace GarsideBaxter.DualArtinGroup

variable {B W : Type*} [Finite B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {w : W} {l : List B}

/-- A lift of the reflections of `[1, w]` to the Artin group with constant product on reduced
factorisations of `w` and the standard generators at the simple reflections makes the map to the
dual Artin group bijective. -/
theorem exists_equiv_of_lift (hl : l.Nodup) (hw : cs.wordProd l = w) (hmem : ∀ i, i ∈ l)
    (f : IntervalReflection cs w → M.BraidGroup) (P : M.BraidGroup)
    (hf : ∀ L : List (IntervalReflection cs w),
      IsReducedFactorization cs w (L.map Subtype.val) → (L.map f).prod = P)
    (hsimple : ∀ (r : IntervalReflection cs w) (i : B), r.1 = cs.simple i →
      f r = M.braidGenerator i) :
    ∃ hS : ∀ i, cs.simple i ∈ reflectionInterval cs w,
      ∃ φ : M.BraidGroup ≃* DualArtinGroup cs w,
        ∀ i, φ (M.braidGenerator i) = of cs w ⟨cs.simple i, cs.isReflection_simple i, hS i⟩ := by
  obtain ⟨φ, hφ, hsurj⟩ := exists_braidGroupHom_surjective hl hw hmem
  obtain ⟨ψ, hψ⟩ := exists_hom_of_prod_eq f P hf
  have hleft : ψ.comp φ = MonoidHom.id _ := PresentedGroup.ext fun i => by
    change ψ (φ (M.braidGenerator i)) = M.braidGenerator i
    rw [hφ, hψ, hsimple _ i rfl]
  exact ⟨fun i => simple_mem_reflectionInterval hl hw (hmem i),
    MulEquiv.ofBijective φ
      ⟨Function.LeftInverse.injective fun x => DFunLike.congr_fun hleft x, hsurj⟩, hφ⟩

end GarsideBaxter.DualArtinGroup
