/-
Crossing the ends of a box gives a shift of the exchanged box.
-/
import Canon.Lemmas.FloerLinks.Webster.BlockEquivalence
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.RigidImage
import Canon.Lemmas.FloerLinks.Webster.Slices

/-!
# The crossed box

For a weight `μ` the derived tensor product with the crossing of `μ` and `μ*` is an equivalence
of the blocks of the two boxes, which keeps what the triples with a black strand on the right of
both red ones cut out.  The module of a box is alone among those killed by these triples, so the
box of `(μ, μ*)` goes to a shift of that of `(μ*, μ)`: this is Webster's Proposition 7.11 before
the shift is named.

## Main results

* `FloerLinks.Webster.exists_isCrossedBox_of_killsMaps`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- An equivalence to a renamed block sends a shift of `L` to the module alone there. -/
theorem exists_iso_castBlock_shift {ls : Fin 2 → I → ℕ} {ν : Multiset I} {ls₀ ls' : Fin 2 → I → ℕ}
    {ν₀ ν' : Multiset I} (h : ls₀ = ls') (hν : ν₀ = ν')
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) [K.IsEquivalence] (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν') (S : Set (TensorProductAlgebra Q ls ν))
    (L : Mod C Q D ls ν) (L₀ : Mod C Q D ls₀ ν₀)
    (hmaps : ∀ M N : Mod C Q D ls ν, IsKilledBy S M → IsKilledBy S N → ¬ IsZero M → ¬ IsZero N →
      ∃ (a : ℤ) (f : M ⟶ (gradingShift C Q D ls ν (-a)).obj N), f ≠ 0)
    (halone : ∀ M : Mod C Q D ls ν, IsKilledBy S M → ¬ IsZero M → HasNoShiftedEnd M →
      HasNoIdempotent M → ∃ a : ℤ, Nonempty (M ≅ (gradingShift C Q D ls ν (-a)).obj L))
    (hne : ¬ IsZero L₀) (hend : HasNoShiftedEnd L₀) (hidem : HasNoIdempotent L₀)
    (hkilled : IsKilledBy (lastBlockIdems Q ls₀ ν₀) L₀)
    (hkills : ∀ L' : Mod C Q D ls' ν', IsKilledBy (lastBlockIdems Q ls' ν') L' →
      KillsMaps S (tensorWith P) L') :
    ∃ a t : ℤ, Nonempty (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 L)) ≅
      (castBlock C Q D h hν).obj ((shift C Q D ls₀ ν₀ a t).obj
        ((scaledQuasiIso C Q D ls₀ ν₀).Q.obj (moduleAt 0 L₀)))) := by
  subst h hν
  obtain ⟨_, hK'⟩ := id hK
  exact exists_iso_shift_of_rigid hres hres' hK'
    (fun a t => nonempty_shift_comp_derivedTensor_iso hres hK a t) S L L₀ hmaps halone hne hend
    hidem (hkills L₀ hkilled)

/-- **Crossing the ends of a box gives a shift of the exchanged box**, if the crossing keeps what
the triples with a black strand on the right cut out and the boxes are alone off them. -/
theorem exists_isCrossedBox_of_killsMaps (hw : C.IsLongestWord w)
    (hequiv : HasCrossingEquivalences C k Q w D)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (μ : I → ℕ)
    (hmaps : ∀ M N : Mod C Q D ![μ, dualWeight C w μ] (content C w μ),
      IsKilledBy (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ)) M →
      IsKilledBy (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ)) N → ¬ IsZero M →
      ¬ IsZero N → ∃ (a : ℤ) (f : M ⟶ (gradingShift C Q D _ _ (-a)).obj N), f ≠ 0)
    (halone : ∀ M : Mod C Q D ![μ, dualWeight C w μ] (content C w μ),
      IsKilledBy (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ)) M → ¬ IsZero M →
      HasNoShiftedEnd M → HasNoIdempotent M → ∃ a : ℤ, Nonempty
        (M ≅ (gradingShift C Q D _ _ (-a)).obj (boxModule C Q D w μ (dualWeight C w μ))))
    (hbox : ¬ IsZero (boxModule C Q D w (dualWeight C w μ) μ) ∧
      HasNoShiftedEnd (boxModule C Q D w (dualWeight C w μ) μ) ∧
      HasNoIdempotent (boxModule C Q D w (dualWeight C w μ) μ) ∧
      IsKilledBy (lastBlockIdems Q ![dualWeight C w μ, μ] (content C w (dualWeight C w μ)))
        (boxModule C Q D w (dualWeight C w μ) μ))
    (hkills : ∀ [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
          ![μ, dualWeight C w μ] (content C w μ))
          (crossingBimodule C D Q ![μ, dualWeight C w μ] (0 : Fin (2 - 1)) (content C w μ)).carrier)]
        (L' : Mod C Q D (![μ, dualWeight C w μ] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)
          (content C w μ)),
      IsKilledBy (lastBlockIdems Q _ (content C w μ)) L' →
      KillsMaps (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ))
        (tensorWith (crossingBimodule C D Q ![μ, dualWeight C w μ] (0 : Fin (2 - 1))
          (content C w μ))) L') :
    ∃ a t : ℤ, IsCrossedBox C Q D w μ a t := by
  let lam : Fin 2 → I → ℕ := ![μ, dualWeight C w μ]
  let i : Fin (2 - 1) := 0
  have := finite_carrier_crossingBimodule Q C D lam i (content C w μ)
  obtain ⟨K₀, hK₀⟩ := exists_isDerivedTensor C Q D (hres lam (content C w μ))
    (crossingBimodule C D Q lam i (content C w μ))
  have h₀ : ![dualWeight C w μ, μ] = lam ∘ ⇑(crossingPerm i)⁻¹ := by
    funext x
    fin_cases x <;> simp [lam, i, crossingPerm, KLRAlgebra.lo, KLRAlgebra.hi]
  have hlab : labels C w (fun x : Fin 2 => (μ, decide ((x : ℕ) = 0))) = lam := by
    funext x
    fin_cases x <;> simp [labels, lam]
  have := isEquivalence_crossing_block hequiv hres _ hlab i (content C w μ) hK₀
  obtain ⟨a, t, ⟨e⟩⟩ := exists_iso_castBlock_shift h₀ (content_dualWeight hw μ) hK₀ (hres _ _)
    (hres _ _) _ (boxModule C Q D w μ (dualWeight C w μ)) (boxModule C Q D w (dualWeight C w μ) μ)
    hmaps halone hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2 hkills
  refine ⟨a, t, fun h hg K hK => ?_⟩
  obtain ⟨u⟩ := nonempty_iso_of_isDerivedTensor hK hK₀
  exact ⟨u.app _ ≪≫ e⟩

end FloerLinks.Webster

end
