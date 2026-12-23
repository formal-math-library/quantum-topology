import Canon.Lemmas.InfinityCat.TruthValuesComposite

/-!
# Truth values: the constant sections are composite algebras

In a pullback of the truth values along the nerve of the cut functor, the constant section at
a truth value is an algebra with `n` compatible multiplications.  Regarded as an algebra over
`Δⁿ_{/I}` it is the algebra of the constant predicate on the boxes of `I`, and it is
composite.

* `InfinityCat.PropFam.overProj_comp_constAlg`: the constant section over `Δⁿ_{/I}` is the
  algebra of the constant predicate on boxes;
* `InfinityCat.PropFam.isComposite_overProj_comp_constAlg`: it is composite.
-/

namespace InfinityCat

namespace PropFam

universe u

open CategoryTheory SSet Simplicial Opposite

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))

/-- In a pullback of the truth values along the nerve of the cut functor, the constant section
at a truth value `P`, regarded as an algebra over `Δⁿ_{/I}`, is the algebra of the constant
predicate at `P` on the boxes of `I`. -/
theorem overProj_comp_constAlg (I : Fin n → SimplexCategory) (P : Prop) :
    NDelta.overProj.{u} I ≫ constAlg sq P = boxAlg sq I (fun _ => P) fun _ _ _ h => h := by
  refine pull_hom_ext (Φ := DeltaN.cut n) sq ?_ fun k => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (NDelta.overProj.{u} I ≫ ·)
      (constAlg_comp sq P)).trans ((Category.comp_id _).trans
      (pullMap_comp_snd (Φ := DeltaN.cut n) sq _ _ _).symm))
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective k
    refine (congrArg ((constAlg sq P).app _)
      (nerveMap_app_mk₀ (Over.forget (DeltaN.of.{u} I)).op x)).trans ?_
    refine (constAlg_app sq P _).trans ?_
    exact (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq (Over.forget (DeltaN.of.{u} I)).op
      (boxFam I fun _ => P) (fun f a a' h => boxFam_mono (fun _ _ _ h => h) f a a' h) x).symm

/-- In a pullback of the truth values along the nerve of the cut functor, the constant section
at a truth value, regarded as an algebra over `Δⁿ_{/I}`, is composite. -/
theorem isComposite_overProj_comp_constAlg (I : Fin n → SimplexCategory) (P : Prop) :
    DeltaAlg.IsComposite p I (NDelta.overProj.{u} I ≫ constAlg sq P) := by
  rw [overProj_comp_constAlg sq I P]
  exact (isComposite_boxAlg_iff sq _).2
    fun ξ hP => ⟨DeltaN.ActCell.padded ξ, fun k => ⟨0, Nat.succ_pos _⟩, hP⟩

end PropFam

end InfinityCat
