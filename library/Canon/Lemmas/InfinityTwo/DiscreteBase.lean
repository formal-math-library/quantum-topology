import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Comma objects over a discrete base

A path in a discrete simplicial set is constant. So the comma object of two maps to a discrete
simplicial set is their fibre product.

## Main results

* `AdditionalLemmas.mono_comma_toProd`: the comma object is a part of the product.
* `AdditionalLemmas.exists_isIso_comma_lift`: a simplicial set whose maps to the two sources make it
  their fibre product is isomorphic to the comma object.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet HigherCat Limits

namespace AdditionalLemmas

variable {E F B W : SSet.{u}} {S : Type u} (φ : B ⟶ discrete.obj S) [Mono φ]

include φ

/-- A family of paths in a discrete simplicial set is constant. -/
theorem eq_snd_comp_of_discrete (A : Δ[1] ⊗ W ⟶ B) :
    A = snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ A := by
  rw [← cancel_mono φ]
  apply discreteHomEquiv.injective
  funext c
  induction c with | _ x
  obtain ⟨v, w⟩ := x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have hw (j : Fin 2) : W.δ j (W.σ 0 w) = w := by
    fin_cases j
    · exact SSet.δ_comp_σ_self_apply 0 w
    · exact SSet.δ_comp_σ_succ_apply 0 w
  exact (discrete_app_edge (A ≫ φ) (SSet.Edge.mk (x₀ := (stdSimplex.obj₀Equiv.symm 0, w))
    (x₁ := (stdSimplex.obj₀Equiv.symm i, w)) (stdSimplex.edge 1 0 i (Fin.zero_le i), W.σ 0 w)
    (Prod.ext (by ext j; fin_cases j; rfl) (hw 1))
    (Prod.ext (by ext j; fin_cases j; rfl) (hw 0)))).symm

variable (p : E ⟶ B) (q : F ⟶ B)

/-- The comma object of two maps to a discrete simplicial set is a part of the product of their
sources. -/
theorem mono_comma_toProd : Mono (comma.toProd p q) := by
  refine ⟨fun {T} f g h => pullback.hom_ext (uncurry_injective ?_) h⟩
  refine (eq_snd_comp_of_discrete φ _).trans (Eq.trans (congrArg (snd _ _ ≫ ·) ?_)
    (eq_snd_comp_of_discrete φ _).symm)
  refine (comma_slices p q f).1.trans (Eq.trans ?_ (comma_slices p q g).1.symm)
  rw [reassoc_of% h]

/-- The two components of a map to the comma object of two maps to a discrete simplicial set have
the same image. -/
theorem toProd_fst_comp_eq : comma.toProd p q ≫ fst _ _ ≫ p = comma.toProd p q ≫ snd _ _ ≫ q := by
  obtain ⟨h₀, h₁⟩ := comma_slices p q (𝟙 _)
  rw [Category.id_comp] at h₀ h₁
  rw [← h₀, ← h₁, eq_snd_comp_of_discrete φ (uncurry _), lift_snd_assoc, lift_snd_assoc]

/-- A simplicial set that is the fibre product of the sources of two maps to a discrete simplicial
set is isomorphic to their comma object. -/
theorem exists_isIso_comma_lift (c : W ⟶ B) (a : W ⟶ E) (b : W ⟶ F) (ha : a ≫ p = c)
    (hb : b ≫ q = c) (hinj : ∀ U x y, a.app U x = a.app U y → b.app U x = b.app U y → x = y)
    (hsurj : ∀ U x y, p.app U x = q.app U y → ∃ w, a.app U w = x ∧ b.app U w = y) :
    ∃ s : W ⟶ comma p q, s ≫ comma.toProd p q = lift a b ∧
      s ≫ comma.toArrow p q = c ≫ B.toEHomStdSimplexZero ≫
        eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) B ∧
      IsIso s := by
  obtain ⟨s, hs, hs'⟩ := exists_comma_lift p q (snd Δ[1] W ≫ c) a b
    (by rw [lift_snd_assoc, Category.id_comp, ha]) (by rw [lift_snd_assoc, Category.id_comp, hb])
  refine ⟨s, hs', ?_, ?_⟩
  · refine hs.trans (Eq.trans ?_ (congrArg (· ≫ eHomWhiskerRight SSet _ B)
      (comp_toEHomStdSimplexZero_eq c)).symm)
    refine Eq.trans (congrArg curry ?_) (curry_comp_eHomWhiskerRight_eq _ _).symm
    rw [whiskerRight_snd_assoc]
  · have hs'' (U) (x : W.obj U) : (comma.toProd p q).app U (s.app U x) = (a.app U x, b.app U x) :=
      congrArg (fun f => f.app U x) hs'
    have := mono_comma_toProd φ p q
    have : ∀ U, IsIso (s.app U) := fun U => by
      rw [isIso_iff_bijective]
      refine ⟨fun x y h => ?_, fun z => ?_⟩
      · have h' := (hs'' U x).symm.trans ((congrArg _ h).trans (hs'' U y))
        exact hinj U x y (congrArg Prod.fst h') (congrArg Prod.snd h')
      · obtain ⟨w, hw, hw'⟩ := hsurj U _ _
          (congrArg (fun f => f.app U z) (toProd_fst_comp_eq φ p q))
        refine ⟨w, (mono_iff_injective ((comma.toProd p q).app U)).1 inferInstance ?_⟩
        exact (hs'' U w).trans (Prod.ext hw hw')
    exact NatIso.isIso_of_isIso_app _

end AdditionalLemmas
