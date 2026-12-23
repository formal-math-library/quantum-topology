import Canon.AlgebraicTopology.KTheory.Global.Connective.Subspectrum

/-!
# An exhaustively filtered spectrum is the colimit of its subspectra

Maps out of the terms of an exhaustive filtration that agree with the inclusions of one term in
a later one are the restrictions of exactly one map out of the whole spectrum.
-/

open CategoryTheory

universe u

namespace FoundationalLemmas.GlobalKTheory

variable {X : OrthogonalSpectrum.{u}} (F : OrthogonalSpectrum.ExhaustiveFiltration X)
  {Z : OrthogonalSpectrum.{u}}

/-- The colimit property of an exhaustive filtration: a compatible family of maps out of the
subspectra has exactly one extension to the spectrum. -/
theorem existsUnique_extension (φ : ∀ m, F.stage m ⟶ Z)
    (hφ : ∀ (m m' : ℕ) (h : m ≤ m'), F.step h ≫ φ m' = φ m) :
    ∃! ψ : X ⟶ Z, ∀ m, F.inclusion m ≫ ψ = φ m := by
  have ext' : ∀ {Y W : OrthogonalSpectrum.{u}} {a b : Y ⟶ W}, a.f = b.f → a = b := by
    intro Y W a b h
    rcases a with ⟨a, _, _, _, _⟩
    rcases b with ⟨b, _, _, _, _⟩
    cases h
    rfl
  choose d hd using F.exhaustive
  have key : ∀ n m x (hx : x ∈ F.level m n), (φ (d n x)).f n ⟨x, hd n x⟩ = (φ m).f n ⟨x, hx⟩ := by
    intro n m x hx
    rw [← hφ (d n x) (max (d n x) m) (le_max_left _ _), ← hφ m (max (d n x) m) (le_max_right _ _)]
    rfl
  let g : ∀ n, X.X n → Z.X n := fun n x => (φ (d n x)).f n ⟨x, hd n x⟩
  refine ⟨{ f := g
            continuous_f := fun n => ?_
            f_base := fun n => ?_
            f_act := fun n A x => ?_
            f_σ := fun n m k h x v => ?_ },
    fun m => ext' (funext fun n => funext fun x => key n m x.1 x.2), fun ψ hψ => ?_⟩
  · refine continuous_def.2 fun U hU => F.isOpen_of n _ fun m => ?_
    have h := ((φ m).continuous_f n).isOpen_preimage U hU
    have e : (Subtype.val : F.level m n → X.X n) ⁻¹' (g n ⁻¹' U) = (φ m).f n ⁻¹' U :=
      Set.ext fun x => iff_of_eq (congrArg (· ∈ U) (key n m x.1 x.2))
    exact e.symm ▸ h
  · exact (key n 0 _ (F.base_mem 0 n)).trans ((φ 0).f_base n)
  · exact (key n (d n x) _ (F.act_mem _ n A x (hd n x))).trans
      ((φ (d n x)).f_act n A ⟨x, hd n x⟩)
  · exact (key k (d n x) _ (F.σ_mem _ n m k h x v (hd n x))).trans
      ((φ (d n x)).f_σ n m k h ⟨x, hd n x⟩ v)
  · refine ext' (funext fun n => funext fun x => ?_)
    show ψ.f n x = g n x
    show ψ.f n x = (φ (d n x)).f n ⟨x, hd n x⟩
    rw [← hψ (d n x)]
    rfl

end FoundationalLemmas.GlobalKTheory
