import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverIdentity

/-!
# Restriction of central functors along the identity

## Main results

* `restrictCentral_identity`: restriction along the identity does not change a central functor.
-/

universe w u v v'

open CategoryTheory HigherFusion

namespace FurtherProofs.RelativeProduct

open MultifusionClassification (restricted restrictCentral)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

omit [Preadditive E] in
theorem braided_identity_comp {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (F : E ⥤ D) (hF : F.Braided) : (inferInstanceAs (𝟭 E ⋙ F).Braided : F.Braided) = hF := by
  refine Functor.Braided.toMonoidal_injective F (Functor.Monoidal.toLaxMonoidal_injective F
    (Functor.LaxMonoidal.ext ?_ ?_))
  · exact (Functor.LaxMonoidal.comp_ε (𝟭 E) F).trans ((congrArg (_ ≫ ·) (F.map_id _)).trans
      (Category.comp_id _))
  · funext e e'
    exact (Functor.LaxMonoidal.comp_μ (𝟭 E) F e e').trans ((congrArg (_ ≫ ·) (F.map_id _)).trans
      (Category.comp_id _))

/-- Restriction along the identity. -/
theorem restrictCentral_identity {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E) :
    restrictCentral (𝟭 E) J = J := by
  have h := funext fun i => braided_identity_comp (J.fn i) (J.braided i)
  obtain ⟨fn, linear, half, h₁, h₂, h₃, h₄⟩ := J
  unfold restrictCentral
  congr 1
  exact proof_irrel_heq _ _

end FurtherProofs.RelativeProduct
