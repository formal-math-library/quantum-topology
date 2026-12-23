/-
Linear Gray monoids weakly equivalent to premultifusion ones.
-/
import Canon.Lemmas.Bicategory.CoveredSemisimple
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Split
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.SumDuals

/-!
# Completions of premultifusion 2-categories are multifusion

* `FurtherProofs.MultifusionClassification.IsPremultifusion.isMultifusion`: a linear Gray monoid
  weakly equivalent to a premultifusion one is multifusion if it has direct sums and idempotents and
  separable monads split.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

/-- **A linear Gray monoid weakly equivalent to a premultifusion one is multifusion** if it has
direct sums of 1-morphisms and of values, and idempotents and the separable monads on sums of values
split. -/
theorem IsPremultifusion.isMultifusion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D E : LinearGrayCat.{u, u} k (Fin 1)} (hD : IsPremultifusion D)
    {Φ : LinearGrayCat.Functor D E} (hΦ : Φ.IsWeakEquivalence)
    (h₁ : ∀ y y' : E.hom 0 0, HasFiniteBiproducts (y ⟶ y'))
    (h₂ : ∀ y y' : E.hom 0 0, IsIdempotentComplete (y ⟶ y'))
    (h₃ : ∀ {n : ℕ} (x : Fin n → D.hom 0 0),
      ∃ S : FamilyDirectSum fun s => (Φ.obj 0 0 (x s) : E.hom 0 0),
        ∀ (p : S.pt ⟶ S.pt) [MonObj p], IsSeparableMonad p →
          ∃ (b : E.hom 0 0) (l : S.pt ⟶ b) (r : b ⟶ S.pt) (T : MonadSplitting p l r),
            IsSplitEpi T.adj.counit) : E.IsMultifusion := by
  have : IsLocallyAdditive (E.hom 0 0).Obj :=
    ⟨h₁, LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)⟩
  obtain ⟨n, a, ha⟩ := hD.exists_generates
  obtain ⟨S, hS⟩ := h₃ a
  choose z hz using fun s => (hD.hasDuals (a s)).1
  choose z' hz' using fun s => (hD.hasDuals (a s)).2
  obtain ⟨T, -⟩ := h₃ z
  obtain ⟨T', -⟩ := h₃ z'
  refine isMultifusion_of_retracts S.pt (isFiniteSemisimple_of_cover_left S.total fun s =>
      isFiniteSemisimple_of_cover_right S.total fun t => ?_)
    (fun f => S.hasAdjoints S f fun s t => ?_) h₂ hS (fun y => ?_)
    ⟨_, isDualPair_sum S T fun s => isDualPair_map Φ (hz s)⟩
    ⟨_, isDualPair_sum T' S fun s => isDualPair_map Φ (hz' s)⟩
  · have := hΦ.isEquivalence 0 0 (a s) (a t)
    have := ((Φ.fn 0 0).linear (a s) (a t)).1
    have := ((Φ.fn 0 0).linear (a s) (a t)).2
    exact isFiniteSemisimple_of_isEquivalence ((Φ.fn 0 0).map (a s) (a t))
      (hD.isFiniteSemisimple (a s) (a t))
  · have := hΦ.isEquivalence 0 0 (a s) (a t)
    obtain ⟨g, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (Φ.fn 0 0).map (a s) (a t))
      (S.incl s ≫ f ≫ S.π t)
    obtain ⟨⟨g₁, ⟨a₁⟩⟩, g₂, ⟨a₂⟩⟩ := hD.hasAdjoints g
    exact Bicategory.HasAdjoints.of_retract ⟨⟨_, ⟨mapAdjunction (Φ.fn 0 0) a₁⟩⟩, _,
      ⟨mapAdjunction (Φ.fn 0 0) a₂⟩⟩ (Retract.ofIso e.symm)
  · obtain ⟨m, b, f, g, s, r, h⟩ := (hΦ.generates 0 0).trans (fun x => (ha x).map (Φ.fn 0 0)) y
    exact S.exists_retract_id h

end FurtherProofs.MultifusionClassification
