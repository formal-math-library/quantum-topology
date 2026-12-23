/-
The skein lasagna module forgets the numbering and the parametrisations of the balls.
-/
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.FurtherNotions.Lasagna.Reparametrisation

/-!
# Only the bare balls of a filling count

The balls of a lasagna filling are numbered and parametrised by the unit ball.  The skein lasagna
module forgets both: two fillings with the same surface and the same balls take the same labels, up
to isomorphisms of the spaces of labels, and have the same class when the labels correspond.

## Main results

* `Lasagna.Filling.exists_labelEquiv`: two fillings with the same surface and the same balls give
  the same elements of the skein lasagna module.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff

universe v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
  {R : Type w} [CommRing R] {N : ℕ}

/-- **Only the bare balls count.**  Let two fillings have the same surface and the same balls,
numbered and parametrised in any way.  Then a bijection of the numbers and isomorphisms of the
spaces of labels of corresponding balls carry the labels of the first to labels of the second with
the same class in the skein lasagna module. -/
theorem Filling.exists_labelEquiv (A : Theory.{v} R N) {n n' : ℕ} {L : Fin n → SphereLink}
    {L' : Fin n' → SphereLink} (F : Filling o bd L) (F' : Filling o bd L')
    (hS : F'.surface = F.surface)
    (hB : (Set.range fun j => (F'.ball j).image) = Set.range fun i => (F.ball i).image) :
    ∃ (e : Fin n ≃ Fin n') (t : ∀ i p, A.space (L i) p ≃ₗ[R] A.space (L' (e i)) p),
      ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        SkeinModule.mk (⟨n, fun i => L' (e i), F'.reindex e, d, fun i => t i (d i) (v i)⟩ :
          LabelledFilling A o bd) = SkeinModule.mk ⟨n, L, F, d, v⟩ := by
  obtain ⟨e, g, hc⟩ := FurtherNotions.LasagnaBalls.exists_isCarriedTo_id F F' hS hB
  obtain ⟨hcar, hfr, hno, hb, hs, hg, hL⟩ := hc
  refine ⟨e, fun i => A.transport (g i) (hg i) (L i) (L' (e i)) (hL i), fun d v =>
    ((Submodule.Quotient.eq (skeinRelations A o bd)).2
      (Submodule.subset_span (Or.inl (Or.inr ?_)))).symm⟩
  refine ⟨⟨n, L, F, d, v⟩, ⟨n, fun i => L' (e i), F'.reindex e, d,
      fun i => A.transport (g i) (hg i) (L i) (L' (e i)) (hL i) (d i) (v i)⟩,
    fun _ => Diffeomorph.refl I W ∞, Equiv.refl _, g, contMDiff_snd, fun _ => rfl,
    fun _ _ _ => rfl, ⟨hcar, hfr, hno, hb, hs, hg, hL⟩, fun i => rfl, ?_⟩
  rw [koszulSign_refl, Units.val_one, one_smul]

end Lasagna

end
