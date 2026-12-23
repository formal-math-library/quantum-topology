/-
Ambient isotopies from smooth families of diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Published2.AmbientIsotopy.Basic

/-!
# The stages of an ambient isotopy

## Main results

* `Published2.AmbientIsotopy.ext_stage`: an ambient isotopy is determined by its stages.
* `Published2.AmbientIsotopy.contMDiff_stage`, `Published2.AmbientIsotopy.contMDiff_stage_symm`: the
  stages and their inverses depend smoothly on the time and the point.
* `Published2.AmbientIsotopy.isClosed_support`, `Published2.AmbientIsotopy.stage_eq_self`: the
  support is closed and contains all points that move.
* `Published2.AmbientIsotopy.exists_stage_eq`: on a finite-dimensional manifold without boundary,
  every smooth family of diffeomorphisms that starts at the identity is the family of the stages of
  an ambient isotopy.
* `Published2.AmbientIsotopy.exists_stage_eq_of_symm`: on any manifold, so is every smooth family of
  diffeomorphisms with smooth inverses that starts at the identity.
-/

open scoped Manifold ContDiff

namespace Published2.AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two ambient isotopies with the same stages are equal. -/
theorem ext_stage {F G : AmbientIsotopy I M} (h : ∀ t x, F.stage t x = G.stage t x) : F = G := by
  refine AmbientIsotopy.ext (Diffeomorph.ext fun p => ?_)
  rw [F.track_apply, G.track_apply, h]

/-- The stages of an ambient isotopy depend smoothly on the time and the point. -/
theorem contMDiff_stage (F : AmbientIsotopy I M) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => F.stage p.1 p.2 :=
  contMDiff_snd.comp F.track.contMDiff

/-- The inverses of the stages of an ambient isotopy depend smoothly on the time and the point. -/
theorem contMDiff_stage_symm (F : AmbientIsotopy I M) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => (F.stage p.1).symm p.2 :=
  contMDiff_snd.comp F.track.symm.contMDiff

/-- An ambient isotopy is the identity at time `0`. -/
theorem stage_zero (F : AmbientIsotopy I M) : F.stage 0 = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun x => congrArg Prod.snd (F.track_zero x)

/-- The support of an ambient isotopy is closed. -/
theorem isClosed_support (F : AmbientIsotopy I M) : IsClosed F.support :=
  isClosed_closure

/-- A point outside the support of an ambient isotopy never moves. -/
theorem stage_eq_self (F : AmbientIsotopy I M) {x : M} (hx : x ∉ F.support) (t : ℝ) :
    F.stage t x = x := by
  by_contra h
  exact hx (subset_closure ⟨t, h⟩)

/-- A smooth family of diffeomorphisms whose inverses depend smoothly on the time and the point and
that starts at the identity is the family of the stages of an ambient isotopy. -/
theorem exists_stage_eq_of_symm (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (hψ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => (ψ p.1).symm p.2)
    (h0 : ∀ x, ψ 0 x = x) : ∃ F : AmbientIsotopy I M, ∀ t, F.stage t = ψ t :=
  ⟨{ track :=
      { toFun := fun p => (p.1, ψ p.1 p.2)
        invFun := fun p => (p.1, (ψ p.1).symm p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        contMDiff_toFun := contMDiff_fst.prodMk hψ
        contMDiff_invFun := contMDiff_fst.prodMk hψ' }
     fst_track := fun _ => rfl
     track_zero := fun x => Prod.ext rfl (h0 x) }, fun _ => Diffeomorph.ext fun _ => rfl⟩

/-- On a finite-dimensional manifold without boundary, a smooth family of diffeomorphisms that
starts at the identity is the family of the stages of an ambient isotopy: its track has an
invertible differential, so the inverses depend smoothly on the time and the point by themselves. -/
theorem exists_stage_eq [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2) (h0 : ∀ x, ψ 0 x = x) :
    ∃ F : AmbientIsotopy I M, ∀ t, F.stage t = ψ t := by
  let g : ℝ × M → ℝ × M := fun p => (p.1, ψ p.1 p.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ g := contMDiff_fst.prodMk hψ
  have hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ g := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hg q)
      (Manifold.bijective_mfderiv_of_injective ((Manifold.injective_mfderiv_iff_of_fst_eq
        (hg.mdifferentiable (by simp) p) fun _ => rfl).2
        ((ψ p.1).mfderivToContinuousLinearEquiv (by simp) p.2).injective))
  have hbij : Function.Bijective g := by
    refine ⟨fun p q h => ?_, fun q => ⟨(q.1, (ψ q.1).symm q.2),
      Prod.ext rfl ((ψ q.1).apply_symm_apply q.2)⟩⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 ((ψ p.1).injective (h2.trans ?_))
    change ψ q.1 q.2 = ψ p.1 q.2
    rw [h1]
  let G := hd.diffeomorphOfBijective hbij
  exact ⟨{ track := G
           fst_track := fun _ => rfl
           track_zero := fun x => Prod.ext rfl (h0 x) }, fun _ => Diffeomorph.ext fun _ => rfl⟩

end Published2.AmbientIsotopy
