/-
Different metrics and perturbations on a bordism have the same effect on homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Diffeomorphism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Numbers

/-!
# Different choices on a bordism

Two maps which count the monopoles on a bordism with a spin-c structure may belong to different
metrics and perturbations, on different diffeomorphic bordisms.  If choices on one bordism have the
same effect on homology, then all choices have.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.Model.map`: the map of a family.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.Structure.IsMap.agreeOnHomology`: **different choices** have
  the same effect on homology.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X X₁ : Bordism Y Y'}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- The map of a family over a model. -/
abbrev Model.map (M : X₁.Model N N') {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : M.bundle.Family Λ} (o : ∀ x, P.Signs (withLimits M.ends.toEnd x)) :
    Chains N →ₗ[ℤ] Chains N' :=
  mapOfMatrix (entries o (P.problem fun _ _ => ()) univ)

/-- **Different metrics and perturbations** have the same effect on homology. -/
theorem Structure.IsMap.agreeOnHomology {σ : X.SignSystem} {S : X.Structure N N'}
    (hex : ∀ {X₁ : Bordism Y Y'} (M : X₁.Model N N'), ∃ P : M.bundle.Family Unit,
      P.metric () = 1 ∧ P.IsOver M.ends ∧ (∀ m, ∃ k, P.neckTerm m = M.ends.endTerm k) ∧
        P.IsRegularOver M.ends (fun _ _ => ()) univ 0)
    (hinv : ∀ {X₁ : Bordism Y Y'} {j} (hj : X₁.IsDiffeomorphism X j) (M : X₁.Model N N')
      {P : M.bundle.Family Unit} (hP : P.IsOver M.ends) x,
        (σ.sign hj M hP.isCylindrical x).IsInvariant)
    (hσ : σ.AgreesAlong σ (.refl X.Space) 1)
    (hpath : ∀ {X₁ : Bordism Y Y'} {j} (hj : X₁.IsDiffeomorphism X j) (M : X₁.Model N N')
      {P Q : M.bundle.Family Unit} (hP : P.IsOver M.ends) (hQ : Q.IsOver M.ends),
      P.IsRegularOver M.ends (fun _ _ => ()) univ 0 →
      Q.IsRegularOver M.ends (fun _ _ => ()) univ 0 →
        AgreeOnHomology (boundary N) (boundary N') (M.map (σ.sign hj M hP.isCylindrical))
          (M.map (σ.sign hj M hQ.isCylindrical)))
    {f g : Chains N →ₗ[ℤ] Chains N'} (hf : S.IsMap σ f) (hg : S.IsMap σ g) :
    AgreeOnHomology (boundary N) (boundary N') f g := by
  obtain ⟨M, i, hi⟩ := S.exists_model
  have hX : X.IsDiffeomorphism X (.refl X.Space) :=
    ⟨(MetricFrame.isIdentification_refl_iff.2 rfl).isPositive, rfl, rfl,
      fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩, fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩⟩
  have key {f} (hf : S.IsMap σ f) : ∃ (Q : M.bundle.Family Unit) (hQ : Q.IsOver M.ends),
      Q.IsRegularOver M.ends (fun _ _ => ()) univ 0 ∧ AgreeOnHomology (boundary N) (boundary N') f
        (M.map (σ.sign hX M hQ.isCylindrical)) := by
    obtain ⟨X₁, j, hj, M₁, P, hS, hP, hr, rfl⟩ := hf
    obtain ⟨P', h1, hP', h2, hr'⟩ := hex M₁
    obtain ⟨F, η, hFj, hF⟩ := (hS.trans_isIso hi.symm).exists_isFlat M₁.ends M.ends hj.source_eq
      hj.target_eq fun k p hp => by
        rcases k with k | k
        · have hp : p.1 < 0 := neg_pos.1 (hp.trans_eq (neg_one_mul _))
          rw [M₁.map_incoming k p hp, hj.incoming k _ (by linarith), M.map_incoming k p hp]
        · have hp : 0 < p.1 := hp.trans_eq (one_mul _)
          rw [M₁.map_outgoing k p hp, hj.outgoing k _ (by linarith), M.map_outgoing k p hp]
    obtain ⟨Q, hQ, h3, -⟩ := hF.exists_carries hP' h1 h2
    refine ⟨Q, hQ, hF.isRegularOver hQ h3 hr',
      (hpath hj.toIsDiffeomorphism M₁ hP hP' hr hr').trans fun a _ => ?_⟩
    have h4 : M₁.map (σ.sign hj.toIsDiffeomorphism M₁ hP'.isCylindrical) =
        M.map (σ.sign hX M hQ.isCylindrical) :=
      congrArg mapOfMatrix (funext₂ fun x y => (hF.number_eq h3 (hinv _ M₁ hP' _)
        (hσ _ hX M₁ M hF (fun x => congrArg (· x) hFj) hP'.isCylindrical hQ.isCylindrical h3
          _)).trans (one_mul _))
    rw [h4, sub_self]
    exact zero_mem _
  obtain ⟨Q, hQ, hr, h1⟩ := key hf
  obtain ⟨Q', hQ', hr', h2⟩ := key hg
  exact h1.trans ((hpath hX M hQ hQ' hr hr').trans h2.symm)

end FurtherProofs.MonopoleKnot.Bordism
