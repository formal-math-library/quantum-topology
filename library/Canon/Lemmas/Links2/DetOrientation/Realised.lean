import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Published2.DetOrientation

/-!
# Families of operators with a Banach realisation

A family of operators on spaces of good sections that is realised by Fredholm operators of Banach
spaces, continuously in the operator norm, is a continuous family of Fredholm operators.  A bounded
operator of Banach spaces with a framing is Fredholm.
-/

open Set SingularInstanton FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)

namespace Published2.DetOrientation

variable {P U T W E : Type*} [TopologicalSpace P] [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
  [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- A family of operators realised by Fredholm operators of Banach spaces, continuously in the norm,
is a continuous family of Fredholm operators. -/
theorem isFredholmFamily_of_realises {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (R : Realisation U0 T0 Q0 W E) {D : P → U → T} {L : P → W →L[ℝ] E}
    (hR : ∀ p, R.Realises (D p) (L p)) (hL : ∀ p, IsFredholm (L p)) (hc : Continuous L) :
    IsFredholmFamily D U0 T0 Q0 where
  isLinearOn p := R.isLinearOn (hR p)
  exists_framing p := by
    obtain ⟨g, hg⟩ := R.exists_framing (hR p) (hL p)
    have h := R.eventually_isFraming (S := univ) (fun p _ => hR p) (fun p _ => hL p)
      hc.continuousOn (mem_univ p) hg
    rw [nhdsWithin_univ] at h
    exact ⟨_, h, g, fun q hq => hq, R.continuousOn_solve (fun q _ => hR q) (fun q _ => hL q)
      hc.continuousOn fun q hq => hq⟩

/-- A bounded operator of Banach spaces with a framing by bounded forms is Fredholm. -/
theorem isFredholm_of_isFraming {L : W →L[ℝ] E} {b : Border W E}
    (hb : b.IsFraming L univ univ (range fun ℓ : W →L[ℝ] ℝ => (ℓ : W → ℝ))) : IsFredholm L := by
  choose ℓ hℓ using hb.2.1
  have hB : ∀ x, bordered L b.ψ ℓ b.M x = Border.extend L b.ψ b.Q b.M x := fun x => by
    rw [bordered_apply]
    exact Prod.ext rfl (funext fun i => congrArg (· + b.M.mulVec x.2 i) (congrFun (hℓ i) x.1))
  have hbij : Function.Bijective (bordered L b.ψ ℓ b.M) :=
    Function.bijective_iff_existsUnique _ |>.2 fun z => by
      simpa [hB] using hb.2.2.2.2 z.1 trivial z.2
  let B := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hBB : ∀ x, B x = (L x.1 + ∑ j, x.2 j • b.ψ j, (fun i => ℓ i x.1) + b.M.mulVec x.2) :=
    bordered_apply L b.ψ ℓ b.M
  let v : E →L[ℝ] W := (ContinuousLinearMap.fst ℝ W (Fin b.m → ℝ)).comp
    (B.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E (Fin b.n → ℝ)))
  refine IsFredholm.of_isQuasiInverse (v := v) ⟨?_, ?_⟩
  · rw [LinearMap.IsLeftQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
    let A : W →ₗ[ℝ] W := (-(LinearMap.fst ℝ W (Fin b.m → ℝ) ∘ₗ B.symm.toLinearMap ∘ₗ
      LinearMap.inr ℝ E (Fin b.n → ℝ))) ∘ₗ LinearMap.pi fun i => (ℓ i).toLinearMap
    have hA : A.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom.comp_right _
    suffices h : v.toLinearMap ∘ₗ L.toLinearMap - LinearMap.id = A from h ▸ hA
    refine LinearMap.ext fun w => ?_
    have h : B.symm (L w, fun i => ℓ i w) = (w, 0) := B.symm_apply_eq.2 (by simp [hBB])
    have h' : ((L w, fun i => ℓ i w) : E × (Fin b.n → ℝ)) = (L w, 0) + (0, fun i => ℓ i w) := by
      simp
    rw [h', map_add] at h
    have h1 : (B.symm (L w, 0)).1 + (B.symm (0, fun i => ℓ i w)).1 = w := congrArg Prod.fst h
    show (B.symm (L w, 0)).1 - w = -(B.symm (0, fun i => ℓ i w)).1
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, h1]
  · rw [LinearMap.IsRightQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
    let A : E →ₗ[ℝ] E := (-Fintype.linearCombination ℝ b.ψ) ∘ₗ
      LinearMap.snd ℝ W (Fin b.m → ℝ) ∘ₗ B.symm.toLinearMap ∘ₗ LinearMap.inl ℝ E (Fin b.n → ℝ)
    have hA : A.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom.comp_right _
    suffices h : L.toLinearMap ∘ₗ v.toLinearMap - LinearMap.id = A from h ▸ hA
    refine LinearMap.ext fun f => ?_
    have h : L (B.symm (f, 0)).1 + ∑ j, (B.symm (f, 0)).2 j • b.ψ j = f :=
      congrArg Prod.fst ((hBB (B.symm (f, 0))).symm.trans (B.apply_symm_apply _))
    show L (B.symm (f, 0)).1 - f = -∑ j, (B.symm (f, 0)).2 j • b.ψ j
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, h]

end Published2.DetOrientation
