import Canon.Lemmas.Links3.Proofs.Clasper.Unfolding

/-!
# Every singular link has an unfolding

In an oriented 3-manifold the branches of a singular link with arcs can be pushed apart
independently at the double points, for small parameters. A change of the parameters makes this an
unfolding over `ℝ ^ k`.

## Main result

* `Published3.Links.exists_isUnfolded`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links

open Clasper (CurveParam SameParam velocity drift)
open Canon (ComponentParam SingularProperLink ProperLink ManifoldOrientation IsPositiveFrame
  curveVelocity componentDomain velocityWithin)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a k : ℕ}

/-- **Unfoldings exist.** In a 3-manifold with smooth boundary every singular link is the centre of
an unfolding with positive frames. -/
theorem exists_isUnfolded (hJ : HasBoundaryFunctions J M) (hdim : finrank ℝ E = 3)
    (S : SingularProperLink J M c a) (o : ManifoldOrientation J M) (e : S.doublePoints ≃ Fin k) :
    ∃ (F : (Fin k → ℝ) → CurveParam a c → M) (A B : Fin k → CurveParam a c),
      IsUnfolded S F A B ∧ (∀ x : S.doublePoints, F 0 (A (e x)) = x) ∧
        ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 →
          IsPositiveFrame (o.orient (F u (A l))) (![velocity J (F u) (A l), velocity J (F u) (B l),
            drift J F u l (A l) - drift J F u l (B l)] ∘ Fin.cast hdim) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨P, G, hG⟩ := S.exists_separation o hdim
  obtain ⟨δ, hδ, hP⟩ := Metric.mem_nhds_iff.1 hG.mem_nhds
  set θ : (Fin k → ℝ) → S.doublePoints → ℝ := fun u x => δ / Real.pi * Real.arctan (u (e x)) with hθ
  have hθP : ∀ u, θ u ∈ P := fun u => hP <| by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    intro x
    have h1 := Real.arctan_lt_pi_div_two (u (e x))
    have h2 := Real.neg_pi_div_two_lt_arctan (u (e x))
    have hp := Real.pi_pos
    rw [Real.norm_eq_abs, hθ, abs_mul, abs_of_pos (by positivity : 0 < δ / Real.pi)]
    have h3 : |Real.arctan (u (e x))| < Real.pi / 2 := abs_lt.2 ⟨h2, h1⟩
    calc δ / Real.pi * |Real.arctan (u (e x))| < δ / Real.pi * (Real.pi / 2) := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hθs : ContDiff ℝ ∞ θ := contDiff_pi.2 fun x =>
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ (e x)))
  have hθ0 : ∀ u x, θ u x = 0 ↔ u (e x) = 0 := fun u x => by
    simp [hθ, hδ.ne', Real.pi_pos.ne']
  have hθz : θ 0 = 0 := funext fun x => (hθ0 0 x).2 rfl
  have hbr : ∀ l : Fin k, ∃ x y : CurveParam a c, ¬SameParam x y ∧
      (componentParam x).point S.circle S.arc = e.symm l ∧
        (componentParam y).point S.circle S.arc = e.symm l := fun l => by
    obtain ⟨p, q, hp, hq, hne, ep, eq⟩ := (Set.Finite.mem_toFinset _).1 (e.symm l).2
    obtain ⟨p, rfl⟩ := exists_componentParam_eq hp
    obtain ⟨q, rfl⟩ := exists_componentParam_eq hq
    exact ⟨p, q, mt isSame_componentParam.2 hne, ep, eq⟩
  choose A B hAB hA hB using hbr
  set F : (Fin k → ℝ) → CurveParam a c → M := fun u x =>
    G (componentParam x).1 (θ u, (componentParam x).2) with hF
  have hcurves : ∀ u, SameCurves (F u) (fun j t => G (Sum.inl j) (θ u, t))
      fun i t => G (Sum.inr i) (θ u, t) := fun u =>
    ⟨fun j t => congrArg (fun s => G (Sum.inl j) (θ u, s)) (inv_mul_cancel_left₀ hπ t).symm,
      fun i t => rfl⟩
  have hF0 : ∀ x, F 0 x = (componentParam x).point S.circle S.arc := fun x =>
    (congrArg (fun b => G (componentParam x).1 (b, (componentParam x).2)) hθz).trans
      (hG.centre _ (isValid_componentParam x))
  have himm := fun u => ((hcurves u).isProperImmersionFamily_iff hJ).1 (hG.immersion (θ u) (hθP u))
  have hstay : ∀ u l, u l = 0 → ∀ x, (componentParam x).point S.circle S.arc = e.symm l →
      F u x = e.symm l := fun u l hl x hx =>
    (hG.eventuallyEq (θ u) (hθP u) (e.symm l) _ ((hθ0 u _).2 (by simpa using hl))
      (isValid_componentParam x) hx).1
  have hcase : ∀ l x, (componentParam x).point S.circle S.arc = e.symm l →
      SameParam x (A l) ∨ SameParam x (B l) := fun l x hx => by
    have h := S.eq_or_eq _ _ _ (isValid_componentParam (A l)) (isValid_componentParam (B l))
      (isValid_componentParam x) ((hA l).trans (hB l).symm) ((hA l).trans hx.symm)
    simp only [isSame_componentParam] at h
    exact (h.resolve_left (hAB l)).imp Clasper.SameParam.symm Clasper.SameParam.symm
  refine ⟨F, A, B, ⟨fun i => ?_, fun j => ?_, ?_, fun u => (himm u).2.2.2.1,
    fun u => (himm u).2.2.2.2, fun u i => ?_, fun u x y => ⟨fun h => ?_, ?_⟩⟩, fun x => ?_,
    fun u l hl => ?_⟩
  · exact (hG.smooth (Sum.inr i)).comp_contMDiff ((hθs.contMDiff.comp contMDiff_fst).prodMk_space
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)) fun q => ⟨hθP _, q.2.2⟩
  · exact (hG.smooth (Sum.inl j)).comp_contMDiff ((hθs.contMDiff.comp contMDiff_fst).prodMk_space
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)) fun q => ⟨hθP _, mem_univ _⟩
  · refine ⟨fun j t => ?_, fun i t => (hF0 (Sum.inl (i, t))).symm⟩
    rw [hF0]
    exact congrArg (S.circle j) (inv_mul_cancel_left₀ hπ t).symm
  · have h0 := fun u => hG.ends (θ u) (hθP u) i 0 (by simp)
    have h1 := fun u => hG.ends (θ u) (hθP u) i 1 (by simp)
    exact ⟨(h0 u).trans (h0 0).symm, (h1 u).trans (h1 0).symm⟩
  · rcases hG.coincide (θ u) (hθP u) _ _ (isValid_componentParam x) (isValid_componentParam y) h
      with h | ⟨z, hz, hx, hy⟩
    · exact Or.inl (isSame_componentParam.1 h)
    · obtain ⟨l, rfl⟩ := e.symm.surjective z
      rcases hcase l x hx with h1 | h1 <;> rcases hcase l y hy with h2 | h2
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr ⟨l, by simpa using (hθ0 u _).1 hz, Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr ⟨l, by simpa using (hθ0 u _).1 hz, Or.inr ⟨h1, h2⟩⟩
      · exact Or.inl (h1.trans h2.symm)
  · rintro (h | ⟨l, hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact (himm u).1 x y h
    · rw [(himm u).1 x _ h1, (himm u).1 y _ h2, hstay u l hl _ (hA l), hstay u l hl _ (hB l)]
    · rw [(himm u).1 x _ h1, (himm u).1 y _ h2, hstay u l hl _ (hA l), hstay u l hl _ (hB l)]
  · rw [hF0, hA, e.symm_apply_apply]
  · have hvel : ∀ x, (componentParam x).point S.circle S.arc = e.symm l →
        ∃ r > (0 : ℝ), velocity J (F u) x = r • (componentParam x).velocity J S.circle S.arc := by
      intro x hx
      obtain ⟨r, hr, er⟩ := (hcurves u).exists_velocity_eq (J := J) (himm u).2.2.1 x
      obtain ⟨h0, hev⟩ := hG.eventuallyEq (θ u) (hθP u) (e.symm l) _
        ((hθ0 u _).2 (by simpa using hl)) (isValid_componentParam x) hx
      refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
      rw [eq_inv_smul_iff₀ hr.ne', ← er]
      rcases x with ⟨i, t⟩ | ⟨j, s⟩
      · exact congrArg (fun A : ℝ →L[ℝ] E => A 1)
          (hev.mfderivWithin_eq (I := 𝓘(ℝ, ℝ)) (I' := J) (h0.trans hx.symm))
      · replace hev := nhdsWithin_univ (_ : ℝ) ▸ hev
        exact congrArg (fun A : ℝ →L[ℝ] E => A 1) (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := J))
    have hdrift : ∀ x, drift J F u l x = velocityWithin J (fun s : ℝ => G (componentParam x).1
        (θ (update u l s), (componentParam x).2)) univ 0 := by
      intro x
      unfold drift velocityWithin
      rw [hl, mfderivWithin_univ]
    have hθd : HasDerivAt (fun s => θ (update u l s) (e.symm l)) (δ / Real.pi) 0 := by
      simpa [hθ] using (Real.hasDerivAt_arctan 0).const_mul (δ / Real.pi)
    obtain ⟨r, hr, er⟩ := hvel (A l) (hA l)
    obtain ⟨s, hs, es⟩ := hvel (B l) (hB l)
    obtain ⟨_, hpos⟩ := hG.positive (fun s => θ (update u l s)) (e.symm l) (δ / Real.pi)
      ((hθ0 _ _).2 (by simp)) hθd (by positivity) _ _ (isValid_componentParam (A l))
      (isValid_componentParam (B l)) (hA l) (hB l) (mt isSame_componentParam.1 (hAB l))
    rw [if_pos (by positivity)] at hpos
    obtain ⟨g, -, hg⟩ := Canon.exists_frame_functional (o.orient (e.symm l : M)) hdim
    have key := alternating_smul_three g r s 1 ((componentParam (A l)).velocity J S.circle S.arc)
      ((componentParam (B l)).velocity J S.circle S.arc)
      (drift J F u l (A l) - drift J F u l (B l))
    rw [hstay u l hl _ (hA l), er, es, hg]
    rw [hg, ← hdrift, ← hdrift] at hpos
    rw [one_smul] at key
    rw [key]
    positivity

end Published3.Links
