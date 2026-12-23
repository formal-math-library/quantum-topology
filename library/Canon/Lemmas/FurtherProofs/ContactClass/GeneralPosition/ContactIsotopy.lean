/-
Legendrian curves are put in general position by contact isotopies.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.GenericParameter
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.LegendrianFamily

/-!
# Contact isotopies

Contact isotopies are smooth families of diffeomorphisms that multiply a contact form by positive
functions.  They carry Legendrian curves to Legendrian curves.  A condition on the times of finitely
many Legendrian curves that fails near each time only for few values of the parameter of a contact
flow is reached by a contact isotopy.

## Main definitions

* `ContactClass.IsContactIsotopy`: contact isotopies.
* `ContactClass.IsLegendrianCurve`: immersed Legendrian curves.

## Main results

* `ContactClass.exists_isContactIsotopy`: generic conditions are reached.
-/

open Set Filter Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A smooth family of diffeomorphisms that begins with the identity and multiplies the form by
positive functions. -/
structure IsContactIsotopy (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2
  /-- The family begins with the identity. -/
  zero_apply : ∀ x, Φ 0 x = x
  /-- The form is multiplied by positive numbers. -/
  exists_pos : ∀ t x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
    α (Φ t x) ![mfderiv (𝓡 3) (𝓡 3) (Φ t) x v] = r * α x ![v]

/-- An immersed curve on which the form vanishes. -/
structure IsLegendrianCurve (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (γ : ℝ → M) : Prop where
  /-- The curve is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ
  /-- The form vanishes on the curve. -/
  apply_eq_zero : ∀ t, α (γ t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)] = 0
  /-- The curve is immersed. -/
  mfderiv_ne_zero : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0

namespace IsContactIsotopy

variable {Φ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- One isotopy after the other. -/
theorem trans (hΦ : IsContactIsotopy α Φ) (hΨ : IsContactIsotopy α Ψ) :
    IsContactIsotopy α fun t => (Φ t).trans (Ψ t) := by
  refine ⟨hΨ.contMDiff.comp (contMDiff_fst.prodMk hΦ.contMDiff), fun x => ?_, fun t x => ?_⟩
  · simp [hΦ.zero_apply, hΨ.zero_apply]
  · obtain ⟨r, hr, h⟩ := hΦ.exists_pos t x
    obtain ⟨r', hr', h'⟩ := hΨ.exists_pos t (Φ t x)
    refine ⟨r' * r, mul_pos hr' hr, fun v => ?_⟩
    rw [mul_assoc, ← h, ← h']
    exact congrArg (fun w => α (Ψ t (Φ t x)) ![w]) (mfderiv_comp_apply x
      ((Ψ t).contMDiff.mdifferentiable (by simp) _) ((Φ t).contMDiff.mdifferentiable (by simp) x) v)

/-- Another speed. -/
theorem comp_mul (hΦ : IsContactIsotopy α Φ) (s : ℝ) : IsContactIsotopy α fun t => Φ (s * t) :=
  ⟨hΦ.contMDiff.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd), fun x => by rw [mul_zero, hΦ.zero_apply], fun t => hΦ.exists_pos (s * t)⟩

end IsContactIsotopy

/-- A diffeomorphism that pulls a form back to multiples of another carries Legendrian curves to
Legendrian curves. -/
theorem IsLegendrianCurve.comp {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M}
    (hγ : IsLegendrianCurve α γ) {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hφ : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
      β (φ x) ![mfderiv (𝓡 3) (𝓡 3) φ x v] = r * α x ![v]) : IsLegendrianCurve β (φ ∘ γ) := by
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (φ ∘ γ) t (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) φ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) := fun t =>
    mfderiv_comp_apply t (φ.contMDiff.mdifferentiable (by simp) _)
      (hγ.contMDiff.mdifferentiable (by simp) t) _
  refine ⟨φ.contMDiff.comp hγ.contMDiff, fun t => ?_, fun t => ?_⟩
  · obtain ⟨r, -, hr⟩ := hφ (γ t)
    rw [hd]
    exact (hr _).trans (by rw [hγ.apply_eq_zero, mul_zero])
  · rw [hd]
    exact fun h => hγ.mfderiv_ne_zero t ((φ.mfderivToContinuousLinearEquiv (by simp) _).injective
      (h.trans (map_zero _).symm))

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The flow of a contact field** is a contact isotopy that moves every Legendrian curve in the
direction of the field.  It rests where the function and its differential are zero. -/
theorem IsContactField.exists_isContactIsotopy {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {f m : M → ℝ} {e : (x : M) → TangentSpace (𝓡 3) x}
    (he : IsContactField α f m e) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧
      (∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x = 0 → ∀ t, Φ t x = x) ∧
      ∀ γ, IsLegendrianCurve α γ → IsLegendrianFamily α e fun p => Φ p.1 (γ p.2) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦc, -, hΦr⟩ := he.exists_flow hα.1
  refine ⟨Φ, ⟨hΦ, hΦ0, hΦr⟩, fun x hx hx' => ?_, fun γ hγ => ?_⟩
  · have h0 : e x = 0 := (nondegenerate_of_isContactForm hα x).2 _ ((he.apply_eq x).trans hx)
      fun v hv => by
        have h1 := he.extDeriv_add x v
        rw [hx', hv, mul_zero] at h1
        exact (add_zero _).symm.trans h1
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (he.contMDiff_field.of_le (by simp)) (hΦc x) (isMIntegralCurve_const h0) (hΦ0 x))
  have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => Φ p.1 (γ p.2) :=
    hΦ.comp (contDiff_fst.contMDiff.prodMk (hγ.contMDiff.comp contDiff_snd.contMDiff))
  have hc : ∀ s, IsLegendrianCurve α (Φ s ∘ γ) := fun s => hγ.comp (hΦr s)
  refine ⟨hσ, fun p => ?_, fun t => ?_, fun t => ?_⟩
  · rw [mfderiv_surface_snd hσ]
    exact (hc p.1).apply_eq_zero p.2
  · rw [mfderiv_surface_fst hσ]
    exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hΦc (γ t) 0).mfderiv).trans (one_smul ℝ _)
  · rw [mfderiv_surface_snd hσ]
    exact (hc 0).mfderiv_ne_zero t

/-- **Generic conditions are reached.**  If near each time the flow of the contact field of `f`
leads to bad curves only for few values of its parameter, then a contact isotopy carries finitely
many Legendrian curves in an open set to good ones.  It rests where `f` and its differential are
zero. -/
theorem exists_isContactIsotopy {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {κ : Type*} [Finite κ] {γ : κ → ℝ → M}
    (hγ : ∀ k, IsLegendrianCurve α (γ k)) {K : Set ℝ} (hK : IsCompact K) {N : Set M} (hN : IsOpen N)
    (hγN : ∀ k, ∀ t ∈ K, γ k t ∈ N) {P : κ → Set ℝ} (hP : ∀ k, (P k).Finite)
    {bad bad' : (ℝ → M) → ℝ → Prop}
    (h : ∀ m e, IsContactField α f m e → ∀ k σ, IsLegendrianFamily α e σ →
      (∀ t, σ (0, t) = γ k t) →
      (∀ t ∈ K, IsThinAt {p | bad (fun u => σ (p.1, u)) p.2} (0, t)) ∧
      ∀ t ∈ P k, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ¬bad' (fun u => σ (s, u)) t) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧
      (∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x = 0 → ∀ t, Φ t x = x) ∧ ∀ k,
      (∀ t ∈ K, Φ 1 (γ k t) ∈ N ∧ ¬bad (Φ 1 ∘ γ k) t) ∧ ∀ t ∈ P k, ¬bad' (Φ 1 ∘ γ k) t := by
  obtain ⟨m, e, he⟩ := exists_isContactField hα hf
  obtain ⟨Φ, hΦ, hfix, hσ⟩ := he.exists_isContactIsotopy hα
  have h' := fun k => h m e he k _ (hσ (γ k) (hγ k)) fun t => hΦ.zero_apply _
  have hthin : ∀ k, ∀ t ∈ K,
      IsThinAt {p | ¬(Φ p.1 (γ k p.2) ∈ N ∧ ¬bad (fun u => Φ p.1 (γ k u)) p.2)} (0, t) := by
    refine fun k t ht => ((h' k).1 t ht).mono ?_
    have h0 : Φ 0 (γ k t) ∈ N := (hΦ.zero_apply (γ k t)).symm ▸ hγN k t ht
    filter_upwards [(hσ (γ k) (hγ k)).contMDiff.continuous.continuousAt.eventually
      (hN.mem_nhds h0)] with p hp hp'
    exact not_not.1 fun hb => hp' ⟨hp, hb⟩
  obtain ⟨s, hs, hs'⟩ := ((frequently_forall_notMem hK hthin).and_eventually
    (eventually_all.2 fun k => (hP k).eventually_all.2 (h' k).2)).exists
  refine ⟨_, hΦ.comp_mul s, fun x hx hx' t => hfix x hx hx' _, fun k => ?_⟩
  rw [mul_one]
  exact ⟨fun t ht => not_not.1 (hs k t ht), hs' k⟩

/-- A smooth function on an open set agrees near a compact part with a smooth function that is zero
near the complement. -/
theorem exists_contMDiff_eventually_eq {W K : Set M} (hW : IsOpen W) (hK : IsCompact K)
    (hKW : K ⊆ W) {h : M → ℝ} (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h W) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = h y) ∧
      ∀ x ∉ W, ∀ᶠ y in 𝓝 x, f y = 0 := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hW.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKW)
  have h0' : ∀ x ∉ W, ∀ᶠ y in 𝓝 x, χ y * h y = 0 := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 h0 x hx] with y hy
    rw [hy, zero_mul]
  refine ⟨fun x => χ x * h x, fun x => ?_, fun x hx => ?_, h0'⟩
  · by_cases hx : x ∈ W
    · exact (χ.contMDiff x).mul (hh.contMDiffAt (hW.mem_nhds hx))
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h0' x hx)
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h1 x hx] with y hy
    rw [hy, one_mul]

/-- **Critical points in general position.**  Let the function `τ` be critical along finitely many
Legendrian curves only off a closed set.  If near such a point the contact flow of `g` leads to bad
critical points only for few values of its parameter, then a contact isotopy that rests on the
closed set carries the curves to curves without bad critical points. -/
theorem exists_isContactIsotopy_critical {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {W : Set M} (hW : IsOpen W) {τ g : M → ℝ}
    (hτ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ W) (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g W) {κ : Type*}
    [Finite κ] {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k)) {K : Set ℝ} (hK : IsCompact K)
    {N : Set M} (hN : IsOpen N) (hNW : N ⊆ W) (hγN : ∀ k, ∀ t ∈ K, γ k t ∈ N) {Q : Set M}
    (hQ : IsClosed Q) (hγQ : ∀ k, ∀ t ∈ K, γ k t ∈ Q → deriv (fun u => τ (γ k u)) t ≠ 0)
    {bad : (ℝ → M) → ℝ → Prop}
    (h : ∀ f m e, IsContactField α f m e → ∀ k σ, IsLegendrianFamily α e σ →
      (∀ t, σ (0, t) = γ k t) → ∀ t ∈ K, (∀ᶠ x in 𝓝 (σ (0, t)), f x = g x) →
      deriv (fun u => τ (γ k u)) t = 0 →
      IsThinAt {p | deriv (fun u => τ (σ (p.1, u))) p.2 = 0 ∧ bad (fun u => σ (p.1, u)) p.2}
        (0, t)) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ x ∈ Q, ∀ t, Φ t x = x) ∧
      ∀ k, ∀ t ∈ K, Φ 1 (γ k t) ∈ N ∧
        (Φ 1 (γ k t) ∈ Q → deriv (fun u => τ (Φ 1 (γ k u))) t ≠ 0) ∧
        (deriv (fun u => τ (Φ 1 (γ k u))) t = 0 → ¬bad (Φ 1 ∘ γ k) t) := by
  have hd : ∀ k, ContinuousOn (deriv fun u => τ (γ k u)) K := fun k t ht =>
    ((contDiffAt_infty.1 ((hτ.contMDiffAt (hW.mem_nhds (hNW (hγN k t ht)))).comp t
      (hγ k).contMDiff.contMDiffAt).contDiffAt 1).derivWithin
        (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hc : ∀ k, IsCompact {t ∈ K | deriv (fun u => τ (γ k u)) t = 0} := fun k =>
    hK.of_isClosed_subset ((hd k).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      (sep_subset _ _)
  obtain ⟨f, hf, hfg, hf0⟩ := exists_contMDiff_eventually_eq (hW.sdiff hQ)
    (isCompact_iUnion fun k => (hc k).image (hγ k).contMDiff.continuous)
    (iUnion_subset fun k => image_subset_iff.2 fun t ht =>
      ⟨hNW (hγN k t ht.1), fun h => hγQ k t ht.1 h ht.2⟩) (hg.mono sdiff_subset)
  obtain ⟨Φ, hΦ, hΦf, h'⟩ := exists_isContactIsotopy hα hf hγ hK hN hγN (P := fun _ => ∅)
    (fun _ => finite_empty) (bad' := fun _ _ => False)
    (bad := fun c t => deriv (fun u => τ (c u)) t = 0 ∧ bad c t) fun m e he k σ hσ hσ0 => by
      refine ⟨fun t ht => ?_, by simp⟩
      by_cases h0 : deriv (fun u => τ (γ k u)) t = 0
      · exact h f m e he k σ hσ hσ0 t ht (hσ0 t ▸ hfg _ (mem_iUnion.2 ⟨k, t, ⟨ht, h0⟩, rfl⟩)) h0
      · refine isThinAt_of_eventually_notMem (eventually_nhdsWithin_of_eventually_nhds ?_)
        filter_upwards [eventually_deriv_ne_zero (g := τ ∘ σ) (p := (0, t)) (contDiffAt_infty.1
          ((hτ.contMDiffAt (hW.mem_nhds (hσ0 t ▸ hNW (hγN k t ht)))).comp _
            (hσ.contMDiff _)).contDiffAt 2) (by simpa only [Function.comp_apply, hσ0] using h0)]
          with p hp hp' using hp hp'.1
  have hrest : ∀ x ∈ Q, ∀ᶠ y in 𝓝 x, ∀ t, Φ t y = y := fun x hx => by
    filter_upwards [(hf0 x fun h => h.2 hx).eventually_nhds] with y hy
    exact hΦf y hy.self_of_nhds ((EventuallyEq.mfderiv_eq hy).trans mfderiv_const)
  refine ⟨Φ, hΦ, fun x hx => (hrest x hx).self_of_nhds, fun k t ht => ⟨((h' k).1 t ht).1,
    fun hx => ?_, fun h0 h1 => ((h' k).1 t ht).2 ⟨h0, h1⟩⟩⟩
  rw [(Φ 1).injective ((hrest _ hx).self_of_nhds 1)] at hx
  refine EventuallyEq.deriv_eq ?_ |>.trans_ne (hγQ k t ht hx)
  filter_upwards [(hγ k).contMDiff.continuous.continuousAt.eventually (hrest _ hx)] with u hu
  rw [hu]

end ContactClass
