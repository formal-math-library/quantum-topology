import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Linking
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SphereConcordanceSurface
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Plumbed knots and the parametrisation of the knot

A knot of the 3-sphere is parametrised, and a plumbed knot enters through its image.  The
presentation of a plumbed knot can be changed so that the component of the distinguished vertex has
any given parametrisation.

## Main results

* `FurtherTheory.isChainedLink_reorient`: the orientation of a chained link is free.
* `FurtherTheory.exists_isKnotPresentation_flip`, `FurtherTheory.exists_isKnotPresentation_reparam`:
  so is its parametrisation in a presentation.
* `FurtherTheory.exists_reparam_of_carrier_eq`: two parametrisations of one knot.
-/

open Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- Reversing components of a chained link of unknots leaves it one. -/
theorem isChainedLink_reorient {n : ℕ} {G : SimpleGraph (Fin n)}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Plumbing.IsChainedLink G L) (ε : Fin n → Bool) :
    Plumbing.IsChainedLink G (L.reorient ε) := by
  obtain ⟨hG, L', σ, hiso, hstep⟩ := h
  refine ⟨hG, L'.reorient ε, σ, hiso.reorient ε, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have h0 := (hstep i).1 hi
    cases hε : ε (σ i)
    · refine (Link.IsotopicB.of_eq (Link.ext fun _ t => ?_)).trans h0
      simp [hε, Link.flip]
    · refine (Link.IsotopicB.of_eq (Link.ext fun _ t => ?_)).trans
        (h0.reverse.trans unknot_isotopic_reverse.toSphere.symm)
      simp [hε, Link.flip]
  · obtain ⟨T, j, hj, hc⟩ := (hstep i).2 hi
    refine ⟨(T.relabel (Function.Embedding.refl _) fun k =>
      ε (((Fin.castLEEmb i.isLt.le).trans σ.toEmbedding) k)).copy _ fun _ _ => rfl, j, hj, ?_⟩
    have hflip : ∀ (b : Bool) (f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Set.range (fun t => f (Link.flip b t)) = Set.range f := fun b f =>
      (Function.Involutive.surjective (Link.flip_flip b)).range_comp f
    rw [carrier_knot, carrier_knot] at hc ⊢
    refine (hflip (ε (σ i)) (L' (σ i))).trans (hc.trans ?_)
    refine (hflip (ε (((Fin.castLEEmb i.isLt.le).trans σ.toEmbedding) j))
      ((T.meridian j) 0)).symm.trans (congrArg Set.range (funext fun t => ?_))
    have key : ∀ b, T j (0, Complex.exp (Link.flip b t * Complex.I)) =
        T j (Tube.flipCLE b (0, Complex.exp (t * Complex.I))) := fun b => by
      cases b
      · rfl
      · simp [Link.flip, ← Complex.exp_conj]
    exact key _

/-- A tube of a link, with the circle parameters changed by increasing functions, is a tube of the
reparametrised link. -/
theorem exists_tube_reparam {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M n}
    (T : Tube L) {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    {ψ : Fin n → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hpos : ∀ i t, 0 < deriv (ψ i) t)
    (hper : ∀ i t, ψ i (t + 2 * Real.pi) = ψ i t + 2 * Real.pi) :
    ∃ T' : Tube (L.reparam ψ hψ hpos hper), T'.PreservesOrientation o ∧
      ∀ i t w, T' i (t, w) = T i (ψ i t, w) := by
  set Φ : Fin n → ℝ × ℂ → ℝ × ℂ := fun i p => (ψ i p.1, p.2) with hΦ
  have hΦs : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => ((hψ i).comp contDiff_fst).prodMk contDiff_snd
  have hΦd : ∀ i (p : ℝ × ℂ), HasFDerivAt (Φ i) ((deriv (ψ i) p.1 •
      ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := fun i p =>
    ((((hψ i).differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ Φ i) := fun i =>
    (T.contMDiff_self i).comp (hΦs i).contMDiff
  have hinj : ∀ i p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ Φ i) p) := fun i p => by
    rw [((T.contMDiff_self i _).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp p
      (hΦd i p).hasMFDerivAt).mfderiv]
    refine (T.mfderiv_self_injective i _).comp fun v w e => ?_
    have h1 : deriv (ψ i) p.1 * v.1 = deriv (ψ i) p.1 * w.1 := congrArg Prod.fst e
    exact Prod.ext (mul_left_cancel₀ (hpos i p.1).ne' h1) (congrArg Prod.snd e :)
  refine ⟨{
    toFun := fun i => T i ∘ Φ i
    contMDiff' := fun i => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hsm i
    periodic' := fun i t w => by
      show T i (ψ i (t + 2 * Real.pi), w) = T i (ψ i t, w)
      rw [hper]
      exact T.periodic i _ _
    mfderiv_injective' := fun i p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hinj i p
    injective' := fun i j s t w w' e => by
      obtain ⟨rfl, hw, m, hm⟩ := T.injective (show T i (ψ i s, w) = T j (ψ j t, w') from e)
      refine ⟨rfl, hw, m, ?_⟩
      have := (strictMono_of_deriv_pos (hpos i)).injective
        (show ψ i s = ψ i (t + m * (2 * Real.pi)) by
          rw [Link.add_int_mul_two_pi_of_add_two_pi (hper i)]; linarith)
      linarith
    core' := fun i t => T.core i _ }, fun i p => ?_, fun i t w => rfl⟩
  refine (hT i (Φ i p)).comp ?_ ((T.contMDiff_self i _).mdifferentiableAt (by simp))
    (hΦd i p).differentiableAt.mdifferentiableAt
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ p _ _).2 (Or.inl ⟨?_, rfl⟩)
  rw [(hΦd i p).fderiv, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, hpos i p.1]

variable {s : ℕ} {Γ : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)} {T : Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- A presentation of a plumbed knot stays one if only the component of the distinguished vertex
changes, to a component of a chained link with the same framing number. -/
theorem isKnotPresentation_of_forall_ne (h : Γ.IsKnotPresentation v₀ T o φ)
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)} {T' : Tube L'}
    (hL' : Plumbing.IsChainedLink Γ.graph L')
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (hne : ∀ i, i ≠ v₀ → ∀ x, T' i x = T i x)
    (hv : (T'.corePair v₀).sphereLinkingNumber 0 1 = (T.corePair v₀).sphereLinkingNumber 0 1) :
    Γ.IsKnotPresentation v₀ T' o φ := by
  obtain ⟨⟨-, hf⟩, -, hM, hφ⟩ := h
  refine ⟨⟨hL', fun i => ?_⟩, hT', ?_, ?_⟩
  · rcases eq_or_ne i v₀ with rfl | hi
    · rw [hv, hf]
    · rw [Tube.corePair_congr (T := T) (T' := T') (i := i) (i' := i) (hne i hi), hf]
  · have e : L'.sublink (Fin.succAboveEmb v₀) = L.sublink (Fin.succAboveEmb v₀) :=
      Link.ext fun i t => by
        rw [Link.sublink_apply, Link.sublink_apply, ← T'.core, ← T.core]
        exact hne _ (Fin.succAbove_ne v₀ i) _
    rw [e, hM]
  · have := hφ.of_equiv (T'.sublink (Fin.succAboveEmb v₀)) (Equiv.refl _) fun i x =>
      hne _ (Fin.succAbove_ne v₀ i) x
    simpa using this

/-- The component of the distinguished vertex can be reversed in a presentation. -/
theorem exists_isKnotPresentation_flip (h : Γ.IsKnotPresentation v₀ T o φ) (b : Bool) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)) (T' : Tube L'),
      Γ.IsKnotPresentation v₀ T' o φ ∧ ∀ x, T' v₀ x = T v₀ (Tube.flipCLE b x) := by
  set ε : Fin (s + 1) → Bool := fun i => decide (i = v₀) && b
  have hv : ε v₀ = b := by simp [ε]
  have hT' : (T.relabel (Function.Embedding.refl _) ε).PreservesOrientation
      (Manifold.sphereOrientation 3) := fun i => by
    cases hi : ε i
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2 (h.2.1 i)
      show T i (Tube.flipCLE (ε i) p) = T i p
      rw [hi, Tube.flipCLE_false]
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2
        ((Tube.preserves_comp_halfTurn_iff T i _).2 (h.2.1 i))
      show T i (Tube.flipCLE (ε i) p) = T i (Tube.halfTurn p)
      rw [hi]
      rfl
  refine ⟨_, T.relabel (Function.Embedding.refl _) ε,
    isKnotPresentation_of_forall_ne h (isChainedLink_reorient h.1.1 ε) hT' (fun i hi x => ?_)
      (T.sphereLinkingNumber_corePair_relabel _ _ _), fun x => ?_⟩
  · rw [Tube.relabel_apply, show ε i = false by simp [ε, hi], Tube.flipCLE_false]
    rfl
  · rw [Tube.relabel_apply, hv]
    rfl

/-- The circle parameter of the component of the distinguished vertex can be changed. -/
theorem exists_isKnotPresentation_reparam (h : Γ.IsKnotPresentation v₀ T o φ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hpos : ∀ t, 0 < deriv θ t)
    (hper : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)) (T' : Tube L'),
      Γ.IsKnotPresentation v₀ T' o φ ∧ ∀ t w, T' v₀ (t, w) = T v₀ (θ t, w) := by
  classical
  set ψ : Fin (s + 1) → ℝ → ℝ := fun i => if i = v₀ then θ else id
  have hv : ψ v₀ = θ := if_pos rfl
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) ∧ (∀ t, 0 < deriv (ψ i) t) ∧
      ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + 2 * Real.pi := fun i => by
    by_cases hi : i = v₀
    · simp only [ψ, if_pos hi]
      exact ⟨hθ, hpos, hper⟩
    · simp only [ψ, if_neg hi]
      exact ⟨contDiff_id, fun t => by simp, fun t => rfl⟩
  obtain ⟨T', hT', hT'e⟩ := exists_tube_reparam T h.2.1 (fun i => (hψ i).1) (fun i => (hψ i).2.1)
    fun i => (hψ i).2.2
  refine ⟨_, T', isKnotPresentation_of_forall_ne h ?_ hT' (fun i hi x => ?_) ?_, fun t w => ?_⟩
  · obtain ⟨hG, L'', σ, hiso, hstep⟩ := h.1.1
    exact ⟨hG, L'', σ, (L.isotopic_reparam _ _ _ _).symm.trans hiso, hstep⟩
  · rw [hT'e, show ψ i = id from if_neg hi]
    rfl
  · refine (Link.IsotopicB.sphereLinkingNumber_eq (Link.isotopic_of_reparam (fun _ => θ)
      (fun _ => hθ) (fun _ => hpos) (fun _ => hper) fun j t => ?_) 0 1).symm
    change T' v₀ (t, _) = T v₀ (θ t, _)
    rw [hT'e, hv]
  · rw [hT'e, hv]

/-- Two knots of the 3-sphere with the same image differ by an increasing change of parameter and
perhaps a reversal. -/
theorem exists_reparam_of_carrier_eq
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K'.carrier = K.carrier) :
    ∃ (b : Bool) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧ ∀ t, K 0 t = K' 0 (Link.flip b (θ t)) := by
  have hrange : ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Set.range (L.coeSphere 0) = Subtype.val '' L.carrier := fun L => by
    rw [carrier_knot, ← Set.range_comp]
    rfl
  have hsm : ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ContDiff ℝ ∞ (L.coeSphere 0) := fun L => contMDiff_iff_contDiff.1 (L.coeSphere.contMDiff 0)
  have hne : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℝ),
      deriv (L.coeSphere 0) t ≠ 0 := fun L t h0 => L.coeSphere.mfderiv_ne_zero 0 t <| by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (fderiv_apply_one_eq_deriv.trans h0)
  have hinj : ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∀ s t,
      L.coeSphere 0 s = L.coeSphere 0 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun L s t e => (L.coeSphere.injective e).2
  obtain ⟨t₁, c, he, hc, hd⟩ := Link.exists_ne_zero_smul_deriv_of_range_subset (hsm K')
    (K'.coeSphere.periodic 0) (hne K') (hinj K') (hsm K) (by rw [hrange, hrange, h])
    (hne K 0)
  have key : ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, L.carrier = K.carrier →
      (∃ t, K.coeSphere 0 0 = L.coeSphere 0 t ∧
        ∃ c : ℝ, 0 < c ∧ deriv (K.coeSphere 0) 0 = c • deriv (L.coeSphere 0) t) →
      ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
        (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧ ∀ t, K 0 t = L 0 (θ t) := by
    rintro L hL ⟨t, ht⟩
    obtain ⟨θ, hθ, hpos, hper, hK⟩ := Link.exists_reparam_of_range_subset (hsm L)
      (L.coeSphere.periodic 0) (hne L) (hinj L) (hsm K) (K.coeSphere.periodic 0) (hne K) (hinj K)
      (by rw [hrange, hrange, hL]) ⟨0, t, ht⟩
    exact ⟨θ, hθ, hpos, hper, fun t => Subtype.ext (hK t)⟩
  rcases lt_or_gt_of_ne hc with hc | hc
  · obtain ⟨θ, h1, h2, h3, h4⟩ := key K'.reverse (by rw [Link.carrier_reverse, h]) ⟨-t₁, by
      rw [he]
      show _ = K'.coeSphere 0 (- -t₁)
      rw [neg_neg], -c, neg_pos.2 hc, by
      rw [Link.deriv_coeSphere_reverse, neg_neg, hd, smul_neg, neg_smul, neg_neg]⟩
    exact ⟨true, θ, h1, h2, h3, h4⟩
  · obtain ⟨θ, h1, h2, h3, h4⟩ := key K' h ⟨t₁, he, c, hc, hd⟩
    exact ⟨false, θ, h1, h2, h3, h4⟩

/-- **A presentation from a plumbing link.**  A surgery along the components of the other vertices
of a plumbing link presents the knot of the vertex `v₀`, when these components are oriented so that
neighbours have linking number `1`. -/
theorem exists_isKnotPresentation_of_isSurgeryMap (hL : Plumbing.IsPlumbingLink Γ T)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3)
      (T.sublink (Fin.succAboveEmb v₀)) 0 1 o φ) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)) (T' : Tube L'),
      Γ.IsKnotPresentation v₀ T' o φ ∧ ∀ x, T' v₀ x = T v₀ x := by
  classical
  obtain ⟨σ, hσ, hσL⟩ := exists_signs_of_isPlumbingLink hL
  set ε : Fin (s + 1) → Bool := fun i => decide (i ≠ v₀ ∧ σ i = -1)
  have hv : ε v₀ = false := by simp [ε]
  have hsign : ∀ i, i ≠ v₀ → (bif ε i then (-1 : ℤ) else 1) = σ i := fun i hi => by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (hσ i)) with h | h <;> simp [ε, hi, h]
  have hT' : (T.relabel (Function.Embedding.refl _) ε).PreservesOrientation
      (Manifold.sphereOrientation 3) := fun i => by
    cases hi : ε i
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2 (hT i)
      show T i (Tube.flipCLE (ε i) p) = T i p
      rw [hi, Tube.flipCLE_false]
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2
        ((Tube.preserves_comp_halfTurn_iff T i _).2 (hT i))
      show T i (Tube.flipCLE (ε i) p) = T i (Tube.halfTurn p)
      rw [hi]
      rfl
  refine ⟨_, T.relabel (Function.Embedding.refl _) ε, ⟨⟨isChainedLink_reorient hL.1 ε, fun i =>
    (T.sphereLinkingNumber_corePair_relabel _ _ _).trans (hL.2 i)⟩, hT', ?_, ?_⟩, fun x => ?_⟩
  · ext i j
    have h := hσL (v₀.succAbove i) (v₀.succAbove j)
    have hij : v₀.succAbove i = v₀.succAbove j ↔ i = j := Fin.succAbove_right_inj
    have hl : (((L.reorient ε).sublink (Fin.succAboveEmb v₀))).sphereLinkingNumber i j =
        σ (v₀.succAbove i) * σ (v₀.succAbove j) *
          L.sphereLinkingNumber (v₀.succAbove i) (v₀.succAbove j) := by
      rw [Link.sphereLinkingNumber_sublink, Link.sphereLinkingNumber_reorient]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hsign _ (Fin.succAbove_ne v₀ i))
        (hsign _ (Fin.succAbove_ne v₀ j))) rfl
    simp only [Link.linkingMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply,
      Plumbing.Graph.deleteVertex, Function.comp_apply, SimpleGraph.comap_adj, hij] at h ⊢
    by_cases e : i = j
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e] at h ⊢
      refine hl.trans ?_
      rw [h]
      linear_combination (σ (v₀.succAbove j) * σ (v₀.succAbove j) *
        (if Γ.graph.Adj (v₀.succAbove i) (v₀.succAbove j) then 1 else 0)) *
          hσ (v₀.succAbove i) + (if Γ.graph.Adj (v₀.succAbove i) (v₀.succAbove j) then 1 else 0) *
          hσ (v₀.succAbove j)
  · have h := (hφ.reorient fun i => ε (v₀.succAbove i)).of_equiv
      ((T.relabel (Function.Embedding.refl _) ε).sublink (Fin.succAboveEmb v₀)) (Equiv.refl _)
      fun i x => rfl
    simpa using h
  · rw [Tube.relabel_apply, hv, Tube.flipCLE_false]
    rfl

end FurtherTheory

end
