/-
The Jacobian criterion for projective hypersurfaces.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.Lemmas.FurtherTheory.Grassmannian.Hypersurface
import Canon.Lemmas.Grassmannian.NonsingularPair
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The Jacobian criterion

A projective hypersurface is nonsingular when the gradient of its equation does not vanish at any
of its points.  In the other direction, a variety is singular at a point at which the limits of its
secants span all directions, unless it contains a neighbourhood of the point.  This detects nodes
and cusps.

## Main results

* `FurtherTheory.isNonsingularPair_hypersurface`.
* `FurtherTheory.not_isNonsingularPair_of_secants`.
-/

open Module MvPolynomial Module.Grassmannian Filter Topology

namespace FurtherTheory

variable {n : ℕ}

/-- The differential of a polynomial has its partial derivatives as coefficients. -/
theorem exists_hasFDerivAt_eval (F : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    ∃ D : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => eval y F) D x ∧
      ∀ j, D (Pi.single j 1) = eval x (pderiv j F) := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const c x, fun j => by simp⟩
  | add p q hp hq =>
    obtain ⟨D, hD, hDj⟩ := hp
    obtain ⟨E, hE, hEj⟩ := hq
    exact ⟨D + E, by simp only [map_add]; exact hD.fun_add hE, fun j => by simp [hDj, hEj]⟩
  | mul_X p i hp =>
    obtain ⟨D, hD, hDj⟩ := hp
    have hX : HasFDerivAt (fun y : Fin n → ℂ => y i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
    refine ⟨_, by simp only [map_mul, eval_X]; exact hD.fun_mul hX, fun j => ?_⟩
    rcases eq_or_ne i j with rfl | h <;> simp [pderiv_X, *, mul_comm]

theorem contDiff_eval (F : MvPolynomial (Fin n) ℂ) : ContDiff ℂ 1 fun y => eval y F := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (contDiff_apply ℂ ℂ i)

theorem homogeneousCoord_rowForm (A : Fin 1 → Fin n → ℂ) : homogeneousCoord (rowForm A) = A 0 :=
  funext fun j => by simp [homogeneousCoord, rowForm, Pi.single_apply]

/-- The coframes of the points of a hypersurface are the non-zero vectors at which its equation
vanishes. -/
theorem mem_coframeSpace_hypersurface_iff {F : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (A : Fin 1 ⊕ Fin 0 → Fin n → ℂ) :
    A ∈ coframeSpace (hypersurface F) ↔ A (Sum.inl 0) ≠ 0 ∧ eval (A (Sum.inl 0)) F = 0 := by
  have hrow : homogeneousCoord (rowForm (A ∘ Sum.inl)) = A (Sum.inl 0) :=
    homogeneousCoord_rowForm _
  constructor
  · rintro ⟨W, hW, h₁, -⟩
    refine ⟨fun h0 => ?_, hrow ▸ hW _ h₁⟩
    refine h₁.linearIndependent.ne_zero 0 ?_
    simp [rowForm, h0]
  · rintro ⟨h0, h⟩
    have key : ∀ {c : ℕ} (f : Fin c → Fin n → ℂ), LinearIndependent ℂ (rowForm f) →
        ∃ W : Grassmannian ℂ (Fin n → ℂ) c, W.IsCoframe (rowForm f) := fun f hf => by
      rw [rowForm_eq_rowForms] at hf ⊢
      exact exists_isCoframe_rowForms hf
    obtain ⟨W, hW⟩ := key (A ∘ Sum.inl) (linearIndependent_unique_iff.2 fun hz => h0 (by
      rw [← hrow]
      exact funext fun j => LinearMap.congr_fun hz (Pi.single j 1)))
    obtain ⟨W', hW'⟩ := key (A ∘ Sum.inr) linearIndependent_empty_type
    exact ⟨(W, W'), (mem_hypersurface_iff hF hW).2 (hrow.symm ▸ h), hW, hW'⟩

/-- **The Jacobian criterion**: a projective hypersurface is nonsingular when the gradient of its
equation vanishes at none of its points. -/
theorem isNonsingularPair_hypersurface {F : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d)
    (h : ∀ x : Fin n → ℂ, x ≠ 0 → eval x F = 0 → ∃ j, eval x (pderiv j F) ≠ 0) :
    IsNonsingularPair (hypersurface F) := by
  intro A hA
  obtain ⟨hA0, hAF⟩ := (mem_coframeSpace_hypersurface_iff hF A).1 hA
  obtain ⟨j, hj⟩ := h _ hA0 hAF
  have hrow : Continuous fun B : Fin 1 ⊕ Fin 0 → Fin n → ℂ => B (Sum.inl 0) := continuous_apply _
  refine ⟨{B | B (Sum.inl 0) ≠ 0} ∩ {B | eval (B (Sum.inl 0)) (pderiv j F) ≠ 0}, 1,
    fun B _ => eval (B (Sum.inl 0)) F, ?_, ⟨hA0, hj⟩, ?_, ?_, ?_⟩
  · exact (isOpen_ne_fun hrow continuous_const).inter
      (isOpen_ne_fun ((contDiff_eval _).continuous.comp hrow) continuous_const)
  · exact (contDiff_pi.2 fun _ => (contDiff_eval F).comp (contDiff_apply ℂ _ _)).contDiffOn
  · rintro B ⟨-, hB⟩
    obtain ⟨D, hD, hDj⟩ := exists_hasFDerivAt_eval F (B (Sum.inl 0))
    let P : (Fin 1 ⊕ Fin 0 → Fin n → ℂ) →L[ℂ] Fin n → ℂ := ContinuousLinearMap.proj (Sum.inl 0)
    have hd : HasFDerivAt (fun (B : Fin 1 ⊕ Fin 0 → Fin n → ℂ) (_ : Fin 1) =>
        eval (B (Sum.inl 0)) F) (ContinuousLinearMap.pi fun _ => D.comp P) B :=
      hasFDerivAt_pi.2 fun _ => HasFDerivAt.comp (g := fun y => eval y F) B hD P.hasFDerivAt
    rw [hd.fderiv]
    intro c
    refine ⟨fun _ => (c 0 / eval (B (Sum.inl 0)) (pderiv j F)) • Pi.single j 1, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    simp [P, hDj, div_mul_cancel₀ _ hB]
  · ext B
    rw [Set.mem_inter_iff, mem_coframeSpace_hypersurface_iff hF]
    exact ⟨fun hB => ⟨hB.2, _root_.funext fun _ => hB.1.2⟩,
      fun hB => ⟨⟨hB.1.1, congrFun hB.2 0⟩, hB.1⟩⟩

/-- A variety is singular at a point where the limits of the secants of its coframes span all
directions, unless it contains a neighbourhood of the point. -/
theorem not_isNonsingularPair_of_secants {a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : A ∈ coframeSpace S) (hS : coframeSpace S ∉ 𝓝 A)
    (hspan : Submodule.span ℂ {v | ∃ (p q : ℂ → Fin a ⊕ Fin b → Fin n → ℂ) (s : ℂ → ℂ),
      Tendsto p (𝓝[≠] 0) (𝓝 A) ∧ Tendsto q (𝓝[≠] 0) (𝓝 A) ∧
        Tendsto (fun t => s t • (p t - q t)) (𝓝[≠] 0) (𝓝 v) ∧
          ∀ᶠ t in 𝓝[≠] 0, p t ∈ coframeSpace S ∧ q t ∈ coframeSpace S} = ⊤) :
    ¬ IsNonsingularPair S := by
  intro h
  obtain ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩ := h A hA
  have hgA : HasStrictFDerivAt g (fderiv ℂ g A) A :=
    (hg.contDiffAt (hU.mem_nhds hAU)).hasStrictFDerivAt one_ne_zero
  have hzero : fderiv ℂ g A = 0 := by
    refine ContinuousLinearMap.coe_injective (LinearMap.ext_on hspan ?_)
    rintro v ⟨p, q, s, hp, hq, hv, hmem⟩
    have hgz : ∀ {p : ℂ → Fin a ⊕ Fin b → Fin n → ℂ}, Tendsto p (𝓝[≠] 0) (𝓝 A) →
        (∀ᶠ t in 𝓝[≠] 0, p t ∈ coframeSpace S) → ∀ᶠ t in 𝓝[≠] 0, g (p t) = 0 := fun hp h => by
      filter_upwards [hp (hU.mem_nhds hAU), h] with t ht ht'
      exact ((Set.ext_iff.1 hSU _).1 ⟨ht', ht⟩).2
    have ho := ((Asymptotics.isBigO_refl s _).smul_isLittleO
      (hgA.isLittleO.comp_tendsto (hp.prodMk_nhds hq))).trans_isBigO (hv.isBigO_one ℂ)
    rw [Asymptotics.isLittleO_one_iff] at ho
    refine neg_eq_zero.1 (tendsto_nhds_unique
      (((fderiv ℂ g A).continuous.tendsto v).comp hv).neg (ho.congr' ?_))
    filter_upwards [hgz hp (hmem.mono fun _ h => h.1), hgz hq (hmem.mono fun _ h => h.2)]
      with t h₁ h₂
    simp only [Function.comp_apply, h₁, h₂, sub_self, zero_sub, map_smul, smul_neg]
  have hr : Subsingleton (Fin r → ℂ) := ⟨fun x y => by
    obtain ⟨u, rfl⟩ := hsurj A hAU x
    obtain ⟨w, rfl⟩ := hsurj A hAU y
    rw [hzero]
    rfl⟩
  refine hS (Filter.mem_of_superset (hU.mem_nhds hAU) fun B hB => ?_)
  exact ((Set.ext_iff.1 hSU B).2 ⟨hB, Subsingleton.elim _ _⟩).1

/-- A projective hypersurface is singular at a point at which the limits of its secants span all
directions. -/
theorem not_isNonsingularPair_hypersurface {F : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) {x : Fin n → ℂ} (hx : x ≠ 0) (hFx : eval x F = 0) {v : Fin n → ℂ}
    (hv : ∃ᶠ t : ℂ in 𝓝 0, eval (x + t • v) F ≠ 0)
    (hspan : ∀ j, ∃ (p q : ℂ → Fin n → ℂ) (s : ℂ → ℂ), Tendsto p (𝓝[≠] 0) (𝓝 x) ∧
      Tendsto q (𝓝[≠] 0) (𝓝 x) ∧
        Tendsto (fun t => s t • (p t - q t)) (𝓝[≠] 0) (𝓝 (Pi.single j 1)) ∧
          ∀ t, eval (p t) F = 0 ∧ eval (q t) F = 0) : ¬ IsNonsingularPair (hypersurface F) := by
  -- a vector as a matrix with one row
  let L : (Fin n → ℂ) →L[ℂ] Fin 1 ⊕ Fin 0 → Fin n → ℂ :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ _
  have hL : ∀ y, y ≠ 0 → eval y F = 0 → L y ∈ coframeSpace (hypersurface F) := fun y h h' =>
    (mem_coframeSpace_hypersurface_iff hF _).2 ⟨h, h'⟩
  refine not_isNonsingularPair_of_secants (hL x hx hFx) (fun h => ?_) (eq_top_iff.2 ?_)
  · have hc : Tendsto (fun t : ℂ => L (x + t • v)) (𝓝 0) (𝓝 (L x)) := by
      have : Continuous fun t : ℂ => L (x + t • v) := by fun_prop
      simpa using this.tendsto 0
    have he : ∀ᶠ t : ℂ in 𝓝 0, L (x + t • v) ∈ coframeSpace (hypersurface F) := hc h
    exact hv (he.mono fun t ht => not_not.2 ((mem_coframeSpace_hypersurface_iff hF _).1 ht).2)
  · have hbasis : ∀ j,
    L (Pi.single j 1) ∈ Submodule.span ℂ {v | ∃ (p q : ℂ → Fin 1 ⊕ Fin 0 → Fin n → ℂ)
        (s : ℂ → ℂ), Tendsto p (𝓝[≠] 0) (𝓝 (L x)) ∧ Tendsto q (𝓝[≠] 0) (𝓝 (L x)) ∧
          Tendsto (fun t => s t • (p t - q t)) (𝓝[≠] 0) (𝓝 v) ∧ ∀ᶠ t in 𝓝[≠] 0,
            p t ∈ coframeSpace (hypersurface F) ∧ q t ∈ coframeSpace (hypersurface F)} := by
      intro j
      obtain ⟨p, q, s, hp, hq, hs, h0⟩ := hspan j
      refine Submodule.subset_span ⟨L ∘ p, L ∘ q, s, (L.continuous.tendsto x).comp hp,
        (L.continuous.tendsto x).comp hq, ?_, ?_⟩
      · refine ((L.continuous.tendsto _).comp hs).congr fun t => ?_
        simp
      · filter_upwards [hp.eventually_ne hx, hq.eventually_ne hx] with t h₁ h₂
        exact ⟨hL _ h₁ (h0 t).1, hL _ h₂ (h0 t).2⟩
    intro B _
    have hB : B = ∑ j, B (Sum.inl 0) j • L (Pi.single j 1) := by
      funext i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]
        ext k
        simp [L, Pi.single_apply]
      · exact i.elim0
    rw [hB]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hbasis j)

end FurtherTheory
