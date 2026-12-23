/-
The bounds on the change between chart families along two rectangles with shifted ends.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndShift
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Transition

/-!
# The change to a chart family along a shifted rectangle is bounded

In each end of a strip a chart family along a rectangle, and one along another rectangle read at
the points of a shift of the ends, depend on a point through two abscissas only, whose derivatives
are bounded by the weight.  So along a section that tends to zero in the ends the derivative along
the fibre of the change, and smooth functions of it, have bounded derivatives.

## Main results

* `FloerTheory.RectangleSigns.exists_bound_pairEnd`: the bounds in one end.
* `FloerTheory.RectangleSigns.exists_bound_shiftChange`: the bounds along a section.
-/

open Set Filter Metric ContinuousLinearMap HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → F} {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ}

/-- The change along a smooth map of the base is smooth on an open set. -/
theorem contDiffOn_changeAlong (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hφ : ContDiffOn ℝ ∞ (fun q => φ (turnField Φ Ψ' q)) (turnDomain Φ V W')) (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) :
    IsOpen (Prod.fst ⁻¹' O ∩
        (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2)) ⁻¹' turnDomain Φ V W') ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => φ (turnField Φ Ψ' ((q.1, g q.1), q.2)))
        (Prod.fst ⁻¹' O ∩
          (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2)) ⁻¹' turnDomain Φ V W') := by
  have hs : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2))
      (Prod.fst ⁻¹' O) :=
    (contDiff_fst.contDiffOn.prodMk (hg.comp contDiff_fst.contDiffOn fun _ hq => hq)).prodMk
      contDiff_snd.contDiffOn
  exact ⟨hs.continuousOn.isOpen_inter_preimage (hO.preimage continuous_fst)
    (contDiffOn_pairChange hf hf').1, hφ.comp (hs.mono inter_subset_left) fun _ hq => hq.2⟩

/-- **The bounds in one end.**  Where the two families may be moved along curves over two
abscissas, and their zero sections agree on the curves, a smooth function of the derivative along
the fibre of the change has bounded derivatives near the zero section, along the strip after
multiplication by the scale. -/
theorem exists_bound_pairEnd (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hφ : ContDiffOn ℝ ∞ (fun q => φ (turnField Φ Ψ' q)) (turnDomain Φ V W')) (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) {C : Finset ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDO : D ⊆ O)
    {θ θ' : ℝ × ℝ → ℝ} {γ γ' : ℝ → ℝ × ℝ} (hγ : ∀ σ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ σ)
    (hγ' : ∀ σ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ' σ)
    (h0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (γ τ, (0 : Fin d → ℂ)) ∈ V ∧
      (γ' σ, (0 : Fin d → ℂ)) ∈ V' ∧ Φ' (γ' σ, 0) = Φ (γ τ, 0))
    {K : ℝ}
    (hθ : ∀ x ∈ D, DifferentiableAt ℝ θ x ∧ θ x ∈ Icc (0 : ℝ) 1 ∧
      Punctured.scale C x * ‖fderiv ℝ θ x‖ ≤ K)
    (hθ' : ∀ x ∈ D, DifferentiableAt ℝ θ' x ∧ θ' x ∈ Icc (0 : ℝ) 1 ∧
      Punctured.scale C x * ‖fderiv ℝ θ' x‖ ≤ K)
    (hmove : ∀ x ∈ D, ∀ w : Fin d → ℂ,
      ((g x, w) ∈ V → (γ (θ x), w) ∈ V ∧ Φ (g x, w) = Φ (γ (θ x), w)) ∧
      ((x, w) ∈ V' → (γ' (θ' x), w) ∈ V' ∧ Φ' (x, w) = Φ' (γ' (θ' x), w))) :
    ∃ r > 0, ∃ B : ℝ, ∀ x ∈ D, ∀ v : Fin d → ℂ, ‖v‖ ≤ r → ((x, g x), v) ∈ turnDomain Φ V W' →
      let G := fun q : (ℝ × ℝ) × (Fin d → ℂ) => φ (turnField Φ Ψ' ((q.1, g q.1), q.2))
      ‖G (x, v)‖ ≤ B ∧ ‖(fderiv ℝ G (x, v)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale C x * ‖(fderiv ℝ G (x, v)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  obtain ⟨hU, hτ, -⟩ := contDiffOn_pairChange hf hf'
  obtain ⟨hP, hGs⟩ := contDiffOn_changeAlong hf hf' hφ hO hg
  set G := fun q : (ℝ × ℝ) × (Fin d → ℂ) => φ (turnField Φ Ψ' ((q.1, g q.1), q.2)) with hG
  set H := fun q => φ (turnField Φ Ψ' q)
  set c := fun σ : ℝ × ℝ => (γ' σ.1, γ σ.2)
  obtain ⟨r, hr, B, hB⟩ := exists_bound_abscissae (K := K) hU hφ (c := c)
    (fun σ hσ => ((hγ' _ hσ.1).comp σ contDiff_fst.contDiffAt).prodMk
      ((hγ _ hσ.2).comp σ contDiff_snd.contDiffAt))
    (fun σ hσ => by
      obtain ⟨hV, hV', he⟩ := h0 σ.1 hσ.1 σ.2 hσ.2
      obtain ⟨hW, -⟩ := hf'.left_inv _ hV'
      rw [he] at hW
      exact ⟨hV, hW⟩)
  refine ⟨r, hr, B, fun x hx v hv hm => ?_⟩
  have hmem : (x, v) ∈ Prod.fst ⁻¹' O ∩
      (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2)) ⁻¹' turnDomain Φ V W' := ⟨hDO hx, hm⟩
  -- the change depends on the two abscissas only
  have hstatic : ∀ y ∈ D, ∀ w, ((y, g y), w) ∈ turnDomain Φ V W' →
      (c (θ' y, θ y), w) ∈ turnDomain Φ V W' ∧
        turnTransition Φ Ψ' (c (θ' y, θ y), w) = turnTransition Φ Ψ' ((y, g y), w) := by
    intro y hy w hw
    obtain ⟨hV, hΦ⟩ := (hmove y hy w).1 hw.1
    obtain ⟨hV₀, he⟩ := hf'.right_inv _ hw.2
    obtain ⟨hV', hΦ'⟩ := (hmove y hy _).2 hV₀
    obtain ⟨hW, hΨ⟩ := hf'.left_inv _ hV'
    have hv : Φ' (γ' (θ' y), Ψ' (y, Φ (g y, w))) = Φ (γ (θ y), w) := hΦ'.symm.trans (he.trans hΦ)
    rw [hv] at hW hΨ
    exact ⟨⟨hV, hW⟩, hΨ⟩
  have heq : ∀ y ∈ D, ∀ w, ((y, g y), w) ∈ turnDomain Φ V W' →
      G (y, w) = H (c (θ' y, θ y), w) := by
    intro y hy w hw
    refine congrArg φ (((hasFDerivAt_pairChange hf hf' hw).congr_of_eventuallyEq ?_).unique
      (hasFDerivAt_pairChange hf hf' (hstatic y hy w hw).1))
    filter_upwards [(hU.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds
      (x := w) hw] with z hz using (hstatic y hy z hz).2
  obtain ⟨hσ0, -, -⟩ := Punctured.scale_spec ({0} : Finset ℝ) x
  obtain ⟨hC0, -, -⟩ := Punctured.scale_spec C x
  set s := Punctured.scale C x / Punctured.scale {0} x
  obtain ⟨hd, hI, hK⟩ := hθ x hx
  obtain ⟨hd', hI', hK'⟩ := hθ' x hx
  set Θ := fun y => (θ' y, θ y)
  have hΘ : HasFDerivAt Θ ((fderiv ℝ θ' x).prod (fderiv ℝ θ x)) x :=
    hd'.hasFDerivAt.prodMk hd.hasFDerivAt
  set a : ℝ × ℝ → ℝ × ℝ := fun y => x + s • (y - x)
  have ha : HasFDerivAt a (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
    (((hasFDerivAt_id x).sub_const x).const_smul s).const_add x
  have hax : a x = x := by simp [a]
  have hΘa : HasFDerivAt (Θ ∘ a) (s • (fderiv ℝ θ' x).prod (fderiv ℝ θ x)) x := by
    have h' : HasFDerivAt Θ ((fderiv ℝ θ' x).prod (fderiv ℝ θ x)) (a x) := by
      rw [hax]
      exact hΘ
    exact (h'.comp x ha).congr_fderiv (by ext <;> simp)
  obtain ⟨hm', b₀, b₁, b₂⟩ := hB (Θ ∘ a) x v hΘa.differentiableAt
    (by rw [Function.comp_apply, hax]; exact ⟨hI', hI⟩) (by
      rw [hΘa.fderiv, norm_smul, Real.norm_of_nonneg (div_pos hC0 hσ0).le, ← mul_assoc,
        mul_div_cancel₀ _ hσ0.ne', opNorm_prod, Prod.norm_def, mul_max_of_nonneg _ _ hC0.le]
      exact max_le hK' hK) hv
  rw [Function.comp_apply, hax] at b₀ b₁ hm'
  have hHd := (hφ.contDiffAt (hU.mem_nhds hm')).differentiableAt (by simp)
  have hGd := (hGs.contDiffAt (hP.mem_nhds hmem)).differentiableAt (by simp)
  refine ⟨(congrArg norm (heq x hx v hm)).trans_le b₀, ?_, ?_⟩
  · have h₁ : HasFDerivAt (fun w => G (x, w))
        ((fderiv ℝ G (x, v)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) v :=
      hGd.hasFDerivAt.comp (g := G) v (hasFDerivAt_prodMk_right x v)
    have h₂ : HasFDerivAt (fun w => G (x, w))
        ((fderiv ℝ H (c (Θ x), v)).comp (inr ℝ _ (Fin d → ℂ))) v := by
      refine (hHd.hasFDerivAt.comp v
        (hasFDerivAt_prodMk_right (c (Θ x)) v)).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds
        (x := v) hm] with z hz using heq x hx z hz
    rwa [h₁.unique h₂]
  · have h₁ : HasFDerivAt (fun y => G (y, v))
        ((fderiv ℝ G (x, v)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))) x :=
      hGd.hasFDerivAt.comp (g := G) (f := fun y => (y, v)) x (hasFDerivAt_prodMk_left x v)
    have hev : (fun y => G (y, v)) =ᶠ[𝓝 x] fun y => H (c (Θ y), v) := by
      filter_upwards [hD.mem_nhds hx, (hP.preimage
        (Continuous.prodMk continuous_id continuous_const)).mem_nhds (x := x) hmem]
        with z hz hz' using heq z hz v hz'.2
    have h₂ := h₁.congr_of_eventuallyEq hev.symm
    have h₃ : fderiv ℝ (fun p => H (c ((Θ ∘ a) p), v)) x =
        s • (fderiv ℝ G (x, v)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
      have h' : HasFDerivAt (fun y => H (c (Θ y), v))
          ((fderiv ℝ G (x, v)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))) (a x) := by
        rw [hax]
        exact h₂
      refine ((h'.comp x ha).congr_fderiv ?_).fderiv
      ext <;> simp
    rw [h₃, norm_smul, Real.norm_of_nonneg (div_pos hC0 hσ0).le, ← mul_assoc,
      mul_div_cancel₀ _ hσ0.ne'] at b₂
    exact b₂

variable {k k₁ : ℝ} {Ta Tb Tc Te Ta' Tb' Tc' Te' : Set X} {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : X}
  {ρ ρ' R R' : ℝ} {T : ℝ × ℝ → ℝ × ℝ} {m : Fin 4}

/-- **The bounds along a section.** -/
theorem exists_bound_shiftChange (hT : IsEndShift k k₁ T m)
    (h : IsRectangleChart Ta Tb Tc Te k₁ x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    (h' : IsRectangleChart Ta' Tb' Tc' Te' k y₁ y₂ y₃ y₄ Φ' Ψ' V' W' ρ' R')
    (hv : ∀ e, ![x₁, x₂, x₃, x₄] (e + m) = ![y₁, y₂, y₃, y₄] e) (hO : IsOpen O)
    (hsub : Punctured.puncturedStrip ({0, k} : Finset ℝ) ⊆ O) (hg : ContDiffOn ℝ ∞ g O)
    (hgc : EqOn g T (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    (hφ : ContDiffOn ℝ ∞ (fun q => φ (turnField Φ Ψ' q)) (turnDomain Φ V W'))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContinuousOn ξ (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    (hgraph : ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      ((p, g p), ξ p) ∈ turnDomain Φ V W')
    (hend : ∀ ε > 0, ∃ S : ℝ, ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      (S ≤ |p.2| ∨ ∃ c ∈ ({0, k} : Finset ℝ), (holoMap (cornerMap c) p).2 ≤ -S) → ‖ξ p‖ ≤ ε) :
    ∃ B : ℝ, ∀ p ∈ interior strip,
      let G := fun q : (ℝ × ℝ) × (Fin d → ℂ) => φ (turnField Φ Ψ' ((q.1, g q.1), q.2))
      ‖G (p, ξ p)‖ ≤ B ∧ ‖(fderiv ℝ G (p, ξ p)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale ({0, k} : Finset ℝ) p *
          ‖(fderiv ℝ G (p, ξ p)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  have hfam := h.isChartFamily
  have hfam' := h'.isChartFamily
  obtain ⟨S₀, γ, hγ, hmove⟩ := exists_endCurve h
  obtain ⟨S₀', γ', hγ', hmove'⟩ := exists_endCurve h'
  obtain ⟨S₁, hS₁, hends⟩ := hT.ends (max S₀ S₀')
  obtain ⟨K, hK, hcomp⟩ := hT.abscissa
  have hgT : ∀ q ∈ interior strip, g q = T q := fun q hq =>
    hgc (Punctured.interior_strip_subset hq)
  have hintO : interior strip ⊆ O := Punctured.interior_strip_subset.trans hsub
  -- each end goes into an end
  have hbound : ∀ e : Fin 4, ∃ r > 0, ∃ B : ℝ,
      ∀ x ∈ interior strip ∩ (fun q => (endPoint k e q).2) ⁻¹' Iio (-S₁),
        ∀ v : Fin d → ℂ, ‖v‖ ≤ r → ((x, g x), v) ∈ turnDomain Φ V W' →
        let G := fun q : (ℝ × ℝ) × (Fin d → ℂ) => φ (turnField Φ Ψ' ((q.1, g q.1), q.2))
        ‖G (x, v)‖ ≤ B ∧ ‖(fderiv ℝ G (x, v)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
          Punctured.scale ({0, k} : Finset ℝ) x *
            ‖(fderiv ℝ G (x, v)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
    intro e
    refine exists_bound_pairEnd hfam hfam' hφ hO hg
      ((continuousOn_endPoint k e).snd.isOpen_inter_preimage isOpen_interior isOpen_Iio)
      (inter_subset_left.trans hintO)
      (θ := fun q => (endPoint k₁ (e + m) (T q)).1) (θ' := fun q => (endPoint k e q).1)
      (fun σ hσ => (hγ (e + m) σ hσ).1) (fun σ hσ => (hγ' e σ hσ).1) (K := max K 2)
      (fun σ hσ τ hτ => ⟨(hγ _ τ hτ).2.1, (hγ' _ σ hσ).2.1,
        (hγ' _ σ hσ).2.2.trans ((hv e).symm.trans (hγ _ τ hτ).2.2.symm)⟩)
      (fun q hq => ?_) (fun q hq => ?_) fun q hq w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨hd, hI, hb⟩ := endPoint_abscissa k₁ (e + m) (hT.mapsTo_interior hq.1)
      obtain ⟨hd', hb'⟩ := hcomp q hq.1 _ hd hb
      exact ⟨hd', hI, hb'.trans (le_max_left _ _)⟩
    · obtain ⟨hd, hI, hb⟩ := endPoint_abscissa k e hq.1
      exact ⟨hd, hI, hb.trans (le_max_right _ _)⟩
    · rw [hgT q hq.1] at hw ⊢
      exact hmove (e + m) _ (hT.mapsTo_interior hq.1)
        ((hends q hq.1 e hq.2).trans_le (neg_le_neg (le_max_left _ _))) w hw
    · exact hmove' e q hq.1
        (hq.2.out.trans_le (neg_le_neg ((le_max_right _ _).trans hS₁))) w hw
  choose r hr B hB using hbound
  -- the compact part
  obtain ⟨T', hT'⟩ := hend (Finset.univ.inf' Finset.univ_nonempty r)
    (by simpa [Finset.lt_inf'_iff] using hr)
  obtain ⟨S, hSt, hSc, hS⟩ := exists_endPoint_lt k (max S₁ T')
  obtain ⟨hP, hGs⟩ := contDiffOn_changeAlong hfam hfam' hφ hO hg
  set G := fun q : (ℝ × ℝ) × (Fin d → ℂ) => φ (turnField Φ Ψ' ((q.1, g q.1), q.2))
  have hgc' : ContinuousOn (fun p => (p, ξ p)) S := (continuousOn_id.prodMk hξ).mono hSt
  have hgm : MapsTo (fun p => (p, ξ p)) S (Prod.fst ⁻¹' O ∩
      (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2)) ⁻¹' turnDomain Φ V W') :=
    fun p hp => ⟨hsub (hSt hp), hgraph p (hSt hp)⟩
  obtain ⟨C₁, hC₁⟩ := hSc.exists_bound_of_continuousOn (hGs.continuousOn.comp hgc' hgm)
  obtain ⟨C₂, hC₂⟩ := hSc.exists_bound_of_continuousOn
    ((hGs.continuousOn_fderiv_of_isOpen hP (by simp)).comp hgc' hgm)
  refine ⟨max (Finset.univ.sup' Finset.univ_nonempty B) (max C₁ C₂), fun p hp => ?_⟩
  have hps : p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ) := Punctured.interior_strip_subset hp
  by_cases hpS : p ∈ S
  · have h₅ : ‖fderiv ℝ G (p, ξ p)‖ ≤
        max (Finset.univ.sup' Finset.univ_nonempty B) (max C₁ C₂) :=
      (hC₂ p hpS).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨(hC₁ p hpS).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_, ?_⟩
    · exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_inr_le_one ℝ (ℝ × ℝ) (Fin d → ℂ)))).trans h₅
    · refine (mul_le_of_le_one_left (opNorm_nonneg _) (Punctured.scale_spec _ p).2.1).trans ?_
      exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_inl_le_one ℝ (ℝ × ℝ) (Fin d → ℂ)))).trans h₅
  obtain ⟨e, he⟩ := hS p hp hpS
  have hsmall : ‖ξ p‖ ≤ r e := by
    refine (hT' p hps ?_).trans (Finset.inf'_le r (Finset.mem_univ e))
    have he' := he.trans_le (neg_le_neg (le_max_right S₁ T'))
    fin_cases e
    · exact Or.inl (le_abs'.2 (Or.inl he'.le))
    · exact Or.inr ⟨0, by simp, he'.le⟩
    · exact Or.inr ⟨k, by simp, he'.le⟩
    · exact Or.inl (le_abs'.2 (Or.inr (neg_le_neg_iff.1 he'.le)))
  have hBe : B e ≤ max (Finset.univ.sup' Finset.univ_nonempty B) (max C₁ C₂) :=
    (Finset.le_sup' B (Finset.mem_univ e)).trans (le_max_left _ _)
  obtain ⟨b₀, b₁, b₂⟩ := hB e p ⟨hp, he.trans_le (neg_le_neg (le_max_left _ _))⟩ (ξ p) hsmall
    (hgraph p hps)
  exact ⟨b₀.trans hBe, b₁.trans hBe, b₂.trans hBe⟩

end FloerTheory.RectangleSigns

end
