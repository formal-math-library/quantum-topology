/-
Floer's equation with a Hamiltonian term on half annuli about the points of the edges.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Neck

/-!
# Solutions with a term on necks

Let `Y` be a vector field and `κ` a function of the strip.  The maps `v` of the strip with
`(∂ₛv - ∂ₛκ Y) + J (∂ₜv - ∂ₜκ Y) = 0` are solutions of Floer's equation with a term.  A holomorphic
change of coordinates of the strip carries them to solutions, so half annuli about a point of an
edge are strips with both edges in one subset.  If `F` is the flow of `Y`, then `F (-κ) v` solves
the equation without the term.

## Main definitions

* `SeidelSmith.IsTermSolution T₀ T₁ J Y κ D v`: the solutions with a term.

## Main results

* `SeidelSmith.IsTermSolution.comp`: holomorphic changes of coordinates.
* `SeidelSmith.IsTermSolution.neck_left`: half annuli as strips.
* `SeidelSmith.IsTermSolution.isStripSolution_flow`: the solution without the term.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-! ### The coordinates of the neck -/

theorem contDiff_neckMap : ContDiff ℝ ∞ neckMap := by
  unfold neckMap
  fun_prop

/-- The coordinates of the neck are holomorphic. -/
theorem fderiv_neckMap_apply (q : ℝ × ℝ) : fderiv ℝ neckMap q (0, 1) =
    (-(fderiv ℝ neckMap q (1, 0)).2, (fderiv ℝ neckMap q (1, 0)).1) := by
  have h1 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul Real.pi).fun_neg).exp
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul Real.pi
  have h3 : HasFDerivAt neckMap _ q := (h1.fun_mul h2.sin).prodMk (h1.fun_mul h2.cos).fun_neg
  rw [h3.fderiv]
  ext <;> simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The map `v` of the part `D` of the strip solves Floer's equation for the structures `J`, with
the term given by the vector field `Y` and the function `κ`, and its edges lie in `T₀` and `T₁`. -/
structure IsTermSolution (T₀ T₁ : Set X)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (Y : ∀ x : X, TangentSpace 𝓘(ℝ, E) x) (κ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) :
    Prop where
  isOpen : IsOpen D
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ)
  contDiffOn_term : ContDiffOn ℝ ∞ κ (D ∩ Icc (0 : ℝ) 1 ×ˢ univ)
  equation : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) - fderiv ℝ κ z (1, 0) • Y (v z)) +
      J z (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1) - fderiv ℝ κ z (0, 1) • Y (v z)) = 0
  edge_zero : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → v (0, t) ∈ T₀
  edge_one : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → v (1, t) ∈ T₁

variable {T₀ T₁ T₀' T₁' : Set X}
  {J K : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {Y : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {κ : ℝ × ℝ → ℝ} {D D' : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}

/-- The Cauchy-Riemann equations rotate with the coordinates. -/
theorem rotation_add_eq_zero {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    {J : T →L[ℝ] T} (hJ : ∀ a, J (J a) = -a) {p q : T} (h : p + J q = 0) (a b : ℝ) :
    (a • p + b • q) + J (-b • p + a • q) = 0 := by
  have hp : p = -J q := eq_neg_of_add_eq_zero_left h
  have hJp : J p = q := by rw [hp, map_neg, hJ, neg_neg]
  rw [map_add, map_smul, map_smul, hJp, hp]
  module

namespace IsTermSolution

/-- Solutions on smaller parts of the strip. -/
theorem mono (h : IsTermSolution T₀ T₁ J Y κ D v) (hD' : IsOpen D')
    (hD : D' ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ D) : IsTermSolution T₀ T₁ J Y κ D' v where
  isOpen := hD'
  contMDiffOn := h.contMDiffOn.mono fun _ hz => ⟨hD hz, hz.2⟩
  contDiffOn_term := h.contDiffOn_term.mono fun _ hz => ⟨hD hz, hz.2⟩
  equation z hz := h.equation z ⟨hD ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩, hz.2⟩
  edge_zero t ht := h.edge_zero t (hD ⟨ht, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
  edge_one t ht := h.edge_one t (hD ⟨ht, ⟨zero_le_one, le_rfl⟩, mem_univ _⟩)

/-- **Holomorphic changes of coordinates** carry solutions to solutions. -/
theorem comp (h : IsTermSolution T₀ T₁ J Y κ D v)
    (hsq : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
      J z (v z) (J z (v z) a) = -a) {n : ℝ × ℝ → ℝ × ℝ} (hn : ContDiff ℝ ∞ n)
    (hcr : ∀ z, fderiv ℝ n z (0, 1) = (-(fderiv ℝ n z (1, 0)).2, (fderiv ℝ n z (1, 0)).1))
    (hD' : IsOpen D')
    (hmaps : MapsTo n (D' ∩ Icc (0 : ℝ) 1 ×ˢ univ) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hint : MapsTo n (D' ∩ Ioo (0 : ℝ) 1 ×ˢ univ) (D ∩ Ioo (0 : ℝ) 1 ×ˢ univ))
    (h₀ : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D' → v (n (0, t)) ∈ T₀')
    (h₁ : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D' → v (n (1, t)) ∈ T₁') :
    IsTermSolution T₀' T₁' (fun z => J (n z)) Y (fun z => κ (n z)) D' fun z => v (n z) where
  isOpen := hD'
  contMDiffOn := h.contMDiffOn.comp hn.contMDiff.contMDiffOn hmaps
  contDiffOn_term := h.contDiffOn_term.comp hn.contDiffOn hmaps
  equation z hz := by
    have hz' := hint hz
    have hnhds : D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ nhds (n z) :=
      Filter.inter_mem (h.isOpen.mem_nhds hz'.1) (Icc_prod_univ_mem_nhds hz'.2)
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) :=
      (h.contMDiffOn.contMDiffAt hnhds).mdifferentiableAt (by simp)
    have hκd : DifferentiableAt ℝ κ (n z) :=
      (h.contDiffOn_term.contDiffAt hnhds).differentiableAt (by simp)
    have hnd : DifferentiableAt ℝ n z := hn.differentiable (by simp) z
    have h1 (ξ : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => v (n z)) z ξ =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) (fderiv ℝ n z ξ) := by
      have := mfderiv_comp z hvd hnd.mdifferentiableAt
      rw [mfderiv_eq_fderiv] at this
      exact DFunLike.congr_fun this ξ
    have h2 (ξ : ℝ × ℝ) : fderiv ℝ (fun z => κ (n z)) z ξ = fderiv ℝ κ (n z) (fderiv ℝ n z ξ) := by
      rw [show (fun z => κ (n z)) = κ ∘ n from rfl, fderiv_comp z hκd hnd]
      rfl
    have hξ (ξ : ℝ × ℝ) :
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) ξ - fderiv ℝ κ (n z) ξ • Y (v (n z)) =
        ξ.1 • (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) (1, 0) -
            fderiv ℝ κ (n z) (1, 0) • Y (v (n z))) +
          ξ.2 • (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) (0, 1) -
            fderiv ℝ κ (n z) (0, 1) • Y (v (n z))) := by
      have h3 : ξ = ξ.1 • ((1 : ℝ), (0 : ℝ)) + ξ.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have h4 : fderiv ℝ κ (n z) ξ =
          ξ.1 * fderiv ℝ κ (n z) (1, 0) + ξ.2 * fderiv ℝ κ (n z) (0, 1) := by
        conv_lhs => rw [h3, map_add, map_smul, map_smul]
        rfl
      have h5 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) ξ =
          ξ.1 • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) (1, 0) +
            ξ.2 • mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (n z) (0, 1) := by
        conv_lhs => rw [h3]
        exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
      rw [h4, h5]
      module
    rw [h1, h1, h2, h2, hcr, hξ (fderiv ℝ n z (1, 0)),
      hξ (-(fderiv ℝ n z (1, 0)).2, (fderiv ℝ n z (1, 0)).1)]
    exact rotation_add_eq_zero (hsq _ hz') (h.equation _ hz') _ _
  edge_zero := h₀
  edge_one := h₁

/-- **Half annuli about the point `0` of the strip** are strips with both edges in one subset. -/
theorem neck_left (h : IsTermSolution T₀ T₁ J Y κ D v)
    (hsq : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
      J z (v z) (J z (v z) a) = -a) {r : ℝ} (hr : 0 < r) :
    IsTermSolution T₀ T₀ (fun z => J (r • neckMap z)) Y (fun z => κ (r • neckMap z))
      {z | r • neckMap z ∈ D ∧ r * Real.exp (-(Real.pi * z.2)) < 1}
      fun z => v (r • neckMap z) := by
  have hn : ContDiff ℝ ∞ fun z => r • neckMap z := contDiff_neckMap.const_smul r
  have hfst (z : ℝ × ℝ) : (r • neckMap z).1 =
      r * Real.exp (-(Real.pi * z.2)) * Real.sin (Real.pi * z.1) := by simp [neckMap, mul_assoc]
  have hpos (z : ℝ × ℝ) : 0 < r * Real.exp (-(Real.pi * z.2)) := by positivity
  have hedge (s : ℝ) (hs : Real.sin (Real.pi * s) = 0) (t : ℝ)
      (ht : r • neckMap (s, t) ∈ D) : v (r • neckMap (s, t)) ∈ T₀ := by
    have h1 : r • neckMap (s, t) = (0, (r • neckMap (s, t)).2) :=
      Prod.ext (by rw [hfst, hs, mul_zero]) rfl
    rw [h1] at ht ⊢
    exact h.edge_zero _ ht
  refine h.comp hsq hn (fun z => ?_) ?_ (fun z hz => ⟨hz.1.1, ?_, mem_univ _⟩)
    (fun z hz => ⟨hz.1.1, ?_, mem_univ _⟩) (fun t ht => hedge 0 (by simp) t ht.1)
    fun t ht => hedge 1 (by simp) t ht.1
  · rw [fderiv_fun_const_smul (contDiff_neckMap.differentiable (by simp) z), smul_apply, smul_apply,
      fderiv_neckMap_apply]
    simp
  · exact (h.isOpen.preimage hn.continuous).inter (isOpen_lt
      (f := fun z : ℝ × ℝ => r * Real.exp (-(Real.pi * z.2))) (by fun_prop) continuous_const)
  · rw [hfst]
    have h1 : 0 ≤ Real.sin (Real.pi * z.1) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_nonneg hz.2.1.1) (mul_le_of_le_one_right Real.pi_nonneg hz.2.1.2)
    exact ⟨mul_nonneg (hpos z).le h1, mul_le_one₀ hz.1.2.le h1 (Real.sin_le_one _)⟩
  · rw [hfst]
    have h1 : 0 < Real.sin (Real.pi * z.1) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hz.2.1.1) (mul_lt_of_lt_one_right Real.pi_pos hz.2.1.2)
    exact ⟨mul_pos (hpos z) h1,
      (mul_le_of_le_one_right (hpos z).le (Real.sin_le_one _)).trans_lt hz.1.2⟩

end IsTermSolution

/-- The derivative of a map moved by a flow, for times that depend on the point. -/
theorem mfderiv_flow_apply {F : ℝ → X → X}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry F))
    (hY : ∀ a x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun b => F b x) a (1 : ℝ) = Y (F a x)) {w : ℝ × ℝ → X}
    {z : ℝ × ℝ} (hκ : DifferentiableAt ℝ κ z) (hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z)
    (ξ : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => F (κ z) (w z)) z ξ =
      fderiv ℝ κ z ξ • Y (F (κ z) (w z)) +
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (κ z)) (w z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z ξ) := by
  have hFd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Function.uncurry F) (κ z, w z) :=
    (hF _).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp z hFd (hκ.mdifferentiableAt.prodMk hw)
  rw [mfderiv_prodMk hκ.mdifferentiableAt hw, mfderiv_eq_fderiv] at h1
  refine (DFunLike.congr_fun h1 ξ).trans ((mfderiv_prod_eq_add_apply hFd).trans ?_)
  refine congrArg₂ _ ?_ rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun b => F b (w z)) (κ z) (fderiv ℝ κ z ξ • (1 : ℝ)) =
      fderiv ℝ κ z ξ • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun b => F b (w z)) (κ z) (1 : ℝ) :=
    map_smul _ _ _
  rw [hY (κ z) (w z), smul_eq_mul, mul_one] at h2
  exact h2

/-- **The solution without the term.**  The flow `F` of the vector field, at the times `-κ`, carries
the solution to a solution without the term, for the structures that the flow carries back. -/
theorem IsTermSolution.isStripSolution_flow [IsManifold 𝓘(ℝ, E) ∞ X]
    (h : IsTermSolution T₀ T₁ J Y κ D v) {F : ℝ → X → X}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry F))
    (hinv : ∀ a x, F a (F (-a) x) = x)
    (hY : ∀ a x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun b => F b x) a (1 : ℝ) = Y (F a x))
    (hK : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x),
      J z (F (κ z) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (κ z)) x a) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (κ z)) x (K z x a))
    (h₀ : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → F (-κ (0, t)) (v (0, t)) ∈ T₀')
    (h₁ : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → F (-κ (1, t)) (v (1, t)) ∈ T₁') :
    IsStripSolution T₀' T₁' K D fun z => F (-κ z) (v z) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z => F (-κ z) (v z))
      (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :=
    hF.comp_contMDiffOn (h.contDiffOn_term.neg.contMDiffOn.prodMk h.contMDiffOn)
  refine ⟨h.isOpen, hsm, fun z hz => ?_, h₀, h₁⟩
  have hz' : D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ nhds z :=
    Filter.inter_mem (h.isOpen.mem_nhds hz.1) (Icc_prod_univ_mem_nhds hz.2)
  have hκd : DifferentiableAt ℝ κ z := (h.contDiffOn_term.contDiffAt hz').differentiableAt (by simp)
  have hwd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => F (-κ z) (v z)) z :=
    (hsm.contMDiffAt hz').mdifferentiableAt (by simp)
  have heq := h.equation z hz
  have hc (c : ℝ) (x : X) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F c) x :=
    (hF.comp (contMDiff_const.prodMk contMDiff_id) x).mdifferentiableAt (by simp)
  suffices key : ∀ w : ℝ × ℝ → X, v = (fun z => F (κ z) (w z)) →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z →
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z (1, 0) +
          K z (w z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z (0, 1)) = 0 from
    key _ (funext fun z => (hinv _ _).symm) hwd
  intro w hvw hw
  subst hvw
  rw [mfderiv_flow_apply hF hY hκd hw, mfderiv_flow_apply hF hY hκd hw, add_sub_cancel_left,
    add_sub_cancel_left, hK z hz, ← map_add] at heq
  have hid := mfderiv_comp (w z) (hc (-κ z) _) (hc (κ z) (w z))
  have hid' : F (-κ z) ∘ F (κ z) = id := funext fun x => by simpa using hinv (-κ z) x
  rw [hid', mfderiv_id] at hid
  have := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-κ z)) (F (κ z) (w z))) heq
  rw [map_zero] at this
  exact (DFunLike.congr_fun hid _).trans this

end SeidelSmith
