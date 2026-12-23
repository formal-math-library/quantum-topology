/-
Smooth paths of exact symplectomorphisms are Hamiltonian flows.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.AmbientHamiltonian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Liouville
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent

/-!
# Paths of exact symplectomorphisms

Let `f r` be a smooth path of diffeomorphisms of a regular fibre and `K r` a smooth path of
functions, so that `f r` changes the Liouville form `θ` by `d K r`.  Then `f r ∘ (f 0)⁻¹` is the
flow of the Hamiltonian `∂ᵣK r ∘ (f r)⁻¹ - θ(∂ᵣf r ∘ (f r)⁻¹)`.

## Main results

* `SeidelSmith.IsRegularFibre.exists_isExactHamiltonianIsotopy`: the Hamiltonian.
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The derivative of a partial derivative along the other variable. -/
theorem fderiv_fderiv_swap {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : P → V} {p : P} (hκ : ContDiffAt ℝ 2 κ p)
    (v w : P) :
    fderiv ℝ (fun q => fderiv ℝ κ q w) p v = fderiv ℝ (fun q => fderiv ℝ κ q v) p w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ κ) p :=
    (hκ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hκ.isSymmSndFDerivAt (by simp)).eq v w

/-- Cartan's formula for a path of maps that pulls the Liouville form back to differentials, up to
a constant form: the product of the velocity with a moved vector `w` is the derivative along `w` of
a function. -/
theorem im_inner_velocity {F : ℝ × E → E} {κ : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hκ : ContDiff ℝ ∞ κ) {x w : E} {c : ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, (⟪F (r, x), fderiv ℝ F (r, x) (0, w)⟫_ℂ).im / 2 - c =
      fderiv ℝ κ (r, x) (0, w)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (⟪fderiv ℝ F (r, x) (1, 0), fderiv ℝ F (r, x) (0, w)⟫_ℂ).im =
      fderiv ℝ (fun z => fderiv ℝ κ (r, z) (1, 0) -
        (⟪F (r, z), fderiv ℝ F (r, z) (1, 0)⟫_ℂ).im / 2) x w := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hF2 := (hF.of_le h2).contDiffAt (x := (r, x))
  have hκ2 := (hκ.of_le h2).contDiffAt (x := (r, x))
  have hF1 := hF.fderiv_right (m := ∞) (by simp)
  have hκ1 := hκ.fderiv_right (m := ∞) (by simp)
  have hθ : ∀ v, ContDiff ℝ ∞ fun q => (⟪F q, fderiv ℝ F q v⟫_ℂ).im / 2 := fun v =>
    (((imInner E).contDiff.comp hF).clm_apply (hF1.clm_apply contDiff_const)).div_const 2
  -- the identity `h` is differentiated in time
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) r := uniqueDiffOn_Icc zero_lt_one r hr
  have hpath : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  have h3 := (((hθ (0, w)).differentiable (by simp) (r, x)).hasFDerivAt.comp_hasDerivAt r
    hpath).sub_const c
  have hκv : ∀ v, ContDiff ℝ ∞ fun q => fderiv ℝ κ q v := fun v => hκ1.clm_apply contDiff_const
  have h4 := ((hκv (0, w)).differentiable (by simp) (r, x)).hasFDerivAt.comp_hasDerivAt r hpath
  have h5 := hu.eq_deriv _ (h3.hasDerivWithinAt.congr (fun s hs => (h s hs).symm) (h r hr).symm)
    h4.hasDerivWithinAt
  -- the partial derivatives are exchanged
  have h6 := fderiv_liouville_sub hF2 (1, 0) (0, w)
  rw [h5, fderiv_fderiv_swap hκ2] at h6
  have h7 : HasFDerivAt (fun z : E => ((r, z) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right r x
  have h8 := (((hκv (1, 0)).sub (hθ (1, 0))).differentiable (by simp) (r, x)).hasFDerivAt.comp x h7
  have h9 := congrArg (fun L : E →L[ℝ] ℝ => L w) h8.fderiv
  refine h6.symm.trans (Eq.trans ?_ h9.symm)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, fderiv_fun_sub
    ((hκv (1, 0)).differentiable (by simp) _) ((hθ (1, 0)).differentiable (by simp) _)]
  rfl

omit [InnerProductSpace ℂ E] in
/-- The derivative of a map with the first variable fixed. -/
theorem fderiv_section [NormedSpace ℝ E] {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : P × E → V} {r : P} {x : E}
    (hF : DifferentiableAt ℝ F (r, x)) (w : E) :
    fderiv ℝ (fun z => F (r, z)) x w = fderiv ℝ F (r, x) (0, w) :=
  congrArg (fun L : E →L[ℝ] V => L w)
    (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right r x)).fderiv

variable [FiniteDimensional ℂ E] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : E → W} {Y : Set E}

/-- **Paths of exact symplectomorphisms are Hamiltonian.**  A smooth path `f r` of diffeomorphisms
of a regular fibre that changes the Liouville form by the differentials of a smooth path of
functions is, up to its start, the flow of a Hamiltonian. -/
theorem IsRegularFibre.exists_isExactHamiltonianIsotopy (h : IsRegularFibre G Y) {f g : ℝ → E → E}
    {K : ℝ → E → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Y))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Y)) (hK : ContDiffOn ℝ ∞ (uncurry K) (univ ×ˢ Y))
    (hfY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f r) Y Y) (hgY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (g r) Y Y)
    (hinv : ∀ r ∈ Icc (0 : ℝ) 1, InvOn (g r) (f r) Y Y)
    (hθ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, ∀ v ∈ tangent Y y,
      liouvilleForm (f r y) (fderivWithin ℝ (f r) Y y v) - liouvilleForm y v =
        fderivWithin ℝ (K r) Y y v) :
    ∃ H, IsExactHamiltonianIsotopy Y H fun r y => f r (g 0 y) := by
  obtain ⟨F, hF, hFf⟩ := h.exists_extension hf
  obtain ⟨Γ, hΓ, hΓg⟩ := h.exists_extension hg
  obtain ⟨κ, hκ, hκK⟩ := h.exists_extension hK
  have hF1 := hF.fderiv_right (m := ∞) (by simp)
  have hκ1 := hκ.fderiv_right (m := ∞) (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the Hamiltonian
  have hΓ' : ContDiff ℝ ∞ fun q : ℝ × E => (q.1, Γ q) := contDiff_fst.prodMk hΓ
  let H : ℝ → E → ℝ := fun r z => fderiv ℝ κ (r, Γ (r, z)) (1, 0) -
    (⟪z, fderiv ℝ F (r, Γ (r, z)) (1, 0)⟫_ℂ).im / 2
  have hH : ContDiff ℝ ∞ (uncurry H) :=
    ((hκ1.comp hΓ').clm_apply contDiff_const).sub ((((imInner E).contDiff.comp
      contDiff_snd).clm_apply ((hF1.comp hΓ').clm_apply contDiff_const)).div_const 2)
  refine ⟨H, .of_contDiff h.isSymplecticSubmanifold hH (fun y hy => (hinv 0 h0).2 hy)
    (fun r hr => ?_) fun y hy r hr => ?_⟩
  · exact ((hinv r hr).bijOn (hfY r hr) (hgY r hr)).comp
      ((hinv 0 h0).symm.bijOn (hgY 0 h0) (hfY 0 h0))
  set x := g 0 y with hx
  have hxY : x ∈ Y := hgY 0 h0 hy
  have hzY : f r x ∈ Y := hfY r hr hxY
  have hFd : ∀ q, DifferentiableAt ℝ F q := hF.differentiable (by simp)
  have hΓd : ∀ q, DifferentiableAt ℝ Γ q := hΓ.differentiable (by simp)
  have hpath : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  have hvel : HasDerivWithinAt (fun s => f s x) (fderiv ℝ F (r, x) (1, 0)) (Icc 0 1) r :=
    ((hFd (r, x)).hasFDerivAt.comp_hasDerivAt r hpath).hasDerivWithinAt.congr
      (fun s _ => (hFf s x hxY).symm) (hFf r x hxY).symm
  refine ⟨fderiv ℝ F (r, x) (1, 0), (h.mem_tangent_iff hzY).2
    (h.fderiv_velocity hr hvel fun s hs => hfY s hs hxY), hvel, fun w' hw' => ?_⟩
  rw [h.mem_tangent_iff hzY] at hw'
  -- the vector that is moved to `w'`
  set z := f r x with hz
  have hΓz : Γ (r, z) = x := (hΓg r z hzY).trans ((hinv r hr).1 hxY)
  have hΓr : DifferentiableAt ℝ (fun z => Γ (r, z)) z := (hΓd (r, z)).comp z (by fun_prop)
  set w := fderiv ℝ (fun z => Γ (r, z)) z w' with hw
  have hFr : ∀ x, DifferentiableAt ℝ (fun x => F (r, x)) x := fun x =>
    (hFd (r, x)).comp x (by fun_prop)
  have hwT : fderiv ℂ G x w = 0 := by
    rw [← hΓz]
    refine h.fderiv_map_eq_zero h hΓr ?_ hzY hw'
    filter_upwards [self_mem_nhdsWithin] with z' hz'
    rw [hΓg r z' hz']
    exact hgY r hr hz'
  have hFw : fderiv ℝ F (r, x) (0, w) = w' := by
    have h1 := h.fderiv_apply_congr (F := fun z => F (r, Γ (r, z))) (F' := id) (y := z) (v := w')
      ((hFr _).comp z hΓr) differentiableAt_id ?_ hzY hw'
    · rw [fderiv_id, ContinuousLinearMap.id_apply] at h1
      rw [← fderiv_section (hFd _), ← h1, ← hΓz]
      exact (congrArg (fun L : E →L[ℝ] E => L w')
        (fderiv_comp (g := fun x => F (r, x)) z (hFr _) hΓr)).symm
    · filter_upwards [self_mem_nhdsWithin] with z' hz'
      have h1 : Γ (r, z') = g r z' := hΓg r z' hz'
      rw [h1, hFf r _ (hgY r hr hz')]
      exact (hinv r hr).2 hz'
  have hθx : ∀ s ∈ Icc (0 : ℝ) 1, (⟪F (s, x), fderiv ℝ F (s, x) (0, w)⟫_ℂ).im / 2 -
      (⟪x, w⟫_ℂ).im / 2 = fderiv ℝ κ (s, x) (0, w) := fun s hs => by
    have h1 := hθ s hs x hxY w ((h.mem_tangent_iff hxY).2 hwT)
    rw [h.fderivWithin_apply (f := f s) (F := fun x => F (s, x)) ((hFd (s, x)).comp x (by fun_prop))
        (eventually_nhdsWithin_of_forall fun z hz => hFf s z hz) hxY hwT,
      h.fderivWithin_apply (f := K s) (F := fun x => κ (s, x))
        ((hκ.differentiable (by simp) (s, x)).comp x (by fun_prop))
        (eventually_nhdsWithin_of_forall fun z hz => hκK s z hz) hxY hwT,
      fderiv_section (hFd _), fderiv_section (hκ.differentiable (by simp) _)] at h1
    rw [hFf s x hxY]
    exact h1
  have hV := im_inner_velocity hF hκ hθx hr
  rw [hFw] at hV
  -- the Hamiltonian at the moved points
  have hψ : ContDiff ℝ ∞ fun x' => fderiv ℝ κ (r, x') (1, 0) -
      (⟪F (r, x'), fderiv ℝ F (r, x') (1, 0)⟫_ℂ).im / 2 := by
    have h1 : ContDiff ℝ ∞ fun x' : E => (r, x') := contDiff_prodMk_right r
    exact ((hκ1.comp h1).clm_apply contDiff_const).sub ((((imInner E).contDiff.comp
      (hF.comp h1)).clm_apply ((hF1.comp h1).clm_apply contDiff_const)).div_const 2)
  have hψd := hψ.differentiable (by simp)
  have h1 := h.fderiv_apply_congr (F := H r) (y := z) (v := w')
    ((hH.comp (contDiff_prodMk_right r)).differentiable (by simp) z)
    ((hψd _).comp z hΓr) ?_ hzY hw'
  · refine hV.trans (Eq.trans ?_ h1.symm)
    rw [fderiv_comp z (hψd _) hΓr, hΓz]
    rfl
  · filter_upwards [self_mem_nhdsWithin] with z' hz'
    have h2 : F (r, Γ (r, z')) = z' := by
      have h3 : Γ (r, z') = g r z' := hΓg r z' hz'
      rw [h3, hFf r _ (hgY r hr hz')]
      exact (hinv r hr).2 hz'
    simp only [H, comp_apply, h2]

end SeidelSmith
