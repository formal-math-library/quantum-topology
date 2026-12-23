/-
The double of a Lie group as a quasi-Hamiltonian space for simultaneous conjugation.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Fusion

/-!
# The fused double

On `G × G`, with projections `a` and `b`, the form `(1/2) (a^*θ, b^*θ̄) + (1/2) (a⁻¹^*θ, b⁻¹^*θ̄)`
has moment map `(a b, a⁻¹ b⁻¹)` for two copies of `G`; fusing them gives a quasi-Hamiltonian
`G`-space for simultaneous conjugation, with moment map `a b a⁻¹ b⁻¹`.

## Main results

* `QuasiHamiltonian.double_fused`: the moment map condition and the non-degeneracy at one point.
* `LieGroup.extDeriv_doubleTwoForm`, `LieGroup.pullback_conj_doubleTwoForm`.
* `LieGroup.isQuasiHamiltonian_double`: the double is a quasi-Hamiltonian space.
-/

open Set Function
open scoped Manifold ContDiff

universe u

noncomputable section

namespace QuasiHamiltonian

variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {B : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ} {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- The fused double at a point: `α`, `β` are the Maurer–Cartan coordinates of the two factors,
`P`, `Q` their adjoint actions and `s` inverts `(α, β)`. -/
theorem double_fused (hs : ∀ x y, B x y = B y x) (hp : ∀ x, B x x = 0 → x = 0)
    {P Q : 𝔤 ≃ₗ[ℝ] 𝔤} (hP : ∀ x y, B (P x) (P y) = B x y) (hQ : ∀ x y, B (Q x) (Q y) = B x y)
    {α β : T →ₗ[ℝ] 𝔤} {s : 𝔤 × 𝔤 →ₗ[ℝ] T} (hα : ∀ z, α (s z) = z.1) (hβ : ∀ z, β (s z) = z.2)
    (hinj : ∀ u, α u = 0 → β u = 0 → u = 0) {σ₀ σ₁ : T →ₗ[ℝ] T →ₗ[ℝ] ℝ}
    (hf₀ : ∀ u w, σ₀ u w = 2⁻¹ * (B (α u) (Q (β w)) - B (α w) (Q (β u)) +
      (B (P (α u)) (β w) - B (P (α w)) (β u))))
    (hf₁ : ∀ u w, σ₁ u w = σ₀ u w + 2⁻¹ *
      (B (Q.symm (α u) + β u) (P.symm (Q.symm (-Q (P (α w)) - Q (β w)))) -
        B (Q.symm (α w) + β w) (P.symm (Q.symm (-Q (P (α u)) - Q (β u))))))
    {v : 𝔤 →ₗ[ℝ] T} (hvα : ∀ ξ, α (v ξ) = P.symm ξ - ξ) (hvβ : ∀ ξ, β (v ξ) = Q.symm ξ - ξ)
    {a : T →ₗ[ℝ] 𝔤} (ha : ∀ u, a u = Q (P (Q.symm (α u) + β u)) + (-Q (P (α u)) - Q (β u))) :
    (∀ ξ w, σ₁ (v ξ) w = 2⁻¹ * B ξ (a w + P (Q (P.symm (Q.symm (a w)))))) ∧
      ∀ u, (∀ w, σ₁ u w = 0) → a u = 0 → u = 0 := by
  let A₁ : 𝔤 ≃ₗ[ℝ] 𝔤 := Q.trans P
  let A₂ : 𝔤 ≃ₗ[ℝ] 𝔤 := Q.symm.trans P.symm
  let a₁ : T →ₗ[ℝ] 𝔤 := Q.symm.toLinearMap ∘ₗ α + β
  let a₂ : T →ₗ[ℝ] 𝔤 := -(Q.toLinearMap ∘ₗ P.toLinearMap ∘ₗ α) - Q.toLinearMap ∘ₗ β
  let v₁ : 𝔤 →ₗ[ℝ] T := s ∘ₗ LinearMap.prod P.symm.toLinearMap (-LinearMap.id)
  let v₂ : 𝔤 →ₗ[ℝ] T := s ∘ₗ LinearMap.prod (-LinearMap.id) Q.symm.toLinearMap
  have ha₁ : ∀ u, a₁ u = Q.symm (α u) + β u := fun u => rfl
  have ha₂ : ∀ u, a₂ u = -Q (P (α u)) - Q (β u) := fun u => rfl
  have hv₁ : ∀ ξ, α (v₁ ξ) = P.symm ξ ∧ β (v₁ ξ) = -ξ := fun ξ => ⟨hα _, hβ _⟩
  have hv₂ : ∀ η, α (v₂ η) = -η ∧ β (v₂ η) = Q.symm η := fun η => ⟨hα _, hβ _⟩
  have hA₁ : ∀ x y, B (A₁ x) (A₁ y) = B x y := fun x y => (hP _ _).trans (hQ x y)
  have hA₂ : ∀ x y, B (A₂ x) (A₂ y) = B x y := fun x y => by
    show B (P.symm (Q.symm x)) (P.symm (Q.symm y)) = _
    rw [← hP, P.apply_symm_apply, P.apply_symm_apply, ← hQ, Q.apply_symm_apply,
      Q.apply_symm_apply]
  have hm₁ : ∀ ξ w, σ₀ (v₁ ξ) w = 2⁻¹ * B ξ (a₁ w + A₁ (a₁ w)) := fun ξ w => by
    rw [hf₀, (hv₁ ξ).1, (hv₁ ξ).2]
    exact double_moment_fst hs hP hQ ξ (α w) (β w)
  have hm₂ : ∀ η w, σ₀ (v₂ η) w = 2⁻¹ * B η (a₂ w + A₂ (a₂ w)) := fun η w => by
    rw [hf₀, (hv₂ η).1, (hv₂ η).2]
    exact double_moment_snd hs hP hQ η (α w) (β w)
  have h₁₁ : ∀ ξ, a₁ (v₁ ξ) = A₁.symm ξ - ξ := fun ξ => by
    rw [ha₁, (hv₁ ξ).1, (hv₁ ξ).2, ← sub_eq_add_neg]
    rfl
  have h₁₂ : ∀ η, a₁ (v₂ η) = 0 := fun η => by
    rw [ha₁, (hv₂ η).1, (hv₂ η).2, map_neg, neg_add_cancel]
  have h₂₁ : ∀ ξ, a₂ (v₁ ξ) = 0 := fun ξ => by
    rw [ha₂, (hv₁ ξ).1, (hv₁ ξ).2, P.apply_symm_apply, map_neg, sub_neg_eq_add, neg_add_cancel]
  have h₂₂ : ∀ η, a₂ (v₂ η) = A₂.symm η - η := fun η => by
    rw [ha₂, (hv₂ η).1, (hv₂ η).2, map_neg, map_neg, neg_neg, Q.apply_symm_apply]
    rfl
  have hsum : ∀ ξ, v ξ = v₁ ξ + v₂ ξ := fun ξ => sub_eq_zero.1 <| hinj _
    (by rw [map_sub, map_add, hvα, (hv₁ ξ).1, (hv₂ ξ).1]; abel)
    (by rw [map_sub, map_add, hvβ, (hv₁ ξ).2, (hv₂ ξ).2]; abel)
  have ha' : ∀ u, a u = A₂.symm (a₁ u) + a₂ u := fun u => ha u
  have hf' : ∀ u w, σ₁ u w = σ₀ u w +
      2⁻¹ * (B (a₁ u) (A₂ (a₂ w)) - B (a₁ w) (A₂ (a₂ u))) := hf₁
  refine ⟨fun ξ w => ?_, fun u hu hau => ?_⟩
  · rw [hsum, ha']
    exact fusion_moment hs hA₁ hA₂ hm₁ hm₂ h₁₁ h₁₂ h₂₁ h₂₂ hf' ξ w
  refine fusion_disjoint (A₃ := LinearEquiv.refl ℝ 𝔤) (a₃ := 0) (v₃ := 0) hs hp hA₁ hA₂
    (fun u => by rw [hf₀]; ring) hm₁ hm₂ h₁₁ h₁₂ h₂₁ h₂₂ (fun _ => rfl) (fun _ => rfl)
    (fun η => (sub_self η).symm) (fun u hu => ?_) hf' hu ((ha' u).symm.trans hau) rfl
  have e₁ : Q (β u) + P.symm (β u) = 0 := by
    refine hp _ ?_
    have h := hu (s (Q (β u) + P.symm (β u), 0))
    rw [hf₀, hα, hβ] at h
    simp only [map_zero, zero_sub, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
    rw [map_add (B _)]
    linarith [isometry_apply_left hP (Q (β u) + P.symm (β u)) (β u)]
  have e₂ : Q.symm (α u) + P (α u) = 0 := by
    refine hp _ ?_
    have h := hu (s (0, Q.symm (α u) + P (α u)))
    rw [hf₀, hα, hβ] at h
    simp only [map_zero, LinearMap.zero_apply, sub_zero, mul_eq_zero, inv_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at h
    rw [map_add B, LinearMap.add_apply]
    linarith [isometry_apply_right hQ (α u) (Q.symm (α u) + P (α u)),
      isometry_apply_left (A := Q.symm) (fun x y => by
        rw [← hQ, Q.apply_symm_apply, Q.apply_symm_apply]) (α u) (Q.symm (α u) + P (α u))]
  have hQβ : Q (β u) = -P.symm (β u) := eq_neg_of_add_eq_zero_left e₁
  have hPα : P (α u) = -Q.symm (α u) := eq_neg_of_add_eq_zero_right e₂
  have hQP : Q (P (α u)) = -α u := by rw [hPα, map_neg, Q.apply_symm_apply]
  have hQP' : Q.symm (P.symm (β u)) = -β u := by
    rw [LinearEquiv.symm_apply_eq, map_neg, hQβ, neg_neg]
  refine ⟨(2 : ℝ)⁻¹ • (P (α u) - β u), -((2 : ℝ)⁻¹ • (α u + P.symm (β u))), 0, ?_, ?_, by simp,
    sub_eq_zero.1 (hinj _ ?_ ?_)⟩
  · show P (Q _) = _
    simp only [map_smul, map_sub, hQP, hQβ, map_neg, P.apply_symm_apply]
    module
  · show P.symm (Q.symm _) = _
    simp only [map_neg, map_smul, map_add, hQP']
    rw [show Q.symm (α u) = -P (α u) from (neg_eq_iff_eq_neg.2 hPα).symm]
    simp only [map_neg, P.symm_apply_apply]
    module
  · simp only [map_sub, map_add, map_zero, (hv₁ _).1, (hv₂ _).1, map_smul,
      P.symm_apply_apply]
    module
  · simp only [map_sub, map_add, map_zero, (hv₁ _).2, (hv₂ _).2, map_smul,
      map_neg, hQP']
    rw [show Q.symm (α u) = -P (α u) from (neg_eq_iff_eq_neg.2 hPα).symm]
    module

end QuasiHamiltonian

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)

/-- The two-form of the fused double. -/
def OrthogonalStructure.doubleTwoForm :
    (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ :=
  m.fusionForm (I.prod I)
    (m.fusionForm (I.prod I) (m.fusionForm (I.prod I) 0 Prod.fst Prod.snd)
      (fun p => p.1⁻¹) fun p => p.2⁻¹)
    (fun p => p.1 * p.2) fun p => p.1⁻¹ * p.2⁻¹

/-- Simultaneous conjugation preserves the two-form of the fused double. -/
theorem pullback_conj_doubleTwoForm (g : G) :
    Manifold.pullback (I.prod I) (I.prod I) (fun p : G × G => (g * p.1 * g⁻¹, g * p.2 * g⁻¹))
      m.doubleTwoForm = m.doubleTwoForm := by
  have h₁ : ContMDiff (I.prod I) I ∞ (Prod.fst : G × G → G) := contMDiff_fst
  have h₂ : ContMDiff (I.prod I) I ∞ (Prod.snd : G × G → G) := contMDiff_snd
  have hf : ContMDiff (I.prod I) (I.prod I) ∞
      fun p : G × G => (g * p.1 * g⁻¹, g * p.2 * g⁻¹) :=
    ((contMDiff_const.mul h₁).mul contMDiff_const).prodMk
      ((contMDiff_const.mul h₂).mul contMDiff_const)
  refine pullback_smul_fusionForm (g := g)
    (pullback_smul_fusionForm (g := g)
      (pullback_smul_fusionForm (g := g) (Manifold.pullback_zero _)
        (hf.mdifferentiable (by simp)) (h₁.mdifferentiable (by simp))
        (h₂.mdifferentiable (by simp)) (fun _ => rfl) fun _ => rfl)
      (hf.mdifferentiable (by simp)) (h₁.inv.mdifferentiable (by simp))
      (h₂.inv.mdifferentiable (by simp)) ?_ ?_)
    (hf.mdifferentiable (by simp)) ((h₁.mul h₂).mdifferentiable (by simp))
    ((h₁.inv.mul h₂.inv).mdifferentiable (by simp)) ?_ ?_ <;>
  exact fun p => by simp [mul_assoc]

variable [I.Boundaryless]

/-- The two-form of the fused double is smooth. -/
theorem isSmoothForm_doubleTwoForm : Manifold.IsSmoothForm (I.prod I) m.doubleTwoForm :=
  isSmoothForm_fusionForm m (isSmoothForm_fusionForm m
    (isSmoothForm_fusionForm m Manifold.isSmoothForm_zero contMDiff_fst contMDiff_snd)
    contMDiff_fst.inv contMDiff_snd.inv)
    (contMDiff_fst.mul contMDiff_snd) (contMDiff_fst.inv.mul contMDiff_snd.inv)

/-- The derivative of the two-form of the fused double is minus the pullback of the Cartan form by
the commutator. -/
theorem extDeriv_doubleTwoForm : Manifold.extDeriv (I.prod I) m.doubleTwoForm =
    -Manifold.pullback (I.prod I) I (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
      m.cartanThreeForm := by
  have h₁ : ContMDiff (I.prod I) I ∞ (Prod.fst : G × G → G) := contMDiff_fst
  have h₂ : ContMDiff (I.prod I) I ∞ (Prod.snd : G × G → G) := contMDiff_snd
  have hs₀ := isSmoothForm_fusionForm m (Manifold.isSmoothForm_zero (I := I.prod I)) h₁ h₂
  have hi₁ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1⁻¹ := h₁.inv
  have hi₂ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.2⁻¹ := h₂.inv
  have hf₁ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1 * p.2 := h₁.mul h₂
  have hf₂ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1⁻¹ * p.2⁻¹ := hi₁.mul hi₂
  have h0 : Manifold.extDeriv (I.prod I)
      (0 : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
    have h := Manifold.extDeriv_smul (I := I.prod I) (0 : ℝ)
      (0 : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ)
    simpa using h
  rw [show (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) =
      fun p => p.1 * p.2 * (p.1⁻¹ * p.2⁻¹) from funext fun p => mul_assoc _ _ _,
    OrthogonalStructure.doubleTwoForm,
    extDeriv_fusionForm m (isSmoothForm_fusionForm m hs₀ hi₁ hi₂) hf₁ hf₂,
    extDeriv_fusionForm m hs₀ hi₁ hi₂,
    extDeriv_fusionForm m Manifold.isSmoothForm_zero h₁ h₂, h0,
    pullback_cartanThreeForm_inv m (h₁.mdifferentiable (by simp)),
    pullback_cartanThreeForm_inv m (h₂.mdifferentiable (by simp))]
  abel

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The two Maurer–Cartan coordinates on `G × G` form a linear bijection. -/
theorem bijective_momentDeriv_fst_snd (p : G × G) :
    Bijective fun u : TangentSpace (I.prod I) p =>
      (momentDeriv I (I.prod I) Prod.fst p u, momentDeriv I (I.prod I) Prod.snd p u) := by
  have hinv : ∀ (a b c : G), a * c = b → LeftInverse
      (fun z : E => @id E (mfderiv I I (fun h : G => a⁻¹ * h) b z))
      (fun z : E => @id E (mfderiv I I (fun h : G => a * h) c z)) := fun a b c hc z => by
    have h := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => a⁻¹ * h)
      (f := fun h : G => a * h) c (mdifferentiableAt_const_mul a⁻¹ b)
      (mdifferentiableAt_const_mul a c) hc z
    rw [show (fun h : G => a⁻¹ * h) ∘ (fun h : G => a * h) = id from
      funext fun h => inv_mul_cancel_left a h, mfderiv_id] at h
    exact h.symm
  have hbij : ∀ a : G, Bijective fun z : E => @id E (mfderiv I I (fun h : G => a⁻¹ * h) a z) :=
    fun a => by
      refine ⟨LeftInverse.injective (g := fun z : E => @id E (mfderiv I I (fun h : G => a * h) 1 z))
        ?_, (hinv a a 1 (mul_one a)).surjective⟩
      have h := hinv a⁻¹ 1 a (inv_mul_cancel a)
      rw [inv_inv] at h
      exact h
  have he : ∀ u : TangentSpace (I.prod I) p,
      (momentDeriv I (I.prod I) Prod.fst p u, momentDeriv I (I.prod I) Prod.snd p u) =
        Prod.map (fun z : E => @id E (mfderiv I I (fun h : G => p.1⁻¹ * h) p.1 z))
          (fun z : E => @id E (mfderiv I I (fun h : G => p.2⁻¹ * h) p.2 z)) u := fun u => by
    simp only [momentDeriv, mfderiv_fst, mfderiv_snd]
    rfl
  simp only [he]
  exact (hbij p.1).prodMap (hbij p.2)

/-- **The double.** For simultaneous conjugation, the fused two-form and the commutator make
`G × G` a quasi-Hamiltonian space. -/
theorem isQuasiHamiltonian_double (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    letI : MulAction G (G × G) := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    IsQuasiHamiltonian (I.prod I) m m.doubleTwoForm
      (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) := by
  let _ : MulAction G (G × G) := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G (G × G) := MulAction.toSemigroupAction.toSMul
  have h₁ : ContMDiff (I.prod I) I ∞ (Prod.fst : G × G → G) := contMDiff_fst
  have h₂ : ContMDiff (I.prod I) I ∞ (Prod.snd : G × G → G) := contMDiff_snd
  have hsmul : ContMDiffSMul I (I.prod I) ∞ G (G × G) := by
    have hg : ContMDiff (I.prod (I.prod I)) I ∞ (Prod.fst : G × G × G → G) := contMDiff_fst
    have hp : ContMDiff (I.prod (I.prod I)) (I.prod I) ∞ (Prod.snd : G × G × G → G × G) :=
      contMDiff_snd
    exact ⟨((hg.mul (h₁.comp hp)).mul hg.inv).prodMk ((hg.mul (h₂.comp hp)).mul hg.inv)⟩
  have hΦ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ :=
    ((h₁.mul h₂).mul h₁.inv).mul h₂.inv
  have hd₁ := h₁.mdifferentiable (n := ∞) (by simp)
  have hd₂ := h₂.mdifferentiable (n := ∞) (by simp)
  have hi₁ := h₁.inv.mdifferentiable (n := ∞) (by simp)
  have hi₂ := h₂.inv.mdifferentiable (n := ∞) (by simp)
  have key : ∀ x : G × G,
      (∀ ξ w, (m.doubleTwoForm x).toBilin (infinitesimalAt (G := G) I (I.prod I) x ξ) w =
        2⁻¹ * m.bilin ξ (momentDeriv I (I.prod I) (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) x w +
          adjointEquiv I (x.1 * x.2 * x.1⁻¹ * x.2⁻¹)
            (momentDeriv I (I.prod I) (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) x w))) ∧
      ∀ u, (∀ w, (m.doubleTwoForm x).toBilin u w = 0) →
        momentDeriv I (I.prod I) (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) x u = 0 → u = 0 := fun x => by
    let τ := LinearEquiv.ofBijective
      ((momentDeriv I (I.prod I) Prod.fst x).prod (momentDeriv I (I.prod I) Prod.snd x))
      (bijective_momentDeriv_fst_snd x)
    have hτ := fun z => τ.apply_symm_apply z
    have hA : ∀ (g h : G) (z : E), adjointEquiv I (g * h) z =
        adjointEquiv I g (adjointEquiv I h z) := fun g h z => adjointRep_mul g h z
    have hI : ∀ (g : G) (z : E), adjointEquiv I g⁻¹ z = (adjointEquiv I g).symm z :=
      fun g z => rfl
    have hI' : ∀ (g : G) (z : E), (adjointEquiv I g⁻¹).symm z = adjointEquiv I g z :=
      fun g z => congrArg (fun k : G => adjointRep I k z) (inv_inv g)
    have hA' : ∀ (g h : G) (z : E), (adjointEquiv I (g * h)).symm z =
        (adjointEquiv I h).symm ((adjointEquiv I g).symm z) := fun g h z =>
      (congrArg (fun k : G => adjointRep I k z) (mul_inv_rev g h)).trans (adjointRep_mul _ _ z)
    have hw : ∀ u, momentDeriv I (I.prod I) (fun p => p.1 * p.2) x u =
        (adjointEquiv I x.2).symm (momentDeriv I (I.prod I) Prod.fst x u) +
          momentDeriv I (I.prod I) Prod.snd x u := momentDeriv_mul (hd₁ x) (hd₂ x)
    have hw' : ∀ u, momentDeriv I (I.prod I) (fun p => p.1⁻¹ * p.2⁻¹) x u =
        -adjointEquiv I x.2 (adjointEquiv I x.1 (momentDeriv I (I.prod I) Prod.fst x u)) -
          adjointEquiv I x.2 (momentDeriv I (I.prod I) Prod.snd x u) := fun u => by
      rw [momentDeriv_mul (hi₁ x) (hi₂ x), momentDeriv_inv (hd₁ x), momentDeriv_inv (hd₂ x),
        hI', map_neg]
      exact (sub_eq_add_neg _ _).symm
    obtain ⟨hmom, hdis⟩ := QuasiHamiltonian.double_fused (B := m.bilin) m.bilin_comm
      (m.bilin_eq_zero hm) (m.bilin_adjointEquiv x.1) (m.bilin_adjointEquiv x.2)
      (α := momentDeriv I (I.prod I) Prod.fst x) (β := momentDeriv I (I.prod I) Prod.snd x)
      (s := τ.symm.toLinearMap)
      (σ₀ := (m.fusionForm (I.prod I) (m.fusionForm (I.prod I) 0 Prod.fst Prod.snd)
        (fun p => p.1⁻¹) (fun p => p.2⁻¹) x).toBilin)
      (σ₁ := (m.doubleTwoForm x).toBilin)
      (v := infinitesimalAt (G := G) I (I.prod I) x)
      (a := momentDeriv I (I.prod I) (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) x)
      (fun z => congrArg Prod.fst (hτ z)) (fun z => congrArg Prod.snd (hτ z))
      (fun u ha hb => τ.map_eq_zero_iff.1 (Prod.ext ha hb))
      (fun u w => by
        rw [fusionForm_toBilin, fusionForm_toBilin]
        simp only [momentDeriv_inv (hd₁ x), momentDeriv_inv (hd₂ x), hI, map_neg,
          LinearEquiv.symm_apply_apply, LinearMap.neg_apply, neg_neg]
        show (0 : ℝ) + _ + _ = _
        ring)
      (fun u w => by
        rw [OrthogonalStructure.doubleTwoForm, fusionForm_toBilin]
        simp only [hw, hw', hA, hI])
      (momentDeriv_infinitesimalAt (hd₁ x) fun g => rfl)
      (momentDeriv_infinitesimalAt (hd₂ x) fun g => rfl)
      (fun u => by
        rw [show (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) =
            fun p => p.1 * p.2 * (p.1⁻¹ * p.2⁻¹) from funext fun p => mul_assoc _ _ _,
          momentDeriv_mul (Φ := fun p : G × G => p.1 * p.2) (Ψ := fun p => p.1⁻¹ * p.2⁻¹)
            (((h₁.mul h₂) x).mdifferentiableAt (by simp))
            (((h₁.inv.mul h₂.inv) x).mdifferentiableAt (by simp)), hw, hw', hA', hI', hI'])
    refine ⟨fun ξ w => (hmom ξ w).trans ?_, hdis⟩
    simp only [hA, hI]
  refine isQuasiHamiltonian_of_disjoint hm hsmul (isSmoothForm_doubleTwoForm m) hΦ
    (fun g p => ?_) (fun g => pullback_conj_doubleTwoForm m g) (extDeriv_doubleTwoForm m)
    (fun x => (key x).1) fun x => (key x).2
  show g * p.1 * g⁻¹ * (g * p.2 * g⁻¹) * (g * p.1 * g⁻¹)⁻¹ * (g * p.2 * g⁻¹)⁻¹ = _
  simp [mul_assoc]

end LieGroup

end
