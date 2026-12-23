/-
The differential of the map of a product into the symmetric product of a connected sum.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.FloerAnalysis.Naturality.Plumbing
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# Paths that become the complex structure

At a tuple of distinct points of the one summand and a point of the other, the map into the
symmetric product of the connected sum has an injective complex linear differential.  So a path
built as a product is the complex structure there only when its factor is, and a biholomorphism
intertwines only the complex structure with the complex structure.

## Main results

* `FloerTheory.StabilisationExample.eq_smul_I_of_intertwinesPaths`: only the complex structure is
  intertwined with the complex structure.
* `FloerTheory.StabilisationExample.eq_smul_I_of_mfderiv_mk_joined`: the differential of the joined
  map detects multiplication by `i`.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.StabilisationExample

/-- A biholomorphism that intertwines a path with the complex structure intertwines nothing but
the complex structure. -/
theorem eq_smul_I_of_intertwinesPaths {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n n' : ℕ} (e : n' = n) {h : S ≃ₜ S'}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    {J₀ : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    (hJ : IntertwinesPaths h J₀ fun _ => complexStructure (SymmetricProductSpace S' n'))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace S n) (v : Fin n → ℂ) :
    J₀ t x v = Complex.I • v := by
  subst e
  obtain ⟨G, hG, hJ⟩ := hJ
  let σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  let F := Transport.symMap (d := n') σ
  obtain rfl : G = F := funext fun x =>
    Carries.unique (hG x) ((Conjugation.carries_iff_eq h x _).2 rfl)
  have hd := Conjugation.hasMFDerivAt_real (F.mdifferentiable (by simp) x)
  let L := F.mfderivToContinuousLinearEquiv (by simp) x
  have key := hJ t ht x v
  rw [hd.mfderiv] at key
  have hI : L (J₀ t x v) = Complex.I • L v := key
  exact L.injective (hI.trans (L.map_smul Complex.I v).symm)

/-- A map into a power of a surface is differentiable when its coordinates are. -/
theorem mdifferentiableAt_tuple {E H N M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace ℂ M] {d : ℕ} {f : N → Fin d → M} {a : N}
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℂ) (fun b => f b i) a) :
    MDifferentiableAt I (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) f a := by
  rw [mdifferentiableAt_iff]
  exact ⟨continuousAt_pi.2 fun i => (hf i).continuousAt,
    differentiableWithinAt_pi.2 fun i => (hf i).differentiableWithinAt_writtenInExtChartAt⟩

variable {S T A : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [TopologicalSpace A] [ChartedSpace ℂ A] [RiemannSurface A] [Nonempty A] {d d' : ℕ}
  {e₁ : OpenPartialHomeomorph S A} {e₂ : OpenPartialHomeomorph T A}

/-- The differential of the map of the product into the symmetric product of the sum sends
`(v₂, 0)` to `i` times the image of `(v, 0)` only for `v₂ = i v`. -/
theorem eq_smul_I_of_mfderiv_mk_joined (hd₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁ e₁.source)
    (hd₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂ e₂.source) (σ : Fin d' ≃ Option (Fin d))
    {p : Fin d → S} (hinj : Injective p) (hs₁ : ∀ k, p k ∈ e₁.source) {y : T} (hs₂ : y ∈ e₂.source)
    (hne : ∀ k, e₁ (p k) ≠ e₂ y) {v v₂ : Fin d → ℂ}
    (hv : mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin d' → ℂ) (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a)) (p, y)
        (v₂, Complex.I * 0) =
      complexStructure (SymmetricProductSpace A d')
        (SymmetricProductSpace.mk (joinTuple e₁ e₂ σ (p, y)))
        (mfderiv ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin d' → ℂ) (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a)) (p, y)
          (v, 0))) :
    v₂ = Complex.I • v := by
  have hi₁ := RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e₁.open_source
    e₁.open_target hd₁ e₁.bijOn e₁.invOn e₁.continuousOn_symm
  have hi₂ := RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e₂.open_source
    e₂.open_target hd₂ e₂.bijOn e₂.invOn e₂.continuousOn_symm
  let P := (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)).prod 𝓘(ℂ)
  let Q := ModelWithCorners.pi fun _ : Fin d' => 𝓘(ℂ)
  let f : (Fin d → S) × T → Fin d' → A := fun a => joinTuple e₁ e₂ σ a
  let g : (Fin d' → A) → (Fin d → S) × T := fun b =>
    (fun k => e₁.symm (b (σ.symm (some k))), e₂.symm (b (σ.symm none)))
  have hproj : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M] {n : ℕ}
      (k : Fin n) (b : Fin n → M), MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℂ))
        𝓘(ℂ) (fun f : Fin n → M => f k) b := fun {M} _ _ _ {n} k b =>
    ((Manifold.contMDiff_pi_apply (n := ω) (fun _ : Fin n => 𝓘(ℂ))
      (M := fun _ : Fin n => M) k) b).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt P Q f (p, y) := mdifferentiableAt_tuple fun i => by
    change MDifferentiableAt P 𝓘(ℂ) (fun a : (Fin d → S) × T =>
      (σ i).elim (e₂ a.2) fun k => e₁ (a.1 k)) _
    cases σ i with
    | none =>
      exact ((hd₂ _ hs₂).mdifferentiableAt
        (e₂.open_source.mem_nhds hs₂)).comp_of_eq _ mdifferentiableAt_snd rfl
    | some k =>
      exact ((hd₁ _ (hs₁ k)).mdifferentiableAt
        (e₁.open_source.mem_nhds (hs₁ k))).comp_of_eq _
          ((hproj k p).comp_of_eq _ mdifferentiableAt_fst rfl) rfl
  have hgd : MDifferentiableAt Q P g (f (p, y)) := by
    refine MDifferentiableAt.prodMk (mdifferentiableAt_tuple fun k => ?_) ?_
    · have he : f (p, y) (σ.symm (some k)) = e₁ (p k) := by simp [f, joinTuple]
      exact ((hi₁ _ (e₁.map_source (hs₁ k))).mdifferentiableAt
        (e₁.open_target.mem_nhds (e₁.map_source (hs₁ k)))).comp_of_eq _ (hproj _ _) he
    · have he : f (p, y) (σ.symm none) = e₂ y := by simp [f, joinTuple]
      exact ((hi₂ _ (e₂.map_source hs₂)).mdifferentiableAt
        (e₂.open_target.mem_nhds (e₂.map_source hs₂))).comp_of_eq _ (hproj _ _) he
  have hid : g ∘ f =ᶠ[nhds (p, y)] id := by
    have hO : ∀ᶠ a in nhds (p, y), (∀ k, a.1 k ∈ e₁.source) ∧ a.2 ∈ e₂.source :=
      (Filter.eventually_all.2 fun k =>
        (((continuous_apply k).comp continuous_fst).continuousAt (x := (p, y))
          ).preimage_mem_nhds (e₁.open_source.mem_nhds (hs₁ k))).and
        (continuous_snd.continuousAt.preimage_mem_nhds (e₂.open_source.mem_nhds hs₂))
    filter_upwards [hO] with a ha
    refine Prod.ext (funext fun k => ?_) ?_
    · simp [g, f, joinTuple, e₁.left_inv (ha.1 k)]
    · simp [g, f, joinTuple, e₂.left_inv ha.2]
  have hfinj : Injective (mfderiv P Q f (p, y)) := by
    refine LeftInverse.injective (g := mfderiv Q P g (f (p, y))) fun a => ?_
    exact DFunLike.congr_fun
      ((mfderiv_comp (p, y) hgd hfd).symm.trans (hid.mfderiv_eq.trans mfderiv_id)) a
  have hqinj : Injective (f (p, y)) := by
    intro i j hij
    refine σ.injective ?_
    change (σ i).elim (e₂ y) (fun k => e₁ (p k)) = (σ j).elim (e₂ y) (fun k => e₁ (p k)) at hij
    cases hi : σ i <;> cases hj : σ j <;>
      simp only [hi, hj, Option.elim_none, Option.elim_some] at hij
    · rfl
    · exact absurd hij.symm (hne _)
    · exact absurd hij (hne _)
    · exact congrArg some (hinj (e₁.injOn (hs₁ _) (hs₁ _) hij))
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] (Fin d' → ℂ) :=
    mfderiv P 𝓘(ℂ, Fin d' → ℂ) (SymmetricProductSpace.mk ∘ f) (p, y) with hL
  have hLd := (SymmetricProductSpace.mdifferentiable_mk (f (p, y))).comp _ hfd
  have hLinj : Injective L := by
    rw [hL, mfderiv_comp _ (SymmetricProductSpace.mdifferentiable_mk _) hfd]
    exact (SymmetricProductSpace.bijective_mfderiv_mk hqinj).1.comp hfinj
  have hr : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace.mk ∘ f) (p, y) (L.restrictScalars ℝ) := by
    have h2 : HasFDerivWithinAt (writtenInExtChartAt P 𝓘(ℂ, Fin d' → ℂ) (p, y)
        (SymmetricProductSpace.mk ∘ f)) L (range P) (extChartAt P (p, y) (p, y)) :=
      hLd.hasMFDerivAt.2
    exact ⟨hLd.hasMFDerivAt.1, h2.restrictScalars ℝ⟩
  have key : L (v₂, Complex.I * 0) = Complex.I • L (v, 0) :=
    (DFunLike.congr_fun hr.mfderiv (v₂, Complex.I * 0)).symm.trans (hv.trans
      (congrArg (fun q : Fin d' → ℂ => Complex.I • q)
        (DFunLike.congr_fun hr.mfderiv (v, (0 : ℂ)))))
  exact congrArg Prod.fst (hLinj (key.trans (map_smul L Complex.I (v, (0 : ℂ))).symm))

end FloerTheory.StabilisationExample

end
