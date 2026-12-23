/-
The line bundle over the moduli space of flat SU(n)-connections that a family of lines gives.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Connection
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Horizontal
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SymplecticForm

/-!
# The prequantum line bundle over the moduli space

A `RelatorLine` gives the prequantum line bundle over the moduli space of flat `SU(n)`-connections:
the curvature of the connection of its circle bundle over the irreducible locus is a multiple of the
symplectic form, and smooth curves of representations have horizontal lifts.

## Main results

* `FurtherTheory.Faithful.RelatorLine.IsConnection.hasCurvatureForm`: the curvature.
* `Supplements.exists_hasChernForm_of_relatorLine`: the line bundle.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- A curve of representations is continuous when its matrix entries are. -/
theorem continuous_of_entries {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (hγ : Continuous fun t => entries (γ t)) : Continuous γ := by
  refine Continuous.subtype_mk (continuous_pi fun o => ?_) _
  cases o with
  | none => exact continuous_const.congr fun t => (γ t).2.2.symm
  | some x => exact Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply x).comp hγ))) _

namespace RelatorLine

variable {L : RelatorLine g n d}

/-- The velocity of a curve in a surface of representations. -/
theorem velocity_eq_fderiv {F : ℝ × ℝ → IrreducibleRep g n d}
    (hF : DifferentiableAt ℝ (fun z => entries (F z).1) 0) {c : ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hc : HasDerivAt c z 0) (hc0 : c 0 = 0) (x : Fin g × Fin 2) :
    velocity (fun t => F (c t)) (FreeGroup.of x) =
      Matrix.of (fderiv ℝ (fun z => entries (F z).1) 0 z x) *
        star ((F 0).holonomy (FreeGroup.of x)) := by
  have h : HasDerivAt (fun t => entries (F (c t)).1) (fderiv ℝ (fun z => entries (F z).1) 0 z) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have h' : ∀ i j, deriv (fun t => (F (c t)).holonomy (FreeGroup.of x) i j) 0 =
      fderiv ℝ (fun z => entries (F z).1) 0 z x i j := fun i j => by
    have h₁ := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 h x) i) j
    rw [← h₁.deriv]
    exact congrArg (fun f => deriv f 0) (funext fun t =>
      (congrFun (congrFun (values_tuple (F (c t)) x) i) j).symm)
  rw [velocity, hc0]
  congr 1
  exact Matrix.ext h'

/-- The curvature of the connection form of the vectors on a surface of vectors. -/
theorem fderiv_vectorForm_sub {G : ℝ × ℝ → L.IrrVector}
    (hG : ContDiff ℝ ∞ fun z => (G z).coord)
    (hγ : IsSmoothRepCurve fun t => (G (t, 0)).rep)
    (hγ' : IsSmoothRepCurve fun t => (G (0, t)).rep) :
    fderiv ℝ (fun z => L.vectorForm (G z).coord (fderiv ℝ (fun z => (G z).coord) z (0, 1))) 0
          (1, 0) -
        fderiv ℝ (fun z => L.vectorForm (G z).coord (fderiv ℝ (fun z => (G z).coord) z (1, 0))) 0
          (0, 1) =
      -(2 * π) * (2 * ampleMultiple n d *
        atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle (ρ := (G 0).rep) rfl)) := by
  have h₁ : ∀ z w, L.vectorForm (G z).coord (fderiv ℝ (fun z => (G z).coord) z w) =
      connectionForm L.form (entries (G z).rep.1) (fderiv ℝ (fun z => entries (G z).rep.1) z w)
        (G z).coord.2 (fderiv ℝ (fun z => (G z).coord.2) z w) := fun z w => by
    have h := (hG.differentiable (by simp) z).hasFDerivAt
    rw [vectorForm_coord, show fderiv ℝ (fun z => entries (G z).rep.1) z = _ from h.fst.fderiv,
      h.snd.fderiv]
    rfl
  have h₂ : ContDiff ℝ ∞ fun z => entries (G z).rep.1 := hG.fst
  simp only [h₁]
  exact L.curvature (fun z => (G z).rep) (fun z => (G z).coord.2) _ _
    (Filter.Eventually.of_forall fun z => ⟨h₂.contDiffAt, hG.snd.contDiffAt, (G z).1.2⟩)
    (velocity_eq_fderiv (F := fun z => (G z).rep) (c := fun t => (t, 0))
      (h₂.differentiable (by simp) 0) ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)) rfl)
    (velocity_eq_fderiv (F := fun z => (G z).rep) (c := fun t => (0, t))
      (h₂.differentiable (by simp) 0) ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)) rfl)

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) L.TotalIrr]

/-- The curvature of the connection form is the symplectic form. -/
theorem IsConnection.hasCurvatureForm [IsManifold (𝓡 (moduliDim g n + 1)) ∞ L.TotalIrr]
    {θ : Π q : L.TotalIrr, TangentSpace (𝓡 (moduliDim g n + 1)) q →L[ℝ] ℝ} (hθ : IsConnection θ)
    (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g)
    {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
      TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ}
    (hΩ : ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
      (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0), Ω (γ 0).toModuli
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) =
        2 * ampleMultiple n d *
          atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm)) :
    HasCurvatureForm (𝓡 (moduliDim g n + 1)) θ fun q v w => Ω q.base
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (TotalIrr.base (L := L)) q v)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (TotalIrr.base (L := L)) q w) := by
  intro X Y hX hY q
  obtain ⟨Λ, hΛ, hΛs⟩ := hB.exists_lift hA hg q
  rw [exteriorDerivative_eq_of_lift hΛs ((contDiffAt_vectorForm (Λ q)).differentiableAt (by simp))
    (hΛs.mono fun p hp => hθ.eq_of_lift hΛ hp) hX hY]
  obtain ⟨c, hc, hcq, hcs, hcd⟩ := exists_contMDiff_surface (I := 𝓡 (moduliDim g n + 1)) hΛs
    (X q) (Y q)
  subst hcq
  have hG : ContDiff ℝ ∞ fun z => (Λ (c z)).coord := contDiff_iff_contDiffAt.2 fun z =>
    (ContMDiffAt.comp (g := fun p => (Λ p).coord) z (hcs z) hc.contMDiffAt).contDiffAt
  have hsub := fderiv_sub_fderiv_of_surface (G := fun z => (Λ (c z)).coord) (b := L.vectorForm)
    (hG.contDiffAt.of_le ENat.LEInfty.out)
    ((contDiffAt_vectorForm (Λ (c 0))).differentiableAt (by simp))
  have hd : ∀ z : ℝ × ℝ, fderiv ℝ (fun z => (Λ (c z)).coord) 0 z =
      (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) (fun p => (Λ p).coord) (c 0)
        (z.1 • X (c 0) + z.2 • Y (c 0)) : L.Coord) := fun z => by
    have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 (moduliDim g n + 1))
      (I'' := 𝓘(ℝ, L.Coord)) (0 : ℝ × ℝ) (g := fun p => (Λ p).coord) (f := c)
      ((hcs 0).mdifferentiableAt (by simp)) (hc.mdifferentiable (by simp) 0) z
    rw [mfderiv_eq_fderiv] at h
    refine h.trans ?_
    exact congrArg (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) (fun p => (Λ p).coord) (c 0))
      (hcd z)
  have h₁ := hd (1, 0)
  have h₂ := hd (0, 1)
  simp only [one_smul, zero_smul, add_zero, zero_add] at h₁ h₂
  rw [h₁, h₂] at hsub
  have hγ : ∀ f : ℝ → ℝ × ℝ, ContDiff ℝ ∞ f → IsSmoothRepCurve fun t => (Λ (c (f t))).rep :=
    fun f hf => isSmoothRepCurve_iff.2 fun t => IrrVector.isSmoothFamilyAt_rep
      (f := fun t => Λ (c (f t))) (hG.comp hf).contMDiff.contMDiffAt
  have hγ₁ := hγ (fun t => (t, 0)) (contDiff_id.prodMk contDiff_const)
  have hγ₂ := hγ (fun t => (0, t)) (contDiff_const.prodMk contDiff_id)
  have h₃ := fderiv_vectorForm_sub (G := fun z => Λ (c z)) hG hγ₁ hγ₂
  have h₄ := hΩ _ _ hγ₁ hγ₂ rfl
  rw [h₃] at hsub
  refine hsub.symm.trans (congrArg (-(2 * π) * ·) (h₄.symm.trans ?_))
  have h₅ : ∀ (f : ℝ → ℝ × ℝ) (z : ℝ × ℝ), HasDerivAt f z 0 → f 0 = 0 →
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (Λ (c (f t))).rep.toModuli) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) =
      mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (TotalIrr.base (L := L)) (c 0)
        (z.1 • X (c 0) + z.2 • Y (c 0)) := fun f z hf hf0 => by
    have h₆ := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
      (I'' := 𝓡 (moduliDim g n + 1)) (0 : ℝ) (g := c) (f := f) (hc.mdifferentiable (by simp) 0)
      hf.differentiableAt.mdifferentiableAt hf0 (1 : ℝ)
    have h₇ := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := 𝓡 (moduliDim g n + 1))
      (I'' := 𝓡 (moduliDim g n)) (0 : ℝ) (g := TotalIrr.base (L := L)) (f := c ∘ f) (y := c 0)
      ((hB.contMDiff_base hA hg).mdifferentiable (by simp) _)
      (MDifferentiableAt.comp (0 : ℝ) (hc.mdifferentiable (by simp) _)
        hf.differentiableAt.mdifferentiableAt) (congrArg c hf0) (1 : ℝ)
    have h₈ : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) f 0 (1 : ℝ) : ℝ × ℝ) = z := by
      rw [mfderiv_eq_fderiv]
      exact hf.deriv
    have h₉ := h₇.trans (congrArg (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
      (TotalIrr.base (L := L)) (c 0)) (h₆.trans
        ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (moduliDim g n + 1)) c 0) h₈).trans (hcd z))))
    refine Eq.trans ?_ h₉
    exact congrArg (fun u : ℝ → irreducibleModuli g n d =>
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) u 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n))))
      (funext fun t => congrArg TotalIrr.base (hΛ (c (f t))))
  have h₆ : ∀ (m m' : irreducibleModuli g n d)
      (u u' v v' : EuclideanSpace ℝ (Fin (moduliDim g n))),
      m = m' → u = u' → v = v' → Ω m u v = Ω m' u' v' := by
    rintro m _ u _ v _ rfl rfl rfl
    rfl
  have h₇ := h₅ (fun t => (t, 0)) (1, 0) ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)) rfl
  have h₈ := h₅ (fun t => (0, t)) (0, 1) ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)) rfl
  simp only [one_smul, zero_smul, add_zero, zero_add] at h₇ h₈
  exact h₆ _ _ _ _ _ _ (congrArg TotalIrr.base (hΛ (c 0))) h₇ h₈

/-- A curve of vectors with vanishing connection form gives a horizontal curve. -/
theorem IsConnection.isHorizontalAt [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    {θ : Π q : L.TotalIrr, TangentSpace (𝓡 (moduliDim g n + 1)) q →L[ℝ] ℝ} (hθ : IsConnection θ)
    (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g) {p : ℝ → L.UnitVector}
    (hp : ContDiff ℝ ∞ fun s => (entries (p s).1.1, (p s).1.2)) {t : ℝ}
    (ht : connectionForm L.form (entries (p t).1.1) (deriv (fun s => entries (p s).1.1) t)
      (p t).1.2 (deriv (fun s => (p s).1.2) t) = 0) {q : ℝ → L.TotalIrr}
    (hq : ∀ᶠ s in 𝓝 t, (q s).1 = (p s).toTotal) :
    IsHorizontalAt (𝓡 (moduliDim g n + 1)) θ q t := by
  classical
  have hirr : ∀ᶠ s in 𝓝 t, IsIrreducible (p s).1.1.1 := hq.mono fun s hs =>
    isIrreducible_of_mk_mem (show toModuli (p s).toTotal ∈ _ from hs ▸ (q s).2)
  set f : ℝ → L.IrrVector := fun s =>
    if h : IsIrreducible (p s).1.1.1 then ⟨p s, h⟩ else ⟨p t, hirr.self_of_nhds⟩ with hf
  have hfp : ∀ᶠ s in 𝓝 t, (f s).1 = p s := hirr.mono fun s hs => by
    rw [hf]
    simp only [dif_pos hs]
  have hfq : q =ᶠ[𝓝 t] fun s => (f s).toTotalIrr := by
    filter_upwards [hfp, hq] with s hs hs'
    exact Subtype.ext (hs'.trans (congrArg UnitVector.toTotal hs.symm))
  have hfc : (fun s => (f s).coord) =ᶠ[𝓝 t] fun s => (entries (p s).1.1, (p s).1.2) :=
    hfp.mono fun s hs => congrArg (fun p : L.UnitVector => (entries p.1.1, p.1.2)) hs
  have hfs : ContDiffAt ℝ ∞ (fun s => (f s).coord) t := hp.contDiffAt.congr_of_eventuallyEq hfc
  refine ⟨((hB.contMDiffAt_toTotalIrr hA hg hfs.contMDiffAt).congr_of_eventuallyEq
    hfq).mdifferentiableAt (by simp), ?_⟩
  have h₁ := hθ f t hfs
  have h₂ := (hp.differentiable (by simp) t)
  rw [hfc.deriv_eq, vectorForm_coord, (h₂.fst.hasDerivAt.prodMk h₂.snd.hasDerivAt).deriv,
    hfc.eq_of_nhds] at h₁
  have h₃ : ∀ (a b : L.TotalIrr) (u v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      a = b → u = v → θ a u = θ b v := by
    rintro a _ u _ rfl rfl
    rfl
  exact (h₃ _ _ _ _ hfq.eq_of_nhds (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ
    (Fin (moduliDim g n + 1)) => A 1) hfq.mfderiv_eq)).trans (h₁.trans ht)

end RelatorLine

open RelatorLine in
/-- **The prequantum line bundle** over the moduli space, from a line over the representations. -/
theorem _root_.Supplements.exists_hasChernForm_of_relatorLine (L : RelatorLine g n d) (hg : 2 ≤ g)
    (hn : n ≠ 0) :
    ∃ B : Supplements.ModuliLineBundle g n d, B.HasChernForm (2 * ampleMultiple n d) := by
  have hg' : 0 < g := two_pos.trans_le hg
  let := (moduliAtlas hg n d).1
  have hA : IsModuliAtlas g n d := (moduliAtlas hg n d).2.2
  have := (moduliAtlas hg n d).2.1
  obtain ⟨chB, hmanB, hB⟩ := L.exists_isBundleAtlas hA hg'
  obtain ⟨θ, hθ⟩ := hB.exists_isConnection hA hg'
  refine ⟨{
    out := hn
    two_le_genus := hg
    Total := L.Total
    proj := toModuli
    isQuotientMap_proj := L.isQuotientMap_toModuli
    proj_eq_iff := RelatorLine.toModuli_eq_iff
    free := eq_one_of_smul_eq
    chartedBundle := chB
    isManifoldBundle := hmanB
    contMDiff_proj := hB.contMDiff_base hA hg'
    surjective_mfderiv_proj := hB.surjective_mfderiv_base hA hg'
    contMDiff_rotation := hB.contMDiff_rotate hA hg'
    θ := θ
    contMDiff_θ := fun X hX => hθ.contMDiff_apply hB hA hg' hX
    θ_vertical := hθ.apply_rotation
    θ_invariant := hθ.apply_mfderiv_rotate hB hA hg'
    exists_horizontal_lift := fun γ hγ => by
      have he : ContDiff ℝ ∞ fun t => entries (γ t) :=
        contDiff_pi.2 fun x => contDiff_pi.2 fun i => contDiff_pi.2 fun j => hγ x i j
      obtain ⟨v, hv, h⟩ := L.exists_horizontal he
      refine ⟨fun t => UnitVector.toTotal ⟨(γ t, v t), (h t).1, (h t).2.1⟩,
        UnitVector.isOpenQuotientMap_toTotal.continuous.comp (Continuous.subtype_mk
          ((continuous_of_entries he.continuous).prodMk hv.continuous) _), fun t => rfl,
        fun t q hq => hθ.isHorizontalAt hB hA hg' (p := fun t => ⟨(γ t, v t), (h t).1, (h t).2.1⟩)
          (he.prodMk hv) (h t).2.2 hq⟩ }, ?_⟩
  exact hθ.hasCurvatureForm
    (Ω := fun m => (2 * ampleMultiple n d : ℝ) • (moduliForm hg n d).1 m) hB hA hg'
    fun γ γ' hγ hγ' h => congrArg ((2 * ampleMultiple n d : ℝ) * ·)
      ((moduliForm hg n d).2.2 γ γ' hγ hγ' h)

end FurtherTheory.Faithful
