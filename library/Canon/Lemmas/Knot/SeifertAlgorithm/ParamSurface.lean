/-
The image of a compact set under an injective immersion of the plane is a smooth surface.
-/
import Canon.Lemmas.Knot.SeifertLevelSet

/-!
# Parametrized surfaces in `ℝ³`

The image of a compact set `K` of the plane under a smooth map into `ℝ³` which is injective on `K`
is a smooth surface near the image of every interior point of `K` at which the differential is
injective, and a smooth surface with edge near the image of a point at which `K` is cut off by a
regular inequality.

## Main statements

* `Knot.exists_straightening_of_injOn`: near the image of a point where the differential is
  injective, the parameters are smooth functions on `ℝ³`, together with an equation of the image.
* `Knot.isSurfaceAt_image_of_injOn`: interior points.
* `Knot.isSurfaceWithEdgeAt_image_of_injOn`: points of the edge.
-/

open Set
open scoped ContDiff Manifold

namespace Knot

/-- **Straightening a parametrized surface.**  Let `Φ` be a smooth map of the plane into `ℝ³`,
injective on the compact set `K`, let `w` be a point of `K` at which the differential `D` of `Φ`
is injective, and let `O` be an open neighbourhood of `w` in the plane.  Then there are an open
neighbourhood `U` of `Φ w` in `ℝ³`, a smooth function `f` on `U` and a smooth map `g` of `U` into
`O` such that a point `x` of `U` with `f x = 0` is `Φ (g x)`, a point `Φ v` of `U` with `v ∈ K`
has `f (Φ v) = 0` and `g (Φ v) = v`, and the differentials `f'`, `g'` of `f`, `g` at `Φ w`
satisfy `f' (D u) = 0`, `g' (D u) = u` for all `u`, and `f' n ≠ 0` for some vector `n`. -/
theorem exists_straightening_of_injOn {Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiff ℝ ∞ Φ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hinj : InjOn Φ K) {w : ℝ × ℝ}
    (hw : w ∈ K) (hd : Function.Injective (fderiv ℝ Φ w)) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hwO : w ∈ O) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (g : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ) (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (g' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ) (n : EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ Φ w ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧ (∀ x ∈ U, g x ∈ O) ∧
        (∀ x ∈ U, f x = 0 → Φ (g x) = x) ∧ (∀ v ∈ K, Φ v ∈ U → f (Φ v) = 0 ∧ g (Φ v) = v) ∧
        HasFDerivAt f f' (Φ w) ∧ HasFDerivAt g g' (Φ w) ∧ f' n ≠ 0 ∧
        ∀ u : ℝ × ℝ, f' (fderiv ℝ Φ w u) = 0 ∧ g' (fderiv ℝ Φ w u) = u := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ Φ w with hD
  -- a vector off the plane of the differential
  obtain ⟨n, hn⟩ : ∃ n : EuclideanSpace ℝ (Fin 3), n ∉ LinearMap.range (D : ℝ × ℝ →ₗ[ℝ] _) := by
    by_contra hall
    have htop : LinearMap.range (D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = ⊤ :=
      Submodule.eq_top_iff'.2 fun n => by_contra fun hn => hall ⟨n, hn⟩
    have hd' : Function.Injective (D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := hd
    have h2 := LinearMap.finrank_range_of_inj hd'
    rw [htop, finrank_top, finrank_euclideanSpace_fin, Module.finrank_prod,
      Module.finrank_self] at h2
    norm_num at h2
  -- the projections and the inclusion of the plane
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let j : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v => !₂[0, v.1, v.2]
  have hj : Continuous j := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  have hPj : ∀ v, P (j v) = v := fun v => rfl
  have hp0j : ∀ v, p0 (j v) = 0 := fun v => rfl
  -- the thickened parametrization
  let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => Φ (P y) + p0 y • n
  have hΨ : ContDiff ℝ ∞ Ψ := (hΦ.comp P.contDiff).add (p0.contDiff.smul contDiff_const)
  have hΨj : ∀ v, Ψ (j v) = Φ v := fun v => by
    show Φ (P (j v)) + p0 (j v) • n = Φ v
    rw [hPj, hp0j, zero_smul, add_zero]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    D.comp P + p0.smulRight n
  have hL : HasFDerivAt Ψ L (j w) := by
    have h1 : HasFDerivAt Φ D (P (j w)) := by
      rw [hPj]
      exact (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact (h1.comp (j w) P.hasFDerivAt).add (p0.hasFDerivAt.smul_const n)
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy' : D (P y) + p0 y • n = 0 := hy
    have h0 : p0 y = 0 := by
      by_contra hne
      apply hn
      refine ⟨(-(p0 y)⁻¹) • P y, ?_⟩
      have h3 : D (P y) = -(p0 y • n) := eq_neg_of_add_eq_zero_left hy'
      show D ((-(p0 y)⁻¹) • P y) = n
      rw [map_smul, h3, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h0, zero_smul, add_zero] at hy'
    have hP : P y = 0 := hd (by rw [hy', map_zero])
    have h1 : y 1 = 0 := congrArg Prod.fst hP
    have h2 : y 2 = 0 := congrArg Prod.snd hP
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hLinj)
      (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hLinj))
  have hA : ∀ y, A y = L y := fun y => rfl
  have hLA : HasFDerivAt Ψ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (j w) :=
    hL
  obtain ⟨Γ, hwΓ, -, hΓΨ, -, hΓs⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ (mem_univ (j w))
      hΨ.contDiffOn hLA
  -- the neighbourhood
  set O' : Set (ℝ × ℝ) := O ∩ j ⁻¹' Γ.source with hO'
  have hO'open : IsOpen O' := hO.inter (Γ.open_source.preimage hj)
  have hwO' : w ∈ O' := ⟨hwO, hwΓ⟩
  set B : Set (EuclideanSpace ℝ (Fin 3)) := Φ '' (K \ O') with hB
  have hBclosed : IsClosed B := ((hK.diff hO'open).image hΦ.continuous).isClosed
  set S : Set (EuclideanSpace ℝ (Fin 3)) := Γ.source ∩ P ⁻¹' O' with hS
  have hSopen : IsOpen S := Γ.open_source.inter (hO'open.preimage P.continuous)
  have hΓj : ∀ v ∈ O', Γ (j v) = Φ v := fun v _ => by rw [hΓΨ, hΨj]
  have hsymm : ∀ v ∈ O', Γ.symm (Φ v) = j v := fun v hv => by
    rw [← hΓj v hv, Γ.left_inv hv.2]
  have hpΓ : Γ (j w) = Φ w := hΓj w hwO'
  have hptarget : Φ w ∈ Γ.target := hpΓ ▸ Γ.map_source hwΓ
  have hder : HasFDerivAt Γ.symm
      (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (Φ w) := by
    refine Γ.hasFDerivAt_symm hptarget ?_
    rw [hsymm w hwO']
    have hΓeq : (Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = Ψ := funext hΓΨ
    rw [hΓeq]
    exact hLA
  have hAn : A.symm n = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hA]
    show n = D (P (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
      p0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) • n
    have hP0 : P (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
      refine Prod.ext ?_ ?_ <;> simp [P]
    have hp00 : p0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 := by simp [p0]
    rw [hP0, map_zero, hp00, one_smul, zero_add]
  have hAD : ∀ u : ℝ × ℝ, A.symm (D u) = j u := fun u => by
    rw [ContinuousLinearEquiv.symm_apply_eq, hA]
    show D u = D (P (j u)) + p0 (j u) • n
    rw [hPj, hp0j, zero_smul, add_zero]
  refine ⟨Γ '' S ∩ Bᶜ, fun x => p0 (Γ.symm x), fun x => P (Γ.symm x),
    p0.comp (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
    P.comp (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)), n,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Γ.isOpen_image_of_subset_source hSopen inter_subset_left).inter hBclosed.isOpen_compl
  · refine ⟨⟨j w, ⟨hwΓ, ?_⟩, hpΓ⟩, ?_⟩
    · show P (j w) ∈ O'
      rw [hPj]
      exact hwO'
    · rintro ⟨v, hv, hvw⟩
      exact hv.2 (hinj hv.1 hw hvw ▸ hwO')
  · exact p0.contDiff.comp_contDiffOn (hΓs.mono fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx.1
      exact Γ.map_source hy.1)
  · exact P.contDiff.comp_contDiffOn (hΓs.mono fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx.1
      exact Γ.map_source hy.1)
  · rintro x ⟨⟨y, hy, rfl⟩, -⟩
    show P (Γ.symm (Γ y)) ∈ O
    rw [Γ.left_inv hy.1]
    exact hy.2.1
  · rintro x ⟨⟨y, hy, rfl⟩, -⟩ hfx
    have hfx' : p0 (Γ.symm (Γ y)) = 0 := hfx
    show Φ (P (Γ.symm (Γ y))) = Γ y
    rw [Γ.left_inv hy.1] at hfx' ⊢
    rw [hΓΨ]
    show Φ (P y) = Φ (P y) + p0 y • n
    rw [hfx', zero_smul, add_zero]
  · intro v hv hvU
    have hvO' : v ∈ O' := by
      by_contra hvO'
      exact hvU.2 ⟨v, ⟨hv, hvO'⟩, rfl⟩
    constructor
    · show p0 (Γ.symm (Φ v)) = 0
      rw [hsymm v hvO', hp0j]
    · show P (Γ.symm (Φ v)) = v
      rw [hsymm v hvO', hPj]
  · exact p0.hasFDerivAt.comp (Φ w) hder
  · exact P.hasFDerivAt.comp (Φ w) hder
  · show p0 (A.symm n) ≠ 0
    rw [hAn]
    simp [p0]
  · intro u
    constructor
    · show p0 (A.symm (D u)) = 0
      rw [hAD, hp0j]
    · show P (A.symm (D u)) = u
      rw [hAD, hPj]

/-- **A parametrized surface is a surface.**  Let `Φ` be a smooth map of the plane into `ℝ³`,
injective on the compact set `K`.  At an interior point `w` of `K` at which the differential of
`Φ` is injective, the image of `K` is a smooth surface near `Φ w`. -/
theorem isSurfaceAt_image_of_injOn {Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ∞ Φ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hinj : InjOn Φ K) {w : ℝ × ℝ} (hw : w ∈ interior K)
    (hd : Function.Injective (fderiv ℝ Φ w)) : IsSurfaceAt (Φ '' K) (Φ w) := by
  obtain ⟨U, f, g, f', g', n, hU, hpU, hf, -, hgO, hfg, hK', hf', -, hn, -⟩ :=
    exists_straightening_of_injOn hΦ hK hinj (interior_subset hw) hd isOpen_interior hw
  refine isSurfaceAt_of_levelSet hU hpU (contMDiffOn_iff_contDiffOn.2 hf) ?_ ?_
  · rw [mfderiv_eq_fderiv, hf'.fderiv]
    exact fun h0 => hn (by rw [h0]; rfl)
  · ext x
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx⟩
      exact ⟨(hK' v hv hx).1, hx⟩
    · rintro ⟨hx0, hx⟩
      exact ⟨⟨g x, interior_subset (hgO x hx), hfg x hx hx0⟩, hx⟩

/-- **A parametrized surface with edge.**  Let `Φ` be a smooth map of the plane into `ℝ³`,
injective on the compact set `K`, and let `w` be a point near which `K` is given by an inequality
`0 ≤ h` and its subset `C` by the equation `h = 0`, where `h` is a smooth function with
`h w = 0` whose differential at `w` is not zero.  If the differential of `Φ` at `w` is
injective, the image of `K` is near `Φ w` a smooth surface with boundary curve the image of
`C`. -/
theorem isSurfaceWithEdgeAt_image_of_injOn {Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiff ℝ ∞ Φ) {K C : Set (ℝ × ℝ)} (hK : IsCompact K) (hinj : InjOn Φ K)
    (hCK : C ⊆ K) {w : ℝ × ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hwV : w ∈ V) {h : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h V) (hhw : h w = 0) (hdh : fderiv ℝ h w ≠ 0)
    (hKV : K ∩ V = {v | 0 ≤ h v} ∩ V) (hCV : C ∩ V = {v | h v = 0} ∩ V)
    (hd : Function.Injective (fderiv ℝ Φ w)) :
    IsSurfaceWithEdgeAt (Φ '' K) (Φ '' C) (Φ w) := by
  have hwK : w ∈ K := by
    have : w ∈ {v | 0 ≤ h v} ∩ V := ⟨hhw.ge, hwV⟩
    exact (hKV ▸ this : w ∈ K ∩ V).1
  obtain ⟨U, f, g, f', g', n, hU, hpU, hf, hg, hgO, hfg, hK', hf', hg', hn, hD⟩ :=
    exists_straightening_of_injOn hΦ hK hinj hwK hd hV hwV
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, fderiv ℝ h w u ≠ 0 := by
    by_contra hall
    exact hdh (ContinuousLinearMap.ext fun u => by_contra fun hu => hall ⟨u, hu⟩)
  have hgw : g (Φ w) = w := (hK' w hwK hpU).2
  have hhg : HasFDerivAt (h ∘ g) ((fderiv ℝ h w).comp g') (Φ w) := by
    have h1 : HasFDerivAt h (fderiv ℝ h w) (g (Φ w)) := by
      rw [hgw]
      exact ((hh.contDiffAt (hV.mem_nhds hwV)).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp (Φ w) hg'
  refine isSurfaceWithEdgeAt_of_levelSet (f := f) (h := h ∘ g) (v := n)
    (w := fderiv ℝ Φ w u) hU hpU (contMDiffOn_iff_contDiffOn.2 hf)
    (contMDiffOn_iff_contDiffOn.2 (hh.comp hg fun x hx => hgO x hx)) ?_ ?_ ?_ ?_ ?_
  · rw [mfderiv_eq_fderiv, hf'.fderiv]
    exact hn
  · rw [mfderiv_eq_fderiv, hf'.fderiv]
    exact (hD u).1
  · rw [mfderiv_eq_fderiv, hhg.fderiv]
    show fderiv ℝ h w (g' (fderiv ℝ Φ w u)) ≠ 0
    rw [(hD u).2]
    exact hu
  · ext x
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx⟩
      obtain ⟨h0, hgv⟩ := hK' v hv hx
      have hvV : v ∈ V := hgv ▸ hgO _ hx
      have hv' : v ∈ {v | 0 ≤ h v} ∩ V := hKV ▸ (⟨hv, hvV⟩ : v ∈ K ∩ V)
      refine ⟨⟨h0, ?_⟩, hx⟩
      show 0 ≤ h (g (Φ v))
      rw [hgv]
      exact hv'.1
    · rintro ⟨⟨hx0, hxh⟩, hx⟩
      have hgK : g x ∈ K ∩ V := hKV ▸ (⟨hxh, hgO x hx⟩ : g x ∈ {v | 0 ≤ h v} ∩ V)
      exact ⟨⟨g x, hgK.1, hfg x hx hx0⟩, hx⟩
  · ext x
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx⟩
      obtain ⟨h0, hgv⟩ := hK' v (hCK hv) hx
      have hvV : v ∈ V := hgv ▸ hgO _ hx
      have hv' : v ∈ {v | h v = 0} ∩ V := hCV ▸ (⟨hv, hvV⟩ : v ∈ C ∩ V)
      refine ⟨⟨h0, ?_⟩, hx⟩
      show h (g (Φ v)) = 0
      rw [hgv]
      exact hv'.1
    · rintro ⟨⟨hx0, hxh⟩, hx⟩
      have hgC : g x ∈ C ∩ V := hCV ▸ (⟨hxh, hgO x hx⟩ : g x ∈ {v | h v = 0} ∩ V)
      exact ⟨⟨g x, hgC.1, hfg x hx hx0⟩, hx⟩

end Knot
