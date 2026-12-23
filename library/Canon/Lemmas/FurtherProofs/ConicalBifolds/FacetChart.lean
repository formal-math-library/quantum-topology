/-
Charts of bifolds along the facets of a foam from local equations.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetCover
import Canon.Lemmas.FurtherProofs.FoamMaps.LocalCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootCoordinates
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# Charts along a facet

Near a point of a facet the double cover which is branched along it is the quotient of space-time by
a half turn, in normal coordinates.

## Main result

* `FoamBifolds.exists_isBifoldChart_of_isEquationSystem`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb Manifold FurtherProofs.FoamMaps FurtherProofs.Orbifold
open FarTopology.Excision.PlaneModel

noncomputable section

namespace FoamBifolds

variable {S : Set SpaceTime} {κ : Type} {V : κ → Set SpaceTime} {g : κ → SpaceTime → ℂ}

/-- Four-space as the complex plane times the plane of the first two coordinates. -/
private def planeEquiv : (ℂ × ℝ × ℝ) ≃L[ℝ] Coord 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun q := pt q.2.1 q.2.2 q.1.re q.1.im
      invFun x := (⟨x 2, x 3⟩, x 0, x 1)
      map_add' q r := FlatModel.coord_ext fun k => by fin_cases k <;> rfl
      map_smul' a q := FlatModel.coord_ext fun k => by fin_cases k <;> simp
      left_inv _ := rfl
      right_inv x := FlatModel.coord_ext fun k => by fin_cases k <;> rfl }

/-- **Local equations of a facet give charts**: the double cover which is branched along it is the
quotient by the sign change of two axes, in normal coordinates. -/
theorem exists_isBifoldChart_of_isEquationSystem (hg : IsEquationSystem 𝓘(ℝ, SpaceTime) S V g)
    {k : κ} {p : SpaceTime} (hp : p ∈ S ∩ V k) :
    ∃ (c : Coord 4 → SpaceTime) (D : Set (Coord 4)) (q : Coord 4 → Coord 4)
      (ψ : Coord 4 → SpaceTime), 0 ∈ D ∧ c 0 = p ∧
        IsBifoldChart 𝓘(ℝ, SpaceTime) S {2, 3} D c ∧ (∀ x ∈ D, IsCoverAt S V g c x) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, SpaceTime) ∞ ψ 0 ∧
            IsSquareAcross {2, 3} q ∧ ∀ᶠ v in 𝓝 0, c v = ψ (q v) := by
  have hT : Module.finrank ℝ SpaceTime = Module.finrank ℝ (ℝ × ℝ) + 2 := by simp
  have hgc : ∀ᶠ z in 𝓝 p, ContMDiffAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ℂ) ∞ (g k) z := by
    filter_upwards [(hg.isOpen k).mem_nhds hp.2] with z hz
    exact (hg.contMDiffOn k).contMDiffAt ((hg.isOpen k).mem_nhds hz)
  obtain ⟨t, ht, ht0⟩ := exists_coordinates hT (hg.surjective hp.2 hp.1)
  obtain ⟨Φ, hpΦ, hΦ⟩ := isLocalDiffeomorphAt_prodMk hT hgc
    (ht.mono fun z hz => hz.sub contMDiffAt_const) (s := fun z => t z - t p) (y := p)
    fun v hv hv' => ht0 v hv (by
      rw [mfderiv_eq_fderiv, fderiv_sub_const] at hv'
      rwa [mfderiv_eq_fderiv])
  have hΦ0 : Φ p = 0 :=
    (hΦ hpΦ).symm.trans (Prod.ext ((hg.eq_zero_iff hp.2).2 hp.1) (sub_self _))
  -- the points over which the chart is the square in these coordinates
  let O : Set (Coord 4) := planeEquiv.symm ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' V k)
  have hO : IsOpen O := (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
    (hg.isOpen k)).preimage planeEquiv.symm.continuous
  have h0 : square 0 = 0 := FlatModel.coord_ext fun k => by fin_cases k <;> simp [square]
  have h0O : 0 ∈ O := by
    rw [mem_preimage, map_zero, ← hΦ0]
    exact ⟨Φ.map_source hpΦ, (congrArg (· ∈ V k) (Φ.left_inv hpΦ)).mpr hp.2⟩
  have hgO {y : Coord 4} (hy : y ∈ O) :
      g k (Φ.symm (planeEquiv.symm y)) = (planeEquiv.symm y).1 :=
    (congrArg Prod.fst (hΦ (Φ.map_target hy.1))).trans (congrArg Prod.fst (Φ.right_inv hy.1))
  have he (x : Coord 4) : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ planeEquiv.symm x :=
    planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph x
  have hψ {y : Coord 4} (hy : y ∈ O) : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, SpaceTime) ∞
      (Φ.symm ∘ planeEquiv.symm) y := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ × ℝ)) ∞
        planeEquiv.symm y := by
      have h := he y
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h1.comp (hg := ⟨Φ.symm, hy.1, eqOn_refl _ _⟩)
  have hsq (x : Coord 4) :
      planeEquiv.symm (square x) = ((planeEquiv.symm x).1 ^ 2, (planeEquiv.symm x).2) := by
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · change square x 2 = (((⟨x 2, x 3⟩ : ℂ)) ^ 2).re
      simp [square, pow_two]
    · change square x 3 = (((⟨x 2, x 3⟩ : ℂ)) ^ 2).im
      simp only [square, pow_two, Complex.mul_im]
      simp
      ring
  refine ⟨Φ.symm ∘ planeEquiv.symm ∘ square, square ⁻¹' O, square, Φ.symm ∘ planeEquiv.symm, ?_, ?_,
    ?_, fun x hx => ?_, hψ h0O, StatementNotions.ConicalBifold.isSquareAcross_square,
    .of_forall fun _ => rfl⟩
  · rwa [mem_preimage, h0]
  · rw [Function.comp_apply, Function.comp_apply, h0, map_zero, ← hΦ0]
    exact Φ.left_inv hpΦ
  · refine isBifoldChart_of_injOn planeAtlas () (hO.preimage contDiff_square.continuous)
      (subset_univ _) (fun s hs x hx => ?_) ?_ (fun x hx => hψ hx) fun x hx => ?_
    · exact (congrArg (· ∈ O) ((planeAtlas.chart_eq_iff () x trivial _ trivial).2
        ⟨s, hs, rfl⟩)).mp hx
    · have h1 : InjOn (Φ.symm ∘ planeEquiv.symm) (planeEquiv.symm ⁻¹' Φ.target) :=
        Φ.toPartialEquiv.symm.injOn.comp planeEquiv.symm.injective.injOn fun y hy => hy
      exact h1.mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)
    · refine (hg.eq_zero_iff hx.2).symm.trans ((congrArg (· = 0) (hgO hx)).to_iff.trans ?_)
      exact Complex.ext_iff
  · have h1 : IsRootAt 𝓘(ℝ, ℂ × ℝ × ℝ) 𝓘(ℝ, SpaceTime) (fun q => Φ.symm (q.1 ^ 2, q.2)) (g k)
        Prod.fst (planeEquiv.symm x) :=
      isRootAt_fst (fun u hu => (congrArg Prod.fst (hΦ hu)).symm) ((congrArg (· ∈ Φ.target)
        (hsq x)).mp hx.1)
    exact isCoverAt_of_isRootAt hg hx.2 ((h1.comp (he x)).congr (.of_forall fun y =>
      congrArg Φ.symm (hsq y)))

end FoamBifolds
