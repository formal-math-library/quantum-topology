/-
Lemmas only: a sheet of a modelled piece carried to the rounding.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.ThickSurface
import Canon.Lemmas.Manifold.MovePoints

/-!
# A sheet carried to the rounding

After a change of the model inside the piece the point at infinity is off the sheet.  The map of
the sheet, read in space, is then smooth everywhere, takes values on the circle over the rounded
part, where its zero set is regular, far out it
stays away from one, and on the frontier its zero set is transversal
to the level of the rounding and to the sutures.  The extension over the open region starts from
this map.

## Main definitions

* `FloerLinks.Lattice.IsCarriedSheet`

## Main results

* `FloerLinks.Lattice.IsModel.trans_of_eqOn`: a change of the model away from the edge.
* `FloerLinks.Lattice.exists_isCarriedSheet`: every sheet of a modelled piece is carried.
-/

noncomputable section

open Set Metric Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The map `g` is the map of the sheet read in space through the model, and its zero set in the
rounded part is regular, bounded and transversal to the frontier and to the sutures. -/
structure IsCarriedSheet (N : ℕ) (κ : ℝ) (L : Layout) (c₀ : Vertex) (P : Piece SphereThree)
    (φ : SphereThree → ℂ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (g : Space → ℂ) : Prop where
  /-- The piece is modelled. -/
  model : IsModel N κ L c₀ P e
  /-- The map is that of the sheet. -/
  eq_sheet : ∀ x y, Canon.toSphereThree y = e x → g y = φ x
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- Over the rounded part it takes values on the circle. -/
  norm_eq_one : ∀ y ∈ roundedPart N κ L.sheets c₀, ‖g y‖ = 1
  /-- The zero set is regular. -/
  regular : ∀ y ∈ roundedPart N κ L.sheets c₀, g y = 1 → fderiv ℝ (fun z => (g z).im) y ≠ 0
  /-- Far out the values keep away from one. -/
  bounded : ∃ r γ : ℝ, 0 < γ ∧ ∀ y ∈ roundedPart N κ L.sheets c₀, r < ‖y‖ → γ ≤ ‖g y - 1‖
  /-- On the frontier the zero set is transversal to the level of the rounding. -/
  transverse : ∀ y ∈ frontier (roundedPart N κ L.sheets c₀), g y = 1 →
    Surjective (fderiv ℝ
      (fun z => (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) z, (g z).im)) y)
  /-- There it is transversal to the sutures. -/
  transverse_sign : ∀ y ∈ frontier (roundedPart N κ L.sheets c₀), g y = 1 →
    P.sign (e.symm (Canon.toSphereThree y)) = 0 →
      Surjective (fderiv ℝ (fun z => (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) z,
        P.sign (e.symm (Canon.toSphereThree z)), (g z).im)) y)

/-- If one function is not negative where another is above its regular value at a zero of the
first, then the derivative of the first is a multiple of that of the second. -/
theorem exists_eq_smul_of_eventually_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F H : E → ℝ} {F' H' : E →L[ℝ] ℝ} {y : E} {a : ℝ} (hF : HasFDerivAt F F' y)
    (hH : HasFDerivAt H H' y) (hFy : F y = a) (hHy : H y = 0) (hne : F' ≠ 0)
    (hev : ∀ᶠ z in 𝓝 y, a ≤ F z → 0 ≤ H z) : ∃ c : ℝ, H' = c • F' := by
  have hpos : ∀ v, 0 < F' v → 0 ≤ H' v := by
    intro v hv
    by_contra! hneg
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
    have hy : y = (fun t : ℝ => y + t • v) 0 := by simp
    have hF₁ : HasDerivAt (fun t : ℝ => F (y + t • v)) (F' v) 0 :=
      (hy ▸ hF).comp_hasDerivAt (f := fun t : ℝ => y + t • v) 0 hline
    have hH₁ : HasDerivAt (fun t : ℝ => H (y + t • v)) (H' v) 0 :=
      (hy ▸ hH).comp_hasDerivAt (f := fun t : ℝ => y + t • v) 0 hline
    have e1 := (hasDerivAt_iff_tendsto_slope.1 hF₁).eventually (lt_mem_nhds hv)
    have e2 := (hasDerivAt_iff_tendsto_slope.1 hH₁).eventually (gt_mem_nhds hneg)
    have e3 : ∀ᶠ t : ℝ in 𝓝[≠] 0, a ≤ F (y + t • v) → 0 ≤ H (y + t • v) := by
      have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝[≠] 0) (𝓝 y) := by
        have := (hline.continuousAt.tendsto).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using this
      exact ht.eventually hev
    have e4 : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono _ fun t (ht : 0 < t) => ne_of_gt ht
    obtain ⟨t, ⟨h1, h2, h3⟩, ht⟩ :=
      (((e1.and (e2.and e3)).filter_mono e4).and self_mem_nhdsWithin).exists
    have ht : (0 : ℝ) < t := ht
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, hFy, hHy] at h1 h2
    rw [lt_div_iff₀ ht, zero_mul] at h1
    rw [div_lt_iff₀ ht, zero_mul] at h2
    linarith [h3 (by linarith)]
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hne
  replace hu : F' u ≠ 0 := hu
  set w := (F' u)⁻¹ • u with hw
  have hw1 : F' w = 1 := by simp [hw, hu]
  refine ⟨H' w, ContinuousLinearMap.ext fun z => ?_⟩
  set k := z - F' z • w with hk
  have hk0 : F' k = 0 := by simp [hk, hw1]
  have hzero : H' k = 0 := by
    by_contra hne'
    have hc : 0 < H' w + 1 := by linarith [hpos w (by rw [hw1]; norm_num)]
    have hs : 0 < |H' k| / (H' w + 1) := div_pos (abs_pos.2 hne') hc
    have h₁ := hpos (k + (|H' k| / (H' w + 1)) • w) (by simp [hk0, hw1, hs])
    have h₂ := hpos (-k + (|H' k| / (H' w + 1)) • w) (by simp [hk0, hw1, hs])
    simp only [map_add, map_neg, map_smul, smul_eq_mul] at h₁ h₂
    have h₃ : |H' k| / (H' w + 1) * H' w < |H' k| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
      nlinarith [abs_pos.2 hne']
    exact absurd (abs_le.2 ⟨by linarith, by linarith⟩ : |H' k| ≤ _) h₃.not_ge
  have : z = k + F' z • w := by simp [hk]
  conv_lhs => rw [this]
  simp [hzero, mul_comm]

/-- A surjective pair stays surjective when its first entry is divided by a number. -/
theorem surjective_prod_of_eq_smul {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A A' : E →L[ℝ] ℝ} {B : E →L[ℝ] V} {c : ℝ}
    (h : A' = c • A) (hs : Surjective (A'.prod B)) : Surjective (A.prod B) := by
  have hc : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu⟩ := hs (1, 0)
    simpa [h] using congrArg Prod.fst hu
  rintro ⟨a, b⟩
  obtain ⟨u, hu⟩ := hs (c * a, b)
  refine ⟨u, ?_⟩
  simpa [h, hc] using hu

/-- A surjective differential on the sphere stays surjective in space, read through a model. -/
theorem surjective_fderiv_comp_symm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : SphereThree → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) {x : SphereThree} {y : Space}
    (h : Canon.toSphereThree y = e x) (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f x)) :
    Surjective (fderiv ℝ (fun z => f (e.symm (Canon.toSphereThree z))) y) := by
  refine (Detection.comp_toSphereThree (g := fun u => f (e.symm u))
    (hf.comp e.symm.contMDiff)).2 y ?_
  have hx : e.symm (Canon.toSphereThree y) = x := by rw [h, e.symm_apply_apply]
  have h1 := mfderiv_comp (Canon.toSphereThree y) (hf.mdifferentiableAt (by simp))
    (e.symm.contMDiff.mdifferentiableAt (by simp) (x := Canon.toSphereThree y))
  have hs' : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f (e.symm (Canon.toSphereThree y))) := by
    rw [hx]
    exact hs
  intro v
  obtain ⟨u, rfl⟩ := hs' v
  obtain ⟨w, rfl⟩ := (e.symm.mfderivToContinuousLinearEquiv (by simp)
    (Canon.toSphereThree y)).surjective u
  exact ⟨w, congrArg (fun T => T w) h1⟩

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- **A change of the model away from the edge.** -/
theorem IsModel.trans_of_eqOn (h : IsModel N κ L c₀ P e)
    {D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {U : Set SphereThree} (hU : IsOpen U)
    (hedge : P.edge ⊆ U) (hD : EqOn D id U) (hside : D '' P.side = P.side) :
    IsModel N κ L c₀ P (D.trans e) := by
  have heq : ∀ x ∈ P.edge, (D.trans e) x = e x := fun x hx => by
    simp [hD (hedge hx)]
  refine ⟨h.pos, h.le_one, ?_, ?_, fun x hx y hy => h.sign_neg x hx y (heq x hx ▸ hy),
    fun x hx y hy => h.sign_pos x hx y (heq x hx ▸ hy), fun x hx y hy hn hp => ?_⟩
  · rw [Diffeomorph.coe_trans, image_comp, hside, h.side]
  · rw [(show EqOn (D.trans e) e P.edge from heq).image_eq, h.edge]
  · rw [heq x hx] at hy
    obtain ⟨w, h₁, h₂, h₃, h₄⟩ := h.transverse x hx y hy hn hp
    refine ⟨w, h₁, h₂, ?_, h₄⟩
    rwa [Filter.EventuallyEq.fderiv_eq (f := fun z => P.sign (e.symm (Canon.toSphereThree z)))]
    have hcont : Continuous fun z => e.symm (Canon.toSphereThree z) :=
      e.symm.continuous.comp Canon.continuous_toSphereThree
    have hmem : e.symm (Canon.toSphereThree y) ∈ U := by
      rw [hy, e.symm_apply_apply]
      exact hedge hx
    filter_upwards [(hU.preimage hcont).mem_nhds hmem] with z hz
    have : D.symm (e.symm (Canon.toSphereThree z)) = e.symm (Canon.toSphereThree z) := by
      conv_lhs => rw [show e.symm (Canon.toSphereThree z) = D (e.symm (Canon.toSphereThree z)) from
        (hD hz).symm]
      rw [D.symm_apply_apply]
    show P.sign ((D.trans e).symm (Canon.toSphereThree z)) = _
    simp [this]

/-- **After a change of the model away from the edge the point at infinity is off the sheet.** -/
theorem IsModel.exists_northPole_notMem_sheet (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hac : ∀ v, IsAcuteAt L.sheets v) (hs : P.IsSheet φ) :
    ∃ e', IsModel N κ L c₀ P e' ∧ (∀ x ∈ P.sheet φ, e' x ≠ SphereThree.northPole) ∧
      ∃ U, IsOpen U ∧ P.edge ⊆ U ∧ EqOn e' e U := by
  set x₀ := e.symm SphereThree.northPole with hx₀
  by_cases hx : x₀ ∈ P.sheet φ
  swap
  · exact ⟨e, h, fun x hxs he => hx (by rwa [hx₀, ← he, e.symm_apply_apply]), univ, isOpen_univ,
      subset_univ _, eqOn_refl _ _⟩
  have hpos : 0 < P.height x₀ := by
    refine lt_of_le_of_ne hx.1 fun he => ?_
    refine northPole_notMem_frontier_roundedSide (c₀ := c₀) hN hac h.pos h.le_one
      L.squares.finite_toSet ?_
    exact h.edge ▸ ⟨x₀, he.symm, e.apply_symm_apply _⟩
  set W := {x | P.height x₀ / 2 < P.height x} with hW
  set U := {x | P.height x < P.height x₀ / 2} with hU
  have hc := P.isCompactSide.contMDiff.continuous
  have hev := Manifold.eventually_exists_diffeomorph_apply_eq
    (I := 𝓡 3) (a := x₀) BoundarylessManifold.isInteriorPoint
    ((isOpen_lt continuous_const hc).mem_nhds (show x₀ ∈ W by simp [hW]; linarith))
  have hfreq : ∃ᶠ b in 𝓝 x₀, φ b ≠ 1 := by
    refine fun hall => hs.regular x₀ hx.1 hx.2 ?_
    have : (fun y => (φ y).im) =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) :=
      hall.mono fun b hb => by simp [not_not.1 hb]
    rw [this.mfderiv_eq]
    exact mfderiv_const
  obtain ⟨b, hb, D, hDb, hDW, -, -⟩ := (hfreq.and_eventually hev).exists
  have hDsymm : ∀ x ∉ W, D.symm x = x := fun x hx => by
    conv_lhs => rw [← hDW x hx]
    rw [D.symm_apply_apply]
  have hWside : W ⊆ P.side := fun x (hx : P.height x₀ / 2 < P.height x) =>
    show 0 ≤ P.height x by linarith
  have hmaps : ∀ (G : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree), (∀ x ∉ W, G x = x) →
      ∀ x ∈ P.side, G x ∈ P.side := fun G hG x hxs => by
    by_cases hxW : x ∈ W
    · refine hWside (by_contra fun hn => hn ?_)
      have e1 : G x = x := G.injective (hG _ hn)
      rwa [e1]
    · rwa [hG x hxW]
  refine ⟨D.symm.trans e, h.trans_of_eqOn (U := U) (isOpen_lt hc continuous_const) ?_ ?_ ?_, ?_,
    U, isOpen_lt hc continuous_const, fun x (hxe : P.height x = 0) => ?_,
    fun x (hxU : P.height x < P.height x₀ / 2) => congrArg e (hDsymm x fun hxW => ?_)⟩
  · intro x (hxe : P.height x = 0)
    show P.height x < _
    linarith
  · exact fun x (hxU : P.height x < P.height x₀ / 2) =>
      hDsymm x fun (hxW : P.height x₀ / 2 < P.height x) => hxU.not_gt hxW
  · refine subset_antisymm (image_subset_iff.2 fun x hx => hmaps _ hDsymm x hx) fun x hx => ?_
    exact ⟨D x, hmaps _ hDW x hx, D.symm_apply_apply x⟩
  · intro x hxs he
    have : D.symm x = x₀ := e.injective (he.trans (e.apply_symm_apply _).symm)
    refine hb ?_
    rw [← hDb, ← this, D.apply_symm_apply]
    exact hxs.2
  · show P.height x < _
    linarith
  · exact hxU.not_gt hxW

/-- **Every sheet of a modelled piece is carried to the rounding**, after a change of the model
away from the edge. -/
theorem exists_isCarriedSheet (hN : 0 < N) (hreg : L.IsRegular) (hs : P.IsSheet φ)
    (h : IsModel N κ L c₀ P e) :
    ∃ e' g, IsCarriedSheet N κ L c₀ P φ e' g ∧
      ∃ U, IsOpen U ∧ P.edge ⊆ U ∧ EqOn e' e U := by
  obtain ⟨e', hm, hnp, heq⟩ := h.exists_northPole_notMem_sheet hN hreg.acute hs
  refine ⟨e', fun z => φ (e'.symm (Canon.toSphereThree z)), ⟨hm,
    fun x y hxy => by simp [hxy], ?_, ?_, ?_, ?_, ?_, ?_⟩, heq⟩
  · exact (Detection.comp_toSphereThree (hs.contMDiff.comp e'.symm.contMDiff)).1
  · intro y hy
    obtain ⟨x, hx, hxy⟩ : Canon.toSphereThree y ∈ e' '' P.side :=
      hm.side ▸ (toSphereThree_mem_roundedSide_iff hreg.acute h.pos h.le_one).2 hy
    show ‖φ _‖ = 1
    rw [← hxy, e'.symm_apply_apply]
    exact hs.norm_eq_one x hx
  · intro y hy hg
    obtain ⟨x, hx, hxy⟩ : Canon.toSphereThree y ∈ e' '' P.side :=
      hm.side ▸ (toSphereThree_mem_roundedSide_iff hreg.acute h.pos h.le_one).2 hy
    have hgx : φ x = 1 := by simpa [← hxy] using hg
    have hne := hs.regular x hx hgx
    have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun u => (φ u).im) x) := by
      let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun u => (φ u).im) x
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (show T ≠ 0 from hne)
      exact fun r => ⟨((show ℝ from r) / T v) • v, (T.map_smul _ _).trans (div_mul_cancel₀ _ hv)⟩
    intro h0
    obtain ⟨u, hu⟩ := surjective_fderiv_comp_symm
      (Complex.imCLM.contDiff.contMDiff.comp hs.contMDiff) e' hxy.symm hsurj (1 : ℝ)
    rw [show fderiv ℝ (fun z => (⇑Complex.imCLM ∘ φ) (e'.symm (Canon.toSphereThree z))) y = 0
      from h0] at hu
    exact zero_ne_one hu
  · -- near infinity the piece is absent or the value is not one
    have hfar : ∃ γ > 0, ∃ U ∈ 𝓝 SphereThree.northPole,
        ∀ z ∈ U, z ∈ e' '' P.side → γ ≤ ‖φ (e'.symm z) - 1‖ := by
      by_cases hx : SphereThree.northPole ∈ e' '' P.side
      · obtain ⟨x, hx, hxe⟩ := hx
        have h1 : 0 < ‖φ x - 1‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun h1 => hnp x ⟨hx, h1⟩ hxe)
        have hcont : Continuous fun z => ‖φ (e'.symm z) - 1‖ :=
          ((hs.contMDiff.continuous.comp e'.symm.continuous).sub continuous_const).norm
        refine ⟨‖φ x - 1‖ / 2, half_pos h1, {z | ‖φ x - 1‖ / 2 < ‖φ (e'.symm z) - 1‖},
          (isOpen_lt continuous_const hcont).mem_nhds ?_, fun z hz _ => le_of_lt hz⟩
        show ‖φ x - 1‖ / 2 < ‖φ (e'.symm SphereThree.northPole) - 1‖
        rw [← hxe, e'.symm_apply_apply]
        exact half_lt_self h1
      · exact ⟨1, one_pos, (e' '' P.side)ᶜ,
          (P.isCompactSide.isCompact.image e'.continuous).isClosed.isOpen_compl.mem_nhds hx,
          fun z hz hz' => absurd hz' hz⟩
    obtain ⟨γ, hγ, U, hU, hUγ⟩ := hfar
    obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 (Canon.tendsto_toSphereThree_cocompact hU)
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    refine ⟨r, γ, hγ, fun y hy hlt => hUγ _ (hKU fun hyK => hlt.not_ge (hr y hyK)) ?_⟩
    exact hm.side ▸ (toSphereThree_mem_roundedSide_iff hreg.acute h.pos h.le_one).2 hy
  all_goals
    intro y hy hg
    obtain ⟨x, (hx : P.height x = 0), hxy⟩ : Canon.toSphereThree y ∈ e' '' P.edge :=
      hm.edge ▸ (toSphereThree_mem_frontier_roundedSide_iff hreg.acute h.pos h.le_one).2 hy
    have hgx : φ x = 1 := by simpa [← hxy] using hg
    obtain ⟨hy₁, hy₂⟩ := (mem_frontier_roundedPart_iff hN hreg.acute h.pos h.le_one).1 hy
    set F := sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) with hFdef
    set H := fun z => P.height (e'.symm (Canon.toSphereThree z)) with hHdef
    set G := fun z => (φ (e'.symm (Canon.toSphereThree z))).im with hGdef
    have hFd : DifferentiableAt ℝ F y := contDiff_sectorValue.differentiable (by simp) y
    have hHc : ContDiff ℝ ∞ H := (Detection.comp_toSphereThree
      (P.isCompactSide.contMDiff.comp e'.symm.contMDiff)).1
    have hGc : ContDiff ℝ ∞ G := (Detection.comp_toSphereThree
      ((Complex.imCLM.contDiff.contMDiff.comp hs.contMDiff).comp e'.symm.contMDiff)).1
    obtain ⟨c, hc⟩ : ∃ c : ℝ, fderiv ℝ H y = c • fderiv ℝ F y := by
      refine exists_eq_smul_of_eventually_nonneg (a := 15 / 16) hFd.hasFDerivAt
        (hHc.differentiable (by simp) y).hasFDerivAt hy₂ (by simp [hHdef, ← hxy, hx]) ?_ ?_
      · intro h0
        obtain ⟨w, hd⟩ := exists_fderiv_sectorValue_neg hN h.pos (hreg.acute (vertexNear N y))
          (o := octantOf N y) (y := y) (by rw [← hFdef, hy₂]; norm_num)
          (by rw [← hFdef, hy₂]; norm_num)
        rw [← hFdef, h0, zero_apply] at hd
        exact lt_irrefl _ hd
      · filter_upwards [eventually_mem_roundedPart_iff hreg.acute h.pos h.le_one hy₁] with z hz hFz
        obtain ⟨u, hu, huz⟩ : Canon.toSphereThree z ∈ e' '' P.side :=
          hm.side ▸ (toSphereThree_mem_roundedSide_iff hreg.acute h.pos h.le_one).2 (hz.1.2 hFz)
        simpa [hHdef, ← huz] using show 0 ≤ P.height u from hu
  · have hsu := surjective_fderiv_comp_symm (f := fun u => (P.height u, (φ u).im))
      (P.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hs.contMDiff))
      e' hxy.symm (hs.transverse x hx hgx)
    rw [show (fun z => (P.height (e'.symm (Canon.toSphereThree z)),
        (φ (e'.symm (Canon.toSphereThree z))).im)) = fun z => (H z, G z) from rfl,
      (hHc.differentiable (by simp) y).fderiv_prodMk (hGc.differentiable (by simp) y)] at hsu
    rw [show (fun z => (F z, (φ (e'.symm (Canon.toSphereThree z))).im)) = fun z => (F z, G z) from
      rfl, hFd.fderiv_prodMk (hGc.differentiable (by simp) y)]
    exact surjective_prod_of_eq_smul hc hsu
  · intro hsign
    set S := fun z => P.sign (e'.symm (Canon.toSphereThree z)) with hSdef
    have hSc : ContDiff ℝ ∞ S :=
      (Detection.comp_toSphereThree (P.contMDiff_sign.comp e'.symm.contMDiff)).1
    have hsu := surjective_fderiv_comp_symm (f := fun u => (P.height u, P.sign u, (φ u).im))
      (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
        (Complex.imCLM.contDiff.contMDiff.comp hs.contMDiff)))
      e' hxy.symm (hs.transverse_sutures x hx (by simpa [hSdef, ← hxy] using hsign) hgx)
    have hSG : DifferentiableAt ℝ (fun z => (S z, G z)) y :=
      (hSc.prodMk hGc).differentiable (by simp) y
    rw [show (fun z => (P.height (e'.symm (Canon.toSphereThree z)), P.sign (e'.symm
        (Canon.toSphereThree z)), (φ (e'.symm (Canon.toSphereThree z))).im))
        = fun z => (H z, S z, G z) from rfl,
      (hHc.differentiable (by simp) y).fderiv_prodMk hSG] at hsu
    rw [show (fun z => (F z, P.sign (e'.symm (Canon.toSphereThree z)),
        (φ (e'.symm (Canon.toSphereThree z))).im)) = fun z => (F z, S z, G z) from rfl,
      hFd.fderiv_prodMk hSG]
    exact surjective_prod_of_eq_smul hc hsu

end FloerLinks.Lattice
