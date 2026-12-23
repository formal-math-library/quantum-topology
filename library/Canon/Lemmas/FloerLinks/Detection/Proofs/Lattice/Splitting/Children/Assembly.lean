/-
A new region as the model of a child.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Child
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Frames

/-!
# Children models

Let a smooth function on the three-sphere be positive inside and zero on the edge of the rounding
of a new region, with the level sets of its shares, and let it be crossed, with frames, with the
cut of a piece that is itself carried to the cut of the parent.  A sign on the edge that has the
signs of the faces where only one sign is near and, where it opposes the suture function of that
cut, grows with it along a tangent, makes the regions models of children of the parent under one
diffeomorphism, under which they cover the cut.  If the sheet of the model never takes the value
`-1` and its carrying map keeps the side of the sheet, the diffeomorphism keeps it.

## Main results

* `FloerLinks.Lattice.exists_isModel_of_sign`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The differential of the inverse stereographic projection at a point. -/
def pushForward (y : Space) : Space →L[ℝ] TangentSpace (𝓡 3) (Canon.toSphereThree y) :=
  mfderiv (𝓡 3) (𝓡 3) Canon.toSphereThree y

/-- A derivative in space is the derivative on the sphere of the pushed vector. -/
theorem fderiv_comp_toSphereThree {f : SphereThree → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (y w : Space) :
    fderiv ℝ (fun z => f (Canon.toSphereThree z)) y w =
      mvfderiv (𝓡 3) f (Canon.toSphereThree y) (pushForward y w) := by
  have h := mfderiv_comp y (hf.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (Canon.toSphereThree y))
    (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun D : Space →L[ℝ] ℝ => D w) h

/-- Every vector at a point in space of the sphere is pushed from space. -/
theorem exists_pushForward_eq (y : Space)
    (v : TangentSpace (𝓡 3) (Canon.toSphereThree y)) : ∃ w, pushForward y w = v :=
  (LinearMap.injective_iff_surjective
    (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      pushForward y).toLinearMap)).1 (Canon.mfderiv_toSphereThree_injective y) v

/-- **The new regions model children.** -/
theorem exists_isModel_of_sign {N : ℕ} {κ : ℝ} {P P₁ : Piece SphereThree}
    {φ φ₁ : SphereThree → ℂ} {ε δ g₀ : ℝ} (hf : P.filled = ∅) (hφ : P.IsSheet φ)
    (hε : P.IsAdmissibleWidth φ ε) (hφ₁ : P₁.IsSheet φ₁) (hδ : P₁.IsAdmissibleWidth φ₁ δ)
    (hg₀ : 0 < g₀) {D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hD : CarriesSide D (P₁.cutHeight φ₁ δ) (P₁.cutSign φ₁) (P.cutHeight φ ε) (P.cutSign φ))
    {L : Layout} {u S : SphereThree → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hnonneg : ∀ x, 0 ≤ u x → 0 ≤ P₁.height x ∧ g₀ < Piece.cutGauge φ₁ x)
    (hpos : ∀ x, 0 < u x → 0 < P₁.height x)
    (hraise : ∀ x, 0 < P₁.height x → 0 < Piece.cutGauge φ₁ x →
      u x * P₁.cutHeight φ₁ δ x ≤ 0 →
      ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧ 0 < mvfderiv (𝓡 3) (P₁.cutHeight φ₁ δ) x v)
    (hframe : ∀ x, P₁.cutSign φ₁ x = 0 → (u x = 0 ∨ (0 < P₁.height x ∧
        0 < Piece.cutGauge φ₁ x ∧ u x * P₁.cutHeight φ₁ δ x ≤ 0)) →
      HasFrame P₁ φ₁ δ u (fun _ => ⊤) x)
    (hsame : ∀ x, u x = 0 → S x * P₁.cutSign φ₁ x ≤ 0 →
      ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧ 0 < mvfderiv (𝓡 3) S x w ∧
        0 < Piece.cutGauge φ₁ x * mvfderiv (𝓡 3) (P₁.cutSign φ₁) x w -
          P₁.cutSign φ₁ x * mvfderiv (𝓡 3) (Piece.cutGauge φ₁) x w)
    (hneg : ∀ y, u (Canon.toSphereThree y) = 0 → IsPureAt N κ L y true →
      S (Canon.toSphereThree y) < 0)
    (hposSign : ∀ y, u (Canon.toSphereThree y) = 0 → IsPureAt N κ L y false →
      0 < S (Canon.toSphereThree y))
    (hmixed : ∀ y, u (Canon.toSphereThree y) = 0 → ¬IsPureAt N κ L y true →
      ¬IsPureAt N κ L y false → ∃ w : Space, (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) ∧
        fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 ∧
          0 < fderiv ℝ (fun z => S (Canon.toSphereThree z)) y w ∧ 0 ≤ balanceSlope N κ L y w) :
    ∃ e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      (∀ x, 0 ≤ P.cutHeight φ ε x → 0 ≤ u (e' x)) ∧
      ((∀ x ∈ P₁.side, φ₁ x ≠ -1) →
        KeepsPositiveInside D (P₁.cutHeight φ₁ δ) (fun x => (φ₁ x).im) (fun x => (φ x).im) →
        KeepsPositiveInside e' (P.cutHeight φ ε) (fun x => (φ x).im) fun x => (φ₁ x).im) ∧
      ∀ (c : Vertex) (x₀ : SphereThree), 0 ≤ u x₀ →
        roundedSide N κ L.sheets c = connectedComponentIn {x | 0 ≤ u x} x₀ →
        frontier (roundedSide N κ L.sheets c) =
          connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0} →
        (∀ y w, Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) →
          fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 →
          fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0) →
        ∃ P', P.IsChildOfWidth φ ε P' ∧ IsModel N κ L c P' e' := by
  set Sc := scaledSign g₀ P₁ φ₁
  obtain ⟨E, hE, hSc, hstay, hut, -⟩ := exists_carriesSide_of_frames hφ₁ hδ hg₀ hu hnonneg hpos hu0
    hraise (V := fun _ => ⊤)
    (M := {x | P₁.cutSign φ₁ x = 0 ∧ (u x = 0 ∨ (0 < P₁.height x ∧
      0 < Piece.cutGauge φ₁ x ∧ u x * P₁.cutHeight φ₁ δ x ≤ 0))})
    (fun x hs h => ⟨hs, h⟩) fun x hx h => hframe x hx.1 h
  -- the scaled suture function is moved to the given sign
  have hd : ∀ {f : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x (mvfderiv (𝓡 3) f x) := fun hf x =>
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hgrow : ∀ x, u x = 0 → S x * Sc x ≤ 0 → ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧
      0 < mvfderiv (𝓡 3) S x w ∧ 0 < mvfderiv (𝓡 3) Sc x w := by
    intro x hx hle
    have hgx := (hnonneg x hx.ge).2
    have hb := inv_pos.2 (boundedGauge_pos hg₀ φ₁ x)
    obtain ⟨w, hw, hwS, hwc⟩ := hsame x hx (by
      have h : S x * P₁.cutSign φ₁ x * (boundedGauge g₀ φ₁ x)⁻¹ ≤ 0 := by
        rw [mul_assoc]; exact hle
      by_contra! hpos'
      exact h.not_gt (mul_pos hpos' hb))
    refine ⟨w, hw, hwS, ?_⟩
    set G := Piece.cutGauge φ₁
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Piece.contMDiff_cutGauge hφ₁.contMDiff
    have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P₁.cutSign φ₁) :=
      Piece.contMDiff_cutSign hφ₁.contMDiff
    have hGx : 0 < G x := hg₀.trans hgx
    have he : (fun z => G z * Sc z) =ᶠ[𝓝 x] P₁.cutSign φ₁ := by
      filter_upwards [(isOpen_lt continuous_const hG.continuous).mem_nhds hgx] with z hz
      simp only [Sc, scaledSign, boundedGauge_of_le hg₀ (le_of_lt hz)]
      show G z * (P₁.cutSign φ₁ z * (G z)⁻¹) = P₁.cutSign φ₁ z
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ (hg₀.trans hz).ne', mul_one]
    have h : G x * mvfderiv (𝓡 3) Sc x w + Sc x * mvfderiv (𝓡 3) G x w =
        mvfderiv (𝓡 3) (P₁.cutSign φ₁) x w :=
      congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D w)
        (hasMFDerivAt_unique ((hd hG x).mul (hd hSc x)) ((hd hC x).congr_of_eventuallyEq he))
    refine pos_of_mul_pos_right (a := G x * G x) ?_ (mul_self_nonneg _)
    have : G x * G x * mvfderiv (𝓡 3) Sc x w = G x * mvfderiv (𝓡 3) (P₁.cutSign φ₁) x w -
        P₁.cutSign φ₁ x * mvfderiv (𝓡 3) G x w := by
      linear_combination G x * h - mvfderiv (𝓡 3) G x w * he.eq_of_nhds
    rw [this]
    exact hwc
  have hgrowT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u x = 0 → (1 - t) * S x + t * Sc x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u z, (1 - t) * S z + t * Sc z)) x) := by
    intro t ht x hx h0
    obtain ⟨w, hw, hwS, hwc⟩ := hgrow x hx (by
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp at h0
        simp [h0]
      · by_contra! hpos'
        have h2 : S x * ((1 - t) * S x + t * Sc x) = 0 := by rw [h0, mul_zero]
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (mul_self_nonneg (S x)), mul_pos ht0 hpos'])
    refine surjective_prod_of_tangent hu
      ((contMDiff_const.mul hS).add (contMDiff_const.mul hSc)) (hu0 x hx) hw ?_
    have he : mvfderiv (𝓡 3) (fun z => (1 - t) * S z + t * Sc z) x w =
        (1 - t) * mvfderiv (𝓡 3) S x w + t * mvfderiv (𝓡 3) Sc x w :=
      congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D w)
        (((hd hS x).const_smul (1 - t)).add ((hd hSc x).const_smul t)).mfderiv
    rw [he]
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa using hwS.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hwS.le)
        (mul_pos ht0 hwc)).ne'
  obtain ⟨E', hE', hkeep'⟩ := exists_carriesSide_keepsPositiveInside (H := fun _ => u)
    (S := fun t z => (1 - t) * S z + t * Sc z) (hu.comp contMDiff_snd)
    (((contMDiff_const.sub contMDiff_fst).mul (hS.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hSc.comp contMDiff_snd)))
    (fun _ _ x hx => hu0 x hx) hgrowT
  have hE'' : CarriesSide E' u S u Sc := by simpa using hE'
  have hED := (hE''.trans hE).trans hD
  have hutS : ∀ x, u x = 0 → S x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u z, S z)) x) := fun x hx hs => by
    obtain ⟨w, hw, hwS, -⟩ := hgrow x hx (by simp [hs])
    exact surjective_prod_of_tangent hu hS (hu0 x hx) hw hwS.ne'
  set F := (E'.trans E).trans D
  refine ⟨F.symm, fun x hx => ?_, fun hne hD' => ?_, fun c x₀ hx₀ hside hedge hlevel => ?_⟩
  · have h := hED (F.symm x)
    rw [show ((E'.trans E).trans D) (F.symm x) = x from F.apply_symm_apply x] at h
    exact hx.eq_or_lt.elim (fun e => (h.2.1.1 e.symm).ge) fun e => (h.1.1 e).le
  · have hne0 : ∀ x, 0 < u x → (φ₁ x).im ≠ 0 := fun x hx =>
      im_ne_zero_of_cutGauge_pos hφ₁ hne (hnonneg x hx.le).1 (hg₀.trans (hnonneg x hx.le).2)
    have hkE : KeepsPositiveInside E u (fun x => (φ₁ x).im) fun x => (φ₁ x).im := fun x hx => by
      set U := {y | 0 < P₁.height y ∧ 0 < Piece.cutGauge φ₁ y}
      have hmem : x ∈ U := ⟨hpos x hx, hg₀.trans (hnonneg x hx.le).2⟩
      have hU : ∀ y ∈ connectedComponentIn U x, (φ₁ y).im ≠ 0 := fun y hy =>
        im_ne_zero_of_cutGauge_pos hφ₁ hne (connectedComponentIn_subset U x hy).1.le
          (connectedComponentIn_subset U x hy).2
      have hc : Continuous fun y => (φ₁ y).im :=
        Complex.continuous_im.comp hφ₁.contMDiff.continuous
      have key : ∀ a ∈ connectedComponentIn U x, ∀ b ∈ connectedComponentIn U x,
          0 < (φ₁ a).im → 0 < (φ₁ b).im := fun a ha b hb h => by
        by_contra hle
        obtain ⟨z, hz, h0⟩ := isPreconnected_connectedComponentIn.intermediate_value hb ha
          hc.continuousOn ⟨not_lt.1 hle, h.le⟩
        exact hU z hz h0
      exact ⟨key _ (hstay x hx) _ (mem_connectedComponentIn hmem),
        key _ (mem_connectedComponentIn hmem) _ (hstay x hx)⟩
    have hk' : KeepsPositiveInside E' u (fun x => (φ₁ x).im) fun x => (φ₁ x).im :=
      hkeep' (fun _ x => (φ₁ x).im)
        (Complex.continuous_im.comp (hφ₁.contMDiff.continuous.comp continuous_snd))
        fun _ _ x hx => hne0 x hx
    exact (((hk'.trans hkE hE'').trans hD' (hE''.trans hE)).symm hED)
  obtain ⟨P', hc, -, hs', he', C, hC, hsign⟩ := exists_child_of_isotopic hf hφ hε
    F hu hS hu0 hutS (fun x => ⟨(hED x).1, (hED x).2.1⟩) (fun x hx => (hED x).2.2 hx) hx₀
  have hback : ∀ A : Set SphereThree, F.symm '' (F '' A) = A := fun A => by
    rw [image_image]; simp
  have hside' : F.symm '' P'.side = roundedSide N κ L.sheets c := by rw [hside, ← hs', hback]
  have hedge' : F.symm '' P'.edge = frontier (roundedSide N κ L.sheets c) := by
    rw [hedge, ← he', hback]
  have hmem : ∀ x ∈ P'.edge, ∀ y, Canon.toSphereThree y = F.symm x →
      Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) ∧
      u (Canon.toSphereThree y) = 0 ∧ P'.sign x = C * S (Canon.toSphereThree y) := by
    intro x hx y hy
    have h := hedge'.le ⟨x, hx, hy.symm⟩
    refine ⟨h, (hedge.le h).2, ?_⟩
    rw [← hsign, hy, F.apply_symm_apply]
  refine ⟨P', hc, ⟨hκ, hκ', hside', hedge', fun x hx y hy hp => ?_,
    fun x hx y hy hp => ?_, fun x hx y hy hn hn' => ?_⟩⟩
  · obtain ⟨-, h0, hv⟩ := hmem x hx y hy
    rw [hv]
    exact mul_neg_of_pos_of_neg hC (hneg y h0 hp)
  · obtain ⟨-, h0, hv⟩ := hmem x hx y hy
    rw [hv]
    exact mul_pos hC (hposSign y h0 hp)
  · obtain ⟨hfr, h0, -⟩ := hmem x hx y hy
    obtain ⟨w, hw, hw0, hw1, hbal⟩ := hmixed y h0 hn hn'
    refine ⟨w, hw, hlevel y w hfr hw0, ?_, hbal⟩
    have hfun : (fun z => P'.sign (F.symm.symm (Canon.toSphereThree z))) =
        fun z => C * S (Canon.toSphereThree z) := funext fun z => hsign _
    rw [hfun]
    have hdS : DifferentiableAt ℝ (fun z => S (Canon.toSphereThree z)) y :=
      ((hS.comp Canon.contMDiff_toSphereThree).contDiff.differentiable (by simp)) y
    rw [fderiv_const_mul hdS, smul_apply, smul_eq_mul]
    exact mul_pos hC hw1

end FloerLinks.Lattice

end
