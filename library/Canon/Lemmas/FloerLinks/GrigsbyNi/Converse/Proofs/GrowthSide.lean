/-
Linear sheets as sheets of the side of the complement.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthSheet
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.PairSheets

/-!
# Linear sheets in the complement

The exterior of the tubes is a compact side of the complement of the link, and a linear sheet of
it is a sheet of this side, transversal to the edge along the lines of the tori.

## Main results

* `FloerLinks.GrigsbyNi.isCompactSide_complement`
* `FloerLinks.GrigsbyNi.eulerBound_image_val`
* `FloerLinks.GrigsbyNi.IsLinearSheet.isSideSheet`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {m : ℕ} {L : Link (𝓡 3) SphereThree m}

/-- A function on the sphere read on the complement has the same differential. -/
theorem mfderiv_complement {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : SphereThree → V) (x : L.complement)
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F (x : SphereThree)) :
    (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y : L.complement => F (y : SphereThree)) x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] V) = mfderiv (𝓡 3) 𝓘(ℝ, V) F (x : SphereThree) := by
  have h := mfderiv_comp x hF
    ((contMDiff_subtype_val (n := (∞ : ℕ∞ω))).mdifferentiableAt (x := x) (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact h

/-- The exterior of the tubes is a compact side of the complement. -/
theorem isCompactSide_complement (T : Tube L) {P : Piece SphereThree}
    (hside : P.side = (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ) :
    Chartwise.IsCompactSide fun x : L.complement => P.height (x : SphereThree) := by
  have hP := P.isCompactSide
  refine ⟨hP.contMDiff.comp contMDiff_subtype_val, fun x hx h0 => hP.regular _ hx ?_, ?_⟩
  · exact (mfderiv_complement P.height x (hP.contMDiff.mdifferentiableAt (by simp))).symm.trans h0
  · refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert hP.isCompact using 1
    ext y
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx,
      fun hy => ⟨⟨y, exterior_subset_complement T (hside.subset hy)⟩, hy, rfl⟩⟩

/-- The image in the sphere of a sheet of the side. -/
theorem image_sheet_complement (T : Tube L) {P : Piece SphereThree}
    (hside : P.side = (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ) (φ : SphereThree → ℂ) :
    Subtype.val '' sheet (fun x : L.complement => P.height (x : SphereThree)) (fun x => φ x) =
      {x | x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ x = 1} := by
  rw [← hside]
  ext x
  exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy,
    fun hx => ⟨⟨x, exterior_subset_complement T (hside.subset hx.1)⟩, hx, rfl⟩⟩

/-- An Euler bound of a compact set of an open subspace holds in the whole space. -/
theorem eulerBound_image_val {M : Type} [TopologicalSpace M] {U : TopologicalSpace.Opens M}
    {S : Set U} {a : ℕ} (h : EulerBound S a) : EulerBound (Subtype.val '' S) a := by
  rintro Z hZ ⟨W, hW, rfl⟩
  have he : Subtype.val '' (S ∩ Subtype.val ⁻¹' W) = Subtype.val '' S ∩ W :=
    (image_inter_preimage _ _ _)
  have hc : IsClosed (S ∩ Subtype.val ⁻¹' W) := by
    have : S ∩ Subtype.val ⁻¹' W = Subtype.val ⁻¹' (Subtype.val '' S ∩ W) := by
      rw [preimage_inter, Subtype.val_injective.preimage_image]
    rw [this]
    exact hZ.preimage continuous_subtype_val
  obtain ⟨χ, hχ, hle⟩ := h _ hc ⟨_, hW.preimage continuous_subtype_val, rfl⟩
  exact ⟨χ, hχ.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr he)), hle⟩

/-- The speed of a function along a curve is its differential on the velocity. -/
theorem exists_vector_of_curve {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {g : N → ℝ} {γ : ℝ → N} {f : ℝ → ℝ} {t d : ℝ}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t)
    (hev : (fun x => g (γ x)) =ᶠ[𝓝 t] f) (hd : HasDerivAt f d t) :
    mvfderiv (𝓡 3) g (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = d := by
  have hc := mfderiv_comp t hg hγ
  rw [show g ∘ γ = fun x => g (γ x) from rfl, hev.mfderiv_eq, mfderiv_eq_fderiv,
    hd.hasFDerivAt.fderiv] at hc
  exact (DFunLike.congr_fun hc (1 : ℝ)).symm.trans (one_smul ℝ d)

/-- A line of a tube off the core, in the complement. -/
def lineCurve (T : Tube L) (i : Fin m) (v : ℝ × ℝ) {p : Circle × ℂ} (hp : p.2 ≠ 0) (x : ℝ) :
    L.complement :=
  ⟨T.circleTube i (lineMove v x p), circleTube_mem_complement T i
    (norm_ne_zero_iff.1 (by rw [norm_lineMove]; exact norm_ne_zero_iff.2 hp))⟩

/-- A line of a tube is differentiable in the complement. -/
theorem mdifferentiableAt_lineCurve (T : Tube L) (i : Fin m) (v : ℝ × ℝ) {p : Circle × ℂ}
    (hp : p.2 ≠ 0) (x : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (lineCurve T i v hp) x := by
  exact ((ContMDiffAt.subtypeVal_comp_iff _ (lineCurve T i v hp) x).1
    (contMDiff_lineMove T i v p x)).mdifferentiableAt (by simp)

namespace IsLinearSheet

variable {T : Tube L} {φ : SphereThree → ℂ} {c e : Fin m → ℤ} {a : ℕ}

/-- The map read on the complement is smooth. -/
theorem contMDiff_complement (h : IsLinearSheet T φ c e a) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x : L.complement => φ (x : SphereThree) := fun x =>
  (h.contMDiffOn.contMDiffAt ((L.complement).isOpen.mem_nhds x.2)).comp x
    contMDiff_subtype_val.contMDiffAt

/-- A linear sheet is a sheet of the side of the complement. -/
theorem isSideSheet (h : IsLinearSheet T φ c e a) {P : Piece SphereThree}
    (hside : P.side = (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ)
    (hh : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → P.height (T.circleTube i (z, w)) = ‖w‖ ^ 2 - 1)
    (hfar : ∀ x, (∀ i, x ∉ T.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ P.height x) :
    IsSideSheet (fun x : L.complement => P.height (x : SphereThree))
      (fun x => φ (x : SphereThree)) := by
  have hcpt := isCompactSide_complement T hside
  have hsm := h.contMDiff_complement
  have hn : ∀ x : L.complement, ‖φ (x : SphereThree)‖ = 1 := fun x => h.norm_eq_one _ x.2
  have hreg : ∀ x ∈ sheet (fun x : L.complement => P.height (x : SphereThree)) (fun x => φ x),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : L.complement => nearTurn (φ y)) x ≠ 0 := by
    rintro x ⟨hx, h1⟩
    have hat := h.contMDiffOn.contMDiffAt ((L.complement).isOpen.mem_nhds x.2)
    have hne := mfderiv_nearTurn_ne_zero hat
      (eventually_of_mem ((L.complement).isOpen.mem_nhds x.2) h.norm_eq_one) h1
      (h.regular _ (hside.subset hx) h1)
    exact fun h0 => hne ((mfderiv_complement (fun y => nearTurn (φ y)) x
      (((contDiff_nearTurn.contMDiff.contMDiffAt).comp _ hat).mdifferentiableAt
        (by simp))).symm.trans h0)
  refine ⟨hcpt, hsm, hn, hreg, fun x hx h0 => ?_⟩
  obtain ⟨i, p, ⟨-, hp⟩, hxp⟩ : ∃ i, (x : SphereThree) ∈
      T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ ({1} : Set ℝ)}) :=
    mem_iUnion.1 ((height_eq_zero_iff T hh hfar _).1 h0)
  have hp1 : ‖p.2‖ = 1 := hp
  have hp0 : p.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [hp1]; exact one_ne_zero)
  set v : ℝ × ℝ := (c i, e i)
  set γ := lineCurve T i v hp0
  have hγ0 : γ 0 = x := Subtype.ext (by simp [γ, lineCurve, hxp])
  set q : ℝ := c i * v.1 + e i * v.2
  have hq : q ≠ 0 := by
    rcases h.slope_ne_zero i with hc | he
    · have : (c i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hc
      nlinarith [mul_self_pos.2 this, mul_self_nonneg (e i : ℝ)]
    · have : (e i : ℝ) ≠ 0 := Int.cast_ne_zero.2 he
      nlinarith [mul_self_pos.2 this, mul_self_nonneg (c i : ℝ)]
  have hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y : L.complement => nearTurn (φ y)) x :=
    ((contDiff_nearTurn.contMDiff.comp hsm) x).mdifferentiableAt (by simp)
  have hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y : L.complement => P.height (y : SphereThree)) x :=
    hcpt.contMDiff.mdifferentiableAt (by simp)
  have hone : φ (T.circleTube i p) = 1 := by rw [hxp]; exact hx.2
  have hturn : (fun t => nearTurn (φ (γ t : SphereThree))) =ᶠ[𝓝 0] fun t => q * t := by
    filter_upwards [(continuous_const.mul continuous_id).abs.continuousAt.eventually_lt_const
      (show |q * id (0 : ℝ)| < 1 / 5 by simp)] with t ht
    show nearTurn (φ (T.circleTube i (lineMove v t p))) = q * t
    have h0 : nearTurn (1 : ℂ) = 0 := (eq_one_iff_nearTurn (by simp) (by norm_num)).1 rfl
    rw [h.apply_lineMove i hp0 (by rw [hp1]; norm_num), hone,
      nearTurn_mul_exp (by simp) (by norm_num) (by rw [h0, zero_add]; exact ht), h0, zero_add]
  have hheight : (fun t => P.height (γ t : SphereThree)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    Eventually.of_forall fun t => by
      show P.height (T.circleTube i (lineMove v t p)) = 0
      rw [show lineMove v t p = ((lineMove v t p).1, (lineMove v t p).2) from rfl,
        hh i _ _ (by rw [norm_lineMove, hp1]; norm_num), norm_lineMove, hp1]
      norm_num
  have hγd := mdifferentiableAt_lineCurve T i v hp0 0
  obtain ⟨w, hw⟩ := exists_vector_ne_zero (hcpt.regular x h0)
  have h1 := exists_vector_of_curve (g := fun y : L.complement => nearTurn (φ y)) (γ := γ)
    (by rw [hγ0]; exact hT) hγd hturn ((hasDerivAt_id (0 : ℝ)).const_mul q)
  have h2 := exists_vector_of_curve (g := fun y : L.complement => P.height (y : SphereThree))
    (γ := γ) (by rw [hγ0]; exact hH) hγd hheight (hasDerivAt_const _ _)
  rw [hγ0] at h1 h2
  exact surjective_pair_of_vectors hT hH (by rw [h1]; simpa using hq) h2 hw

end IsLinearSheet

end FloerLinks.GrigsbyNi

end
