/-
The Artin generators of the group of a closed braid are inverses of meridians.
-/
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.Braid.PageCircle
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.Multivariable
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.PeripheralLoops

/-!
# The generators of the group of a closed braid and the meridians

Let `L` be the closed braid of a non-empty word `w` on `n` strands.  Its group has the
presentation by the Artin relators of `w` (`Braid.IsClosedBraid.exists_mulEquiv_presentedGroup`),
in which the generator `x_k` is the class of the slice of a small circle of the page about the
slot `k`, run through counterclockwise.  The tube of `Braid.IsClosedBraidFrom.exists_tube` has its
meridian discs in the half-planes of the axis, and the direction of the strands, the vertical
direction and the direction away from the axis form a positive frame; seen in the page, whose
real axis points towards the axis of the closed braid, the meridian circle of the tube over the
slot `k` is therefore the circle about `k` run through clockwise.  Hence the inverse of every
generator `x_k` is a meridian of the component through the slot `k`, with the same sign for all
slots.

* `FundamentalGroup.exists_path_of_freeHomotopy`: freely homotopic loops are conjugate.
* `Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_slotCircle`: the generators as slices of
  the circles about the slots.
* `Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_meridianClass`: the meridian classes of
  the tube, in space.
* `Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_isMeridian`: the inverses of the
  generators are meridians, in the 3-sphere.
-/

open scoped Manifold
open unitInterval

namespace FurtherProofs.RationalSurgery.FundamentalGroup

open _root_.FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Loops joined by a free homotopy are conjugate: the class of the first loop is carried to
the class of the second along some path between their base points. -/
theorem exists_path_of_freeHomotopy (K : C(I × I, X)) (hK : ∀ r, K (r, 0) = K (r, 1))
    {y₀ y₁ : X} (γ₀ : Path y₀ y₀) (γ₁ : Path y₁ y₁) (h₀ : ∀ s, γ₀ s = K (0, s))
    (h₁ : ∀ s, γ₁ s = K (1, s)) :
    ∃ δ : Path y₀ y₁, fundamentalGroupMulEquivOfPath δ
      (fromPath (Path.Homotopic.Quotient.mk γ₀)) = fromPath (Path.Homotopic.Quotient.mk γ₁) :=
  ⟨{ toFun := fun r => K (r, 0)
     continuous_toFun := K.continuous.comp (by fun_prop)
     source' := by rw [← h₀ 0, γ₀.source]
     target' := by rw [← h₁ 0, γ₁.source] },
    transport_of_freeHomotopy K hK γ₀ γ₁ _ h₀ h₁ fun _ => rfl⟩

end FurtherProofs.RationalSurgery.FundamentalGroup

namespace FurtherProofs.RationalSurgery.Braid

open _root_.Braid
open FurtherProofs.RationalSurgery
open Straighten _root_.FundamentalGroup FurtherProofs.RationalSurgery.FundamentalGroup ClosedBraid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The slices of the circles about the slots, at a given slice.**  In a presentation `e` of
the group of a link at the base point of a slice `ζ` of the page, read off by `ψ` and the
crossing function `Ψ` as in `Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_slice`, a loop
that is the slice of a small circle about the slot `k` is carried to `e x_k` along some path. -/
theorem exists_path_slotCircle_of_slice
    {ζ : C(↥(page n), ↥(L.carrierᶜ))}
    {ψ : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ ≃* FreeGroup (Fin n)}
    {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    {e : PresentedGroup (Set.range (artinRelator w)) ≃*
      FundamentalGroup ↥(L.carrierᶜ) (ζ ⟨base n, base_mem_page n⟩)}
    (hζ : ∀ q, (ζ q : EuclideanSpace ℝ (Fin 3)) = wordChart w (q, 1 / 4))
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = MulOpposite.op (side k b * (side k a)⁻¹))
    (hψΨ : ∀ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n),
      ψ (VanKampen.loopClass (base_mem_page n) l hl) = (Ψ _ _ l).unop)
    (he : ∀ g, e (PresentedGroup.mk _ (ψ g)) = FundamentalGroup.map ζ _ g)
    (k : Fin n) (δ : ℝ) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (b : ↥(L.carrierᶜ)) (μ : Path b b)
    (hμ : ∀ t, (μ t : EuclideanSpace ℝ (Fin 3)) =
      cylMap n w.length (wordMap w (1 / 4) (slotCircle k δ t), 1 / 4)) :
    ∃ γ : Path b (ζ ⟨base n, base_mem_page n⟩), fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk μ)) = e (PresentedGroup.of k) := by
  set q₀ : ℂ := (k.val : ℂ) - δ * Complex.I with hq₀
  have hc := fun t => slotCircle_mem_page k hδ hδ8 t
  have hq₀p : q₀ ∈ page n := by simpa using hc 0
  have hbase_re : (base n).re = n - 1 / 4 := rfl
  have hbase_im : (base n).im = -2 := rfl
  -- the segment from the base point of the page to the point below the slot
  have haC : ∀ t, Path.segment (base n) q₀ t ∈ pageCut n := by
    intro t
    have hre : (Path.segment (base n) q₀ t).re = (1 - (t : ℝ)) * (base n).re + t * q₀.re := by
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    have him : (Path.segment (base n) q₀ t).im = (1 - (t : ℝ)) * (base n).im + t * q₀.im := by
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    have hq₀re : q₀.re = k.val := by simp [hq₀]
    have hq₀im : q₀.im = -δ := by simp [hq₀]
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have ht0 := t.2.1
    have ht1 := t.2.2
    refine mem_pageCut_of_im_neg ?_ ?_
    · rw [hre, hbase_re, hq₀re]
      nlinarith
    · rw [him, hbase_im, hq₀im]
      nlinarith
  have hcutpage : pageCut n ⊆ page n := by
    rw [← pageCut_union_sheet n]
    exact Set.subset_union_left
  have haP : ∀ t, Path.segment (base n) q₀ t ∈ page n := fun t => hcutpage (haC t)
  set aC : Path (base n) q₀ := Path.segment (base n) q₀ with haCdef
  let a : Path (⟨base n, base_mem_page n⟩ : ↥(page n)) ⟨q₀, hq₀p⟩ := aC.subtypeMk haP
  let c : Path (⟨q₀, hq₀p⟩ : ↥(page n)) ⟨q₀, hq₀p⟩ := (slotCircle k δ).subtypeMk hc
  -- the loop of the page: to the circle, around it, and back
  set μC : Path (base n) (base n) := aC.trans ((slotCircle k δ).trans aC.symm) with hμC
  have hμP : ∀ t, μC t ∈ page n :=
    Path.trans_mem haP (Path.trans_mem hc (Path.symm_mem haP))
  have hΨμ : Ψ _ _ μC = MulOpposite.op (FreeGroup.of k) := by
    rw [hμC, hM _ _ haP (Path.trans_mem hc (Path.symm_mem haP)), hM _ _ hc (Path.symm_mem haP),
      hC aC haC, hC aC.symm (Path.symm_mem haC), cocycle_slotCircle hM hH hC hS k hδ hδ8,
      one_mul, mul_one]
  have h1 : e (PresentedGroup.of k) = fundamentalGroupMulEquivOfPath
      (a.map ζ.continuous).symm
      (fromPath (Path.Homotopic.Quotient.mk (c.map ζ.continuous))) := by
    have h2 : (PresentedGroup.of k : PresentedGroup (Set.range (artinRelator w))) =
        PresentedGroup.mk _ (ψ (VanKampen.loopClass (base_mem_page n) μC hμP)) := by
      rw [hψΨ μC hμP, hΨμ]
      rfl
    rw [h2, he, fundamentalGroupMulEquivOfPath_mk, Path.symm_symm]
    have e0 : μC.subtypeMk hμP = a.trans (c.trans a.symm) := by
      rw [Path.subtypeMk_trans aC _ haP (Path.trans_mem hc (Path.symm_mem haP)),
        Path.subtypeMk_trans _ _ hc (Path.symm_mem haP)]
      rfl
    show fromPath (Path.Homotopic.Quotient.mk ((μC.subtypeMk hμP).map ζ.continuous)) = _
    rw [e0, Path.map_trans, Path.map_trans, Path.map_symm]
  -- the given loop is the slice of the circle
  have hpt : ∀ t, μ t = (c.map ζ.continuous) t := by
    intro t
    apply Subtype.ext
    rw [hμ t]
    show _ = (ζ ⟨slotCircle k δ t, hc t⟩ : EuclideanSpace ℝ (Fin 3))
    rw [hζ]
    rfl
  have hb : b = ζ ⟨q₀, hq₀p⟩ := by simpa using hpt 0
  subst hb
  have hμc : μ = c.map ζ.continuous := Path.ext (funext hpt)
  subst hμc
  exact ⟨(a.map ζ.continuous).symm, h1.symm⟩

/-- **The generators of the group of a closed braid are slices of the circles about the slots.**
For the closed braid `L` of a non-empty word `w` on `n` strands there are a base point `y` of
the complement and a presentation `e` of its fundamental group at `y` by the Artin relators of
`w` such that every loop of the complement that is the slice at the depth `1 / 4` of a small
circle of the page about the slot `k`, run through counterclockwise from the point below `k`,
is carried to the generator `x_k` along some path to the base point. -/
theorem IsClosedBraid.exists_mulEquiv_presentedGroup_slotCircle (hw : w ≠ [])
    (hL : IsClosedBraid w L) :
    ∃ (y : L.complement)
      (e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup L.complement y),
      ∀ (k : Fin n) (δ : ℝ), 0 < δ → δ ≤ 1 / 8 → ∀ (b : L.complement) (μ : Path b b),
        (∀ t, (μ t : EuclideanSpace ℝ (Fin 3)) =
          cylMap n w.length (wordMap w (1 / 4) (slotCircle k δ t), 1 / 4)) →
        ∃ γ : Path b y, fundamentalGroupMulEquivOfPath γ
          (fromPath (Path.Homotopic.Quotient.mk μ)) = e (PresentedGroup.of k) := by
  obtain ⟨ζ, ψ, Ψ, e, hζ, hM, hH, hC, hS, hψΨ, -, he⟩ :=
    hL.exists_mulEquiv_presentedGroup_slice hw
  exact ⟨ζ ⟨base n, base_mem_page n⟩, e,
    exists_path_slotCircle_of_slice hζ hM hH hC hS hψΨ he⟩

/-- **The meridians of a tube, at a given presentation.**  Where the slices of the circles about
the slots are the generators of a presentation `e` of the group of a closed braid, a tube of the
closed braid has meridian classes that go to the inverses of the generators. -/
theorem IsClosedBraidFrom.exists_tube_meridianClass {f : Fin m → Fin n} (hw : w ≠ [])
    (hL : IsClosedBraidFrom w f L) {y : L.complement}
    {e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup L.complement y}
    (he : ∀ (k : Fin n) (δ : ℝ), 0 < δ → δ ≤ 1 / 8 → ∀ (b : L.complement) (μ : Path b b),
      (∀ t, (μ t : EuclideanSpace ℝ (Fin 3)) =
        cylMap n w.length (wordMap w (1 / 4) (slotCircle k δ t), 1 / 4)) →
      ∃ γ : Path b y, fundamentalGroupMulEquivOfPath γ
        (fromPath (Path.Homotopic.Quotient.mk μ)) = e (PresentedGroup.of k)) :
    ∃ T : Knot.Tube L, T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        ∃ γ : Path (T.basePoint c) y,
          fundamentalGroupMulEquivOfPath γ (T.meridianClass c) = (e (PresentedGroup.of k))⁻¹ := by
  have hL' : IsClosedBraid w L := ⟨f, hL⟩
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  obtain ⟨T, δ, hδ, hδ8, hT, hTf⟩ := hL.exists_tube
  refine ⟨T, hT, fun c k hk => ?_⟩
  obtain ⟨j, rfl⟩ := hk
  have hNpos : (0 : ℝ) < Function.minimalPeriod (strandPerm w) (f c) := by
    exact_mod_cast minimalPeriod_pos (strandPerm w) (f c)
  set k : Fin n := (strandPerm w ^ j) (f c) with hk
  set tj : ℝ := 2 * Real.pi * j / Function.minimalPeriod (strandPerm w) (f c) with htj
  have hc := fun t => slotCircle_mem_page k hδ hδ8 t
  have hexp : ∀ s : ℝ, (2 * (Real.pi : ℂ) * s * Complex.I) =
      ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := fun s => by
    push_cast
    ring
  -- the circle of the tube over the slot `k` is the circle of the page about `k`, reversed
  have hmer : ∀ s : I, T c (tj, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)) =
      cylMap n w.length (slotCircle k δ (σ s), 0) := by
    intro s
    have h1 : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * tj = 0 + j * (2 * Real.pi) := by
      rw [htj]
      field_simp
      ring
    rw [hTf c tj _ (by rw [hexp]; exact Complex.norm_exp_ofReal_mul_I _), h1,
      apply_add_int_mul_two_pi (strandPerm w) (strandPos w) (strandPos_add_two_pi w),
      cyl_add_int_mul_two_pi, strandPos_zero, hexp]
    have h2 : (2 : ℝ) * Real.pi * 0 / w.length = 0 := by simp
    rw [cylMap, h2]
    congr 1
    have h3 : (2 : ℝ) * Real.pi * ((σ s : I) : ℝ) = 2 * Real.pi - 2 * Real.pi * s := by
      rw [unitInterval.coe_symm_eq]
      ring
    ext
    · simp only [pagePos, re_slotCircle, h3, Real.sin_two_pi_sub, Prod.fst_add,
        Complex.exp_ofReal_mul_I_im]
      ring
    · simp only [pagePos, im_slotCircle, h3, Real.cos_two_pi_sub, Prod.snd_add,
        Complex.exp_ofReal_mul_I_re]
      ring
  -- the homotopy between the depths `0` and `1 / 4` stays off the closed braid
  have hmem : ∀ p : I × I, cylMap n w.length
      (wordMap w ((p.1 : ℝ) / 4) (slotCircle k δ (σ p.2)), (p.1 : ℝ) / 4) ∈ L.carrierᶜ := by
    intro p hp
    have h0 : (0 : ℝ) ≤ (p.1 : ℝ) / 4 := div_nonneg p.1.2.1 (by norm_num)
    have h1 : (p.1 : ℝ) / 4 ≤ w.length := by
      have := p.1.2.2
      linarith
    have hre : (wordMap w ((p.1 : ℝ) / 4) (slotCircle k δ (σ p.2))).re < n :=
      (wordMap_re_lt_iff w _ _ n (by linarith)).2 (hc _).1
    obtain ⟨k', hk'⟩ := (hL'.cylMap_mem_carrier_iff hw hre h0 h1).1 hp
    rw [← wordMap_natCast] at hk'
    exact (hc (σ p.2)).2 k' (wordMap_injective w _ hk')
  -- the three loops: the meridian of the tube over the slot `k`, the slice of the circle
  let b₁ : L.complement := ⟨T c (tj, 1), T.mem_complement c tj one_ne_zero⟩
  let m₁ : Path b₁ b₁ :=
    { toFun := fun s => ⟨T c (tj, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)),
        T.mem_complement c _ (Complex.exp_ne_zero _)⟩
      continuous_toFun :=
        Continuous.subtype_mk ((T.contMDiff c).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [b₁]
      target' := by
        apply Subtype.ext
        simp [b₁] }
  let b₂ : L.complement := ⟨_, hmem (1, 1)⟩
  let μ : Path b₂ b₂ :=
    { toFun := fun t => ⟨cylMap n w.length (wordMap w (1 / 4) (slotCircle k δ t), 1 / 4), by
        show _ ∈ L.carrierᶜ
        have h := hmem (1, σ t)
        simpa using h⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_cylMap n _).comp (((continuous_wordMap_prod w).comp
          (continuous_const.prodMk (slotCircle k δ).continuous)).prodMk continuous_const)
      source' := by
        apply Subtype.ext
        simp [b₂]
      target' := by
        apply Subtype.ext
        simp [b₂] }
  -- along the tube
  let K₁ : C(I × I, L.complement) :=
    ⟨fun p => ⟨T c ((p.1 : ℝ) * tj, Complex.exp (2 * Real.pi * (p.2 : ℝ) * Complex.I)),
        T.mem_complement c _ (Complex.exp_ne_zero _)⟩,
      Continuous.subtype_mk ((T.contMDiff c).continuous.comp (by fun_prop)) _⟩
  obtain ⟨δ₁, hδ₁⟩ := exists_path_of_freeHomotopy K₁
    (fun r => Subtype.ext (by simp [K₁])) (T.torusLoop c 1 0) m₁
    (fun s => Subtype.ext (by
      rw [Knot.Tube.coe_torusLoop_one_zero]
      simp [K₁]))
    (fun s => Subtype.ext (by simp [K₁, m₁]))
  -- from the depth `0` to the depth `1 / 4`
  let K₃ : C(I × I, L.complement) :=
    ⟨fun p => ⟨_, hmem p⟩, by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun p : I × I => ((p.1 : ℝ) / 4 : ℝ) := by fun_prop
      have h2 : Continuous fun p : I × I => slotCircle k δ (σ p.2) :=
        (slotCircle k δ).continuous.comp (unitInterval.continuous_symm.comp continuous_snd)
      exact (continuous_cylMap n _).comp (((continuous_wordMap_prod w).comp
        (h1.prodMk h2)).prodMk h1)⟩
  obtain ⟨δ₃, hδ₃⟩ := exists_path_of_freeHomotopy K₃
    (fun r => Subtype.ext (by simp [K₃])) m₁ μ.symm
    (fun s => Subtype.ext (by
      show T c (tj, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)) = _
      rw [hmer s]
      simp [K₃, wordMap_of_nonpos]))
    (fun s => Subtype.ext (by simp [K₃, μ]))
  -- the slice of the circle is the generator
  obtain ⟨γ, hγ⟩ := he k δ hδ hδ8 b₂ μ fun t => rfl
  refine ⟨δ₁.trans (δ₃.trans γ), ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_trans]
  show fundamentalGroupMulEquivOfPath γ (fundamentalGroupMulEquivOfPath δ₃
    (fundamentalGroupMulEquivOfPath δ₁
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop c 1 0))))) = _
  rw [hδ₁, hδ₃, ← hγ, ← map_inv]
  rfl

/-- **The meridians of a closed braid in the Artin presentation, in space.**  The closed braid
`L` of a non-empty word `w`, whose component `c` starts in the slot `f c`, has a tube `T`,
which preserves orientation when seen in the 3-sphere, and a presentation `e` of its group by
the Artin relators of `w` such that, for every slot `k` of the cycle of `f c`, the meridian class
of `T` around the component `c` is carried to the inverse of the generator `x_k` along some path
of the complement. -/
theorem IsClosedBraidFrom.exists_mulEquiv_presentedGroup_meridianClass {f : Fin m → Fin n}
    (hw : w ≠ []) (hL : IsClosedBraidFrom w f L) :
    ∃ (T : Knot.Tube L) (y : L.complement)
      (e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup L.complement y),
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        ∃ γ : Path (T.basePoint c) y,
          fundamentalGroupMulEquivOfPath γ (T.meridianClass c) = (e (PresentedGroup.of k))⁻¹ := by
  obtain ⟨y, e, he⟩ :=
    (show IsClosedBraid w L from ⟨f, hL⟩).exists_mulEquiv_presentedGroup_slotCircle hw
  obtain ⟨T, hT⟩ := hL.exists_tube_meridianClass hw he
  exact ⟨T, y, e, hT⟩

/-- **The generators of the group of a closed braid are inverses of meridians.**  Let `L` be
the closed braid of a non-empty word `w` on `n` strands whose component `c` starts in the slot
`f c`, seen in the 3-sphere.  At every base point the group of `L` has a presentation `E` by the
Artin relators of `w` in which, for every slot `k` of the cycle of `f c`, the inverse of the
generator `x_k` is a meridian of the component `c`. -/
theorem IsClosedBraidFrom.exists_mulEquiv_presentedGroup_isMeridian {f : Fin m → Fin n}
    (hw : w ≠ []) (hL : IsClosedBraidFrom w f L) (x : L.toSphere.complement) :
    ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup L.toSphere.complement x,
      ∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        L.toSphere.IsMeridian c (E (PresentedGroup.of k))⁻¹ := by
  have hL' : IsClosedBraid w L := ⟨f, hL⟩
  obtain ⟨T, y, e, hT, hmer⟩ := hL.exists_mulEquiv_presentedGroup_meridianClass hw
  -- the inverse stereographic projection, from the complement in space to that in the sphere
  have hpc := (hL'.exists_mulEquiv_presentedGroup hw).1
  have hcar : L.toSphere.carrier = Knot.stereoInv '' L.carrier := Knot.Link.carrier_toSphere L
  have hconn' : PathConnectedSpace ↥(L.toSphere.carrier)ᶜ := by
    rw [hcar]
    exact isPathConnected_iff_pathConnectedSpace.1
      (Knot.isPathConnected_compl_image_stereoInv L.isCompact_carrier hpc)
  have hconn : PathConnectedSpace L.toSphere.complement := hconn'
  have hAC : ∀ z, Knot.stereoInv z ∈ L.toSphere.carrier ↔ z ∈ L.carrier := by
    intro z
    rw [hcar]
    exact ⟨fun ⟨z', hz', h⟩ => Knot.stereoInv_injective h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have hpole : Knot.spherePole ∉ L.toSphere.carrier := by
    rw [hcar]
    rintro ⟨z, -, hz⟩
    have h1 : Knot.stereoInv z ∈ Set.range Knot.stereoInv := Set.mem_range_self z
    rw [Knot.range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  let ι : C(L.complement, L.toSphere.complement) :=
    ⟨fun z => ⟨Knot.stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hbij : Function.Bijective (FundamentalGroup.map ι y) :=
    Knot.map_bijective_of_coe_eq_stereoInv L.toSphere.isClosed_carrier hpole hAC ι
      (fun _ => rfl) y
  let e₁ : FundamentalGroup L.complement y ≃* FundamentalGroup L.toSphere.complement (ι y) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι y) hbij
  let p : Path (ι y) x := PathConnectedSpace.somePath _ _
  refine ⟨(e.trans e₁).trans (fundamentalGroupMulEquivOfPath p), fun c k hk => ?_⟩
  obtain ⟨γ, hγ⟩ := hmer c k hk
  -- the meridian class of the tube in the sphere is the image of that of the tube in space
  have h1 : L.toSphere.IsMeridian c (FundamentalGroup.map ι y (e (PresentedGroup.of k))⁻¹) := by
    refine ⟨T.toSphere, hT, γ.map ι.continuous, ?_⟩
    rw [← hγ, map_fundamentalGroupMulEquivOfPath]
    rfl
  have h2 := h1.map_path p
  have h3 : ((e.trans e₁).trans (fundamentalGroupMulEquivOfPath p) (PresentedGroup.of k))⁻¹ =
      fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map ι y (e (PresentedGroup.of k))⁻¹) := by
    rw [map_inv, map_inv]
    rfl
  rw [h3]
  exact h2

end FurtherProofs.RationalSurgery.Braid
