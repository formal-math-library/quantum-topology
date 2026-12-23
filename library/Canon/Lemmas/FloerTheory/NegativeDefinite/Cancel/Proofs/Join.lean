/-
Joining the Morse functions of glued bordisms.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Concatenation
import Canon.Lemmas.Bordism.SaddlePotential
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Lemmas.Manifold.MorsePostcomp
import Canon.Lemmas.Analysis.NondegenerateCritical

/-!
# Morse functions of glued bordisms and connectedness

A bordism with connected incoming end and an adapted Morse function without points of index zero
is connected: the minimum on a component is taken on the incoming end.  Adapted Morse functions
of two composable bordisms which are collared heights join to one of their gluing with the same
critical points and the same indices.

## Main results

* `FloerTheory.NegativeDefinite.connectedSpace_of_indices`: connectedness;
* `FloerTheory.NegativeDefinite.exists_join`: the function of a gluing.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

variable {m : ℕ}

/-- At an interior point where a smooth function has a local minimum it is critical of index
zero. -/
private theorem isCriticalPoint_and_index_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X] {f : X → ℝ}
    {p : X} (hf : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f p)
    (hp : (𝓡∂ (m + 1)).IsInteriorPoint p) (hmin : IsLocalMin f p) :
    Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f p ∧
      Manifold.morseIndexB (𝓡∂ (m + 1)) f p = 0 := by
  set g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm
  set a := extChartAt (𝓡∂ (m + 1)) p p
  have hg : ContDiffAt ℝ 2 g a :=
    (Manifold.contDiffAt_comp_extChartAt_symm hf hp).of_le (by norm_cast)
  have hmin' : IsLocalMin g a := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ (m + 1)) p).tendsto
    rw [extChartAt_to_inv] at h
    show ∀ᶠ z in 𝓝 a, g a ≤ g z
    filter_upwards [h.eventually hmin] with z hz
    exact (congrArg f (extChartAt_to_inv (I := 𝓡∂ (m + 1)) p)).trans_le hz
  have h0 : fderiv ℝ g a = 0 := hmin'.fderiv_eq_zero
  have hR : fderivWithin ℝ g (range (𝓡∂ (m + 1))) a = fderiv ℝ g a :=
    fderivWithin_of_mem_nhds (Manifold.range_mem_nhds_of_isInteriorPoint hp)
  refine ⟨Manifold.isCriticalPoint_iff_fderivWithin.2 ⟨hf.continuousAt,
    (hg.differentiableAt two_ne_zero).differentiableWithinAt, hR.trans h0⟩,
    Manifold.morseIndex_eq_zero_of_nonneg fun u => ?_⟩
  rw [Manifold.chartHessian_eq_of_eventuallyEq hg EventuallyEq.rfl]
  by_contra! hu
  -- on the line along `u` the point would be a maximum too
  set h : ℝ → ℝ := fun t => g (a + t • u)
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => a + s • u) u t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const u).const_add a
  have hl0 : Tendsto (fun s : ℝ => a + s • u) (𝓝 0) (𝓝 a) := by
    simpa using (hl 0).continuousAt.tendsto
  have hd : deriv h =ᶠ[𝓝 0] fun t => fderiv ℝ g (a + t • u) u := by
    filter_upwards [hl0.eventually (hg.eventually (by simp))] with t ht
    exact ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd2 : deriv (deriv h) 0 = fderiv ℝ (fderiv ℝ g) a u u := by
    rw [hd.deriv_eq]
    have h2 : HasFDerivAt (fun x => fderiv ℝ g x u) ((fderiv ℝ (fderiv ℝ g) a).flip u) a :=
      (((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const u _)).congr_fderiv (by simp)
    exact (h2.comp_hasDerivAt_of_eq 0 (hl 0) (by simp)).deriv
  have hmax : IsLocalMax h 0 := isLocalMax_of_deriv_deriv_neg (hd2 ▸ hu)
    (by rw [hd.eq_of_nhds]; simp [h0])
    (show Tendsto h (𝓝 0) (𝓝 (h 0)) by
      simpa [h, Function.comp_def] using hg.continuousAt.tendsto.comp hl0)
  have hc : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hmax, hl0.eventually hmin'] with t h1 h2
    exact le_antisymm h1 (by simpa [h] using h2)
  have hzero : deriv (deriv h) 0 = 0 := by
    rw [hc.deriv.deriv_eq]
    simp
  exact hu.ne (hd2 ▸ hzero)

variable {A B C : BordismB.ClosedOrientedManifold m}

/-- **No index zero over a connected end.**  A bordism with connected incoming end and an
adapted Morse function without critical point of index zero is connected. -/
theorem connectedSpace_of_indices (W : BordismB A B) [ConnectedSpace A.carrier]
    (F : BordismB.AdaptedMorseFunction W)
    (h : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x →
      Manifold.morseIndexB (𝓡∂ (m + 1)) F.toFun x ≠ 0) : ConnectedSpace W.carrier := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) W.carrier
  obtain ⟨y₀⟩ : Nonempty A.carrier := inferInstance
  refine connectedSpace_iff_connectedComponent.2 ⟨W.inEnd y₀, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨p, hp, hmin⟩ := (isClosed_connectedComponent (x := x)).isCompact.exists_isMinOn
    ⟨x, mem_connectedComponent⟩ F.contMDiff_toFun.continuous.continuousOn
  have hloc : IsLocalMin F.toFun p := hmin.isLocalMin (isOpen_connectedComponent.mem_nhds hp)
  have hp1 : F.toFun p ≠ 1 := fun he => by
    obtain ⟨⟨t, y⟩, ht, rfl⟩ := F.preimage_one.subset (show p ∈ F.toFun ⁻¹' {1} from he)
    obtain rfl : t = Manifold.halfLineMk 0 := (BordismB.halfLine_coord_eq_zero_iff t).1 ht
    have hc : Tendsto (fun s : ℝ => W.outCollar (Manifold.halfLineMk s, y)) (𝓝[>] 0)
        (𝓝 (W.outCollar (Manifold.halfLineMk 0, y))) :=
      (W.continuous_outCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
        ).continuousWithinAt
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually hloc).and self_mem_nhdsWithin).exists
    rw [he] at hs
    obtain ⟨q, hq, hqe⟩ := F.preimage_one.subset
      (show _ ∈ F.toFun ⁻¹' {1} from le_antisymm (F.mem_Icc _).2 hs)
    obtain rfl := W.injective_outCollar hqe
    exact (show (0 : ℝ) < s from hs0).ne'
      ((Manifold.halfLineCoord_mk_of_nonneg (show (0 : ℝ) ≤ s from hs0.le)).symm.trans hq)
  have hp0 : F.toFun p = 0 := by
    by_contra h0
    have hint : (𝓡∂ (m + 1)).IsInteriorPoint p := by
      refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint p).resolve_right fun hb => ?_
      have hb' : p ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
      rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at hb'
      exact hb'.elim h0 hp1
    obtain ⟨hc, hi⟩ := isCriticalPoint_and_index_zero (F.contMDiff_toFun p) hint hloc
    exact h p hc hi
  obtain ⟨y, rfl⟩ : p ∈ range W.inEnd := by
    rw [show range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} from W.image_inCollar_zero.symm,
      ← F.preimage_zero]
    exact hp0
  have hy : W.inEnd y ∈ connectedComponent (W.inEnd y₀) :=
    (isConnected_range W.inEnd.continuous).subset_connectedComponent (mem_range_self y₀)
      (mem_range_self y)
  rw [connectedComponent_eq hy, ← connectedComponent_eq hp]
  exact mem_connectedComponent

/-- An adapted Morse function satisfies the clauses of a Morse function adapted to the ends. -/
private theorem isAdapted {W : BordismB A B} (F : BordismB.AdaptedMorseFunction W) :
    Canon.IsAdaptedMorseFunction (𝓡∂ (m + 1)) F.toFun
      (W.inCollar '' {p | p.1.1 0 = 0}) (W.outCollar '' {p | p.1.1 0 = 0}) := by
  have hM : Canon.IsMorseFunction (𝓡∂ (m + 1)) F.toFun :=
    ⟨F.contMDiff_toFun, fun x hx => by
      obtain ⟨hi, -, hn⟩ := F.nondegenerate x hx
      refine ⟨hi, (F.contMDiff_toFun x).of_le (by norm_cast), hx, fun u hu => ?_⟩
      by_contra hne
      obtain ⟨v, hv⟩ := hn u hne
      rw [Manifold.chartHessian_eq_of_eventuallyEq ((Manifold.contDiffAt_comp_extChartAt_symm
        (F.contMDiff_toFun x) hi).of_le (by norm_cast)) EventuallyEq.rfl] at hv
      exact hv (hu v)⟩
  refine ⟨hM, F.mem_Icc, F.preimage_zero, F.preimage_one, W.boundary_eq,
    hM.finite_setOf_isCriticalPoint, F.injOn, fun {x} hx => ?_⟩
  have hb : x ∉ (𝓡∂ (m + 1)).boundary W.carrier :=
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 (F.isInteriorPoint x hx)
  rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at hb
  exact ⟨(F.mem_Icc x).1.lt_of_ne fun e => hb (Or.inl e.symm),
    (F.mem_Icc x).2.lt_of_ne fun e => hb (Or.inr e)⟩

/-- Along a local diffeomorphism at a critical point, a function which reads as an increasing
change of values of another has the same index. -/
private theorem index_eq {P Q P' Q' : BordismB.ClosedOrientedManifold m} {W : BordismB P Q}
    {U : BordismB P' Q'} (F : BordismB.AdaptedMorseFunction W)
    (G : BordismB.AdaptedMorseFunction U) {j : W.carrier → U.carrier} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (he : G.toFun ∘ j = φ ∘ F.toFun)
    {w : W.carrier} (hw : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun w)
    (hj : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w)
    (hG : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) G.toFun (j w)) :
    Manifold.morseIndexB (𝓡∂ (m + 1)) G.toFun (j w) =
      Manifold.morseIndexB (𝓡∂ (m + 1)) F.toFun w := by
  rw [← Manifold.morseIndex_comp_of_isLocalDiffeomorphAt hj (G.contMDiff_toFun _) hG
    (F.isInteriorPoint w hw) (G.isInteriorPoint _ hG), he]
  exact Manifold.morseIndexB_postcomp ((F.contMDiff_toFun w).of_le (by norm_cast))
    (hφ.contDiffAt.of_le (by norm_cast)) (hφd _) hw

/-- **Joining.**  Collared adapted Morse functions of two bordisms give one of their gluing:
squeezed into the two halves of the interval, with the same critical points and indices. -/
theorem exists_join {W₁ : BordismB A B} {W₂ : BordismB B C} {U : BordismB A C}
    {j₁ : W₁.carrier → U.carrier} {j₂ : W₂.carrier → U.carrier}
    (h : BordismB.IsGluing W₁ W₂ U j₁ j₂)
    (F₁ : BordismB.AdaptedMorseFunction W₁) (F₂ : BordismB.AdaptedMorseFunction W₂) {δ₁ δ₂ : ℝ}
    (hh₁ : BordismB.IsCollaredHeight W₁ F₁.toFun δ₁)
    (hh₂ : BordismB.IsCollaredHeight W₂ F₂.toFun δ₂) :
    ∃ (G : BordismB.AdaptedMorseFunction U) (δ : ℝ) (φ : ℝ → ℝ),
      BordismB.IsCollaredHeight U G.toFun δ ∧ ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      φ 0 = 0 ∧ φ 1 = 1 / 2 ∧
      (∀ w, G.toFun (j₁ w) = φ (F₁.toFun w)) ∧ (∀ w, G.toFun (j₂ w) = φ (F₂.toFun w) + 1 / 2) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) G.toFun x ↔
        (∃ w, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F₁.toFun w ∧ j₁ w = x) ∨
          ∃ w, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F₂.toFun w ∧ j₂ w = x) ∧
      (∀ w, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F₁.toFun w →
        Manifold.morseIndexB (𝓡∂ (m + 1)) G.toFun (j₁ w) =
          Manifold.morseIndexB (𝓡∂ (m + 1)) F₁.toFun w) ∧
      ∀ w, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F₂.toFun w →
        Manifold.morseIndexB (𝓡∂ (m + 1)) G.toFun (j₂ w) =
          Manifold.morseIndexB (𝓡∂ (m + 1)) F₂.toFun w := by
  obtain ⟨f, δ, φ, hf, hh, ⟨hφ, hφd⟩, hφ0, hφ1, e₁, e₂, hiff⟩ :=
    BordismB.exists_concatenation h (isAdapted F₁) hh₁ (isAdapted F₂) hh₂
  let G : BordismB.AdaptedMorseFunction U :=
    { toFun := f
      contMDiff_toFun := hf.isMorse.1
      preimage_zero := hf.preimage_zero
      preimage_one := hf.preimage_one
      mem_Icc := hf.mem_Icc
      nondegenerate := fun x hx => by
        obtain ⟨hi, -, -, hn⟩ := hf.isMorse.2 x hx
        refine ⟨hi, hx, fun u hu => ?_⟩
        rw [Manifold.chartHessian_eq_of_eventuallyEq ((Manifold.contDiffAt_comp_extChartAt_symm
          (hf.isMorse.1 x) hi).of_le (by norm_cast)) EventuallyEq.rfl]
        by_contra! hne
        exact hu (hn u hne)
      isInteriorPoint := fun x hx => (hf.isMorse.2 x hx).1
      injOn := hf.injOn_criticalPoints }
  have hbd : ∀ {P Q : BordismB.ClosedOrientedManifold m} {V : BordismB P Q}
      (F : BordismB.AdaptedMorseFunction V) {w : V.carrier},
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun w →
      w ∉ V.inCollar '' {p | p.1.1 0 = 0} ∧ w ∉ V.outCollar '' {p | p.1.1 0 = 0} :=
    fun {P Q V} F {w} hw => by
      have hb : w ∉ (𝓡∂ (m + 1)).boundary V.carrier :=
        ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 (F.isInteriorPoint w hw)
      rwa [V.boundary_eq, mem_union, not_or] at hb
  exact ⟨G, δ, φ, hh, hφ, hφd, hφ0, hφ1, e₁, e₂, hiff,
    fun w hw => index_eq F₁ G hφ hφd (funext e₁) hw
      (h.isLocalDiffeomorphAt_left w (hbd F₁ hw).2) ((hiff _).2 (Or.inl ⟨w, hw, rfl⟩)),
    fun w hw => index_eq F₂ G (φ := fun t => φ t + 1 / 2) (hφ.add contDiff_const)
      (fun t => by rw [deriv_add_const]; exact hφd t) (funext e₂) hw
      (h.isLocalDiffeomorphAt_right w (hbd F₂ hw).1) ((hiff _).2 (Or.inr ⟨w, hw, rfl⟩))⟩

end FloerTheory.NegativeDefinite
