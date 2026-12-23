/-
Isotopies of subsets of the slab of space-time, and changes of time.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.InstantonFloer.Webs.Foam

/-!
# Isotopies of subsets of the slab

`GaugeAnalysis.FoamIsotopy.IsMovedTo X Y` is the condition of `InstantonWeb.Foam.IsIsotopic`, read
for arbitrary subsets of space-time in place of foams.  It is an equivalence relation on the
subsets of the slab, and a change of time with positive derivative that fixes `0` and `1` moves
every subset of the slab to the one with the times changed.

## Main results

* `GaugeAnalysis.FoamIsotopy.IsMovedTo.trans`, `GaugeAnalysis.FoamIsotopy.isIsotopic_trans`: isotopy is
  transitive.
* `GaugeAnalysis.FoamIsotopy.isMovedTo_of_timeChange`: changes of time are isotopies.
* `GaugeAnalysis.FoamIsotopy.contDiffAt_of_leftInverse`: a left inverse of an injective smooth map is
  smooth where the derivative is invertible.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.FoamIsotopy

open InstantonWeb

/-- A smooth family of diffeomorphisms of the slab that fix its boundary starts at the identity
and at time one carries `X` onto `Y`. -/
def IsMovedTo (X Y : Set SpaceTime) : Prop :=
  ∃ h k : ℝ × SpaceTime → SpaceTime, ContDiffOn ℝ ∞ h (univ ×ˢ Foam.slab) ∧
    ContDiffOn ℝ ∞ k (univ ×ˢ Foam.slab) ∧
    (∀ s, MapsTo (fun q => h (s, q)) Foam.slab Foam.slab ∧
      MapsTo (fun q => k (s, q)) Foam.slab Foam.slab ∧
      ∀ q ∈ Foam.slab, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q ∧
        (q.1 = 0 ∨ q.1 = 1 → h (s, q) = q)) ∧
    (∀ q ∈ Foam.slab, h (0, q) = q) ∧ (fun q => h (1, q)) '' X = Y

/-- Two foams are isotopic exactly when their carriers are moved one to the other. -/
theorem isIsotopic_iff {K₀ K₁ : Web} {F F' : Foam K₀ K₁} :
    F.IsIsotopic F' ↔ IsMovedTo F.carrier F'.carrier :=
  Iff.rfl

/-- Moving subsets of the slab is transitive. -/
theorem IsMovedTo.trans {X Y Z : Set SpaceTime} (hXY : IsMovedTo X Y)
    (hYZ : IsMovedTo Y Z) : IsMovedTo X Z := by
  obtain ⟨h, k, hh, hk, hs, h0, hi⟩ := hXY
  obtain ⟨h', k', hh', hk', hs', h0', hi'⟩ := hYZ
  refine ⟨fun p => h' (p.1, h p), fun p => k (p.1, k' p),
    hh'.comp (contDiffOn_fst.prodMk hh) fun p hp => ⟨mem_univ _, (hs p.1).1 hp.2⟩,
    hk.comp (contDiffOn_fst.prodMk hk') fun p hp => ⟨mem_univ _, (hs' p.1).2.1 hp.2⟩,
    fun s => ⟨(hs' s).1.comp (hs s).1, (hs s).2.1.comp (hs' s).2.1, fun q hq => ?_⟩,
    fun q hq => ?_, ?_⟩
  · have a := (hs s).1 hq
    have b := (hs' s).2.1 hq
    refine ⟨?_, ?_, fun hb => ?_⟩
    · change k (s, k' (s, h' (s, h (s, q)))) = q
      rw [((hs' s).2.2 _ a).1, ((hs s).2.2 q hq).1]
    · change h' (s, h (s, k (s, k' (s, q)))) = q
      rw [((hs s).2.2 _ b).2.1, ((hs' s).2.2 q hq).2.1]
    · change h' (s, h (s, q)) = q
      rw [((hs s).2.2 q hq).2.2 hb, ((hs' s).2.2 q hq).2.2 hb]
  · change h' (0, h (0, q)) = q
    rw [h0 q hq, h0' q hq]
  · calc (fun q => h' (1, h (1, q))) '' X
        = (fun q => h' (1, q)) '' ((fun q => h (1, q)) '' X) :=
          (image_image (fun q => h' (1, q)) (fun q => h (1, q)) X).symm
      _ = Z := by rw [hi, hi']

/-- Isotopy of foams is transitive. -/
theorem isIsotopic_trans {K₀ K₁ : Web} {F F' F'' : Foam K₀ K₁} (h : F.IsIsotopic F')
    (h' : F'.IsIsotopic F'') : F.IsIsotopic F'' :=
  IsMovedTo.trans h h'

/-- A left inverse of an injective map is smooth at the value at every point where the map is
smooth with invertible derivative. -/
theorem contDiffAt_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F ι : E → E} {a : E} {L : E →L[ℝ] E} (hF : ContDiffAt ℝ ∞ F a)
    (hL : HasFDerivAt F L a) (hinj : Function.Injective L) {U : Set E} (hU : U ∈ 𝓝 a)
    (hι : ∀ z ∈ U, ι (F z) = z) : ContDiffAt ℝ ∞ ι (F a) := by
  have := FiniteDimensional.complete ℝ E
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (L : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have he : HasFDerivAt F (e : E →L[ℝ] E) a := by
    convert hL using 1
    ext x
    rfl
  set φ := hF.toOpenPartialHomeomorph F he (by simp) with hφ
  have hsrc : a ∈ φ.source := hF.mem_toOpenPartialHomeomorph_source he (by simp)
  have htgt : φ a ∈ φ.target := φ.map_source hsrc
  have hs : ContDiffAt ℝ ∞ φ.symm (F a) := by
    have hsym : φ.symm (F a) = a := φ.left_inv hsrc
    refine φ.contDiffAt_symm (f₀' := e) htgt ?_ ?_
    · rw [hsym]
      exact he
    · rw [hsym]
      exact hF
  refine hs.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ y in 𝓝 (φ a), φ.symm y ∈ U :=
    (φ.continuousAt_symm htgt).preimage_mem_nhds (by rwa [φ.left_inv hsrc])
  filter_upwards [h1, φ.open_target.mem_nhds htgt] with y hy hyt
  conv_lhs => rw [← φ.right_inv hyt]
  exact hι _ hy

/-- The straight line family from the identity to a change of time, run with a smooth clock. -/
def timeFamily (φ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * t + Real.smoothTransition s * φ t

/-- Every map of the family is strictly increasing. -/
theorem strictMono_timeFamily {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hd : ∀ t, 0 < deriv φ t) (s : ℝ) : StrictMono (timeFamily φ s) := by
  refine strictMono_of_deriv_pos fun t => ?_
  have h : HasDerivAt (timeFamily φ s)
      ((1 - Real.smoothTransition s) * 1 + Real.smoothTransition s * deriv φ t) t :=
    ((hasDerivAt_id t).const_mul _).add ((hφ t).hasDerivAt.const_mul _)
  rw [h.deriv]
  rcases eq_or_lt_of_le (Real.smoothTransition.nonneg s) with h0 | h0
  · rw [← h0]; norm_num
  · nlinarith [Real.smoothTransition.le_one s, hd t]

/-- **A change of time is an isotopy.**  If `φ` is smooth with positive derivative and fixes `0`
and `1`, a subset of the slab is moved to each one that holds `(φ t, x)` exactly when it holds
`(t, x)`. -/
theorem isMovedTo_of_timeChange {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) {X Y : Set SpaceTime} (hX : X ⊆ Foam.slab)
    (hY : Y ⊆ Foam.slab)
    (hXY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (φ t, x) ∈ Y ↔ (t, x) ∈ X) : IsMovedTo X Y := by
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hmono : ∀ s, StrictMono (timeFamily φ s) := strictMono_timeFamily hdφ hd
  have he0 : ∀ s, timeFamily φ s 0 = 0 := fun s => by simp [timeFamily, h0]
  have he1 : ∀ s, timeFamily φ s 1 = 1 := fun s => by simp [timeFamily, h1]
  have hclock0 : ∀ t, timeFamily φ 0 t = t := fun t => by simp [timeFamily]
  have hclock1 : ∀ t, timeFamily φ 1 t = φ t := fun t => by simp [timeFamily]
  let G : ℝ × ℝ → ℝ := fun z => timeFamily φ z.1 z.2
  have hG : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hφ.comp contDiff_snd))
  have hbij : ∀ s, ∀ y ∈ Icc (0 : ℝ) 1,
      Function.invFun (timeFamily φ s) y ∈ Icc (0 : ℝ) 1 ∧
        timeFamily φ s (Function.invFun (timeFamily φ s) y) = y := fun s y hy => by
    have hc : Continuous (timeFamily φ s) :=
      hG.continuous.comp (Continuous.prodMk_right s)
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (by rw [he0, he1]; exact hy)
    have : Function.invFun (timeFamily φ s) y = t := by
      rw [← hty]; exact Function.leftInverse_invFun (hmono s).injective t
    rw [this]
    exact ⟨ht, hty⟩
  have hinv : ∀ s t, Function.invFun (timeFamily φ s) (timeFamily φ s t) = t := fun s =>
    Function.leftInverse_invFun (hmono s).injective
  have hmaps : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, timeFamily φ s t ∈ Icc (0 : ℝ) 1 := fun s t ht =>
    ⟨he0 s ▸ (hmono s).monotone ht.1, he1 s ▸ (hmono s).monotone ht.2⟩
  let ι : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, Function.invFun (timeFamily φ z.1) z.2)
  have hι : ∀ s, ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ ι (s, y) := fun s y hy => by
    obtain ⟨-, hty⟩ := hbij s y hy
    set t := Function.invFun (timeFamily φ s) y
    have hGd : HasFDerivAt G (fderiv ℝ G (s, t)) (s, t) :=
      (hG.differentiable (by simp) _).hasFDerivAt
    have hpart : 0 < fderiv ℝ G (s, t) (0, 1) := by
      have h := hGd.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
      have h' : HasDerivAt (timeFamily φ s) ((1 - Real.smoothTransition s) * 1 +
          Real.smoothTransition s * deriv φ t) t :=
        ((hasDerivAt_id t).const_mul _).add ((hdφ t).hasDerivAt.const_mul _)
      rw [h.unique h']
      rcases eq_or_lt_of_le (Real.smoothTransition.nonneg s) with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith [Real.smoothTransition.le_one s, hd t]
    have hΨ : HasFDerivAt (fun z : ℝ × ℝ => (z.1, G z))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ G (s, t))) (s, t) :=
      hasFDerivAt_fst.prodMk hGd
    have hinj : Function.Injective
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ G (s, t))) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have ha : a = 0 := by simpa using congrArg Prod.fst hab
      have hb : fderiv ℝ G (s, t) (a, b) = 0 := by simpa using congrArg Prod.snd hab
      subst ha
      rw [show ((0 : ℝ), b) = b • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul] at hb
      simp [(mul_eq_zero.1 hb).resolve_right hpart.ne']
    have h := contDiffAt_of_leftInverse (ι := ι)
      ((contDiff_fst.prodMk hG).contDiffAt (x := (s, t))) hΨ hinj univ_mem
      (fun z _ => Prod.ext rfl (hinv z.1 z.2))
    rwa [show G (s, t) = y from hty] at h
  refine ⟨fun p => (timeFamily φ p.1 p.2.1, p.2.2),
    fun p => (Function.invFun (timeFamily φ p.1) p.2.1, p.2.2), ?_, fun p hp => ?_,
    fun s => ⟨fun q hq => ⟨hmaps s _ hq.1, mem_univ _⟩,
      fun q hq => ⟨(hbij s _ hq.1).1, mem_univ _⟩, fun q hq => ⟨?_, ?_, fun hb => ?_⟩⟩,
    fun q _ => by simp [hclock0], ?_⟩
  · exact (hG.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd) |>.contDiffOn
  · refine (ContDiffAt.prodMk ?_ (contDiff_snd.comp contDiff_snd).contDiffAt).contDiffWithinAt
    exact (contDiffAt_snd.comp _ (hι p.1 p.2.1 hp.2.1)).comp p
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  · simp [hinv]
  · simp [(hbij s q.1 hq.1).2]
  · rcases hb with hb | hb
    · exact Prod.ext (by simp [hb, he0]) rfl
    · exact Prod.ext (by simp [hb, he1]) rfl
  · apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      simpa [hclock1] using (hXY q.1 (hX hq).1 q.2).2 hq
    · intro q hq
      obtain ⟨ht, hty⟩ := hbij 1 q.1 (hY hq).1
      refine ⟨(Function.invFun (timeFamily φ 1) q.1, q.2), (hXY _ ht q.2).1 ?_, Prod.ext hty rfl⟩
      rw [← hclock1, hty]
      exact hq

end GaugeAnalysis.FoamIsotopy

end
