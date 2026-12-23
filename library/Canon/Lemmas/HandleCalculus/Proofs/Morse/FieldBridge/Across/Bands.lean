/-
Isotopies of a level in a stack of bands.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.BandFamily
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Connection
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bands
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph

/-!
# Stacks of bands

Isotopies with compact support of an open set of space, parametrising a part of the bottom level
of a band crossed at unit speed, are put into narrower bands one over the other by a family of
pseudo-gradients of one function with a parameter for each.  The orbit from the image of a point
under the composite of the stages leaves the band where the given orbit from the point does.

## Main results

* `HandleCalculus.Cerf.exists_levelIsotopy`: an isotopy of space put on the level;
* `HandleCalculus.Cerf.exists_bandStack`: the family.
-/

noncomputable section

open Set Filter Function TopologicalSpace Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M}

/-- An isotopy with compact support of an open set of space, parametrising a part of a section of
a flow, is one of the section. -/
theorem exists_levelIsotopy {s : FlowClock φ X} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty)
    {e : ℂ × ℝ → M} (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ e U) (hinj : InjOn e U)
    (hd : ∀ q ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) e q))
    (hlev : ∀ q ∈ U, ∃ y : s.Section, FlowClock.incl y = e q)
    {T : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hT : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => T q.1 q.2)
    (hT' : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (T q.1).symm q.2) (hT0 : ∀ q, T 0 q = q)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hfix : ∀ u, ∀ q ∉ K, T u q = q) :
    ∃ Φ : ℝ → s.Section ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.Section,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × s.Section => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × s.Section => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧
      (∀ u y, ∀ q ∈ U, FlowClock.incl y = e q → FlowClock.incl (Φ u y) = e (T u q)) ∧
      ∀ u y, FlowClock.incl y ∉ e '' K → Φ u y = y := by
  let O : Opens (ℂ × ℝ) := ⟨U, hU⟩
  have : Nonempty O := hne.to_subtype
  choose π hπ using fun p : O => hlev p.1 p.2
  have heO : ∀ p : O, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ e p.1 := fun p =>
    he.contMDiffAt (hU.mem_nhds p.2)
  have hπs : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ π := fun p => by
    refine FlowClock.contMDiffAt_of_incl ?_
    rw [show FlowClock.incl ∘ π = fun p : O => e p.1 from funext hπ]
    exact (contMDiffAt_subtype_iff (U := O)).2 (heO p)
  have hπi : Injective π := fun p q h =>
    Subtype.ext (hinj p.2 q.2 (by rw [← hπ, ← hπ, h]))
  have hπd : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) π p) := fun p => by
    have e1 := mfderiv_comp p (FlowClock.contMDiff_incl.mdifferentiableAt (by simp))
      (hπs.mdifferentiableAt (by simp))
    have e2 := mfderiv_comp (f := (Subtype.val : O → ℂ × ℝ)) p
      ((heO p).mdifferentiableAt (by simp)) (contMDiff_subtype_val.mdifferentiableAt (n := ∞)
        (by simp))
    rw [show FlowClock.incl ∘ π = e ∘ Subtype.val from funext hπ] at e1
    rw [Manifold.mfderiv_opens_subtype_val] at e2
    have hinj' : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) π p) := fun v w h => hd p.1 p.2 (by
      have hv := DFunLike.congr_fun (e1.symm.trans e2) v
      have hw := DFunLike.congr_fun (e1.symm.trans e2) w
      exact hv.symm.trans ((congrArg (fun z => mfderiv (𝓡 3) (𝓡 4) FlowClock.incl (π p) z)
        h).trans hw))
    have hfr : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
        finrank_euclideanSpace_fin]
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := ℂ × ℝ) (V₂ := EuclideanSpace ℝ (Fin 3))
      (f := (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) π p).toLinearMap) hfr).1 hinj'⟩
  have hπo : Topology.IsOpenEmbedding π := .of_continuous_injective_isOpenMap hπs.continuous hπi
    (isLocalDiffeomorph_of_bijective_mfderiv hπs hπd).isOpenMap
  have hKO : IsCompact ((Subtype.val : O → ℂ × ℝ) ⁻¹' K) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset (fun q hq => ⟨⟨q, hKU hq⟩, rfl⟩)]
    exact hK
  -- both directions extend
  have hext : ∀ S : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => S q.1 q.2) → (∀ u, ∀ q ∉ K, S u q = q) →
      ∃ (hm : ∀ u, ∀ q ∈ U, S u q ∈ U) (Ψ : ℝ → s.Section ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.Section),
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × s.Section => Ψ p.1 p.2) ∧
        (∀ u (p : O), Ψ u (π p) = π ⟨S u p.1, hm u p.1 p.2⟩) ∧
        (∀ u, (∀ q, S u q = q) → ∀ y, Ψ u y = y) ∧
        ∀ u y, y ∉ π '' ((Subtype.val : O → ℂ × ℝ) ⁻¹' K) → Ψ u y = y := fun S hS hSK => by
    have hm : ∀ u, ∀ q ∈ U, S u q ∈ U := fun u q hq => by
      by_contra h
      exact h ((S u).injective (hSK u _ fun hK' => h (hKU hK')) |>.symm ▸ hq)
    let G : ℝ → O → O := fun u p => ⟨S u p.1, hm u p.1 p.2⟩
    have hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ × ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ fun q : ℝ × O => G q.1 q.2 :=
      fun q => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
        ((hS.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp
          contMDiff_snd))).contMDiffAt)
    have hGb : ∀ u, Bijective (G u) := fun u => by
      refine ⟨fun p q h => Subtype.ext ((S u).injective (congrArg Subtype.val h)), fun q => ?_⟩
      obtain ⟨x, hx⟩ := (S u).surjective q.1
      have hxU : x ∈ U := by
        by_contra h
        exact h ((hSK u x fun hK' => h (hKU hK')).symm.trans hx ▸ q.2)
      exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
    have hGd : ∀ u p, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (G u) p) := fun u p => by
      have e1 := mfderiv_comp p (f := G u) (contMDiff_subtype_val.mdifferentiableAt (n := ∞)
        (by simp))
        ((hG.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)).mdifferentiableAt (by simp))
      have e2 := mfderiv_comp (f := (Subtype.val : O → ℂ × ℝ)) p
        ((S u).contMDiff.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      rw [show (Subtype.val : O → ℂ × ℝ) ∘ G u = S u ∘ Subtype.val from rfl] at e1
      rw [Manifold.mfderiv_opens_subtype_val] at e1 e2
      have h := ((S u).mfderivToContinuousLinearEquiv (by simp) p.1).bijective
      have hv : (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (G u) p : ℂ × ℝ → ℂ × ℝ) =
          mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (S u) p.1 :=
        funext fun v => DFunLike.congr_fun (e1.symm.trans e2) v
      show Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (G u) p : ℂ × ℝ → ℂ × ℝ)
      rw [hv]
      exact h
    obtain ⟨Ψ, hΨ, hin, hid, hout⟩ := exists_diffeomorph_extend (I := 𝓡 3) hπo hπs hπd hG hGb hGd
      hKO fun u p hp => Subtype.ext (hSK u p.1 hp)
    exact ⟨hm, Ψ, hΨ, hin, fun u hu => hid u (funext fun p => Subtype.ext (hu p.1)), hout⟩
  obtain ⟨hm, Φ, hΦ, hin, hid, hout⟩ := hext T hT hfix
  obtain ⟨hm', Φ', hΦ', hin', -, hout'⟩ := hext (fun u => (T u).symm) hT' fun u q hq => by
    conv_lhs => rw [← hfix u q hq]
    exact (T u).symm_apply_apply q
  have hsymm : ∀ u y, (Φ u).symm y = Φ' u y := fun u y => by
    refine (Φ u).injective ?_
    show Φ u ((Φ u).symm y) = Φ u (Φ' u y)
    rw [(Φ u).apply_symm_apply]
    by_cases hy : y ∈ π '' ((Subtype.val : O → ℂ × ℝ) ⁻¹' K)
    · obtain ⟨p, -, rfl⟩ := hy
      rw [hin', hin]
      exact congrArg π (Subtype.ext ((T u).apply_symm_apply p.1).symm)
    · rw [hout' u y hy, hout u y hy]
  refine ⟨Φ, hΦ, hΦ'.congr fun p => hsymm p.1 p.2, hid 0 hT0, fun u y q hq hy => ?_,
    fun u y hy => hout u y ?_⟩
  · obtain rfl : y = π ⟨q, hq⟩ := FlowClock.isEmbedding_incl.injective (hy.trans (hπ ⟨q, hq⟩).symm)
    rw [hin, hπ]
  · rintro ⟨p, hp, rfl⟩
    exact hy ⟨p.1, hp, (hπ p).symm⟩

variable [CompactSpace M]

/-- **A stack of bands.**  Isotopies of an open set of space parametrising a part of the bottom
level of a band crossed at unit speed are realised in it, one over the other, the first lowest, by
a family of pseudo-gradients of the function with a parameter for each. -/
theorem exists_bandStack (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hX : IsPseudoGradient g X)
    (hφ : IsFlowOf φ X) {U : Set (ℂ × ℝ)} (hU : IsOpen U) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) {n : ℕ} :
    ∀ {v v' : ℝ}, v < v' →
      (∀ x, g x ∈ Icc v v' → differential (𝓡 4) 𝓘(ℝ, ℝ) g x (X x) = 1) →
      ∀ {e : ℂ × ℝ → M}, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ e U → InjOn e U →
      (∀ q ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) e q)) → (∀ q ∈ U, g (e q) = v) →
      ∀ (T : Fin n → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)),
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => T i q.1 q.2) →
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (T i q.1).symm q.2) →
      (∀ i q, T i 0 q = q) → (∀ i u, ∀ q ∉ K, T i u q = q) →
    ∃ (W : (Fin n → ℝ) → M → EuclideanSpace ℝ (Fin 4)) (ψ : (Fin n → ℝ) → ℝ → M → M),
      IsSmoothFieldFamily W ∧ (∀ p, IsFlowOf (ψ p) (W p)) ∧ (∀ p, IsPseudoGradient g (W p)) ∧
      W 0 = X ∧ (∀ p x, g x ∉ Ioo v v' → W p x = X x) ∧
      (∀ p x, g x ∈ Icc v v' → differential (𝓡 4) 𝓘(ℝ, ℝ) g x (W p x) = 1) ∧
      (∀ p t x, g x ≤ v → t ≤ 0 → ψ p t x = φ t x) ∧
      (∀ p t x, v' ≤ g x → 0 ≤ t → ψ p t x = φ t x) ∧
      (∀ p, ∀ q ∈ U,
        ψ p (v' - v) (e ((List.ofFn fun i => T i (p i)).foldr (fun P y => P y) q)) =
          φ (v' - v) (e q)) ∧
      ∀ p x, g x = v → x ∉ e '' K → ψ p (v' - v) x = φ (v' - v) x := by
  induction n with
  | zero =>
    intro v v' hv hunit e he hinj hd hlev T _ _ _ _
    exact ⟨fun _ => X, fun _ => φ, isSmoothFieldFamily_const hX.contMDiff_field, fun _ => hφ,
      fun _ => hX, rfl, fun _ _ _ => rfl, fun _ => hunit, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ => by simp, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    intro v v' hv hunit e he hinj hd hlev T hT hT' hT0 hfix
    rcases U.eq_empty_or_nonempty with hU0 | hne
    · exact ⟨fun _ => X, fun _ => φ, isSmoothFieldFamily_const hX.contMDiff_field, fun _ => hφ,
        fun _ => hX, rfl, fun _ _ _ => rfl, fun _ => hunit, fun _ _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun _ q hq => absurd hq (by simp [hU0]), fun _ _ _ _ => rfl⟩
    set w := (v + v') / 2
    have hvw : v < w := by simp only [w]; linarith
    have hwv : w < v' := by simp only [w]; linarith
    have hreg : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ v := fun p hp h => by
      have := hunit p ⟨h.ge, h.le.trans hv.le⟩
      rw [hX.eq_zero p hp, map_zero] at this
      exact zero_ne_one this
    have hh := isFlowCut_sub_const hg hX hreg
    obtain ⟨q₀, hq₀⟩ := hne
    have : Nonempty (cutClock hh hφ).Section :=
      ⟨(exists_incl_cutClock_eq hh hφ (sub_eq_zero.2 (hlev q₀ hq₀))).choose⟩
    obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦe, hΦout⟩ := exists_levelIsotopy (s := cutClock hh hφ) hU
      ⟨q₀, hq₀⟩ he hinj hd (fun q hq => exists_incl_cutClock_eq hh hφ (sub_eq_zero.2 (hlev q hq)))
      (hT 0) (hT' 0) (hT0 0) hK hKU (hfix 0)
    obtain ⟨B, β, hBs, -, hβ, hB0, hBpg, hBout, hBunit, -, -, hBcross⟩ :=
      exists_bandFamily (n := 3) hg hX hφ hvw
        (fun x hx => hunit x ⟨hx.1, hx.2.trans hwv.le⟩) hh Φ hΦ hΦ' hΦ0
    -- the level in the middle
    set e' : ℂ × ℝ → M := fun q => φ (w - v) (e q)
    have hφs : ContMDiff (𝓡 4) (𝓡 4) ∞ (φ (w - v)) :=
      hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hφi : Injective (φ (w - v)) := fun a b h => by
      rw [← hφ.neg_apply (w - v) a, h, hφ.neg_apply]
    have he' : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ e' U := hφs.comp_contMDiffOn he
    have hd' : ∀ q ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) e' q) := fun q hq => by
      rw [show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) e' q = _ from mfderiv_comp (g := φ (w - v)) q
        (hφs.mdifferentiableAt (by simp))
        ((he.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))]
      exact ((hφ.isLocalDiffeomorph_time (w - v) (e q)).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp (hd q hq)
    have hlev' : ∀ q ∈ U, g (e' q) = w := fun q hq => by
      rw [show g (e' q) = v + (w - v) from height_eq_add hX hφ hg hunit (hlev q hq)
        ⟨by linarith, by linarith⟩]
      ring
    obtain ⟨R, ρ, hRs, hρ, hRpg, hR0, hRout, hRunit, -, -, hRcross, hRfix⟩ :=
      ih hwv (fun x hx => hunit x ⟨hvw.le.trans hx.1, hx.2⟩) he'
        (hφi.comp_injOn hinj) hd' hlev' (fun i => T i.succ) (fun i => hT _) (fun i => hT' _)
        (fun i => hT0 _) fun i => hfix _
    set W : (Fin (n + 1) → ℝ) → M → EuclideanSpace ℝ (Fin 4) :=
      fun p x => B (p 0) x + R (fun i => p i.succ) x - X x
    have hlow : ∀ p x, g x ∉ Ioo w v' → W p x = B (p 0) x := fun p x hx => by
      simp only [W, hRout _ x hx, add_sub_cancel_right]
    have hhigh : ∀ p x, g x ∉ Ioo v w → W p x = R (fun i => p i.succ) x := fun p x hx => by
      simp only [W, hBout _ x hx, add_sub_cancel_left]
    have hsplit : ∀ p x, W p x = B (p 0) x ∨ W p x = R (fun i => p i.succ) x := fun p x => by
      by_cases hx : g x ∈ Ioo v w
      · exact .inl (hlow p x fun h => lt_asymm hx.2 h.1)
      · exact .inr (hhigh p x hx)
    have hWs : IsSmoothFieldFamily W := by
      have hlift : ∀ V : (Fin (n + 1) → ℝ) → M → EuclideanSpace ℝ (Fin 4),
          ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
            (fun q : (Fin (n + 1) → ℝ) × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle (𝓡 4) M)) →
          IsSmoothFieldFamily V := fun V hV =>
        (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, Fin (n + 1) → ℝ)) (I' := 𝓡 4)
          (M := Fin (n + 1) → ℝ) (M' := M) (n := ∞)).comp
          (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin (n + 1) → ℝ) :
            (Fin (n + 1) → ℝ) → Type _)).comp contMDiff_fst).prodMk hV)
      have h0 : IsSmoothFieldFamily fun p : Fin (n + 1) → ℝ => B (p 0) := hlift _
        (hBs.comp (((contDiff_apply ℝ ℝ (0 : Fin (n + 1))).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd))
      have h1 : IsSmoothFieldFamily fun p : Fin (n + 1) → ℝ => R fun i => p i.succ := hlift _
        ((contMDiff_family_field hRs).comp (((contDiff_pi.2 fun i : Fin n =>
          contDiff_apply ℝ ℝ i.succ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      refine (ContMDiff.sub_section (ContMDiff.add_section h0 h1)
        (isSmoothFieldFamily_const hX.contMDiff_field)).congr fun q => ?_
      congr 1
      show ((0 : Fin (n + 1) → ℝ), B (q.1 0) q.2 + R (fun i => q.1 i.succ) q.2 - X q.2) =
        ((0 : Fin (n + 1) → ℝ), B (q.1 0) q.2) + ((0 : Fin (n + 1) → ℝ),
          R (fun i => q.1 i.succ) q.2) - ((0 : Fin (n + 1) → ℝ), X q.2)
      simp
    have hpg : ∀ p, IsPseudoGradient g (W p) := fun p => by
      refine ⟨hWs.contMDiff_field p, fun x hx => ?_, fun x hx => ?_⟩ <;>
        rcases hsplit p x with h | h <;> rw [h]
      exacts [(hBpg _).eq_zero x hx, (hRpg _).eq_zero x hx, (hBpg _).pos x hx, (hRpg _).pos x hx]
    choose ψ hψ using fun p => exists_isFlowOf (hWs.contMDiff_field p)
    have hout : ∀ p x, g x ∉ Ioo v v' → W p x = X x := fun p x hx => by
      rw [hlow p x fun h => hx ⟨hvw.trans h.1, h.2⟩,
        hBout _ x fun h => hx ⟨h.1, h.2.trans hwv⟩]
    -- the two halves of an orbit from the level
    have hfirst : ∀ p x, g x = v → ψ p (w - v) x = β (p 0) (w - v) x := fun p x hx =>
      flow_eq_of_segment (hβ _) (hψ p) (hWs.contMDiff_field p) fun s hs => by
        rw [uIcc_of_le (by linarith)] at hs
        refine hlow p _ fun h => ?_
        rw [height_eq_add (hBpg _) (hβ _) hg (hBunit _) hx hs] at h
        linarith [h.1, hs.2]
    have hsecond : ∀ p x, g x = w →
        ψ p (v' - w) x = ρ (fun i => p i.succ) (v' - w) x := fun p x hx =>
      flow_eq_of_segment (hρ _) (hψ p) (hWs.contMDiff_field p) fun s hs => by
        rw [uIcc_of_le (by linarith)] at hs
        refine hhigh p _ fun h => ?_
        rw [height_eq_add (hRpg _) (hρ _) hg (hRunit _) hx hs] at h
        linarith [h.2, hs.1]
    refine ⟨W, ψ, hWs, hψ, hpg, ?_, hout, fun p x hx => ?_, fun p t x hx ht => ?_,
      fun p t x hx ht => ?_, fun p q hq => ?_, fun p x hx hxK => ?_⟩
    · funext x
      show B 0 x + R (fun _ => 0) x - X x = X x
      rw [hB0, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, hR0, add_sub_cancel_right]
    · rcases le_or_gt (g x) w with h | h
      · rw [hlow p x fun h' => h.not_gt h'.1]
        exact hBunit _ x ⟨hx.1, h⟩
      · rw [hhigh p x fun h' => h.not_gt h'.2]
        exact hRunit _ x ⟨h.le, hx.2⟩
    · refine flow_eq_of_segment hφ (hψ p) (hWs.contMDiff_field p) fun s hs => hout p _ fun h => ?_
      rw [uIcc_of_ge ht] at hs
      have := monotone_height hX hφ hg x hs.2
      simp only [hφ.map_zero] at this
      linarith [h.1]
    · refine flow_eq_of_segment hφ (hψ p) (hWs.contMDiff_field p) fun s hs => hout p _ fun h => ?_
      rw [uIcc_of_le ht] at hs
      have := monotone_height hX hφ hg x hs.1
      simp only [hφ.map_zero] at this
      linarith [h.2]
    · set z := (List.ofFn fun i => T i.succ (p i.succ)).foldr (fun P y => P y) q with hz
      have hzU : z ∈ U := by
        refine List.foldrRecOn (motive := (· ∈ U)) _ _ hq fun y hy P hP => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
        by_contra h
        exact h ((T _ _).injective (hfix _ _ _ fun hK' => h (hKU hK')) |>.symm ▸ hy)
      obtain ⟨y, hy⟩ := exists_incl_cutClock_eq hh hφ (sub_eq_zero.2 (hlev z hzU))
      have hy' : FlowClock.incl (Φ (p 0) y) = e (T 0 (p 0) z) := hΦe _ y z hzU hy
      have hgy : g (e (T 0 (p 0) z)) = v := by
        rw [← hy']
        exact sub_eq_zero.1 (apply_incl_cutClock (hh := hh) (hφ := hφ) (Φ (p 0) y))
      have hmid : ψ p (w - v) (e (T 0 (p 0) z)) = e' z := by
        rw [hfirst p _ hgy, ← hy', hBcross, (Φ _).symm_apply_apply, hy]
      rw [List.ofFn_succ, List.foldr_cons, ← hz, show v' - v = v' - w + (w - v) by ring,
        (hψ p).map_add, hmid, hsecond p _ (hlev' z hzU), hRcross _ q hq, hφ.map_add]
    · obtain ⟨y, hy⟩ := exists_incl_cutClock_eq hh hφ (sub_eq_zero.2 hx)
      have hfixy : Φ (p 0) y = y := hΦout _ y (by rwa [hy])
      have hsy : (Φ (p 0)).symm y = y := by
        conv_lhs => rw [← hfixy]
        exact (Φ (p 0)).symm_apply_apply y
      have hmid : ψ p (w - v) x = φ (w - v) x := by
        rw [hfirst p x hx, ← hy, hBcross]
        exact congrArg (fun z => φ (w - v) (FlowClock.incl z)) hsy
      have hg' : g (φ (w - v) x) = w := by
        rw [height_eq_add hX hφ hg hunit hx ⟨by linarith, by linarith⟩]
        ring
      rw [show v' - v = v' - w + (w - v) by ring, (hψ p).map_add, hmid, hsecond p _ hg',
        hRfix _ _ hg' (fun ⟨q, hq, h⟩ => hxK ⟨q, hq, hφi h⟩), hφ.map_add]

end HandleCalculus.Cerf

end
