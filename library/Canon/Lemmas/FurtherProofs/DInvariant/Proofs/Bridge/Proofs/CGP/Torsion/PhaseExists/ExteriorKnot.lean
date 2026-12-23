import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.HalfPlaneRegion
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Knot.LinkingNumber
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Knot.Link
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.ComponentLinking
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.LinkUnion

/-!
# Knots in exteriors with given linking numbers

A loop in the complement of two links with given linking numbers with one of them is pushed
radially out of solid tori around that link, and is then homotopic to a knot outside them.

## Main results

* `FurtherProofs.DInvariant.CGP.ExteriorCharge.exists_knot_linking`: the knot.
-/

open Set Filter Topology Metric

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.CGP.ExteriorCharge

open FurtherProofs.DInvariant

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

open _root_.Knot FurtherProofs.DInvariant.Knot

/-- Conjugate loops have the same linking number. -/
private theorem linkingHom_conj {K : ℝ → E3} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {a b : ↥(range K)ᶜ} (p : Path a b) (ℓ : Path b b) :
    linkingHom hK hp a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm))) =
      linkingHom hK hp b (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
  rw [← linkingHom_mulEquivOfPath hK hp p.symm (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ℓ))]
  refine congrArg _ ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  show _ = CategoryTheory.Iso.conj _ _
  rw [CategoryTheory.Iso.conj_apply]
  nth_rewrite 1 [← Path.symm_symm p]
  rw [Path.Homotopic.Quotient.mk_symm]
  rfl

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {C : Link (𝓡 3) E3 m}

/-- **A knot outside given solid tori with given linking numbers.** -/
theorem exists_knot_linking (T : Tube L) {R R' : ℝ} (hR : 0 < R) (hR' : R < R')
    (hC : ∀ i p c t, ‖p.2‖ ≤ R' → T i p ≠ C c t) (k : Fin n → ℤ) :
    ∃ l : Link (𝓡 3) E3 1, (∀ t, l 0 t ∉ C.carrier) ∧
      (∀ i p t, ‖p.2‖ ≤ R → T i p ≠ l 0 t) ∧ ∀ j, curveLinkingNumber (l 0) (L j) = k j := by
  classical
  have hd : ∀ c j s t, C c s ≠ L j t := fun c j s t e =>
    hC j (t, 0) c s (by simp; linarith) ((T.core j t).trans e.symm)
  -- a base point outside the solid tori
  set KR : Set E3 := ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R') with hKR
  have hKRc : IsCompact (KR ∪ C.carrier) :=
    (T.isCompact_iUnion_image_closedBall R').union C.isCompact_carrier
  obtain ⟨u₀, hu₀⟩ : (KR ∪ C.carrier)ᶜ.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    exact noncompact_univ E3 (hne ▸ hKRc)
  set U := C.append L hd with hU
  have hUmem : ∀ x : E3, x ∈ U.complement ↔ x ∉ C.carrier ∧ x ∉ L.carrier := fun x => by
    rw [U.mem_complement]
    refine ⟨fun h => ⟨fun hx => ?_, fun hx => ?_⟩, fun h i t e => ?_⟩
    · obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hx
      exact h (Fin.castAdd n c) t (Link.append_castAdd C L hd c t)
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact h (Fin.natAdd m j) t (Link.append_natAdd C L hd j t)
    · induction i using Fin.addCases with
      | left c => exact h.1 (mem_iUnion.2 ⟨c, t, (Link.append_castAdd C L hd c t).symm.trans e⟩)
      | right j => exact h.2 (mem_iUnion.2 ⟨j, t, (Link.append_natAdd C L hd j t).symm.trans e⟩)
  have hu₀U : u₀ ∈ U.complement := (hUmem u₀).2 ⟨fun h => hu₀ (.inr h), fun h => hu₀ (.inl (by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨j, (t, 0), ⟨mem_univ _, by simp; linarith⟩, T.core j t⟩))⟩
  let u : U.complement := ⟨u₀, hu₀U⟩
  -- a class with the linking numbers
  obtain ⟨μ, hμ1, hμ0⟩ := Link.exists_forall_componentLinkingHom_eq (L := U) u
  let ε : Fin n → ℤ := fun j =>
    Multiplicative.toAdd (U.componentLinkingHom (Fin.natAdd m j) u (μ (Fin.natAdd m j)))
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup U.complement u, ∀ j,
      Multiplicative.toAdd (U.componentLinkingHom (Fin.natAdd m j) u g) = k j := by
    have key : ∀ s : Finset (Fin n), ∃ g : FundamentalGroup U.complement u, ∀ j,
        Multiplicative.toAdd (U.componentLinkingHom (Fin.natAdd m j) u g) =
          if j ∈ s then k j else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, fun j => by rw [map_one, toAdd_one, if_neg (Finset.notMem_empty j)]⟩
      | insert i s hi ih =>
        obtain ⟨g, hg⟩ := ih
        refine ⟨μ (Fin.natAdd m i) ^ (ε i * k i) * g, fun j => ?_⟩
        rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hg]
        rcases eq_or_ne j i with rfl | hji
        · have h1 : ε j * ε j = 1 := by
            rcases hμ1 (Fin.natAdd m j) with h | h <;> simp [ε, h]
          rw [if_neg hi, if_pos (Finset.mem_insert_self _ _), add_zero, smul_eq_mul]
          show ε j * k j * ε j = k j
          rw [mul_right_comm, h1, one_mul]
        · rw [hμ0 _ _ fun e => hji ((Fin.natAdd_inj m).1 e).symm]
          simp [Finset.mem_insert, hji]
    obtain ⟨g, hg⟩ := key Finset.univ
    exact ⟨g, fun j => by simpa using hg j⟩
  obtain ⟨γ, rfl⟩ : ∃ γ : Path u u,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    Quotient.exists_rep g
  -- the radial push
  let h : ℝ → ℝ → ℝ := fun s r => (1 - s) * r + s * ((R + R') / 2 + r * ((R' - R) / (2 * R')))
  have hh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, 0 < r → 0 < h s r := fun s hs r hr => by
    have : 0 < R' := hR.trans hR'
    have h2 : 0 < (R + R') / 2 + r * ((R' - R) / (2 * R')) :=
      add_pos_of_pos_of_nonneg (by linarith) (by positivity)
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa [h] using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hr.le) (mul_pos hs0 h2)
  have hhR : ∀ s, h s R' = R' := fun s => by
    have : R' ≠ 0 := (hR.trans hR').ne'
    simp only [h]
    field_simp
    ring
  have hh1 : ∀ r, 0 < r → R < h 1 r := fun r hr => by
    have : 0 ≤ r * ((R' - R) / (2 * R')) :=
      mul_nonneg hr.le (div_nonneg (by linarith) (by linarith))
    simp only [h]
    linarith
  set P : ℝ → ℂ → ℂ := fun s z => ((h s ‖z‖ / ‖z‖ : ℝ) : ℂ) * z with hP
  have hPn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, z ≠ 0 → ‖P s z‖ = h s ‖z‖ := fun s hs z hz => by
    have hz' := norm_pos_iff.2 hz
    simp only [hP, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (hh s hs _ hz').le hz'.le)]
    rw [div_mul_cancel₀ _ hz'.ne']
  have hcore : ∀ (i : Fin n) (t : ℝ) (z : ℂ), T i (t, z) ∉ L.carrier → z ≠ 0 := fun i t z hz e =>
    hz (mem_iUnion.2 ⟨i, t, by rw [e, T.core]⟩)
  -- the push as a family
  have hpush : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i (p : ℝ × ℂ), T i p ∈ U.complement → ‖p.2‖ ≤ R' →
      T i (p.1, P s p.2) ∈ U.complement := by
    intro s hs i p hp hpR
    have hz := hcore i p.1 p.2 ((hUmem _).1 hp).2
    have hz' := norm_pos_iff.2 hz
    refine (hUmem _).2 ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨c, t, e⟩ := mem_iUnion.1 hx
      refine hC i (p.1, P s p.2) c t ?_ e.symm
      show ‖P s p.2‖ ≤ R'
      rw [hPn s hs _ hz]
      have hmono : h s ‖p.2‖ ≤ h s R' := by
        have : 0 < R' := hR.trans hR'
        have h3 : (0 : ℝ) ≤ (R' - R) / (2 * R') := div_nonneg (by linarith) (by linarith)
        exact add_le_add (mul_le_mul_of_nonneg_left hpR (by linarith [hs.2]))
          (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpR h3)) hs.1)
      exact hmono.trans_eq (hhR s)
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 hx
      rw [← T.core] at e
      obtain ⟨-, hw, -⟩ := T.injective e
      have := hh s hs _ hz'
      rw [← hPn s hs _ hz, ← hw, norm_zero] at this
      exact lt_irrefl _ this
  have hPc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, z ≠ 0 →
      ContinuousAt (fun q : ℝ × ℂ => P q.1 q.2) (s, z) := fun s _ z hz => by
    refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_) continuousAt_snd
    exact ((by fun_prop : Continuous fun q : ℝ × ℂ => h q.1 ‖q.2‖)).continuousAt.div
      (by fun_prop) (norm_ne_zero_iff.2 hz)
  -- for each time a map of space continuous on the complement
  have hPp : ∀ s, ∀ z, ‖z‖ = R' → P s z = z := fun s z hz => by
    simp only [hP, hz, hhR, div_self (hR.trans hR').ne', Complex.ofReal_one, one_mul]
  obtain ⟨H, hHc, hHin, hHout⟩ : ∃ H : E3 → C(I, E3), ContinuousOn H U.complement ∧
      (∀ i p, ‖p.2‖ ≤ R' → T i p ∈ U.complement → ∀ s : I, H (T i p) s = T i (p.1, P s p.2)) ∧
      ∀ x, (∀ i p, ‖p.2‖ ≤ R' → T i p ≠ x) → ∀ s : I, H x s = x := by
    let G : Fin n → ℝ × ℂ → C(I, E3) := fun i p =>
      if hz : p.2 = 0 then ContinuousMap.const I (T i p) else
        ⟨fun s => T i (p.1, P s p.2), (T.continuous i).comp (continuous_const.prodMk
          (continuous_iff_continuousAt.2 fun s =>
            ContinuousAt.comp (g := fun q : ℝ × ℂ => P q.1 q.2)
              (f := fun a : I => ((a : ℝ), p.2)) (hPc s s.2 p.2 hz)
              (continuous_subtype_val.prodMk continuous_const).continuousAt))⟩
    have hG : ∀ i, ContinuousOn (G i) {p | T i p ∈ U.complement ∧ ‖p.2‖ ≤ R'} := fun i => by
      have hne : ∀ p : ℝ × ℂ, T i p ∈ U.complement → p.2 ≠ 0 := fun p hp =>
        hcore i p.1 p.2 ((hUmem _).1 hp).2
      rw [continuousOn_iff_continuous_domRestrict]
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have : Continuous fun q : {p : ℝ × ℂ | T i p ∈ U.complement ∧ ‖p.2‖ ≤ R'} × I =>
          T i (q.1.1.1, P q.2 q.1.1.2) :=
        (T.continuous i).comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
          ).prodMk (continuous_iff_continuousAt.2 fun q =>
            ContinuousAt.comp (g := fun a : ℝ × ℂ => P a.1 a.2)
              (f := fun a : {p : ℝ × ℂ | T i p ∈ U.complement ∧ ‖p.2‖ ≤ R'} × I =>
                ((a.2 : ℝ), a.1.1.2)) (hPc q.2 q.2.2 q.1.1.2 (hne _ q.1.2.1))
              ((continuous_subtype_val.comp continuous_snd).prodMk
                (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).continuousAt))
      refine this.congr fun q => ?_
      show _ = (G i q.1.1) q.2
      simp only [G, dif_neg (hne _ q.1.2.1), ContinuousMap.coe_mk]
    have hper : ∀ i t z, G i (t + 2 * Real.pi, z) = G i (t, z) := fun i t z => by
      simp only [G]
      split_ifs <;> ext s <;> simp [T.periodic]
    obtain ⟨H, hHc, hHin, hHout⟩ := T.exists_replace R' (A := (U.complement : Set E3))
      (f := fun x => ContinuousMap.const I x)
      (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst).continuousOn G hG hper
      (fun i p hp hmem => by
        have hz : p.2 ≠ 0 := hcore i p.1 p.2 ((hUmem _).1 hmem).2
        ext1 s
        simp [G, hz, hPp _ _ hp])
    refine ⟨H, hHc, fun i p hp hmem s => ?_, fun x hx s => ?_⟩
    · have hz : p.2 ≠ 0 := hcore i p.1 p.2 ((hUmem _).1 hmem).2
      rw [hHin i p hp]
      simp [G, hz]
    · rw [hHout x hx]
      rfl
  have hHmem : ∀ x ∈ U.complement, ∀ s : I, H x s ∈ U.complement := fun x hx s => by
    by_cases hxR : ∃ i p, ‖(p : ℝ × ℂ).2‖ ≤ R' ∧ T i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hxR
      rw [hHin i p hp hx]
      exact hpush s s.2 i p hx hp
    · rw [hHout x fun i p hp e => hxR ⟨i, p, hp, e⟩]
      exact hx
  have hH0 : ∀ x ∈ U.complement, H x 0 = x := fun x hx => by
    by_cases hxR : ∃ i p, ‖(p : ℝ × ℂ).2‖ ≤ R' ∧ T i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hxR
      have hz : p.2 ≠ 0 := hcore i p.1 p.2 ((hUmem _).1 hx).2
      rw [hHin i p hp hx]
      simp only [hP, h, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
        div_self (norm_ne_zero_iff.2 hz), Complex.ofReal_one]
    · exact hHout x (fun i p hp e => hxR ⟨i, p, hp, e⟩) _
  -- the open set outside
  let O : TopologicalSpace.Opens E3 := ⟨((⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R)) ∪ C.carrier)ᶜ,
    ((T.isClosed_iUnion_image_closedBall R).union C.isCompact_carrier.isClosed).isOpen_compl⟩
  have hOU : ∀ x ∈ O, x ∈ U.complement := fun x hx => (hUmem x).2 ⟨fun e => hx (.inr e), fun e => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 e
    exact hx (.inl (mem_iUnion.2 ⟨j, (t, 0), ⟨mem_univ _, by simp; linarith⟩, T.core j t⟩))⟩
  have hH1 : ∀ x ∈ U.complement, H x 1 ∈ O := fun x hx hmem => by
    by_cases hxR : ∃ i p, ‖(p : ℝ × ℂ).2‖ ≤ R' ∧ T i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hxR
      have hz : p.2 ≠ 0 := hcore i p.1 p.2 ((hUmem _).1 hx).2
      rw [hHin i p hp hx, Set.Icc.coe_one] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hmem
        obtain ⟨-, hw, -⟩ := T.injective e
        rw [mem_closedBall_zero_iff, hw, hPn 1 ⟨zero_le_one, le_rfl⟩ _ hz] at hq
        linarith [hh1 _ (norm_pos_iff.2 hz)]
      · exact ((hUmem _).1 (hpush 1 ⟨zero_le_one, le_rfl⟩ i p hx hp)).1 hmem
    · rw [hHout x (fun i p hp e => hxR ⟨i, p, hp, e⟩)] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hmem
        exact hxR ⟨j, q, (mem_closedBall_zero_iff.1 hq).trans hR'.le, e⟩
      · exact ((hUmem _).1 hx).1 hmem
  have hfix : ∀ s : I, H u₀ s = u₀ := hHout u₀ fun i p hp e =>
    hu₀ (.inl (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, e⟩))
  -- the pushed loop and the knot
  have hHs : ∀ s : I, ContinuousOn (fun x => H x s) U.complement := fun s =>
    (continuous_eval_const s).comp_continuousOn hHc
  let o : O := ⟨u₀, by
    rintro (hm | hm)
    · obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 hm
      exact hu₀ (.inl (mem_iUnion.2
        ⟨i, p, ⟨mem_univ _, closedBall_subset_closedBall hR'.le hp⟩, e⟩))
    · exact hu₀ (.inr hm)⟩
  let γ' : Path o o :=
    { toFun := fun t => ⟨H (γ t : E3) 1, hH1 _ (γ t).2⟩
      continuous_toFun := ((hHs 1).comp_continuous
        (continuous_subtype_val.comp γ.continuous) fun t => (γ t).2).subtype_mk _
      source' := Subtype.ext (by simp [o, u, hfix])
      target' := Subtype.ext (by simp [o, u, hfix]) }
  obtain ⟨K, hK, hKg⟩ :
      ∃ K : Canon.FramedLink (𝓡 3) O, K.numComponents = 1 ∧ ∀ i, Canon.LoopRepresents (K.curve i)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) :=
    Canon.Skein.exists_knot_loopRepresents finrank_euclideanSpace_fin o _
  let i₀ : Fin K.numComponents := ⟨0, by omega⟩
  set c : ℝ → E3 := fun t => (K.curve i₀ t : E3) with hc
  have hcs : ContDiff ℝ ∞ c :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp (K.contMDiff_curve i₀))
  have hder : ∀ t, deriv c t ≠ 0 := fun t h0 => by
    refine ((K.isFramedLinkBand.independent i₀ t).ne_zero 0) ?_
    have hcomp : mfderiv 𝓘(ℝ) (𝓡 3) (Subtype.val ∘ K.curve i₀) t =
        mfderiv 𝓘(ℝ) (𝓡 3) (K.curve i₀) t := by
      rw [mfderiv_comp t (contMDiff_subtype_val (n := ∞) |>.mdifferentiable (by simp) _)
        ((K.contMDiff_curve i₀).mdifferentiable (by simp) t), Canon.mfderiv_subtypeVal_opens]
      rfl
    show mfderiv 𝓘(ℝ) (𝓡 3) (K.curve i₀) t (1 : ℝ) = 0
    rw [← hcomp, mfderiv_eq_fderiv]
    show fderiv ℝ c t 1 = (0 : E3)
    rw [fderiv_apply_one_eq_deriv, h0]
  have hcp : Function.Periodic c 1 := fun t => congrArg Subtype.val (K.periodic_curve i₀ t)
  set γc : ℝ → E3 := fun t => c ((2 * Real.pi)⁻¹ * t) with hγc
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  let l : Link (𝓡 3) E3 1 := Link.ofContDiff (fun _ => γc)
    (fun _ => hcs.comp (contDiff_const.mul contDiff_id))
    (fun _ t => by
      simp only [hγc, mul_add, inv_mul_cancel₀ hπ]
      exact hcp _)
    (fun _ t => by
      rw [hγc, Knot.Link.deriv_curve_comp_const_mul]
      exact smul_ne_zero (inv_ne_zero hπ) (hder _))
    (fun a b s t e => by
      obtain ⟨-, k', hk'⟩ := K.isFramedLinkBand.injective i₀ i₀ _ _ (Subtype.ext e)
      refine ⟨Subsingleton.elim _ _, -k', ?_⟩
      field_simp at hk'
      push_cast
      linarith)
  have hl : ∀ t, l 0 t = γc t := fun t => rfl
  refine ⟨l, fun t hmem => (K.curve i₀ _).2 (.inr (hl t ▸ hmem)), fun i p t hp e => ?_, fun j => ?_⟩
  · exact (K.curve i₀ _).2 (.inl (mem_iUnion.2
      ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, e⟩))
  -- the linking number through the group
  set J := Fin.natAdd m j with hJ
  have hJL : ∀ t, U J t = L j t := fun t => Link.append_natAdd C L hd j t
  let ιO : C(O, ↥(range (U J))ᶜ) :=
    ⟨fun x => U.complementInclusion J ⟨x.1, hOU x.1 x.2⟩,
      (U.complementInclusion J).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hUc : ContDiff ℝ 1 (U J) := (U.contDiff J).of_le ENat.LEInfty.out
  have hval := hg j
  -- the push is a homotopy relative to the ends
  have hhom : (γ.map (U.complementInclusion J).continuous).Homotopic (γ'.map ιO.continuous) :=
    ⟨{ toFun := fun q => U.complementInclusion J ⟨H (γ q.2 : E3) q.1, hHmem _ (γ q.2).2 _⟩
       continuous_toFun := (U.complementInclusion J).continuous.comp (Continuous.subtype_mk
          (continuous_eval.comp ((hHc.comp_continuous
            (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
              fun q => (γ q.2).2).prodMk continuous_fst)) _)
       map_zero_left := fun t => Subtype.ext (hH0 _ (γ t).2)
       map_one_left := fun t => rfl
       prop' := fun s t ht => by
        rcases ht with rfl | rfl <;> refine Subtype.ext ?_
        · show H (γ 0 : E3) s = (γ 0 : E3)
          rw [γ.source]
          exact hfix s
        · show H (γ 1 : E3) s = (γ 1 : E3)
          rw [γ.target]
          exact hfix s }⟩
  obtain ⟨ℓ, p, hℓ, hgp⟩ := hKg i₀
  have e1 : U.componentLinkingHom J u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      linkingHom hUc (U.periodic J) (ιO (K.curve i₀ 0))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ.map ιO.continuous))) := by
    rw [← linkingHom_conj hUc (U.periodic J) (p.map ιO.continuous) (ℓ.map ιO.continuous)]
    show linkingHom hUc (U.periodic J) _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (U.complementInclusion J).continuous))) = _
    rw [Path.Homotopic.Quotient.eq.2 hhom]
    refine (congrArg (fun a => linkingHom hUc (U.periodic J) _ (FundamentalGroup.map ιO o a))
      hgp).trans ?_
    refine congrArg _ (congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_))
    show ((p.trans ℓ).trans p.symm).map ιO.continuous = _
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  have hne : ∀ a b, U J a ≠ γc b := fun a b e =>
    ((U.mem_complement _).1 (hOU _ (K.curve i₀ _).2)) J a e
  have key := toAdd_linkingHom_mul hUc (U.periodic J) (γ := γc)
    ((hcs.of_le (by simp)).comp (contDiff_const.mul contDiff_id)) hne (ℓ.map ιO.continuous)
    (fun s => by
      show ((ℓ s : O) : E3) = c ((2 * Real.pi)⁻¹ * (2 * Real.pi * s))
      rw [inv_mul_cancel_left₀ hπ, hℓ])
  rw [e1] at hval
  rw [hval] at key
  have hsymm : linkingIntegral (l 0) (L j) = 4 * Real.pi * k j := by
    rw [linkingIntegral_symm ((l.contDiff 0).of_le ENat.LEInfty.out)
      ((L.contDiff j).of_le ENat.LEInfty.out) fun a b e => hne b a ((hJL b).trans e.symm),
      ← funext hJL, show l 0 = γc from funext hl, ← key]
    ring
  rw [curveLinkingNumber, hsymm, mul_div_cancel_left₀ _ (by positivity), round_intCast]

end FurtherProofs.DInvariant.CGP.ExteriorCharge
