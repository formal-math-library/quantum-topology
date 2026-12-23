/-
The framed HOMFLYPT skein algebra of a surface, with a closed interval of heights.
-/
import Canon.Lemmas.Goldman.Turaev.MulAbove
import Canon.Lemmas.Skein.ClosedHeights
import Canon.Lemmas.Skein.HalfInterval
import Canon.Lemmas.Skein.OrientedBandIsotopy

/-!
# The framed HOMFLYPT skein algebra with a closed interval of heights

The inclusion of `F × [0, 1]` in the thickened surface `F × ℝ` is an isomorphism of framed HOMFLYPT
skeins.  Under it the product of the skein algebra places the first link in the upper half of
`F × [0, 1]` and the second one in the lower half.

## Main results

* `Homfly.FramedSkein.bijective_map_closedInterval`: the isomorphism of skeins.
* `Homfly.FramedSkeinAlgebra.exists_linearEquiv_closedInterval`: the isomorphism with the product.
-/

open scoped Manifold ContDiff
open Set Function Skein

noncomputable section

namespace Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) [T2Space F] {R : Type*} [CommRing R] (a z δ : R)

/-- The inclusion of `F × [0, 1]` in the thickened surface `F × ℝ` is an isomorphism of framed
HOMFLYPT skeins. -/
theorem FramedSkein.bijective_map_closedInterval :
    Bijective (map a z δ (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
      ((injective_id (α := F)).prodMap (Subtype.val_injective (p := (· ∈ unitInterval))))
      (preserves_prodMap_unitInterval o)) := by
  have hs := MixedLemmas.Skein.contMDiff_squeeze (I := I) (F := F)
  have hsi := (injective_id (α := F)).prodMap unitInterval.sigmoid_injective
  have hso := MixedLemmas.Skein.preserves_squeeze o
  have hσ : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hσ' (t : ℝ) : 0 < deriv Real.sigmoid t := by
    rw [(Real.hasDerivAt_sigmoid t).deriv]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  obtain ⟨h, hh, hhi, hho, e0, e1⟩ := exists_family_sigmoid o
  have hhs (u : ℝ) : ContMDiff (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (Prod.map (id : F → F) (h u)) :=
    contMDiff_id.prodMap (hh.comp (contMDiff_const.prodMk contMDiff_id))
  have h1 : (map a z δ hs hsi hso).comp (map a z δ (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
      ((injective_id (α := F)).prodMap (Subtype.val_injective (p := (· ∈ unitInterval))))
      (preserves_prodMap_unitInterval o)) = LinearMap.id := hom_ext fun n b hb => by
    rw [LinearMap.comp_apply, map_mk, map_mk]
    refine mk_congr _ _ _ _ (Quotient.sound (OrientedFramedLink.isotopic_of_family hb _
      (F := fun u i p => Prod.map id (h u) (b i p)) (fun i => ?_)
      (fun u _ => hb.comp_of_preserves (hhs u) (injective_id.prodMap (hhi u)) (hho u)) ?_ ?_).symm)
    · have hbi := (hb.1 i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff
      exact (contMDiff_fst.comp hbi).prodMk
        (hh.comp (contDiff_fst.contMDiff.prodMk (contMDiff_snd.comp hbi)))
    · simp [e0]
    · simp only [e1]
      rfl
  have h2 : (map a z δ (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
      ((injective_id (α := F)).prodMap (Subtype.val_injective (p := (· ∈ unitInterval))))
      (preserves_prodMap_unitInterval o)).comp (map a z δ hs hsi hso) = LinearMap.id :=
    hom_ext fun n b hb => by
      rw [LinearMap.comp_apply, map_mk, map_mk]
      exact mk_congr _ _ _ _ (FramedSkeinAlgebra.mk_heightChange hb hσ hσ')
  exact ⟨LeftInverse.injective (LinearMap.congr_fun h1),
    RightInverse.surjective (LinearMap.congr_fun h2)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A point of a band in `F × [0, 1]` lies below the top. -/
theorem _root_.Skein.IsBandFamily.snd_lt_one {n : ℕ} {b : Fin n → ℝ × ℝ → F × unitInterval}
    (hb : IsBandFamily (I.prod (𝓡∂ 1)) b) {q : F × unitInterval} (hq : q ∈ bandSet b) :
    (q.2 : ℝ) < 1 := by
  obtain ⟨i, s, t, ht, rfl⟩ := hq
  have h : b i (s, t) ∈ (I.prod (𝓡∂ 1)).interior (F × unitInterval) := hb.2.2.2.2 i s t ht
  rw [ModelWithCorners.interior_prod, ← ModelWithCorners.compl_boundary (I := 𝓡∂ 1),
    boundary_Icc] at h
  exact unitInterval.lt_one_iff_ne_one.2 fun e => h.2 (Or.inr e)

/-- **A closed interval of heights.** The framed HOMFLYPT skein algebra of the surface `F` is the
skein of `F × [0, 1]`, by the inclusion in `F × ℝ`: the link `b`, pushed to the upper half, together
with the link `c`, pushed to the lower half, represents the product of the classes of `b` and
`c`. -/
theorem FramedSkeinAlgebra.exists_linearEquiv_closedInterval :
    ∃ e : FramedSkein (o.prod (Manifold.Orientation.icc 0 1)) a z δ ≃ₗ[R]
        FramedSkein (thickenedOrientation o) a z δ,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval) (hb : IsBandFamily (I.prod (𝓡∂ 1)) b),
        ∃ h, e (FramedSkein.mk _ a z δ b hb) =
          FramedSkein.mk _ a z δ (fun i p => ((b i p).1, ((b i p).2 : ℝ))) h) ∧
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval) (c : Fin m → ℝ × ℝ → F × unitInterval)
        (hb : IsBandFamily (I.prod (𝓡∂ 1)) b) (hc : IsBandFamily (I.prod (𝓡∂ 1)) c),
        ∃ h, e (FramedSkein.mk _ a z δ (Fin.append (fun i p => ((b i p).1, upperHalf (b i p).2))
            fun i p => ((c i p).1, lowerHalf (c i p).2)) h) =
          mul o a z δ (e (FramedSkein.mk _ a z δ b hb)) (e (FramedSkein.mk _ a z δ c hc)) := by
  have hcoe : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ)) :=
    contMDiff_id.prodMap contMDiff_subtypeVal_Icc
  have hci := (injective_id (α := F)).prodMap (Subtype.val_injective (p := (· ∈ unitInterval)))
  have hco := preserves_prodMap_unitInterval o
  -- the two halves
  have hd (v : ℝ) (t : ℝ) : 0 < deriv (fun t : ℝ => t / 2 + v) t := by simp
  have hs (v : ℝ) : ContDiff ℝ ∞ fun t : ℝ => t / 2 + v :=
    (contDiff_id.div_const _).add contDiff_const
  have key {h : unitInterval → unitInterval} {v : ℝ} (hh : ∀ t, (h t : ℝ) = t / 2 + v) {n : ℕ}
      {b : Fin n → ℝ × ℝ → F × unitInterval} (hb : IsBandFamily (I.prod (𝓡∂ 1)) b) :
      IsBandFamily (I.prod (𝓡∂ 1)) fun i p => ((b i p).1, h (b i p).2) := by
    have hsm : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t => (h t : ℝ) := by
      simp only [hh]
      exact (hs v).contMDiff.comp contMDiff_subtypeVal_Icc
    have hsm' : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ h :=
      contMDiff_iff_comp_subtypeVal_Icc.2 ⟨continuous_induced_rng.2 hsm.continuous, hsm⟩
    exact hb.comp_of_preserves (contMDiff_id.prodMap hsm')
      (injective_id.prodMap fun t t' e => Subtype.ext (by
        have := congrArg Subtype.val e
        rw [hh, hh] at this
        linarith))
      (preserves_prodMap_of_deriv_pos o hsm' ((hs v).differentiable (by simp)) (fun t => hd v t) hh)
  refine ⟨LinearEquiv.ofBijective _ (FramedSkein.bijective_map_closedInterval o a z δ),
    fun n b hb => ⟨_, FramedSkein.map_mk a z δ hcoe hci hco b hb⟩, fun n m b c hb hc => ?_⟩
  have hlow (t : unitInterval) : (lowerHalf t : ℝ) = t / 2 + 0 := by rw [coe_lowerHalf, add_zero]
  have hlt (i s t j s') {t' : ℝ} (ht' : |t'| ≤ 1) :
      ((c j (s', t')).2 : ℝ) / 2 + 0 < ((b i (s, t)).2 : ℝ) / 2 + 1 / 2 := by
    linarith [hc.snd_lt_one (mem_bandSet c j ht' (s := s')), (b i (s, t)).2.2.1]
  have h := (key coe_upperHalf hb).append (key hlow hc) (Set.disjoint_left.2 (by
    rintro _ ⟨i, s, t, -, rfl⟩ ⟨j, s', t', ht', e⟩
    refine (hlt i s t j s' ht').ne ?_
    rw [← coe_upperHalf, ← hlow]
    exact congrArg (fun q => (q.2 : ℝ)) e))
  refine ⟨h, ?_⟩
  have hB := hb.comp_of_preserves hcoe hci hco
  have hC := hc.comp_of_preserves hcoe hci hco
  have hB' := hB.prodMap_id (hs (1 / 2)) (hd (1 / 2))
  have hC' := hC.prodMap_id (hs 0) (hd 0)
  have hU := hB'.append hC' (Set.disjoint_left.2 (by
    rintro _ ⟨i, s, t, -, rfl⟩ ⟨j, s', t', ht', e⟩
    exact (hlt i s t j s' ht').ne (congrArg Prod.snd e)))
  calc
    _ = FramedSkein.mk (thickenedOrientation o) a z δ _ hU := by
      refine (FramedSkein.map_mk a z δ hcoe hci hco _ h).trans (FramedSkein.mk_congr _ _ _ _
        (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_))
      induction i using Fin.addCases with
      | left i =>
        funext p
        simp [coe_upperHalf]
      | right i =>
        funext p
        simp [coe_lowerHalf]
    _ = FramedSkein.mk _ a z δ _ hB' * FramedSkein.mk _ a z δ _ hC' :=
      (Goldman.mul_mk_of_above hB' hC' (by
        rintro _ ⟨i, s, t, -, rfl⟩ _ ⟨j, s', t', ht', rfl⟩ -
        exact hlt i s t j s' ht') hU).symm
    _ = _ := by
      rw [FramedSkein.mk_congr _ a z δ (mk_heightChange hB (hs (1 / 2)) (hd (1 / 2))),
        FramedSkein.mk_congr _ a z δ (mk_heightChange hC (hs 0) (hd 0)),
        LinearEquiv.ofBijective_apply, FramedSkein.map_mk, LinearEquiv.ofBijective_apply,
        FramedSkein.map_mk]
      rfl

end Homfly
