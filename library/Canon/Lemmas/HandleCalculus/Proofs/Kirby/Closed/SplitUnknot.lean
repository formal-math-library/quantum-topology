/-
A split unknot of the sphere and the split union of framed links.
-/
import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlowUpHeights
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic

/-!
# A split unknot as a split union

A component of a framed link in space that bounds a disc missing the others becomes the flat
circle, shrinks and moves below them; then the two parts slide to the two sides of a plane.  So,
whatever its framing, an unknot that is split in the sphere makes the link a split union of the
others and the flat circle.

## Main results

* `Canon.SpatialFramedLink.isSplitUnion_join_of_below`
* `Canon.SpatialFramedLink.exists_isSplitUnion_of_disc`
* `HandleCalculus.exists_isSplitUnion_of_isSplitUnknot`
-/

noncomputable section

open scoped Manifold ContDiff
open Function Set Metric Real

namespace Canon.SpatialFramedLink

open CircleFraming

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem moved_zero (F : SpatialFramedLink) :
    F.moved one_ne_zero (0 : E3) = F := by
  obtain ⟨⟨k, γ, _, _, _, _⟩, v, _⟩ := F
  simp [moved]

private theorem abs_apply_le_norm (x : E3) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (p := 2) x k

/-- Two framed links, the second below the first, make a split union. -/
theorem isSplitUnion_join_of_below {A B : SpatialFramedLink} (h : A.IsApart B)
    (hlow : ∀ i j s t, B.curve j t 2 < A.curve i s 2) : A.IsSplitUnion B (A.join B h) := by
  obtain ⟨R, hR⟩ := A.exists_norm_curve_le
  obtain ⟨S, hS⟩ := B.exists_norm_curve_le
  set v : E3 := EuclideanSpace.single 0 (|R| + |S| + 1)
  have hv : ∀ u : ℝ, (u • v) 2 = 0 := fun u => by simp [v]
  have h₁ : ∀ u : ℝ, A.IsApart (B.moved one_ne_zero (u • v)) := fun u i j s t e => by
    have e₂ : A.curve i s 2 = (u • v) 2 + B.curve j t 2 := by
      simpa [moved] using congrArg (fun x : E3 => x 2) e
    rw [hv, zero_add] at e₂
    exact (hlow i j s t).ne e₂.symm
  set B' := B.moved one_ne_zero v
  have h₂ : ∀ u : ℝ, B'.IsApart (A.moved one_ne_zero (u • -v)) := fun u j i t s e => by
    have e₂ : v 2 + B.curve j t 2 = (u • -v) 2 + A.curve i s 2 := by
      simpa [B', moved] using congrArg (fun x : E3 => x 2) e
    rw [smul_neg, PiLp.neg_apply, hv, show v 2 = 0 by simp [v], neg_zero, zero_add, zero_add]
      at e₂
    exact (hlow i j s t).ne e₂
  have hd : ∀ w : E3, ContDiff ℝ ∞ fun u : ℝ => u • w := fun w =>
    contDiff_id.smul contDiff_const
  have m₁ := join_moved_isIsotopic (A := A) (K := B) (a := fun _ => 1)
    (ha := fun _ => one_ne_zero) contDiff_const (hd v) h₁
  have m₂ := join_moved_isIsotopic (A := B') (K := A) (a := fun _ => 1)
    (ha := fun _ => one_ne_zero) contDiff_const (hd (-v)) h₂
  simp only [zero_smul, one_smul, moved_zero] at m₁ m₂
  have hap : (A.moved one_ne_zero (-v)).IsApart B' := by
    have := (h₂ 1).symm
    rwa [one_smul] at this
  refine ⟨_, _, hap, A.isIsotopic_moved _, B.isIsotopic_moved _, fun i t => ?_, fun j t => ?_,
    m₁.trans ((join_isIsotopic_comm _).trans (m₂.trans (join_isIsotopic_comm _)))⟩
  · have := (abs_apply_le_norm (A.curve i t) 0).trans (hR i t)
    simp [moved, v]
    linarith [le_abs_self (A.curve i t 0), le_abs_self R, abs_nonneg S]
  · have := (abs_apply_le_norm (B.curve j t) 0).trans (hS j t)
    simp [B', moved, v]
    linarith [neg_abs_le (B.curve j t 0), le_abs_self S, abs_nonneg R]

/-- A framed link with the curves and framing numbers of a join with a knot is isotopic to the
join. -/
theorem isIsotopic_join_of_curve_eq {A U G : SpatialFramedLink} (hap : A.IsApart U)
    (hU : U.numComponents = 1) (e : Option (Fin A.numComponents) ≃ Fin G.numComponents)
    (hs : ∀ k, G.curve (e (some k)) = A.curve k) (h₀ : ∀ i, G.curve (e none) = U.curve i)
    (hns : ∀ k, G.framingNumber (e (some k)) = A.framingNumber k)
    (hn₀ : ∀ i, G.framingNumber (e none) = U.framingNumber i) : G.IsIsotopic (A.join U hap) := by
  let o : Fin U.numComponents := ⟨0, hU ▸ Nat.one_pos⟩
  have ho : ∀ i, i = o := fun i => Fin.ext (by have := i.isLt; simp only [o]; omega)
  let u : Fin U.numComponents ≃ PUnit.{1} :=
    ⟨fun _ => PUnit.unit, fun _ => o, fun i => (ho i).symm, fun _ => rfl⟩
  let oe : Option (Fin A.numComponents) ≃ Fin (A.numComponents + U.numComponents) :=
    (Equiv.optionEquivSumPUnit _).trans
      ((Equiv.sumCongr (Equiv.refl _) u.symm).trans finSumFinEquiv)
  let w : Fin G.numComponents ≃ Fin (A.join U hap).numComponents := e.symm.trans oe
  have hw₀ : w (e none) = Fin.natAdd A.numComponents o :=
    congrArg oe (e.symm_apply_apply none)
  have hw : ∀ k, w (e (some k)) = Fin.castAdd U.numComponents k := fun k =>
    congrArg oe (e.symm_apply_apply (some k))
  refine ⟨w, isIsotopicVia_of_framingNumber_eq w .refl (fun _ => .id) (fun i t => ?_)
    fun i => ?_⟩
  all_goals obtain ⟨x, rfl⟩ := e.surjective i
  all_goals cases x
  · exact congrFun ((h₀ o).trans ((join_curve_right hap o).symm.trans
      (congrArg (A.join U hap).curve hw₀.symm))) t
  · exact congrFun ((hs _).trans ((join_curve_left hap _).symm.trans
      (congrArg (A.join U hap).curve (hw _).symm))) t
  · exact (congrArg (A.join U hap).framingNumber hw₀).trans
      ((framingNumber_join_right hap o).trans (hn₀ o).symm)
  · exact (congrArg (A.join U hap).framingNumber (hw _)).trans
      ((framingNumber_join_left hap _).trans (hns _).symm)

/-- A component bounding an embedded disc that misses the others makes the link a split union of
the others and a flat circle with the same framing number. -/
theorem exists_isSplitUnion_of_disc {A B : SpatialFramedLink}
    (e : Option (Fin A.numComponents) ≃ Fin B.numComponents)
    (hA : ∀ k, B.curve (e (some k)) = A.curve k ∧ B.framing (e (some k)) = A.framing k)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : range (B.curve (e none)) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → ∀ k t, A.curve k t ≠ d z) :
    ∃ A' U L : SpatialFramedLink, U.toLink = Link.unlink 1 ∧
      (∀ i, U.framingNumber i = B.framingNumber (e none)) ∧ A.IsIsotopicUnoriented A' ∧
      B.IsIsotopicUnoriented L ∧ A'.IsSplitUnion U L := by
  obtain ⟨Θ, hcircle, hout⟩ := exists_ambientIsotopy_flatDisc A.toLink.isCompact_image.isClosed
    hd himm hinj fun z hz hm => by
      obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
      exact hmiss z hz k t ht
  have hvia : ∀ F : SpatialFramedLink, F.IsIsotopicVia (F.stage Θ 1) (Equiv.refl _) := fun F =>
    ⟨Θ, fun _ => .id, fun _ _ => rfl, fun k => ((F.stage Θ 1).isFraming k).homotopic_refl⟩
  set A' := A.stage Θ 1
  set B' := B.stage Θ 1
  have hAB : ∀ k, B'.curve (e (some k)) = A'.curve k ∧ B'.framing (e (some k)) = A'.framing k :=
    fun k => ⟨funext fun t => congrArg (Θ.toFun 1) (congrFun (hA k).1 t), funext fun t => by
      show fderiv ℝ (Θ.toFun 1) (B.curve (e (some k)) t) (B.framing (e (some k)) t) = _
      rw [(hA k).1, (hA k).2]
      rfl⟩
  -- the component runs along the flat circle
  set o : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hr : range (HopfPair.horizontalCircle) = range (B'.curve (e none)) := by
    rw [SurgeryExamples.range_horizontalCircle]
    refine Eq.trans ?_ (Eq.symm (show range (Θ.toFun 1 ∘ B.curve (e none)) = _ by
      rw [range_comp, hrim, hcircle]))
    rfl
  obtain ⟨G, ε, hBG, hcirc, hrest, hnum⟩ := B'.exists_isIsotopicUnoriented_curve (e none)
    (curve_unlink_one o ▸ (Link.unlink 1).smooth o) HopfPair.periodic_horizontalCircle
    (fun t => curve_unlink_one o ▸ (Link.unlink 1).deriv_ne_zero o t)
    (fun s t h => ((Link.unlink 1).eq_imp o o s t
      ((curve_unlink_one o).symm ▸ h)).2) hr
  obtain ⟨v, hv, hn⟩ := exists_framingNumber_eq_apply (Link.unlink 1)
    fun _ => B.framingNumber (e none)
  set U : SpatialFramedLink := ⟨Link.unlink 1, v, hv⟩
  have hU : ∀ i, U.curve i = HopfPair.horizontalCircle := curve_unlink_one
  have hunit : ∀ i t, ‖U.curve i t‖ = 1 := fun i t => by
    rw [hU, HopfPair.horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [sq_abs]
  have hout' : ∀ k t, 2 < ‖A'.curve k t‖ := fun k t => hout _ (mem_iUnion.2 ⟨k, t, rfl⟩)
  have hap : A'.IsApart U := fun i j s t h' => by
    have := hout' i s
    rw [h', hunit] at this
    norm_num at this
  have hGJ : G.IsIsotopic (A'.join U hap) :=
    isIsotopic_join_of_curve_eq hap rfl (e.trans ε)
      (fun k => (hrest _ (e.injective.ne (Option.some_ne_none k))).trans (hAB k).1)
      (fun i => hcirc.trans (hU i).symm)
      (fun k => (hnum (e (some k))).trans (by
        have hp : ∀ δ, B'.pushOff (e (some k)) δ = A'.pushOff k δ := fun δ => funext fun t =>
          congrArg₂ (fun p q => p t + δ • q t) (hAB k).1 (hAB k).2
        simp only [SpatialFramedLink.framingNumber, hp, (hAB k).1]))
      fun i => (hnum (e none)).trans
        (((hvia B).framingNumber_eq (e none)).trans (hn i).symm)
  obtain ⟨c, hc, hjoin, hlow⟩ :=
    exists_isIsotopic_join_below hap hunit hout' A'.isIsotopic_refl U.isIsotopic_refl
  exact ⟨A', U, A'.join U hap, rfl, hn, (hvia A).isIsotopic.isIsotopicUnoriented,
    (hvia B).isIsotopic.isIsotopicUnoriented.trans (hBG.trans
      hGJ.isIsotopicUnoriented),
    (isSplitUnion_join_of_below hc hlow).congr A'.isIsotopic_refl (U.isIsotopic_moved c) hjoin⟩

end Canon.SpatialFramedLink

namespace HandleCalculus

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

open Canon (SpatialFramedLink)

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {k : Fin n}
  {ι : Fin m ↪ Fin n}

/-- A framed link of the sphere and one made of some of its components are represented by a
rotated copy of the first in space and the corresponding components of this copy. -/
theorem exists_spatial_sublink (hsub : L'.toLink.sublink ι = L.toLink)
    (hfr : ∀ i, L'.framing (ι i) = L.framing i) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (G A : SpatialFramedLink) (e : Fin n ≃ Fin G.numComponents)
      (a : Fin m ≃ Fin A.numComponents),
      L'.toLink.rotate R = K.toSphere ∧
      L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G e).toSphere ∧
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere ∧
      (∀ i t, G.curve (e i) ((2 * π)⁻¹ * t) = K i t) ∧
      (∀ i, G.framingNumber (e i) = L'.framing i) ∧
      ∀ i, A.curve (a i) = G.curve (e (ι i)) ∧ A.framing (a i) = G.framing (e (ι i)) ∧
        A.framingNumber (a i) = G.framingNumber (e (ι i)) := by
  obtain ⟨K, R, hK, hiso⟩ := L'.toLink.exists_rotate_eq_toSphere
  obtain ⟨G, e, he⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨K, L'.framing⟩
  have hcurve : ∀ i t, G.curve (e i) ((2 * π)⁻¹ * t) = K i t := fun i t => by
    rw [← show (Knot.IntFramedLink.ofPeriodOne G e).toLink = K from congrArg (·.toLink) he]
    rfl
  have hnum : ∀ i, G.framingNumber (e i) = L'.framing i := fun i =>
    congrFun (congrArg (·.framing) he) i
  obtain ⟨A, a, ha⟩ := G.exists_embedding_components (ι.trans e.toEmbedding)
  refine ⟨K, R, G, A, e, a, hK, ?_, ?_, hcurve, hnum, ha⟩
  · rw [he]
    exact Knot.IntFramedLink.isotopicB_of_toLink (hiso.trans (Knot.Link.IsotopicB.of_eq hK))
      fun _ => rfl
  · refine Knot.IntFramedLink.isotopicB_of_toLink ?_ fun i => ?_
    · refine (Knot.Link.IsotopicB.of_eq hsub.symm).trans ((hiso.sublink ι).trans
        (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)))
      rw [hK]
      exact congrArg Knot.stereoInv
        ((hcurve (ι i) t).symm.trans (congrFun (ha i).1 _).symm)
    · exact ((ha i).2.2.trans (hnum (ι i))).trans (hfr i)

/-- A split unknot in the sphere makes the link, up to isotopy, a split union in space of the
others and a flat circle. -/
theorem exists_isSplitUnion_of_isSplitUnknot (hι : range ι = {k}ᶜ)
    (hsub : L'.toLink.sublink ι = L.toLink) (hfr : ∀ i, L'.framing (ι i) = L.framing i)
    (hk : Kirby.IsSplitUnknot L'.toLink k) :
    ∃ (A U G : SpatialFramedLink) (a : Fin m ≃ Fin A.numComponents)
      (b : Fin n ≃ Fin G.numComponents), U.toLink = Canon.Link.unlink 1 ∧
      (∀ i, U.framingNumber i = L'.framing k) ∧
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere ∧
      L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere ∧ A.IsSplitUnion U G := by
  obtain ⟨d, hd, hinj, himm, hb, hmiss⟩ := hk
  obtain ⟨K, R, G, A, e, a, hK, hG, hA, hcurve, hnum, ha⟩ := exists_spatial_sublink hsub hfr
  -- the disc, rotated with the link, gives one in space
  have hrot : Kirby.IsSplitUnknot K.toSphere k := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      Manifold.fact_finrank_euclideanSpace_succ 3
    have hR : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv R) :=
      (Manifold.contMDiff_sphereEquiv (n := 3) R).of_le le_top
    rw [← hK]
    refine ⟨Manifold.sphereEquiv R ∘ d, hR.comp hd,
      (Manifold.sphereEquiv R).injective.comp_injOn hinj, fun w hw => ?_, fun t => ?_,
      fun j hj t ⟨w, hw, hwt⟩ => hmiss j hj t ⟨w, hw, (Manifold.sphereEquiv R).injective hwt⟩⟩
    · rw [mfderiv_comp w (hR.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
      exact (Knot.Link.injective_mfderiv_sphereEquiv (n := 3) R (d w)).comp (himm w hw)
    · rw [comp_apply, hb t]
      rfl
  obtain ⟨D, hD, hDinj, hDimm, hDb, hDmiss⟩ := (Kirby.isSplitUnknot_toSphere_iff K k).1 hrot
  obtain ⟨ec, hec, hec'⟩ := Kirby.exists_optionEquiv_of_range_eq hι
  let ε : Option (Fin A.numComponents) ≃ Fin G.numComponents :=
    ((Equiv.optionCongr a.symm).trans ec).trans e
  have hεn : ε none = e k := congrArg e hec
  have hεs : ∀ i, ε (some (a i)) = e (ι i) := fun i => congrArg e
    ((congrArg (fun j => ec (some j)) (a.symm_apply_apply i)).trans (hec' i))
  have hne : ∀ i, ι i ≠ k := fun i h => (hι.subset (mem_range_self i)) h
  have hper : ∀ x, (2 * π)⁻¹ * (2 * π * x) = x := fun x =>
    inv_mul_cancel_left₀ (by positivity) x
  obtain ⟨A', U, G', hU, hUn, hAA, hGG, hsplit⟩ :=
    SpatialFramedLink.exists_isSplitUnion_of_disc (B := G) ε
      (fun j => by
        obtain ⟨i, rfl⟩ := a.surjective j
        rw [hεs]
        exact ⟨(ha i).1.symm, (ha i).2.1.symm⟩)
      (contMDiff_iff_contDiff.1 hD)
      (fun z hz => by
        rw [← mfderiv_eq_fderiv]
        exact hDimm z (mem_closedBall_zero_iff.2 hz))
      hDinj
      (by
        rw [hεn]
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _),
            (hDb (2 * π * t)).trans (by rw [← hcurve, hper])⟩
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 (mem_sphere_zero_iff_norm.1 hz)
          exact ⟨_, (hcurve k θ).trans (hDb θ).symm⟩)
      (fun z hz j t h => by
        obtain ⟨i, rfl⟩ := a.surjective j
        refine hDmiss (ι i) (hne i) (2 * π * t) ⟨z, mem_closedBall_zero_iff.2 hz, ?_⟩
        rw [← h, (ha i).1, ← hcurve, hper])
  obtain ⟨a', hA'⟩ : ∃ a' : Fin m ≃ Fin A'.numComponents,
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A' a').toSphere := by
    obtain ⟨r, f, hf⟩ := id hAA
    exact ⟨a.trans f, hA.trans
      ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a _).1 hAA)⟩
  obtain ⟨b, hG'⟩ : ∃ b : Fin n ≃ Fin G'.numComponents,
      L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G' b).toSphere := by
    obtain ⟨r, f, hf⟩ := id hGG
    exact ⟨e.trans f, hG.trans
      ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere e _).1 hGG)⟩
  exact ⟨A', U, G', a', b, hU, fun i => (hUn i).trans (by rw [hεn, hnum]), hA', hG', hsplit⟩

end HandleCalculus

end
