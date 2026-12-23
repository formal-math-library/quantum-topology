/-
Models of cancelling pairs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.TubeLinks
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.UnknotUnique
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.MeridianPair

/-!
# A cancelling pair in tubes

The two diagrams of a cancelling pair have models made of tubes: dotted tubes, framed tubes and a
positive tube `T`, with the dotted circle of the pair the meridian ring of `T` and the framed one
its core.

## Main results

* `HandleCalculus.KirbyDiagram.IsCancellingPair.exists_tubeModel`
-/

noncomputable section

open Set Function Metric Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink IsTubeSystem)
open Canon.SolidTorus (coverManifoldOrientation)

namespace HandleCalculus

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- Some of the tubes of a system, numbered anew. -/
private theorem isTubeSystem_sub {n : ℕ} {τ : Fin n → ℝ × ℂ → E3} (h : IsTubeSystem τ)
    {f : Fin m → Fin n} (hf : Injective f) : IsTubeSystem fun i => τ (f i) where
  isLocalDiffeomorph i := h.isLocalDiffeomorph (f i)
  periodic i := h.periodic (f i)
  eq_imp _ _ p q e := ⟨hf (h.eq_imp _ _ p q e).1, (h.eq_imp _ _ p q e).2⟩

/-- Tubes in space about a link are a tube system. -/
private theorem isTubeSystem_of_isOpenTubeFamily {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} (h : L.IsOpenTubeFamily τ) : IsTubeSystem τ where
  isLocalDiffeomorph i p := Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (h.smooth i).contMDiff.contMDiffOn (mem_univ p)
    (by rw [mfderiv_eq_fderiv]; exact h.deriv_bijective i p)
  periodic := h.periodic
  eq_imp := h.eq_imp

/-- Tubes with the cores and longitudes of framed tubes have their framing numbers. -/
private theorem framingNumber_tubesLink_of_eq {G : SpatialFramedLink}
    {τ₀ : Fin G.numComponents → ℝ × ℂ → E3} (hτ₀ : G.toLink.HasTubeFramings τ₀ G.framingNumber)
    {τ : Fin m → ℝ × ℂ → E3} (h : IsTubeSystem τ) (φ : Fin m → Fin G.numComponents)
    (hc : ∀ i t, τ i (t, 0) = τ₀ (φ i) (t, 0)) (hl : ∀ i t, τ i (t, 1) = τ₀ (φ i) (t, 1))
    (i : Fin m) : (tubesLink h).framingNumber i = G.framingNumber (φ i) := by
  refine framingNumber_tubesLink (f := fun i => G.framingNumber (φ i)) h
    ⟨h.isOpenTubeFamily, fun i => ?_⟩ i
  obtain ⟨hd, hlk⟩ := hτ₀.2 (φ i)
  have e₁ : h.coreLink.curve i = G.curve (φ i) :=
    funext fun t => (hc i t).trans (hτ₀.1.core (φ i) t)
  have e₂ : (fun t => τ i (t, 1)) = fun t => τ₀ (φ i) (t, 1) := funext (hl i)
  have hd' : Canon.AreDisjointLoops (h.coreLink.curve i) fun t => τ i (t, 1) := by
    rw [e₁, e₂]
    exact hd
  refine ⟨hd', Eq.trans ?_ hlk⟩
  rw [Canon.linkingNumber, Canon.linkingNumber, e₁, e₂]

/-- A tube is positive, or becomes so with the disc reflected. -/
private theorem exists_positiveTube {T : ℝ × ℂ → E3} (hT : IsTubeSystem fun _ : Fin 1 => T) :
    ∃ T' : ℝ × ℂ → E3, IsTubeSystem (fun _ : Fin 1 => T') ∧
      (∀ p, Canon.PreservesOrientationAt coverManifoldOrientation
        (Canon.ManifoldOrientation.sphere 3) (Canon.toSphereThree ∘ T') p) ∧
      range T' ⊆ range T ∧ (∀ t, T' (t, 0) = T (t, 0)) ∧ ∀ t, T' (t, 1) = T (t, 1) := by
  have hS : IsTubeSystem fun _ : Fin 1 => Canon.toSphereThree ∘ T :=
    hT.isOpenTubeFamily.isTubeSystem_toSphereThree
  rcases hS.positive_or_negative (Canon.ManifoldOrientation.sphere 3) 0 with h | h
  · exact ⟨T, hT, h, subset_rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨T ∘ Canon.discReflection, hT.comp_reflection (fun _ => Canon.discReflection)
    fun _ => Or.inr (Or.inr rfl), fun p => ?_, range_comp_subset_range _ _,
    fun t => by simp, fun t => by simp⟩
  have hc := Canon.PreservesOrientationAt.comp (f := Canon.discReflection)
    (g := Canon.toSphereThree ∘ T) (by
      have := Canon.preservesOrientationAt_neg_neg_iff.2 (h (Canon.discReflection p))
      rwa [neg_neg] at this)
    (Canon.preservesOrientationAt_neg_cover Canon.det_discReflection_neg p)
    ((hS.isLocalDiffeomorph 0).contMDiff.mdifferentiable (by simp) _)
    (Canon.discReflection.differentiableAt.mdifferentiableAt)
  exact hc

namespace KirbyDiagram

/-- **A cancelling pair in tubes.** -/
theorem IsCancellingPair.exists_tubeModel {D D' : KirbyDiagram} (h : D.IsCancellingPair D') :
    ∃ (k l : ℕ) (τ : Fin k → ℝ × ℂ → E3) (σ : Fin l → ℝ × ℂ → E3) (T : ℝ × ℂ → E3)
      (hτ : IsTubeSystem τ) (hσ : IsTubeSystem σ) (_ : IsTubeSystem fun _ : Fin 1 => T)
      (hA : IsTubeSystem (Fin.append τ fun _ : Fin 1 => meridianRing T))
      (hB : IsTubeSystem (Fin.append σ fun _ : Fin 1 => T))
      (h₀ : (tubesLink hτ).IsApart (tubesLink hσ)) (h₁ : (tubesLink hA).IsApart (tubesLink hB))
      (q₀ : Fin D.numComponents ≃ Fin ((tubesLink hτ).join (tubesLink hσ) h₀).numComponents)
      (q : Fin D'.numComponents ≃ Fin ((tubesLink hA).join (tubesLink hB) h₁).numComponents),
      (∀ p, Canon.PreservesOrientationAt coverManifoldOrientation
        (Canon.ManifoldOrientation.sphere 3) (Canon.toSphereThree ∘ T) p) ∧
      (∀ i p u, τ i p ≠ T u) ∧ (∀ i p u, σ i p ≠ T u) ∧ (∀ i j p u, τ i p ≠ σ j u) ∧
      HasModel D.link ((tubesLink hτ).join (tubesLink hσ) h₀) q₀ ∧
      (∀ i, i ∈ D.dotted ↔ (q₀ i).val < k) ∧
      HasModel D'.link ((tubesLink hA).join (tubesLink hB) h₁) q ∧
      ∀ i, i ∈ D'.dotted ↔ (q i).val < k + 1 := by
  classical
  obtain ⟨a, b, ι, hab, ha, hb, hι, hsub, hfr, hdot, Δ, hΔ, hmiss, z, hz, s, hcross, honce,
    htrans⟩ := h
  have hne : ∀ i, ι i ≠ a ∧ ι i ≠ b := fun i => by simpa using hι.subset (mem_range_self i)
  -- the numbering of the old components
  let k := Fintype.card {i // i ∈ D.dotted}
  let l := Fintype.card {i // i ∉ D.dotted}
  let f : Fin (k + l) ≃ Fin D.numComponents := finSumFinEquiv.symm.trans
    (((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl fun i => i ∈ D.dotted))
  have hfl : ∀ i, f (Fin.castAdd l i) ∈ D.dotted := fun i => by
    simp [f]
  have hfr' : ∀ j, f (Fin.natAdd k j) ∉ D.dotted := fun j => by
    simpa [f] using ((Fintype.equivFin {i // i ∉ D.dotted}).symm j).2
  -- the link in space
  obtain ⟨K, R, hK, hiso⟩ := D'.link.toLink.exists_rotate_eq_toSphere
  obtain ⟨G, e, he⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨K, D'.link.framing⟩
  have hKG : Knot.Link.ofPeriodOne G.toLink e = K := congrArg (·.toLink) he
  have hnum : ∀ i, G.framingNumber (e i) = D'.link.framing i := fun i =>
    congrFun (congrArg (·.framing) he) i
  have hG : SpatialModel D'.link G e :=
    ⟨hiso.trans (Knot.Link.IsotopicB.of_eq (by rw [hK, hKG])), fun i => (hnum i).symm⟩
  have hcurve : ∀ i t, G.curve (e i) ((2 * π)⁻¹ * t) = K i t := fun i t => by
    rw [← hKG]
    rfl
  have hrange : ∀ i, range (K i) = range (G.curve (e i)) := fun i => by
    refine (range_subset_iff.2 fun t => mem_range.2 ⟨_, hcurve i t⟩).antisymm
      (range_subset_iff.2 fun u => mem_range.2 ⟨2 * π * u, ?_⟩)
    rw [← hcurve, inv_mul_cancel_left₀ (by positivity)]
  -- the tubes
  obtain ⟨τ₀, hτ₀⟩ := G.exists_hasTubeFramings
  have hsys := isTubeSystem_of_isOpenTubeFamily hτ₀.1
  obtain ⟨T, hT, hpos, hTr, hT0, hT1⟩ :=
    exists_positiveTube (isTubeSystem_sub hsys (f := fun _ : Fin 1 => e b)
      (injective_of_subsingleton _))
  let fA : Fin k → Fin G.numComponents := fun i => e (ι (f (Fin.castAdd l i)))
  let fB : Fin l → Fin G.numComponents := fun j => e (ι (f (Fin.natAdd k j)))
  have hinjA : Injective fA :=
    e.injective.comp (ι.injective.comp (f.injective.comp (Fin.castAdd_injective k l)))
  have hinjB : Injective fB :=
    e.injective.comp (ι.injective.comp (f.injective.comp (Fin.natAdd_injective l k)))
  have hτ : IsTubeSystem fun i => τ₀ (fA i) := isTubeSystem_sub hsys hinjA
  have hσ : IsTubeSystem fun j => τ₀ (fB j) := isTubeSystem_sub hsys hinjB
  have hoffT : ∀ i, i ≠ b → ∀ p u, τ₀ (e i) p ≠ T u := fun i hi p u hpu => by
    obtain ⟨u', hu'⟩ := hTr (mem_range_self u)
    exact hi (e.injective (hsys.eq_imp (e i) (e b) p u' (hpu.trans hu'.symm)).1)
  have hAd : ∀ (i : Fin k) (j : Fin 1), Disjoint (range (τ₀ (fA i)))
      (range ((fun _ : Fin 1 => meridianRing T) j)) := fun i j =>
    disjoint_left.2 fun x ⟨p, hp⟩ ⟨u, hu⟩ => by
      obtain ⟨u', hu'⟩ := meridianRing_mem_range (T := T) u
      exact hoffT _ (hne _).2 p u' (hp.trans (hu.symm.trans hu'.symm))
  have hA : IsTubeSystem (Fin.append (fun i => τ₀ (fA i)) fun _ : Fin 1 => meridianRing T) :=
    hτ.append (isTubeSystem_meridianRing hT) hAd
  have hB : IsTubeSystem (Fin.append (fun j => τ₀ (fB j)) fun _ : Fin 1 => T) :=
    hσ.append hT fun i j => disjoint_left.2 fun x ⟨p, hp⟩ ⟨u, hu⟩ =>
      hoffT _ (hne _).2 p u (hp.trans hu.symm)
  have hAB : ∀ i j p u, τ₀ (fA i) p ≠ τ₀ (fB j) u := fun i j p u h => by
    have := f.injective (ι.injective (e.injective (hsys.eq_imp _ _ p u h).1))
    exact (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k j)).ne (congrArg Fin.val this)
  have h₀ := isApart_tubesLink hτ hσ hAB
  have h₁ : (tubesLink hA).IsApart (tubesLink hB) := fun x y s' t' hxy => by
    change Fin.append (fun i => τ₀ (fA i)) (fun _ : Fin 1 => meridianRing T) x (s', 0) =
      Fin.append (fun j => τ₀ (fB j)) (fun _ : Fin 1 => T) y (t', 0) at hxy
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hxy
    · exact hAB _ _ _ _ hxy
    · exact hoffT _ (hne _).2 _ _ hxy
    · obtain ⟨u', hu'⟩ := meridianRing_mem_range (T := T) (s', (0 : ℂ))
      exact hoffT _ (hne _).2 _ _ (hxy.symm.trans hu'.symm)
    · rw [meridianRing, Canon.IsTubeSystem.pairTube_core] at hxy
      have h2 := (hT.eq_imp 0 0 _ _ hxy).2.1
      exact absurd (congrArg norm h2) (by simp [Canon.unitPoint])
  -- the numbering of all components
  let g : Fin ((k + 1) + (l + 1)) → Fin D'.numComponents :=
    Fin.addCases (Fin.addCases (fun i => ι (f (Fin.castAdd l i))) fun _ => a)
      (Fin.addCases (fun j => ι (f (Fin.natAdd k j))) fun _ => b)
  have hgdot : ∀ x, g x ∈ D'.dotted ↔ x.val < k + 1 := fun x => by
    induction x using Fin.addCases with
    | left x => induction x using Fin.addCases <;> simp [g, hdot, hfl, ha]
    | right y => induction y using Fin.addCases <;> simp [g, hdot, hfr', hb] <;> omega
  have hginj : Injective g := fun x y hxy => by
    have hd : (x.val < k + 1 ↔ y.val < k + 1) := by rw [← hgdot, ← hgdot, hxy]
    induction x using Fin.addCases <;> induction y using Fin.addCases
    · rename_i x y
      congr 1
      induction x using Fin.addCases <;> induction y using Fin.addCases <;>
        simp only [g, Fin.addCases_left, Fin.addCases_right] at hxy
      · exact congrArg _ (Fin.castAdd_injective k l (f.injective (ι.injective hxy)))
      · exact absurd hxy (hne _).1
      · exact absurd hxy.symm (hne _).1
      · exact congrArg _ (Subsingleton.elim _ _)
    · simp at hd; omega
    · simp at hd; omega
    · rename_i x y
      congr 1
      induction x using Fin.addCases <;> induction y using Fin.addCases <;>
        simp only [g, Fin.addCases_left, Fin.addCases_right] at hxy
      · exact congrArg _ (Fin.natAdd_injective l k (f.injective (ι.injective hxy)))
      · exact absurd hxy (hne _).2
      · exact absurd hxy.symm (hne _).2
      · exact congrArg _ (Subsingleton.elim _ _)
  have hgsurj : Surjective g := fun y => by
    rcases eq_or_ne y a with rfl | hya
    · exact ⟨Fin.castAdd _ (Fin.natAdd k 0), by simp [g]⟩
    rcases eq_or_ne y b with rfl | hyb
    · exact ⟨Fin.natAdd _ (Fin.natAdd l 0), by simp [g]⟩
    obtain ⟨i, rfl⟩ : y ∈ range ι := by rw [hι]; simp [hya, hyb]
    obtain ⟨x, rfl⟩ := f.surjective i
    induction x using Fin.addCases with
    | left x => exact ⟨Fin.castAdd _ (Fin.castAdd 1 x), by simp [g]⟩
    | right y => exact ⟨Fin.natAdd _ (Fin.castAdd 1 y), by simp [g]⟩
  let q : Fin D'.numComponents ≃ Fin ((tubesLink hA).join (tubesLink hB) h₁).numComponents :=
    (Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm
  -- the framed circle and the old ones
  let sM : Fin (k + l + 1) → ℝ × ℂ → E3 :=
    Fin.append (fun x => τ₀ (e (ι (f x)))) fun _ : Fin 1 => T
  have hM : IsTubeSystem sM :=
    (isTubeSystem_sub hsys (e.injective.comp (ι.injective.comp f.injective))).append hT
      fun i j => disjoint_left.2 fun x ⟨p, hp⟩ ⟨u, hu⟩ =>
        hoffT _ (hne _).2 p u (hp.trans hu.symm)
  set M := hM.coreLink
  have hMl : ∀ x t, M.curve (Fin.castAdd 1 x) t = G.curve (e (ι (f x))) t := fun x t => by
    show sM (Fin.castAdd 1 x) (t, 0) = _
    simp [sM, hτ₀.1.core]
  have hMr : ∀ t, M.curve (Fin.natAdd (k + l) 0) t = G.curve (e b) t := fun t => by
    show sM (Fin.natAdd (k + l) 0) (t, 0) = _
    simp only [sM, Fin.append_right]
    rw [hT0, hτ₀.1.core]
  obtain ⟨η, hη, hηi, hηinj, hrim, ⟨hη0, hηt⟩, hav⟩ :=
    exists_meridianDisc hK hΔ hmiss hz hcross honce htrans
  have hmer : M.IsMeridian (Fin.natAdd (k + l) 0) (G.curve (e a)) := by
    refine ⟨η, ⟨hη, hηi, hηinj, ⟨(2 * π)⁻¹ * s, ?_, fun v hv => ?_⟩, fun w hw hw0 hm => ?_⟩,
      by rw [← hrange, hrim]⟩
    · rw [hMr, hcurve, hη0]
    · refine hηt ⟨(2 * π)⁻¹ • v, ?_⟩
      rw [map_smul, hv, show M.curve (Fin.natAdd (k + l) 0) = G.curve (e b) from funext hMr,
        show (K b : ℝ → E3) = fun x => G.curve (e b) ((2 * π)⁻¹ * x) from
          funext fun x => (hcurve b x).symm, deriv_comp_mul_left]
    · obtain ⟨x, t, hxt⟩ := mem_iUnion.1 hm
      have hno : ∀ i, i ≠ a → η w ≠ G.curve (e i) t := fun i hi h =>
        hav w hw hw0 i hi (2 * π * t) (by
          rw [← hcurve, inv_mul_cancel_left₀ (by positivity)]; exact h)
      induction x using Fin.addCases with
      | left x => exact hno _ (hne _).1 (hxt.symm.trans (hMl x t))
      | right y =>
        rw [Subsingleton.elim y 0] at hxt
        exact hno b (Ne.symm hab) (hxt.symm.trans (hMr t))
  have hmer' : M.IsMeridian (Fin.natAdd (k + l) 0) fun t => T (0, Canon.unitPoint t) := by
    refine hT.isMeridian_circle 0 (fun t => (hT0 t).trans ((hτ₀.1.core _ t).trans (hMr t).symm))
      fun x hx p t => ?_
    induction x using Fin.addCases with
    | left x =>
      rw [hMl, ← hτ₀.1.core]
      exact (hoffT _ (hne _).2 _ _).symm
    | right y => exact absurd (by rw [Subsingleton.elim y 0]) hx
  obtain ⟨ψ, hψM, hψa⟩ := Canon.Link.exists_ambientIsotopy_meridians hmer hmer'
  -- the old diagram
  let q₀ : Fin D.numComponents ≃ Fin ((tubesLink hτ).join (tubesLink hσ) h₀).numComponents :=
    f.symm
  have hold : SpatialModel D.link ((tubesLink hτ).join (tubesLink hσ) h₀) q₀ := by
    have hU : ∀ x, (∀ t, ((tubesLink hτ).join (tubesLink hσ) h₀).curve x t =
        G.curve (e (ι (f x))) t) ∧ ((tubesLink hτ).join (tubesLink hσ) h₀).framingNumber x =
          G.framingNumber (e (ι (f x))) := fun x => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.framingNumber_join_left]
        exact ⟨fun t => hτ₀.1.core _ t,
          framingNumber_tubesLink_of_eq hτ₀ hτ fA (fun _ _ => rfl) (fun _ _ => rfl) i⟩
      · rw [SpatialFramedLink.join_curve_right, SpatialFramedLink.framingNumber_join_right]
        exact ⟨fun t => hτ₀.1.core _ t,
          framingNumber_tubesLink_of_eq hτ₀ hσ fB (fun _ _ => rfl) (fun _ _ => rfl) j⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [show (Knot.Link.ofPeriodOne ((tubesLink hτ).join (tubesLink hσ) h₀).toLink q₀).toSphere =
          (Knot.Link.ofPeriodOne G.toLink e).toSphere.sublink ι from Knot.Link.ext fun i t => by
        show Knot.stereoInv _ = Knot.stereoInv _
        exact congrArg Knot.stereoInv (((hU (q₀ i)).1 _).trans
          (by rw [show f (q₀ i) = i from f.apply_symm_apply i]; rfl)), ← hsub]
      exact hG.isotopic.sublink ι
    · rw [(hU (q₀ i)).2, show f (q₀ i) = i from f.apply_symm_apply i, hnum, hfr]
  -- the new diagram
  have hV : ∀ x, ψ.toFun 1 '' range (G.curve (e (g x))) =
        range (((tubesLink hA).join (tubesLink hB) h₁).curve x) ∧
      ((tubesLink hA).join (tubesLink hB) h₁).framingNumber x = G.framingNumber (e (g x)) := by
    have hkeep : ∀ y, ψ.toFun 1 '' range (M.curve y) = range (M.curve y) := fun y =>
      (image_congr fun p hp => hψM p (mem_iUnion.2 ⟨y, hp⟩)).trans (image_id _)
    have hkold : ∀ x, ψ.toFun 1 '' range (G.curve (e (ι (f x)))) =
        range (G.curve (e (ι (f x)))) := fun x => by
      rw [← show M.curve (Fin.castAdd 1 x) = G.curve (e (ι (f x))) from funext (hMl x)]
      exact hkeep _
    intro x
    refine Fin.addCases (fun x => ?_) (fun y => ?_) x
    · erw [SpatialFramedLink.join_curve_left, SpatialFramedLink.framingNumber_join_left]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · refine ⟨?_, (framingNumber_tubesLink_congr hA hτ (Fin.append_left _ _ i)).trans
          ((framingNumber_tubesLink_of_eq hτ₀ hτ fA (fun _ _ => rfl) (fun _ _ => rfl) i).trans
            (by simp [g, fA]))⟩
        simp only [g, Fin.addCases_left]
        rw [hkold]
        exact congrArg range (funext fun t => by
          show _ = Fin.append (fun i => τ₀ (fA i)) (fun _ : Fin 1 => meridianRing T) _ (t, 0)
          rw [Fin.append_left, hτ₀.1.core])
      · refine ⟨?_, (framingNumber_tubesLink_congr hA (isTubeSystem_meridianRing hT)
          (Fin.append_right _ _ j)).trans ((framingNumber_tubesLink _
            hT.hasTubeFramings_pairTube j).trans ?_)⟩
        · simp only [g, Fin.addCases_left, Fin.addCases_right, hψa]
          exact congrArg range (funext fun t => by
            show _ = Fin.append (fun i => τ₀ (fA i)) (fun _ : Fin 1 => meridianRing T) _ (t, 0)
            rw [Fin.append_right]
            exact (Canon.IsTubeSystem.pairTube_core t).symm)
        · simp only [g, Fin.addCases_left, Fin.addCases_right]
          rw [hnum, D'.framing_dotted a ha]
    · erw [SpatialFramedLink.join_curve_right, SpatialFramedLink.framingNumber_join_right]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) y
      · refine ⟨?_, (framingNumber_tubesLink_congr hB hσ (Fin.append_left _ _ i)).trans
          ((framingNumber_tubesLink_of_eq hτ₀ hσ fB (fun _ _ => rfl) (fun _ _ => rfl) i).trans
            (by simp [g, fB]))⟩
        simp only [g, Fin.addCases_left, Fin.addCases_right]
        rw [hkold]
        exact congrArg range (funext fun t => by
          show _ = Fin.append (fun i => τ₀ (fB i)) (fun _ : Fin 1 => T) _ (t, 0)
          rw [Fin.append_left, hτ₀.1.core])
      · refine ⟨?_, (framingNumber_tubesLink_congr hB hT (Fin.append_right _ _ j)).trans
          ((framingNumber_tubesLink_of_eq hτ₀ hT (fun _ => e b) (fun _ t => hT0 t)
            (fun _ t => hT1 t) j).trans (by simp [g]))⟩
        simp only [g, Fin.addCases_right]
        rw [← show M.curve (Fin.natAdd (k + l) 0) = G.curve (e b) from funext hMr]
        refine (hkeep _).trans ?_
        exact congrArg range (funext fun t => by
          show _ = Fin.append (fun i => τ₀ (fB i)) (fun _ : Fin 1 => T) _ (t, 0)
          rw [Fin.append_right, hMr, hT0, hτ₀.1.core])
  obtain ⟨r, hr⟩ := exists_isIsotopicVia_of_image (e.symm.trans q) ψ
    (fun y => by
      have := (hV (q (e.symm y))).1
      rwa [show g (q (e.symm y)) = e.symm y from
        (Equiv.ofBijective g ⟨hginj, hgsurj⟩).apply_symm_apply _,
        e.apply_symm_apply] at this)
    fun y => by
      have := (hV (q (e.symm y))).2
      rwa [show g (q (e.symm y)) = e.symm y from
        (Equiv.ofBijective g ⟨hginj, hgsurj⟩).apply_symm_apply _,
        e.apply_symm_apply] at this
  have hmodel : ∀ {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {U : SpatialFramedLink} {c : Fin n ≃ Fin U.numComponents},
      SpatialModel L U c → HasModel L U c := fun {n L U c} hs =>
    ⟨fun _ => false, (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => by simp)).trans
      hs.isotopic, hs.framing⟩
  refine ⟨k, l, _, _, T, hτ, hσ, hT, hA, hB, h₀, h₁, q₀, q, hpos,
    fun i p u => hoffT _ (hne _).2 p u, fun i p u => hoffT _ (hne _).2 p u, hAB, hmodel hold,
    fun i => ?_, ?_, fun i => ?_⟩
  · rw [← f.apply_symm_apply i]
    show _ ↔ (f.symm (f (f.symm i))).val < k
    rw [f.symm_apply_apply]
    induction f.symm i using Fin.addCases <;> simp [hfl, hfr']
  · have := (hmodel hG).isotopicVia hr
    rwa [show e.trans (e.symm.trans q) = q from Equiv.ext fun i => by simp] at this
  · have := hgdot (q i)
    rwa [show g (q i) = i from (Equiv.ofBijective g ⟨hginj, hgsurj⟩).apply_symm_apply i] at this

end KirbyDiagram

end HandleCalculus

end
