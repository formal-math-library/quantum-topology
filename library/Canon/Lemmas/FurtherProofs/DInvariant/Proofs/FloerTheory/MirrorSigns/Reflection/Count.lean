import Canon.Lemmas.FloerApplications.Signs.Dual.Count
import Canon.Lemmas.HeegaardFloer.Conjugation.Moduli
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorSigns.Reflection.System

/-!
# The counts of the mirrored system

The reflection of the strip carries the linearised operator and the velocity of translation along
a disc to those along the reflected disc for the path `-J_{1-s}`, without a change of sign.  So
the counts in the mirrored system are the counts times a sign of the crossings that changes along
them.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.diskSign_mirroredOrientation`: the signs of
  reflected orbits.
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.exists_signs_signedCount_mirroredOrientation`:
  the counts. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton

open HeegaardFloer.Conjugation (reflectStrip reflectStrip_reflectStrip reflectStrip_mem_strip_iff
  hasFDerivAt_reflectStrip reflectDeriv diskEquiv)
open FurtherProofs.DInvariant.HeegaardFloer.Conjugation (mirrorPath)

open FarFloer.Signs (levelSum swapPoint turnSign)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorSigns

/-- The derivative of a reflected function of the plane, smooth or not. -/
theorem fderiv_comp_reflectStrip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × ℝ → F) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => g (reflectStrip q)) p v =
      fderiv ℝ g (reflectStrip p) (reflectDeriv v) := by
  by_cases h : DifferentiableAt ℝ g (reflectStrip p)
  · have := (h.hasFDerivAt.comp p (hasFDerivAt_reflectStrip p)).fderiv
    rw [show (fun q => g (reflectStrip q)) = g ∘ reflectStrip from rfl, this]
    rfl
  · have h' : ¬DifferentiableAt ℝ (fun q => g (reflectStrip q)) p := fun h' => h <| by
      have he : g = (fun q => g (reflectStrip q)) ∘ reflectStrip :=
        funext fun q => congrArg g (reflectStrip_reflectStrip q).symm
      rw [he]
      exact (reflectStrip_reflectStrip p).symm ▸ h' |>.comp (reflectStrip p)
        (hasFDerivAt_reflectStrip _).differentiableAt
    simp [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']

/-- The reflection of a point of the open strip lies in it. -/
theorem reflectStrip_mem_interior {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    reflectStrip p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  refine ⟨?_, mem_univ _⟩
  rw [Conjugation.reflectStrip_fst]
  exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The reflected linearised operator** is that at the reflected map for `-J_{1-s}`. -/
theorem isLinearization_mirrorRep {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : r.IsLinearization J) : (mirrorRep r).IsLinearization (mirrorPath J) := by
  intro ξ hξ p hp
  have hq := h (mirrorBack d ξ) (show mirrorBack d ξ ∈ stripSections d from
    Conjugation.reflectSection_mem_stripSections _ hξ) (reflectStrip p)
    (reflectStrip_mem_interior hp)
  rw [operator_mirrorRep r J]
  simp only [map_mirrorRep, frame_mirrorRep, mirrorOut_apply]
  erw [map_neg, hq]
  set g : ℝ × ℝ → Fin d → ℂ :=
    fun p' => r.frameInChart (r.map (reflectStrip p)) p' (mirrorBack d ξ p')
  have hf : (fun p' => (mirrorRep r).frameInChart (r.map (reflectStrip p)) p' (ξ p')) =
      fun p' => g (reflectStrip p') := funext fun p' => by simp [g, frameInChart_mirrorRep]
  have e1 : reflectDeriv (1, 0) = -((1, 0) : ℝ × ℝ) := by simp
  have e2 : reflectDeriv (0, 1) = ((0, 1) : ℝ × ℝ) := by simp
  rw [hf, fderiv_comp_reflectStrip g, fderiv_comp_reflectStrip g,
    fderiv_comp_reflectStrip
      (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (reflectStrip p)) (r.map p')),
    mirrorBack_apply, reflectStrip_reflectStrip, e1, e2, map_neg]
  have hs : (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) (mirrorPath J) (r.map (reflectStrip p))
      (p.1, z)) = fun z => -pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map (reflectStrip p))
        ((reflectStrip p).1, z) := funext fun z =>
    (show ∀ A B C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), A.comp ((-B).comp C) = -(A.comp (B.comp C))
      from fun A B C => by
        rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]) _ _ _
  rw [hs, fderiv_fun_neg, neg_apply, neg_apply]
  simp only [mirrorPath, Conjugation.reflectStrip_fst]
  refine (neg_add _ _).trans ?_
  refine congrArg₂ (fun a b : Fin d → ℂ => a + b) ?_ rfl
  exact neg_add _ _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The velocity of translation is kept**: its reflection is the velocity of the reflected
map. -/
theorem isTranslationVelocity_mirrorRep {r : StripRep d X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {v : ℝ × ℝ → Fin d → ℂ}
    (h : r.IsTranslationVelocity J v) :
    (mirrorRep r).IsTranslationVelocity (mirrorPath J) (mirrorBack d v) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [map_mirrorRep, frame_mirrorRep, mirrorBack_apply]
    rw [h.1 _ (reflectStrip_mem_interior hp), fderiv_comp_reflectStrip
      (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (reflectStrip p)) (r.map p')),
      show reflectDeriv (0, 1) = ((0, 1) : ℝ × ℝ) by simp]
  · rw [operator_mirrorRep r J, mirrorBack_mirrorBack, h.2, map_zero]

variable {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The reflection carries a path to the conjugate path. -/
theorem intertwinesConjugate_mirrorPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    Conjugation.IntertwinesConjugate (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) J (mirrorPath J) := by
  intro s _ p v
  simp only [Diffeomorph.coe_refl, mfderiv_id, mirrorPath, sub_sub_cancel]
  exact (neg_neg _).symm

/-- The reflected path of an almost complex path is one. -/
theorem isAlmostComplexPath_mirrorPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (mirrorPath J) :=
  Conjugation.isAlmostComplexPath_neg (Duality.isAlmostComplexPath_reversePath _ hJ)

/-- The orbits in a reflected class are the reflected orbits. -/
theorem unparametrizedModuli_mirrorPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {x y : X} (φ : WhitneyClass Tα Tβ x y) :
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (mirrorPath J) Tβ Tα x y (mirrorClass φ) =
      (fun O => diskEquiv (Homeomorph.refl X) '' O) ''
        unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ :=
  (Conjugation.image_unparametrizedModuli (intertwinesConjugate_mirrorPath J) hJ
    (isAlmostComplexPath_mirrorPath hJ) (image_id Tβ) (image_id Tα) φ).symm

/-- **The sign of a reflected disc.**  Where a system is, after the reflection, the sign `c` times
another one on the framings of the velocities over a class, a disc of sign `ε` reflects to one of
sign `c ε`. -/
theorem hasDiskSign_mirror {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tβ Tα}
    {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : mirrorPath J ∈ 𝒥')
    (hm : ∀ r : StripRep d X, r.IsOver φ →
      MapsTo (r.operator J) (stripSections d) (stripTargets d))
    {c : ℤ} (hsign : ∀ (r : StripRep d X) (b : StripBorder d), b.m = 0 → b.n = 1 →
      o'.sign (x := swapPoint Tα Tβ x) (y := swapPoint Tα Tβ y) (mirrorClass φ) (mirrorPath J)
          (mirrorRep r) (mirrorBorder b) = c * o.sign φ J r b)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    o'.HasDiskSign (x := swapPoint Tα Tβ x) (y := swapPoint Tα Tβ y) (mirrorPath J)
      (mirrorClass φ) (diskEquiv (Homeomorph.refl X) '' O) (c * ε) := by
  obtain ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm0, hn1, hb, ⟨v, hv, hvel, hpos⟩, hε⟩ := h
  have hb' := (mirrorChange d).isFraming (intertwines_mirrorRep r J (hm r hr.1)) hb
  refine ⟨hJ', (unparametrizedModuli_mirrorPath hac φ).ge (mem_image_of_mem _ hO),
    diskEquiv (Homeomorph.refl X) u, mem_image_of_mem _ hu, mirrorRep r, mirrorBorder b,
    isSmoothlyOver_mirrorRep hr, fun p hp => ?_, isLinearization_mirrorRep hlin,
    (mirrorBorder_level b).1.trans hm0, (mirrorBorder_level b).2.trans hn1, hb',
    ⟨mirrorBack d v, Conjugation.reflectSection_mem_stripSections _ hv,
      isTranslationVelocity_mirrorRep hvel, ?_⟩, by rw [hsign r b hm0 hn1, hε]⟩
  · rw [map_mirrorRep, hmap _ (reflectStrip_mem_strip_iff.2 hp),
      Conjugation.stripPoint_reflectStrip, Conjugation.diskEquiv_apply,
      Conjugation.diskExtension_conjDisk]
    rfl
  · obtain ⟨m, n, ψ, Q, M⟩ := b
    intro i
    show 0 < Q (mirrorBack d (mirrorBack d v)) i
    rw [mirrorBack_mirrorBack]
    exact hpos i

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (o : CoherentOrientation 𝒥 Tα Tβ)
  {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
  (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) (h' : MapsTo mirrorPath 𝒥' 𝒥)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}

/-- **The sign of a reflected orbit.** -/
theorem diskSign_mirroredOrientation (hJ : J ∈ 𝒥) (hJ' : mirrorPath J ∈ 𝒥')
    (φ : WhitneyClass Tα Tβ (x : X) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (mirroredOrientation o hF h𝒥 h').diskSign (x := swapPoint Tα Tβ x) (y := swapPoint Tα Tβ y)
        (mirrorPath J) (mirrorClass φ) (diskEquiv (Homeomorph.refl X) '' O) =
      turnSign (levelSum F x) (levelSum F y) * o.diskSign J φ O := by
  set c := turnSign (levelSum F (x : X)) (levelSum F (y : X))
  set o' := mirroredOrientation o hF h𝒥 h'
  have hc : c * c = 1 := by
    rcases FarFloer.Signs.turnSign_eq_one_or (levelSum F x) (levelSum F y) with e | e <;>
      simp [c, e]
  have hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J := (h𝒥 J hJ).1
  have hm : ∀ r : StripRep d X, r.IsOver φ →
      MapsTo (r.operator J) (stripSections d) (stripTargets d) := fun r hr ξ hξ =>
    ((h𝒥 J hJ).realises two_lt_four four_ne_top hF hr).mapsTo ⟨ξ, hξ⟩
  have hto : ∀ ε, o.HasDiskSign J φ O ε → o'.HasDiskSign (x := swapPoint Tα Tβ x)
      (y := swapPoint Tα Tβ y) (mirrorPath J) (mirrorClass φ)
      (diskEquiv (Homeomorph.refl X) '' O) (c * ε) := fun ε h => by
    refine hasDiskSign_mirror hac hJ' hm (c := c) (fun r b hm0 hn1 => ?_) h
    show indexSign (((mirrorBorder b).n : ℤ) - ((mirrorBorder b).m : ℤ)) * c *
      o.sign (x := x) (y := y) (mirrorClass (mirrorClass φ)) (mirrorPath (mirrorPath J))
        (mirrorRep (mirrorRep r)) (mirrorBorder (mirrorBorder b)) = _
    rw [mirrorClass_mirrorClass, mirrorPath_mirrorPath, mirrorRep_mirrorRep,
      mirrorBorder_mirrorBorder, (mirrorBorder_level b).1, (mirrorBorder_level b).2, hm0, hn1]
    simp
  have hfrom : ∀ ε, o'.HasDiskSign (x := swapPoint Tα Tβ x) (y := swapPoint Tα Tβ y)
      (mirrorPath J) (mirrorClass φ) (diskEquiv (Homeomorph.refl X) '' O) ε →
        o.HasDiskSign J φ O (c * ε) := fun ε h => by
      have hm' : ∀ r : StripRep d X, r.IsOver (mirrorClass φ) →
          MapsTo (r.operator (mirrorPath J)) (stripSections d) (stripTargets d) := fun r hr => by
        have hr' := isOver_mirrorRep hr
        rw [mirrorClass_mirrorClass] at hr'
        have := mapsTo_mirrorRep (hm _ hr')
        rwa [mirrorRep_mirrorRep] at this
      have := hasDiskSign_mirror (o := o') (o' := o) (c := c)
        (isAlmostComplexPath_mirrorPath hac) (by rwa [mirrorPath_mirrorPath]) hm'
        (fun r b hm0 hn1 => by
          show _ = c * (indexSign ((b.n : ℤ) - b.m) * c * o.sign (x := x) (y := y)
            (mirrorClass (mirrorClass φ)) (mirrorPath (mirrorPath J)) (mirrorRep r)
            (mirrorBorder b))
          rw [hm0, hn1, Nat.cast_one, Nat.cast_zero, sub_zero, indexSign_one, one_mul, ← mul_assoc,
            hc, one_mul]
          rfl) h
      have hinv : ∀ u : C(Metric.closedBall (0 : ℂ) 1, X),
          diskEquiv (Homeomorph.refl X) (diskEquiv (Homeomorph.refl X) u) = u :=
        Conjugation.conjDisk_conjDisk (Homeomorph.refl X)
      rw [image_image, image_congr (fun u _ => hinv u), image_id', mirrorPath_mirrorPath] at this
      exact (congrArg (fun ψ => o.HasDiskSign J ψ O (c * ε)) (mirrorClass_mirrorClass φ)).mp this
  by_cases h : ∃ ε, o.HasDiskSign J φ O ε
  · obtain ⟨ε, hε⟩ := h
    rw [diskSign_eq o hε, diskSign_eq o' (hto ε hε)]
  · simp only [not_exists] at h
    have h0 : ∀ ε, ¬ o'.HasDiskSign (x := swapPoint Tα Tβ x) (y := swapPoint Tα Tβ y)
        (mirrorPath J) (mirrorClass φ) (diskEquiv (Homeomorph.refl X) '' O) ε :=
      fun ε hε => h _ (hfrom ε hε)
    simp [CoherentOrientation.diskSign, h, h0]

/-- **The counts of the mirrored system** are the counts up to a sign of the ends. -/
theorem signedCount_mirroredOrientation (hJ : J ∈ 𝒥) (hJ' : mirrorPath J ∈ 𝒥')
    {P : WhitneyClass Tα Tβ (x : X) y → Prop}
    {P' : WhitneyClass Tβ Tα (swapPoint Tα Tβ x : X) (swapPoint Tα Tβ y) → Prop}
    (hP : ∀ φ, P' (mirrorClass φ) ↔ P φ) :
    (mirroredOrientation o hF h𝒥 h').signedCount (mirrorPath J) (swapPoint Tα Tβ x)
        (swapPoint Tα Tβ y) P' =
      turnSign (levelSum F x) (levelSum F y) * o.signedCount J x y P := by
  have hinj : Function.Injective fun O : Set C(Metric.closedBall (0 : ℂ) 1, X) =>
      diskEquiv (Homeomorph.refl X) '' O :=
    image_injective.2 (diskEquiv (Homeomorph.refl X)).injective
  simp only [CoherentOrientation.signedCount]
  rw [mul_finsum]
  refine (finsum_comp_equiv (mirrorClass (Tα := Tα) (Tβ := Tβ) (x := (x : X))
    (y := (y : X)))).symm.trans (finsum_congr fun φ => ?_)
  by_cases h : P φ
  · rw [if_pos h, mul_finsum_mem]
    refine (if_pos ((hP φ).2 h)).trans ((finsum_mem_congr
      (unparametrizedModuli_mirrorPath (h𝒥 J hJ).1 φ) fun _ _ => rfl).trans
        ((finsum_mem_image hinj.injOn).trans ?_))
    exact finsum_congr fun O => finsum_congr fun _ =>
      diskSign_mirroredOrientation o hF h𝒥 h' hJ hJ' φ O
  · rw [if_neg h, mul_zero]
    exact if_neg fun e => h ((hP φ).1 e)

/-- **The counts of the mirrored system up to signs of the sources**: the counts times signs of
the crossings that change along them. -/
theorem exists_signs_signedCount_mirroredOrientation :
    ∃ s : ↥(Tα ∩ Tβ) → ℤˣ, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X), J ∈ 𝒥 →
      mirrorPath J ∈ 𝒥' → ∀ (x y : ↥(Tα ∩ Tβ)) (P : WhitneyClass Tα Tβ (x : X) y → Prop)
        (P' : WhitneyClass Tβ Tα (swapPoint Tα Tβ x : X) (swapPoint Tα Tβ y) → Prop),
        (∀ φ, P' (mirrorClass φ) ↔ P φ) →
          (mirroredOrientation o hF h𝒥 h').signedCount (mirrorPath J) (swapPoint Tα Tβ x)
              (swapPoint Tα Tβ y) P' = (s x : ℤ) * o.signedCount J x y P ∧
            (o.signedCount J x y P ≠ 0 → s y = -s x) := by
  refine ⟨fun x => if Odd (levelSum F (x : X)) then -1 else 1,
    fun J hJ hJ' x y P P' hP => ?_⟩
  rw [signedCount_mirroredOrientation o hF h𝒥 h' hJ hJ' hP]
  rcases eq_or_ne (o.signedCount J x y P) 0 with h0 | h0
  · simp [h0]
  obtain ⟨φ, hφ⟩ := not_forall.1 fun hall => h0 <| finsum_eq_zero_of_forall_eq_zero hall
  split_ifs at hφ with hPφ
  · obtain ⟨O, -, hO⟩ := exists_ne_zero_of_finsum_mem_ne_zero hφ
    have he := FarFloer.Signs.even_one_add_levels_of_diskSign_ne_zero o hF h𝒥 hO
    rcases Int.even_or_odd (levelSum F (x : X)) with hx | hx <;>
      rcases Int.even_or_odd (levelSum F (y : X)) with hy | hy <;>
      simp_all [turnSign, Int.even_add, ← Int.not_even_iff_odd]
  · exact absurd rfl hφ

end FurtherProofs.DInvariant.FloerTheory.MirrorSigns

end
