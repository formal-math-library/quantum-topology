/-
Discs with a condition on the centre in a crossed section.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Sign

/-!
# Dots in a crossed section

A condition on the points of a manifold is one on the points of a crossed section.  A disc of the
crossed section that satisfies it has the sign that it has in the manifold: the linearised equations
have one kernel, and the normal part of the derivative of the function does not enter.

## Main definitions

* `SeidelSmith.PointCondition.comap`: the condition along a map.

## Main results

* `SeidelSmith.PointCondition.isFraming_border_iff`: when a condition frames an operator.
* `SeidelSmith.PointCondition.dotSign_eq_ite`: the sign of a disc with a condition in any frame.
* `SeidelSmith.IsCrossedSection.IsRestriction.dotSign_eq_of_isLift`,
  `SeidelSmith.IsCrossedSection.IsRestriction.dotSign_eq`: signs in a crossed section.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open SingularInstanton
open EmbeddedKahler (IsCutOutWithIndex)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

namespace PointCondition

section Comap

variable {d m : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]

/-- The condition on the points of `Z` that their images in `X` satisfy the condition `h`. -/
def comap (h : PointCondition m X) {j : Z → X}
    (hj : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ j) : PointCondition d Z where
  source := j ⁻¹' h.source
  toFun := h.toFun ∘ j
  isOpen_source := h.isOpen_source.preimage hj.continuous
  contMDiffOn := h.contMDiffOn.comp hj.contMDiffOn fun _ hz => hz

/-- The derivative along a map. -/
theorem form_comap (h : PointCondition m X) {j : Z → X}
    (hj : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ j) {z : Z} (hz : j z ∈ h.source) :
    (h.comap hj).form z = (h.form (j z)).comp
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j z : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)) :=
  mfderiv_comp z ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hz)).mdifferentiableAt
    (by simp)) ((hj z).mdifferentiableAt (by simp))

end Comap

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The condition frames a map** exactly when the map is onto and the derivative of the function
takes every value once on the kernel. -/
theorem isFraming_border_iff (h : PointCondition d X) (r : StripRep d X) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hD : IsLinearMap ℝ fun u : sectionSubmodule d => D u) :
    (h.border r q).IsFraming D (stripSections d) (stripTargets d) (stripForms d) ↔
      SurjOn D (stripSections d) (stripTargets d) ∧
        ∀ c, ∃! v, v ∈ stripSections d ∧ D v = 0 ∧ h.form (r.map q) (r.frame q (v q)) = c := by
  set L : (Fin d → ℂ) →L[ℝ] ℂ := (h.form (r.map q)).comp (r.frame q) with hL
  have hext : ∀ (v : ℝ × ℝ → Fin d → ℂ) (z : Fin 0 → ℝ) (f : ℝ × ℝ → Fin d → ℂ) (a : Fin 2 → ℝ),
      Border.extend D (Fin.elim0 : Fin 0 → ℝ × ℝ → Fin d → ℂ)
          (fun ξ => ![(h.form (r.map q) (r.frame q (ξ q))).re,
            (h.form (r.map q) (r.frame q (ξ q))).im]) 0 (v, z) = (f, a) ↔
        D v = f ∧ L (v q) = ⟨a 0, a 1⟩ := fun v z f a => by
    simp [Border.extend, Complex.ext_iff, funext_iff, Fin.forall_fin_two, hL]
  refine (Border.isFraming_mk_iff _ _ _).trans ⟨fun ⟨_, _, _, _, hsol⟩ => ⟨fun f hf => ?_,
    fun c => ?_⟩, fun ⟨hs, hk⟩ => ⟨fun i => i.elim0, fun i => ?_, ?_, ?_, fun f hf a => ?_⟩⟩
  · obtain ⟨⟨v, z⟩, ⟨hv, he⟩, -⟩ := hsol f hf 0
    exact ⟨v, hv, ((hext v z f 0).1 he).1⟩
  · obtain ⟨⟨v, z⟩, ⟨hv, he⟩, hu⟩ := hsol 0 (targetSubmodule d).zero_mem ![c.re, c.im]
    refine ⟨v, ⟨hv, (hext v z _ _).1 he⟩, fun w hw => ?_⟩
    exact congrArg Prod.fst (hu (w, z) ⟨hw.1, (hext w z _ _).2 hw.2⟩)
  · fin_cases i
    exacts [⟨q, Complex.reCLM.comp L, hq, rfl⟩, ⟨q, Complex.imCLM.comp L, hq, rfl⟩]
  · intro u _ v _
    ext i
    fin_cases i <;> simp
  · intro a u _
    ext i
    fin_cases i <;> simp
  · obtain ⟨v₀, hv₀, rfl⟩ := hs hf
    obtain ⟨v, ⟨hv, hDv, hLv⟩, hu⟩ := hk (⟨a 0, a 1⟩ - L (v₀ q))
    refine ⟨(v₀ + v, Fin.elim0), ⟨(sectionSubmodule d).add_mem hv₀ hv, (hext _ _ _ _).2 ⟨?_, ?_⟩⟩,
      fun ⟨w, z⟩ ⟨hw, he⟩ => Prod.ext ?_ (Subsingleton.elim _ _)⟩
    · exact (hD.map_add ⟨v₀, hv₀⟩ ⟨v, hv⟩).trans (by rw [hDv, add_zero])
    · rw [Pi.add_apply, map_add]
      exact (congrArg (_ + ·) hLv).trans (add_sub_cancel _ _)
    · obtain ⟨h₁, h₂⟩ := (hext w z _ _).1 he
      refine eq_add_of_sub_eq' (hu _ ⟨(sectionSubmodule d).sub_mem hw hv₀, ?_, ?_⟩)
      · exact (hD.map_sub ⟨w, hw⟩ ⟨v₀, hv₀⟩).trans (sub_eq_zero.2 h₁)
      · show L ((w - v₀) q) = _
        rw [Pi.sub_apply, map_sub, h₂]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(closedBall (0 : ℂ) 1, X)}

open Classical in
/-- **The sign of a disc with a condition** is that of the border in any frame, if it frames. -/
theorem dotSign_eq_ite {h : PointCondition d X} (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r : StripRep d X} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u p) (hl : r.IsLinearization J) :
    h.dotSign o J φ u = if (h.border r centre).IsFraming (r.operator J) (stripSections d)
      (stripTargets d) (stripForms d) then o.sign φ J r (h.border r centre) else 0 := by
  split_ifs with hb
  · exact HasDotSign.dotSign_eq hJa ⟨hJ, r, isSmoothlyOver_of_isOver hr, hmap, hl, hb, rfl⟩
  · have h₀ : ∀ ε, ¬ h.HasDotSign o J φ u ε := by
      rintro ε ⟨-, r', hr', hmap', hl', hb', -⟩
      have key := isFraming_transport hr' (isSmoothlyOver_of_isOver hr) (c := 0)
        (fun p hp => by rw [hmap p hp, sub_zero, hmap' p hp]) hJa hl' hl hb'
      rw [border_transport hr'.1 centre_mem_strip (by
        rw [hmap _ centre_mem_strip, hmap' _ centre_mem_strip])] at key
      exact hb key
    rw [dotSign, if_neg (h₀ 1), if_neg (h₀ (-1))]

end PointCondition

namespace IsLift

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X] {c : Fin n → ℝ}
  {j : Z → X} {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {r : StripRep d Z} {r' : StripRep m X}
  (h : IsLift e c j N J' J r r')
include h

/-- The derivative of the function of a condition, along the sections of the crossed section. -/
theorem form_frame_inl (H : PointCondition m X) (hj : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ j)
    {q : ℝ × ℝ} (hq : j (r.map q) ∈ H.source) (v : Fin d → ℂ) :
    H.form (r'.map q) (r'.frame q (e.inl v)) = (H.comap hj).form (r.map q) (r.frame q v) := by
  rw [H.form_comap hj hq, h.map_eq, h.frame_eq]
  let D : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j (r.map q)
  refine congrArg (H.form (j (r.map q))) ((congrArg (crossedFrame e j N (r.map q))
    (blockMap_inl e _ _ v)).trans ?_)
  show D (e.fst (e.inl _)) + N (r.map q) (e.snd (e.inl _)) = D _
  rw [e.fst_inl, e.snd_inl, map_zero, add_zero]

/-- **The kernel of the operator in the manifold** is that in the crossed section, if a border by
equations alone frames both. -/
theorem exists_inclSection_eq {b : StripBorder d} (hm : b.m = 0)
    (hb : b.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (liftBorder e b).IsFraming (r'.operator J) (stripSections m) (stripTargets m)
      (stripForms m)) {v : ℝ × ℝ → Fin m → ℂ} (hv : v ∈ stripSections m)
    (hDv : r'.operator J v = 0) :
    ∃ w ∈ stripSections d, r.operator J' w = 0 ∧ inclSection e w = v := by
  obtain ⟨k, l, ψ, Q, M⟩ := b
  obtain rfl : k = 0 := hm
  obtain ⟨-, -, -, -, hs⟩ := (Border.isFraming_mk_iff ψ Q M).1 hb
  obtain ⟨-, -, -, -, hs'⟩ := (Border.isFraming_mk_iff (fun i => inclSection e (ψ i))
    (fun v => Q (projSection e v)) M).1 hb'
  obtain ⟨⟨w, z⟩, ⟨hw, he⟩, -⟩ := hs 0 (targetSubmodule d).zero_mem (Q (projSection e v))
  have hDw : r.operator J' w = 0 := by simpa [Border.extend] using congrArg Prod.fst he
  have hQw : Q w = Q (projSection e v) := by simpa [Border.extend] using congrArg Prod.snd he
  have hi : inclSection e w ∈ stripSections m :=
    comp_mem_stripSections e.inl (fun _ hz => e.inl_mem_realVectors hz) hw
  have hp : projSection e (inclSection e w) = w := funext fun p => e.fst_inl _
  have hDi : r'.operator J (inclSection e w) = 0 := by
    rw [h.operator_inclSection w hw.1.2.1, hDw, map_zero]
  refine ⟨w, hw, hDw, congrArg Prod.fst ((hs' 0 (targetSubmodule m).zero_mem
    (Q (projSection e v))).unique (y₁ := (inclSection e w, Fin.elim0)) (y₂ := (v, Fin.elim0))
      ⟨hi, ?_⟩ ⟨hv, ?_⟩)⟩
  · simp [Border.extend, hDi, hp, hQw, Matrix.mulVec_eq_sum]
  · simp [Border.extend, hDv, Matrix.mulVec_eq_sum]

/-- **The condition frames in the crossed section** exactly when it frames in the manifold. -/
theorem isFraming_border_iff {H : PointCondition m X}
    (hj : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ j) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hqH : j (r.map q) ∈ H.source) {b : StripBorder d} (hm : b.m = 0)
    (hb : b.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (liftBorder e b).IsFraming (r'.operator J) (stripSections m) (stripTargets m)
      (stripForms m)) :
    ((H.comap hj).border r q).IsFraming (r.operator J') (stripSections d) (stripTargets d)
        (stripForms d) ↔
      (H.border r' q).IsFraming (r'.operator J) (stripSections m) (stripTargets m)
        (stripForms m) := by
  have hi : ∀ w ∈ stripSections d, r.operator J' w = 0 → inclSection e w ∈ stripSections m ∧
      r'.operator J (inclSection e w) = 0 := fun w hw h0 =>
    ⟨comp_mem_stripSections e.inl (fun _ hz => e.inl_mem_realVectors hz) hw, by
      rw [h.operator_inclSection w hw.1.2.1, h0, map_zero]⟩
  have hinj : ∀ w w', inclSection e w = inclSection e w' → w = w' := fun w w' h => funext fun p =>
    (e.fst_inl (w p)).symm.trans ((congrArg e.fst (congrFun h p)).trans (e.fst_inl (w' p)))
  have hf := fun v => h.form_frame_inl H hj hqH v
  rw [PointCondition.isFraming_border_iff _ r hq (isLinearMap_operator r J'),
    PointCondition.isFraming_border_iff _ r' hq (isLinearMap_operator r' J)]
  refine and_congr (iff_of_true (surjOn_of_isFraming hm hb) (surjOn_of_isFraming hm hb'))
    (forall_congr' fun c => ⟨fun ⟨w, ⟨hw, hDw, hc⟩, hu⟩ => ?_, fun ⟨v, ⟨hv, hDv, hc⟩, hu⟩ => ?_⟩)
  · refine ⟨inclSection e w, ⟨(hi w hw hDw).1, (hi w hw hDw).2, (hf (w q)).trans hc⟩, ?_⟩
    rintro v ⟨hv, hDv, hvc⟩
    obtain ⟨w', hw', hDw', rfl⟩ := h.exists_inclSection_eq hm hb hb' hv hDv
    rw [hu w' ⟨hw', hDw', (hf (w' q)).symm.trans hvc⟩]
  · obtain ⟨w, hw, hDw, rfl⟩ := h.exists_inclSection_eq hm hb hb' hv hDv
    exact ⟨w, ⟨hw, hDw, (hf (w q)).symm.trans hc⟩, fun w' ⟨hw', hDw', hc'⟩ =>
      hinj _ _ (hu _ ⟨(hi w' hw' hDw').1, (hi w' hw' hDw').2, (hf (w' q)).trans hc'⟩)⟩

end IsLift

namespace IsCrossedSection

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}
  {h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}
  {x y : ↥(Aα ∩ Aβ)} {φ : WhitneyClass Aα Aβ x.1 y} {u : C(closedBall (0 : ℂ) 1, Z)}

/-- **Discs of a crossed section with a condition have the signs that they have in the manifold**,
when framings of the linearised equation in the section are framings in the manifold. -/
theorem IsRestriction.dotSign_eq_of_isLift (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    {k : ℕ} (hcut : IsCutOutWithIndex J' φ u k) {H : PointCondition m X}
    (hu : j (stripForm u PointCondition.centre) ∈ H.source)
    (hlin : ∀ r : StripRep d Z, r.IsOver φ →
      (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) →
        r.IsLinearization J' → ∃ r' : StripRep m X, IsLift e c j N J' J r r' ∧
          r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) ∧ r'.IsLinearization J ∧
          ∀ f : StripBorder d,
            f.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d) →
            (liftBorder e f).IsFraming (r'.operator J) (stripSections m) (stripTargets m)
                (stripForms m) ∧
              o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J
                  r' (liftBorder e f) =
                o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ)
                  J (crossedRep e c j N r) (liftBorder e f)) :
    (H.comap h.contMDiff).dotSign o' J' φ u = H.dotSign (x := h.point x) (y := h.point y) o J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (j.comp u) := by
  classical
  obtain ⟨r, b, hr, hmap, hl, hm, -, hb⟩ := hcut
  obtain ⟨r', hr', hover, hl', hf'⟩ := hlin r hr hmap hl
  have hmap₁ : ∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u p := fun p hp =>
    (hmap p hp).trans (Transverse.diskExtension_stripPoint u p)
  have hmap₂ : ∀ p ∈ HeegaardFloer.strip, r'.map p = stripForm (j.comp u) p := fun p hp => by
    rw [hr'.map_eq, ← Transverse.diskExtension_stripPoint, MaslovTransport.diskExtension_comp]
    exact congrArg j (hmap p hp)
  have hc := PointCondition.centre_mem_strip
  have hs : j (r.map PointCondition.centre) ∈ H.source := by rwa [hmap₁ _ hc]
  have hiff := hr'.isFraming_border_iff (H := H) h.contMDiff hc hs hm hb (hf' b hb).1
  refine (PointCondition.dotSign_eq_ite o' (mem_singleton J') hJ' hr hmap₁ hl).trans (Eq.trans ?_
    (PointCondition.dotSign_eq_ite (x := h.point x) (y := h.point y) o hJ hJa hover hmap₂ hl').symm)
  by_cases hB : ((H.comap h.contMDiff).border r PointCondition.centre).IsFraming (r.operator J')
      (stripSections d) (stripTargets d) (stripForms d)
  swap
  · rw [if_neg hB, if_neg (mt hiff.2 hB)]
  rw [if_pos hB, if_pos (hiff.1 hB), ho, ← (hf' _ hB).2]
  -- vectors of the kernel with the values `1` and `i`
  obtain ⟨-, hk⟩ := (PointCondition.isFraming_border_iff _ r hc (isLinearMap_operator r J')).1 hB
  choose w hw using fun c => (hk c).exists
  have hv : ∀ (Q : (ℝ × ℝ → Fin m → ℂ) → ℂ), (∀ c, Q (inclSection e (w c)) = c) →
      valueMatrix (fun v => ![(Q v).re, (Q v).im])
        (fun i => inclSection e (w (![1, Complex.I] i))) = 1 := fun Q hQ => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [valueMatrix, hQ]
  have h₁ := hv (fun v => H.form (r'.map PointCondition.centre)
    (r'.frame PointCondition.centre (v PointCondition.centre)))
    fun c => (hr'.form_frame_inl H h.contMDiff hs _).trans (hw c).2.2
  have h₂ := hv (fun v => (H.comap h.contMDiff).form (r.map PointCondition.centre)
    (r.frame PointCondition.centre (projSection e v PointCondition.centre))) fun c => by
      rw [show projSection e (inclSection e (w c)) = w c from funext fun p => e.fst_inl _]
      exact (hw c).2.2
  have key : ∀ {a b : ℤ} {A B : Matrix (Fin 2) (Fin 2) ℝ}, A = 1 → B = 1 →
      a * (SignType.sign A.det : ℤ) = b * (SignType.sign B.det : ℤ) → b = a := by
    rintro a b _ _ rfl rfl h
    simpa using h.symm
  exact key h₁ h₂ (sign_mul_sign_det o (x := h.point x) (y := h.point y) hJ hover (hf' _ hB).1
    (hiff.1 hB)
    (fun i => comp_mem_stripSections e.inl (fun _ hz => e.inl_mem_realVectors hz) (hw _).1)
    fun i => by rw [hr'.operator_inclSection _ (hw _).1.1.2.1, (hw _).2.1, map_zero])

/-- **Discs of a crossed section with a condition have the signs that they have in the manifold**,
when the normal form of a crossing is the normal part of the linearised equation. -/
theorem IsRestriction.dotSign_eq (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    {k : ℕ} (hcut : IsCutOutWithIndex J' φ u k) {H : PointCondition m X}
    (hu : j (stripForm u PointCondition.centre) ∈ H.source)
    (hlin : ∀ r : StripRep d Z, r.IsOver φ →
      (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) →
        r.IsLinearization J' → (crossedRep e c j N r).IsLinearization J) :
    (H.comap h.contMDiff).dotSign o' J' φ u = H.dotSign (x := h.point x) (y := h.point y) o J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (j.comp u) :=
  ho.dotSign_eq_of_isLift hJ hJa hJ' hcut hu fun r hr hmap hl => ⟨crossedRep e c j N r,
    h.isLift_crossedRep r, h.isOver_crossedRep hr, hlin r hr hmap hl, fun _ hf =>
      ⟨h.isFraming_liftBorder hf, rfl⟩⟩

end IsCrossedSection

end SeidelSmith
