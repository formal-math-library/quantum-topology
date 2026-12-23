/-
The parallels of a framed knot, reflected and partly reversed, as reoriented cables.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.ParallelExistence
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereLinkingMirror
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.LinkPoly.Mutation.ParallelCable

/-!
# Reflected parallels and cables

Let `T` be a tube of a knot `K` of the 3-sphere and let the parallel of `T` link `K` `f` times.
The reflection of the sphere carries it to a tube of the mirror image whose parallel links the
core `-f` times.  So the curves `t ↦ T (t, q l)`, reflected, are the parallels drawn by the cable
of a diagram of the mirror image with writhe `-f`; reversing some of them reverses the same
components of the cable.

## Main results

* `Kirby.ExoticTrace.exists_mirrorTube`: the reflected tube, made positive.
* `Kirby.ExoticTrace.sphereLinkingNumber_constPoints`: the linking numbers of the copies.
* `Kirby.ExoticTrace.exists_cable_of_parallels`: the reflected parallels and the cable.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.ExoticTrace

/-- The mirror image of a knot has a tube that preserves orientation, links its core with the
opposite number and has the reflected curves at the real points of the disc. -/
theorem exists_mirrorTube {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) :
    ∃ U : Knot.Tube K.sphereMirror, U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (U.corePair 0).sphereLinkingNumber 0 1 = -(T.corePair 0).sphereLinkingNumber 0 1 ∧
      ∀ (t x : ℝ), (U 0 (t, (x : ℂ)) : EuclideanSpace ℝ (Fin 4)) =
        Knot.sphereMirrorMap (T 0 (t, (x : ℂ))) := by
  rw [Knot.Link.sphereMirror_eq_reflected]
  have href : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Braid.reflectDiffeomorph y : EuclideanSpace ℝ (Fin 4)) = Knot.sphereMirrorMap y := fun y => by
    show Knot.reflectFour (y : EuclideanSpace ℝ (Fin 4)) = _
    rw [Knot.sphereMirrorMap_apply, Knot.reflectFour_apply]
  let S := T.mapDiffeo Braid.reflectDiffeomorph
  have hlk : (S.corePair 0).sphereLinkingNumber 0 1 =
      -(T.corePair 0).sphereLinkingNumber 0 1 := by
    rw [← Knot.Link.sphereLinkingNumber_mapDiffeo_of_reverses (T.corePair 0)
      Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses 0 1]
    rfl
  have hconj : S.conj.corePair 0 = S.corePair 0 := by
    refine Knot.Link.ext fun j t => ?_
    fin_cases j <;> simp [Knot.Tube.corePair]
  rcases S.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
    Manifold3.stdOrientationRealComplex with h | h
  · exact ⟨S, fun i => by rw [Fin.fin_one_eq_zero i]; exact h, hlk, fun t x => href _⟩
  · refine ⟨S.conj, fun i => by rw [Fin.fin_one_eq_zero i]; exact S.preserves_comp_discConj 0 h,
      by rw [hconj, hlk], fun t x => ?_⟩
    rw [Knot.Tube.conj_apply, Complex.conj_ofReal]
    exact href _

/-- Copies of a knot at distinct points `i / k` of the disc link each other as often as the core
of the tube links its parallel. -/
theorem sphereLinkingNumber_constPoints
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (U : Knot.Tube K) {k : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hL : ∀ l t, L l t = U 0 (t, ((l : ℕ) : ℂ) / k)) {i j : Fin k} (hij : i < j) :
    L.sphereLinkingNumber i j = (U.corePair 0).sphereLinkingNumber 0 1 := by
  let e : Fin 2 ↪ Fin k := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne']⟩
  let r : ℝ → Fin 2 → ℝ := fun u c =>
    (1 - Real.smoothTransition u) * ((e c : ℕ) / k) + Real.smoothTransition u * (c : ℕ)
  have hne : ∀ u, r u 0 < r u 1 := by
    intro u
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hd : ((i : ℕ) / k : ℝ) < (j : ℕ) / k :=
      div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (Nat.cast_pos.2 i.pos)
    show (1 - Real.smoothTransition u) * ((i : ℕ) / k : ℝ) + _ * ((0 : ℕ) : ℝ) <
      (1 - Real.smoothTransition u) * ((j : ℕ) / k : ℝ) + _ * ((1 : ℕ) : ℝ)
    rcases h1.eq_or_lt with h2 | h2
    · rw [h2]; norm_num
    · push_cast
      nlinarith
  have ha : ∀ u, Function.Injective fun c => ((r u c : ℝ) : ℂ) := by
    intro u c d hcd
    have hr : r u c = r u d := Complex.ofReal_injective hcd
    have := hne u
    fin_cases c <;> fin_cases d <;> first | rfl | (simp at hr; linarith)
  choose F hF using fun u => U.exists_constLink _ (ha u)
  have hFs : Knot.Link.IsSmoothFamily F := by
    intro c
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((r p.1 c : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub
        (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_const).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const))
    exact ((U.contMDiff 0).comp ((Knot.Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Knot.Link.contMDiff_prod_iff_contDiff.2 hc))).congr fun p => hF p.1 c p.2
  have h0 : F 0 = L.sublink e := Knot.Link.ext fun c t => by
    rw [hF]
    show _ = L (e c) t
    rw [hL]
    simp [r, Real.smoothTransition.zero]
  have h1 : F 1 = U.corePair 0 := Knot.Link.ext fun c t => by
    rw [hF]
    fin_cases c <;> simp [r, Knot.Tube.corePair, Real.smoothTransition.one]
  have h := (Knot.Link.isotopic_of_isSmoothFamily hFs 0 1).sphereLinkingNumber_eq 0 1
  rw [h0, h1, Knot.Link.sphereLinkingNumber_sublink] at h
  exact h

/-- **Reflected parallels and cables.**  Let the parallel of the tube `T` link the knot `K` `f`
times and let the code `P` be a diagram of the mirror image of `K` with writhe `-f`.  For some
distinct points `q l` of the disc the cable of `P` with `k` copies is drawn on a plane diagram
`D` of a link `N` such that, whatever components `ε` marks, the curves `t ↦ T (t, q l)`,
reflected and reversed where `ε` says, form a link isotopic to `N` so reversed, of which `D` so
reversed is a diagram; two different components of `N` link `-f` times. -/
theorem exists_cable_of_parallels
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1) (k : ℕ) :
    ∃ (q : Fin k → ℂ) (oE : (P.cable fun _ => k).Orientation) (D : Diagram.PlaneDiagram k)
      (comp : (P.cable fun _ => k).Dart → Fin k) (par : (P.cable fun _ => k).Dart → ℝ)
      (N : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      Function.Injective q ∧
      (∀ i j, i ≠ j → N.linkingNumber i j = -(T.corePair 0).sphereLinkingNumber 0 1) ∧
      (∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2)) ∧
      (P.cable fun _ => k).IsMarking oE D comp par ∧
      ∀ (ε : Fin k → Bool) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
        (∀ l t, (L l t : EuclideanSpace ℝ (Fin 4)) =
          Knot.sphereMirrorMap (T 0 (bif ε l then -t else t, q l))) →
        L.IsotopicB (N.reorient ε).toSphere ∧ (D.reorient ε).IsDiagramOf (N.reorient ε) := by
  obtain ⟨U, hU, hlk, hreal⟩ := exists_mirrorTube T
  rw [← hw] at hlk
  set f := P.writhe o
  have hf : U.HasFraming 0 f :=
    (U.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Knot.Tube.preservesOrientation_sphere_iff U).1 hU 0 (0, 0)) (U.parallelLoop 0)
      (U.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) f).2 hlk
  let A := U.twist fun _ => -f
  have hA : A.PreservesOrientation (Manifold.sphereOrientation 3) :=
    U.preservesOrientation_twist_sphere hU _
  have hz : A.IsZeroFramed := fun i => by
    rw [Fin.fin_one_eq_zero i]
    have h := (U.hasFraming_twist_iff (fun _ => -f) 0 f).2 hf
    unfold Knot.Tube.HasFraming at h
    simpa [A] using h
  obtain ⟨L₀, hL₀⟩ := U.exists_constLink _ (Knot.parallelRadius_injective k)
  have hpar : Knot.IsParallelLink (Manifold.sphereOrientation 3) f K.sphereMirror L₀ := by
    refine Knot.isSatelliteLink_knot_iff.2 ⟨Knot.contDiff_parallelPattern k f,
      Knot.norm_parallelPattern_lt_one k f, A, hz, hA, L₀, fun i s => ?_,
      Knot.Link.IsotopicB.refl L₀⟩
    rw [hL₀, Knot.Tube.apply_parallelPattern, Knot.Tube.twist_apply, Knot.Tube.twist_apply,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    rw [show -(f : ℂ) * (s : ℂ) * Complex.I + (f : ℂ) * (s : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, one_mul]
  obtain ⟨oE, hoE⟩ := P.exists_orientation_cable_const o k
  obtain ⟨N, hLN, D, ⟨comp, par, hm⟩, hD⟩ := hP.cable_of_isParallelLink hoE hpar
  refine ⟨fun l => ((l : ℕ) : ℂ) / k, oE, D, comp, par, N, Knot.parallelRadius_injective k,
    fun i j hij => ?_, hoE, hm, fun ε L hL => ⟨?_, hD.reorient ε⟩⟩
  · have key : ∀ {i j : Fin k}, i < j → N.linkingNumber i j = f := fun {i j} h => by
      rw [← Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hLN,
        sphereLinkingNumber_constPoints U hL₀ h, hlk]
    rw [← hw]
    rcases hij.lt_or_gt with h | h
    · exact key h
    · rw [Knot.Link.linkingNumber_symm, key h]
  have e : L = L₀.reorient ε := by
    refine Knot.Link.ext fun l t => Subtype.ext ?_
    have hx : ((l : ℕ) : ℂ) / k = (((l : ℕ) / k : ℝ) : ℂ) := by push_cast; rfl
    show _ = (L₀ l (Knot.Link.flip (ε l) t) : EuclideanSpace ℝ (Fin 4))
    rw [hL l t, hL₀, Knot.Link.flip]
    simp only [hx]
    exact (hreal _ _).symm
  rw [e, Knot.Link.toSphere_reorient]
  exact hLN.reorient ε

end Kirby.ExoticTrace
