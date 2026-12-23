/-
Diagrams of closed curves in given free homotopy classes.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Skein.CoreHomotopy
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.GeneralPosition

/-!
# Generic families of closed curves

Finitely many loops of an oriented surface are homotopic, one by one, to the curves of a diagram:
smooth immersed curves in the interior whose only multiple points are transverse double points.
The loops are realised by the cores of a link in the thickened surface, which general position
moves to cores with a regular shadow.

* `Goldman.circleCurve c`: a smooth closed curve as a curve of period one.
* `Goldman.IsDiagram.isGenericPair`: two curves of a diagram form a generic pair.
* `Goldman.exists_isDiagram_shadow`: regular shadows of core families are diagrams.
* `Goldman.exists_isDiagram_homotopic`: diagrams in given classes.
-/

open Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Goldman

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A smooth closed curve, run as a curve of period one. -/
def circleCurve (c : C^∞⟮𝓡 1, Circle; J, S⟯) (t : ℝ) : S :=
  c (Circle.exp (2 * π * t))

/-- The curve of a closed curve is smooth. -/
theorem contMDiff_circleCurve (c : C^∞⟮𝓡 1, Circle; J, S⟯) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (circleCurve c) :=
  c.contMDiff.comp (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)

/-- The velocity of the curve of a closed curve is `2π` times that of the closed curve. -/
theorem pathVelocity_circleCurve (c : C^∞⟮𝓡 1, Circle; J, S⟯) (t : ℝ) :
    pathVelocity J (circleCurve c) t =
      (2 * π) • circleVelocity c (Circle.exp (2 * π * t)) := by
  have hg : HasFDerivAt (fun u : ℝ => 2 * π * (u - t))
      ((2 * π) • ContinuousLinearMap.id ℝ ℝ) t :=
    ((hasFDerivAt_id t).sub_const t).const_mul (2 * π)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) J
      (fun u : ℝ => c (Circle.exp (2 * π * t) * Circle.exp u)) 0 :=
    (c.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt (by simp)
  have hcomp : circleCurve c =
      (fun u : ℝ => c (Circle.exp (2 * π * t) * Circle.exp u)) ∘ fun u => 2 * π * (u - t) := by
    funext u
    simp only [circleCurve, Function.comp_apply, ← Circle.exp_add]
    congr 2
    ring
  have h0 : 2 * π * (t - t) = 0 := by ring
  have key : mfderiv 𝓘(ℝ, ℝ) J (circleCurve c) t (1 : ℝ) =
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ) J (fun u : ℝ => c (Circle.exp (2 * π * t) * Circle.exp u)) 0)
        (((2 * π) • ContinuousLinearMap.id ℝ ℝ) 1) := by
    rw [hcomp]
    refine (mfderiv_comp_apply_of_eq (x := t) (f := fun u => 2 * π * (u - t))
      (g := fun u : ℝ => c (Circle.exp (2 * π * t) * Circle.exp u)) hf
      hg.differentiableAt.mdifferentiableAt h0 (1 : ℝ)).trans ?_
    rw [mfderiv_eq_fderiv, hg.fderiv]
    rfl
  unfold pathVelocity circleVelocity
  rw [smul_apply, ContinuousLinearMap.id_apply, map_smul] at key
  exact key

/-- Two parameters of the curve of period one give the same point of the circle exactly when
they differ by an integer. -/
theorem exp_two_pi_mul_eq_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ k : ℤ, t = s + k := by
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

namespace IsDiagram

variable {k : ℕ} {c : Fin k → C^∞⟮𝓡 1, Circle; J, S⟯}

/-- The closed curves of a diagram are immersed. -/
theorem circleVelocity_ne_zero (h : IsDiagram J fun i => circleCurve (c i)) (i : Fin k)
    (s : Circle) : circleVelocity (c i) s ≠ 0 := by
  obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul s
  intro h0
  refine h.velocity_ne_zero i t ?_
  rw [pathVelocity_circleCurve, h0, smul_zero]

/-- Two branches of a diagram through one point are transverse. -/
theorem linearIndependent_circleVelocity (h : IsDiagram J fun i => circleCurve (c i))
    {i j : Fin k} {s s' : Circle} (heq : c i s = c j s') (hne : i ≠ j ∨ s ≠ s') :
    LinearIndependent ℝ ![circleVelocity (c i) s, circleVelocity (c j) s'] := by
  obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul s
  obtain ⟨t', rfl⟩ := Circle.exists_exp_two_pi_mul s'
  have h1 := h.transverse i t j t' heq fun hs => by
    rcases hne with hne | hne
    · exact hne hs.1
    · exact hne (exp_two_pi_mul_eq_iff.2 hs.2)
  rw [pathVelocity_circleCurve, pathVelocity_circleCurve] at h1
  rw [LinearIndependent.pair_iff] at h1 ⊢
  intro a b hab
  refine h1 a b ?_
  rw [smul_comm a, smul_comm b, ← smul_add, hab, smul_zero]

/-- A point lies on at most two branches of a diagram. -/
theorem eq_or_eq_circle (h : IsDiagram J fun i => circleCurve (c i)) {i j l : Fin k}
    {s s' s'' : Circle} (h1 : c i s = c j s') (h2 : c i s = c l s'') :
    (i = j ∧ s = s') ∨ (i = l ∧ s = s'') ∨ (j = l ∧ s' = s'') := by
  obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul s
  obtain ⟨t', rfl⟩ := Circle.exists_exp_two_pi_mul s'
  obtain ⟨t'', rfl⟩ := Circle.exists_exp_two_pi_mul s''
  simp only [exp_two_pi_mul_eq_iff]
  by_cases hs : SameParam i t j t'
  · exact Or.inl hs
  · exact Or.inr (h.eq_or_eq i t j t' l t'' h1 h2 hs)

/-- **Two curves of a diagram form a generic pair.** -/
theorem isGenericPair (h : IsDiagram J fun i => circleCurve (c i)) {i j : Fin k} (hij : i ≠ j) :
    IsGenericPair (c i) (c j) := by
  set ix : Circle ⊕ Circle → Fin k := Sum.elim (fun _ => i) (fun _ => j) with hix
  set pt : Circle ⊕ Circle → Circle := Sum.elim id id with hpt
  have hinj : ∀ a b, ix a = ix b → pt a = pt b → a = b := by
    rintro (a | a) (b | b) <;> simp [hix, hpt, hij, Ne.symm hij]
  have hval : ∀ a, Sum.elim (c i) (c j) a = c (ix a) (pt a) := by
    rintro (a | a) <;> rfl
  have hvel : ∀ a, Sum.elim (circleVelocity (c i)) (circleVelocity (c j)) a =
      circleVelocity (c (ix a)) (pt a) := by
    rintro (a | a) <;> rfl
  refine ⟨h.circleVelocity_ne_zero i, h.circleVelocity_ne_zero j, fun p => ?_,
    fun a b hab heq => ?_⟩
  · by_contra hp
    rw [not_le] at hp
    obtain ⟨t, ht, ht3⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hp)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 (ht3.trans two_add_one_eq_three)
    have hx : c (ix x) (pt x) = p := (hval x).symm.trans (ht (by simp))
    have hy : c (ix y) (pt y) = p := (hval y).symm.trans (ht (by simp))
    have hz : c (ix z) (pt z) = p := (hval z).symm.trans (ht (by simp))
    rcases h.eq_or_eq_circle (hx.trans hy.symm) (hx.trans hz.symm) with h1 | h1 | h1
    · exact hxy (hinj x y h1.1 h1.2)
    · exact hxz (hinj x z h1.1 h1.2)
    · exact hyz (hinj y z h1.1 h1.2)
  · rw [hval, hval] at heq
    rw [hvel, hvel]
    refine h.linearIndependent_circleVelocity heq ?_
    by_contra hne
    rw [not_or, not_not, not_not] at hne
    exact hab (hinj a b hne.1 hne.2)

end IsDiagram

variable [IsManifold J ∞ S]

/-- Every interior point of the surface lies in a fibre chart of the thickened surface whose
chart of the surface is smooth. -/
theorem exists_isFibreChart_contMDiffAt (o : Manifold.Orientation J S) {x : S}
    (hx : J.IsInteriorPoint x) : ∃ e ψ,
      Skein.Fibred.IsFibreChart (Skein.thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ ∧
        x ∈ e.source ∧ ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e x := by
  obtain ⟨e, hxe, -, -, het, hes, hesymm, heint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) hx Filter.univ_mem
  have hsm : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e x :=
    hes.contMDiffAt (e.open_source.mem_nhds hxe)
  rcases Skein.Fibred.isFibreChart_fst_or_isFibreChart_mirror finrank_euclideanSpace_fin o het
    hes hesymm heint with h | h
  · exact ⟨_, _, h, hxe, hsm⟩
  · refine ⟨_, _, h, hxe, ?_⟩
    have hm : ContDiff ℝ ∞ Skein.Fibred.planeMirror := by
      change ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
        (!₂[-v 0, v 1] : EuclideanSpace ℝ (Fin 2))
      rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact hm.contMDiff.contMDiffAt.comp x hsm

/-- A regular shadow in the interior is a diagram. -/
theorem isDiagram_of_isRegularOver (o : Manifold.Orientation J S) {k : ℕ}
    {d : Fin k → ℝ → S × ℝ} (hd : Skein.Fibred.IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) d)
    (hreg : Skein.Fibred.IsRegularOver (Skein.thickenedOrientation o) Prod.fst d univ) :
    IsDiagram J fun i s => (d i s).1 := by
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s => (d i s).1 := fun i =>
    contMDiff_fst.comp (hd.1 i)
  have hint : ∀ i s, J.IsInteriorPoint (d i s).1 := by
    intro i s
    have h := hd.2.2.2.2 i s
    change d i s ∈ (J.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) at h
    rw [ModelWithCorners.interior_prod] at h
    exact h.1
  -- read in a smooth chart, the derivative is a linear image of the velocity
  have hchain : ∀ (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (i : Fin k) (s : ℝ)
      (x : S), (d i s).1 = x → ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e x →
      deriv (fun s => e (d i s).1) s =
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x)
          (pathVelocity J (fun s => (d i s).1) s) := by
    rintro e i s x rfl he
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ fun s => (d i s).1) s (1 : ℝ) =
        mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (d i s).1
          (mfderiv 𝓘(ℝ, ℝ) J (fun s => (d i s).1) s (1 : ℝ)) :=
      mfderiv_comp_apply s (he.mdifferentiableAt (by simp))
        ((hsm i).mdifferentiableAt (by simp)) _
    rw [mfderiv_eq_fderiv] at h1
    exact fderiv_apply_one_eq_deriv.symm.trans h1
  refine
    { contMDiff := hsm
      periodic := fun i s => congrArg Prod.fst (hd.2.1 i s)
      velocity_ne_zero := fun i s h0 => ?_
      isInteriorPoint := hint
      transverse := fun i t j t' heq hne => ?_
      eq_or_eq := fun i t j t' l t'' h1 h2 hne => ?_ }
  · obtain ⟨e, ψ, he, hxe, hsmooth⟩ := exists_isFibreChart_contMDiffAt o (hint i s)
    refine hreg.1 e ψ he i s trivial hxe ?_
    rw [hchain e i s _ rfl hsmooth, h0, map_zero]
  · obtain ⟨e, ψ, he, hxe, hsmooth⟩ := exists_isFibreChart_contMDiffAt o (hint i t)
    have h1 := hreg.2.1 e ψ he i j t t' trivial hxe heq hne
    rw [hchain e i t _ rfl hsmooth, hchain e j t' _ heq.symm hsmooth] at h1
    set L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (d i t).1).toLinearMap with hL
    refine LinearIndependent.of_comp L ?_
    convert h1 using 1
    funext m
    fin_cases m <;> rfl
  · rcases hreg.2.2 i j l t t' t'' trivial h1 (h1.symm.trans h2) with h | h | h
    · exact absurd h hne
    · exact Or.inr h
    · exact Or.inl h

/-- **The end of a family of cores with regular shadow.**  Its shadow consists of the curves of a
diagram, which are homotopic to the shadows of the first cores. -/
theorem exists_isDiagram_shadow [T2Space S] (o : Manifold.Orientation J S) {k : ℕ}
    {C : ℝ → Fin k → ℝ → S × ℝ}
    (hC : Skein.Fibred.IsCoreFamily (J.prod 𝓘(ℝ, ℝ)) C)
    (hreg : Skein.Fibred.IsRegularOver (Skein.thickenedOrientation o) Prod.fst (C 1) univ) :
    ∃ c : Fin k → C^∞⟮𝓡 1, Circle; J, S⟯,
      IsDiagram J (fun i => circleCurve (c i)) ∧
      (∀ i t, circleCurve (c i) t = (C 1 i t).1) ∧
      ∀ (κ : Fin k → C(Circle, S)), (∀ i t, κ i (Circle.exp (2 * π * t)) = (C 0 i t).1) →
        ∀ i, (⟨c i, (c i).contMDiff.continuous⟩ : C(Circle, S)).Homotopic (κ i) := by
  set γ : ℝ → Fin k → ℝ → S := fun u i t => (C u i (t / (2 * π))).1 with hγ
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Function.Periodic (γ u i) (2 * π) := by
    intro u hu i t
    simp only [hγ]
    rw [show (t + 2 * π) / (2 * π) = t / (2 * π) + 1 by field_simp, (hC.2 u hu).2.1]
  have h1 := hC.2 1 (right_mem_Icc.2 zero_le_one)
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (γ 1 i) := fun i =>
    (contMDiff_fst.comp (h1.1 i)).comp (contDiff_id.div_const _).contMDiff
  set c : Fin k → C^∞⟮𝓡 1, Circle; J, S⟯ := fun i =>
    ⟨Manifold.circleDescent (γ 1 i),
      Manifold.contMDiff_circleDescent (hsm i) (hper 1 (right_mem_Icc.2 zero_le_one) i)⟩ with hc
  have hval : ∀ i t, circleCurve (c i) t = (C 1 i t).1 := by
    intro i t
    refine (Manifold.circleDescent_exp (hper 1 (right_mem_Icc.2 zero_le_one) i) _).trans ?_
    simp only [hγ]
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  refine ⟨c, ?_, hval, fun κ hκ i => ?_⟩
  · convert isDiagram_of_isRegularOver o h1 hreg using 1
    funext i t
    exact hval i t
  · have hcont : Continuous fun p : unitInterval × Circle =>
        Manifold.circleDescent (γ p.1 i) p.2 := by
      rw [continuous_iff_continuousAt]
      intro p₀
      have e : (fun p : unitInterval × Circle => Manifold.circleDescent (γ p.1 i) p.2) =
          fun p => (C p.1 i (Manifold.circleSection p₀.2 p.2 / (2 * π))).1 := by
        funext p
        exact congrFun
          (Manifold.circleDescent_eq_comp_circleSection (hper p.1 p.1.2 i) p₀.2) p.2
      rw [e]
      have hs : ContinuousAt (fun p : unitInterval × Circle =>
          Manifold.circleSection p₀.2 p.2 / (2 * π)) p₀ :=
        (((Manifold.contMDiffAt_circleSection (n := 0) p₀.2).continuousAt).comp
          continuousAt_snd).div_const _
      exact ((continuous_fst.comp (hC.1 i).continuous).continuousAt).comp
        ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk hs)
    refine (?_ : (κ i).Homotopic _).symm
    refine ⟨{ toFun := fun p => Manifold.circleDescent (γ p.1 i) p.2
              continuous_toFun := hcont
              map_zero_left := fun z => ?_
              map_one_left := fun _ => rfl }⟩
    conv_rhs => rw [← Circle.exp_arg z, show (Complex.arg z : ℝ) =
      2 * π * (Complex.arg z / (2 * π)) by field_simp, hκ]
    rfl

/-- **Diagrams in given classes.**  Finitely many loops of an oriented surface are homotopic, one
by one, to the closed curves of a diagram. -/
theorem exists_isDiagram_homotopic [T2Space S] (o : Manifold.Orientation J S) {k : ℕ}
    (γ : Fin k → C(Circle, S)) :
    ∃ c : Fin k → C^∞⟮𝓡 1, Circle; J, S⟯, IsDiagram J (fun i => circleCurve (c i)) ∧
      ∀ i, (⟨c i, (c i).contMDiff.continuous⟩ : C(Circle, S)).Homotopic (γ i) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  obtain ⟨L, κ, ⟨b, hb, -, hbκ⟩, hκγ⟩ :=
    Skein.Homotopy.exists_hasCores_homotopic (I := J.prod 𝓘(ℝ, ℝ)) hE
      fun i => (ContinuousMap.prodMk (γ i) (ContinuousMap.const Circle (0 : ℝ)))
  obtain ⟨C, hC, hC0, hreg⟩ := Skein.Fibred.exists_isCoreFamily_isRegularOver
    (Skein.Fibred.isFibred_fst finrank_euclideanSpace_fin o)
    (Skein.Fibred.isCoreSystem_of_isBandFamily hb)
  obtain ⟨c, hdiag, -, hhom⟩ := exists_isDiagram_shadow o hC hreg
  refine ⟨c, hdiag, fun i => ?_⟩
  let p : C(S × ℝ, S) := ⟨Prod.fst, continuous_fst⟩
  refine (hhom (fun i => p.comp (κ i)) (fun i t => ?_) i).trans ?_
  · rw [hC0]
    exact congrArg Prod.fst (hbκ i t)
  · exact (ContinuousMap.Homotopic.refl p).comp (hκγ i)

end Goldman

end
