/-
The signature of a link from the corners and the writhe of a diagram.
-/
import Canon.Lemmas.Knot.CrossingTwist.CoreLinking
import Canon.Lemmas.Knot.CrossingTwist.Surface
import Canon.Lemmas.Knot.Signature.AvoidCircle
import Canon.Lemmas.Knot.Signature.ChainSignature
import Canon.Lemmas.Knot.Signature.CrossingInduction
import Canon.Lemmas.Knot.Signature.Reduction

/-!
# The signature of a link from a diagram

At a crossing change the circle around the crossing links neither of the two knots, so a chain of
Seifert surfaces whose neighbours meet only in the knot leads from a given surface to one that
misses the circle.  The signature is constant along the chain, and the twist along the circle
changes the matrix of the last surface by `± u uᵀ`.  So twice the signature of a Seifert matrix
`S` of a link with `det (S + Sᵀ) ≠ 0` is minus the sum of the corner signature and the writhe of
each diagram.

## Main results

* `Knot.exists_onSurface_disjoint`: a matrix of the same signature on a surface off a loop;
* `Knot.IsSeifertMatrix.signature_eq_of_isDiagramOf`: the signature from a diagram.
-/

open scoped Manifold ContDiff
open Set Matrix

namespace Knot

/-- **A matrix of the same signature on a surface off a loop.**  An oriented surface of a knot
with a matrix of its Seifert form has the signature of such a matrix of a surface that misses a
given embedded loop which does not link the knot. -/
theorem exists_onSurface_disjoint {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface K F ν) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hinj : Function.Injective ℓ) (hℓ : ∀ z, ℓ z ∉ range (K 0))
    (hlk : linkingWith ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0) ℓ hℓ = 0) :
    ∃ (F' : Set (EuclideanSpace ℝ (Fin 3)))
      (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r' : ℕ)
      (T : Matrix (Fin r') (Fin r') ℤ),
      IsSeifertMatrix.IsOrientedSurface K F' μ ∧ IsSeifertMatrix.OnSurface F' μ T ∧
        Disjoint F' (range ℓ) ∧
        ((T + T.transpose).map (Int.cast : ℤ → ℝ)).signature =
          ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨F', -, -, hdisj, hchain⟩ := exists_surface_chain_avoiding hF ℓ hinj hℓ hlk
  obtain ⟨μ, r', T, hμ, hT, hsig⟩ := signature_eq_of_reflTransGen hchain hF hS
  exact ⟨F', μ, r', T, hμ, hT, hdisj, hsig⟩

namespace CrossingTwist

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)
  {Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The loop of the circle around a crossing is embedded. -/
theorem injective_curveLoop_coreKnot :
    Function.Injective (curveLoop (coreKnot hφ hinj hdet 0)
      ((coreKnot hφ hinj hdet).contDiff 0).continuous ((coreKnot hφ hinj hdet).periodic 0)) := by
  intro z w h
  obtain ⟨s, rfl⟩ := exists_exp_eq z
  obtain ⟨t, rfl⟩ := exists_exp_eq w
  rw [curveLoop_exp, curveLoop_exp] at h
  obtain ⟨-, m, hm⟩ := (coreKnot hφ hinj hdet).injective h
  exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩

/-- The points of the loop of the circle are those of the circle. -/
theorem range_curveLoop_coreKnot :
    range (curveLoop (coreKnot hφ hinj hdet 0) ((coreKnot hφ hinj hdet).contDiff 0).continuous
      ((coreKnot hφ hinj hdet).periodic 0)) = φ '' coreSet := by
  rw [← range_coreKnot hφ hinj hdet]
  refine Subset.antisymm (range_subset_iff.2 fun z => curveLoop_mem_range _ _ _ z) ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨Circle.exp t, curveLoop_exp _ _ _ t⟩

variable
  (hcross : ∃ (i j : Fin 1) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
    (∀ t ∈ Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
      Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
    ∀ t ∈ Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
      Lm j (b + d * t) = φ (mirrorMap (underArc t)))
  (hcar : Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
  (hout : ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s)

include hcross hcar

/-- The linking number of the circle with the positive knot is zero. -/
theorem curveLinkingNumber_coreKnot_eq_zero :
    curveLinkingNumber (Lp 0) (coreKnot hφ hinj hdet 0) = 0 := by
  obtain ⟨i, j, a, b, c, d, hc, hd, hover, hunder⟩ := hcross
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  rw [curveLinkingNumber, linkingIntegral_coreKnot_eq_zero hφ hinj hdet hc hd
    (fun t ht => (hover t ht).1) (fun t ht => (hunder t ht).1) hcar, zero_div, round_zero]

include hout

/-- The circle links neither of the two knots of the crossing change. -/
theorem linkingWith_coreLoop_eq_zero :
    (∃ h, linkingWith ((Lp.contDiff 0).of_le ENat.LEInfty.out) (Lp.periodic 0)
        (curveLoop (coreKnot hφ hinj hdet 0) ((coreKnot hφ hinj hdet).contDiff 0).continuous
          ((coreKnot hφ hinj hdet).periodic 0)) h = 0) ∧
      ∃ h, linkingWith ((Lm.contDiff 0).of_le ENat.LEInfty.out) (Lm.periodic 0)
        (curveLoop (coreKnot hφ hinj hdet 0) ((coreKnot hφ hinj hdet).contDiff 0).continuous
          ((coreKnot hφ hinj hdet).periodic 0)) h = 0 := by
  set C := coreKnot hφ hinj hdet with hC
  have hC1 : ContDiff ℝ 1 (C 0) := (C.contDiff 0).of_le ENat.LEInfty.out
  have hCℓ := curveLoop_exp (C 0) (C.contDiff 0).continuous (C.periodic 0)
  have hst := ballTwist_strands hinj hcross hcar hout 0
  have hLp : ∀ s, Lp 0 s ∉ φ '' coreSet := fun s => (hst s).1
  have hLm : ∀ s, Lm 0 s ∉ φ '' coreSet := fun s => (hst s).2 ▸ ballTwist_notMem hinj (hst s).1
  have hoff : ∀ {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}, (∀ s, L 0 s ∉ φ '' coreSet) →
      ∀ z, curveLoop (C 0) (C.contDiff 0).continuous (C.periodic 0) z ∉ range (L 0) := by
    rintro L hL z ⟨s, hs⟩
    exact hL s (range_curveLoop_coreKnot hφ hinj hdet ▸ ⟨z, hs.symm⟩)
  -- the linking numbers of the circle with the knot, read from either side
  have hsymm : ∀ {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : ∀ s, L 0 s ∉ φ '' coreSet),
      linkingWith ((L.contDiff 0).of_le ENat.LEInfty.out) (L.periodic 0)
        (curveLoop (C 0) (C.contDiff 0).continuous (C.periodic 0)) (hoff hL) =
        curveLinkingNumber (C 0) (L 0) := by
    intro L hL
    have hL1 : ContDiff ℝ 1 (L 0) := (L.contDiff 0).of_le ENat.LEInfty.out
    have hLoff : ∀ z, curveLoop (L 0) (L.contDiff 0).continuous (L.periodic 0) z ∉ range (C 0) := by
      intro z hz
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [curveLoop_exp, hC, range_coreKnot] at hz
      exact hL t hz
    rw [linkingWith_symm hL1 (L.periodic 0) hC1 (C.periodic 0) _ _ (hoff hL) hLoff
      (curveLoop_exp _ _ _) hCℓ,
      curveLinkingNumber_eq_linkingWith hC1 (C.periodic 0) hL1 _ hLoff (curveLoop_exp _ _ _)]
  have hp : linkingWith ((Lp.contDiff 0).of_le ENat.LEInfty.out) (Lp.periodic 0)
      (curveLoop (C 0) (C.contDiff 0).continuous (C.periodic 0)) (hoff hLp) = 0 := by
    rw [← curveLinkingNumber_eq_linkingWith _ _ hC1 _ (hoff hLp) hCℓ]
    exact curveLinkingNumber_coreKnot_eq_zero hφ hinj hdet hcross hcar
  refine ⟨⟨_, hp⟩, hoff hLm, ?_⟩
  rw [hsymm hLm, show Lm 0 = fun t => ballTwist φ (Lp 0 t) from funext fun t => (hst t).2,
    curveLinkingNumber_core_ballTwist hφ hinj hdet (Lp.contDiff 0) (Lp.periodic 0) hLp,
    ← hsymm hLp, hp]

end CrossingTwist

open CrossingTwist in
/-- **The signature of a link from a diagram.**  Twice the signature of each Seifert matrix `S`
of a link with `det (S + Sᵀ) ≠ 0` is minus the sum of the corner signature and the writhe of
each diagram of the link. -/
theorem IsSeifertMatrix.signature_eq_of_isDiagramOf {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) (hdet : (S + S.transpose).det ≠ 0)
    {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature * 2 =
      -(Goeritz.cornerSig P + P.writhe o) := by
  refine IsSeifertMatrix.signature_eq_of_forall_knot
    (IsSeifertMatrix.signature_eq_of_crossingChange ?_ ?_) hn hS hdet hP
  · rintro m Lp Lm L0 ⟨φ, hball, hcross, hcar, hout, -⟩ r S ⟨F, ν, hF, hS⟩
    have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hball.1
    have hdet' : ∀ x, 0 < (fderiv ℝ φ x).det :=
      (Manifold.Orientation.preserves_ofModel_iff _ hφ.continuous (hφ.differentiable (by simp))
        fun _ _ => rfl).1 hball.2.1
    obtain ⟨⟨hℓ, hlk⟩, -⟩ := linkingWith_coreLoop_eq_zero hφ hball.2.2 hdet' hcross hcar hout
    obtain ⟨F', μ, r', T, hF', hT, hdisj, hsig⟩ := exists_onSurface_disjoint hF hS _
      (injective_curveLoop_coreKnot hφ hball.2.2 hdet') hℓ hlk
    rw [range_curveLoop_coreKnot] at hdisj
    obtain ⟨u, hu⟩ := exists_isSeifertMatrix_add_vecMulVec hball hcross hcar hout hF' hdisj hT
    exact ⟨r', T, u, ⟨F', μ, hF', hT⟩, hu, hsig⟩
  · rintro m Lp Lm L0 ⟨φ, hball, hcross, hcar, hout, -⟩ r S ⟨F, ν, hF, hS⟩
    have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hball.1
    have hdet' : ∀ x, 0 < (fderiv ℝ φ x).det :=
      (Manifold.Orientation.preserves_ofModel_iff _ hφ.continuous (hφ.differentiable (by simp))
        fun _ _ => rfl).1 hball.2.1
    obtain ⟨-, hℓ, hlk⟩ := linkingWith_coreLoop_eq_zero hφ hball.2.2 hdet' hcross hcar hout
    obtain ⟨F', μ, r', T, hF', hT, hdisj, hsig⟩ := exists_onSurface_disjoint hF hS _
      (injective_curveLoop_coreKnot hφ hball.2.2 hdet') hℓ hlk
    rw [range_curveLoop_coreKnot] at hdisj
    obtain ⟨u, hu⟩ := exists_isSeifertMatrix_sub_vecMulVec hball hcross hcar hout hF' hdisj hT
    exact ⟨r', T, u, ⟨F', μ, hF', hT⟩, hu, hsig⟩

end Knot
