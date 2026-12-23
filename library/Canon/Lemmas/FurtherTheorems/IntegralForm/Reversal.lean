/-
The quantum invariants of a 3-manifold with the opposite orientation.
-/
import Canon.WRT.LinkTrace
import Canon.WRT.TQFT
import Canon.Lemmas.Checks.WRT.Encircling
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.LinkPoly.CableMirror
import Canon.Lemmas.FurtherTheorems.IntegralForm.ConjClosed
import Canon.Lemmas.WRT.OddLevelRoots

/-!
# The invariants of a 3-manifold with the opposite orientation

Let `p ≥ 3` be odd and `A` a primitive `2p`-th root of unity.  The mirror image of a surgery
presentation of a 3-manifold with a framed link, with the opposite framings, presents the manifold
with the opposite orientation and the same link.  The Kauffman bracket of the mirror image at `A` is
the bracket at `A⁻¹`, the complex conjugate of `A`, so the invariant becomes its complex conjugate.

## Main results

* `FurtherTheorems.IntegralForm.isPairDiagram_mirror`: the mirror image of a presentation.
* `FurtherTheorems.IntegralForm.isPairValue_neg`: the invariant of a 3-manifold with a framed link and
  with the opposite orientation.
* `FurtherTheorems.IntegralForm.isExtendedValue_reverse`: the invariant of a closed extended 3-manifold
  with the opposite orientation and weight.
-/

open scoped Manifold ContDiff
open Metric Polynomial WRT

noncomputable section

namespace FurtherTheorems.IntegralForm

/-! ### The constants and colours at the conjugate parameter -/

section Colours

variable {A : ℂˣ} (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
include hA

/-- Complex conjugation inverts the parameter. -/
theorem map_conj : Units.map (starRingEnd ℂ : ℂ →* ℂ) A = A⁻¹ := Units.ext hA

/-- The complex conjugate of a power of a twist factor. -/
theorem conj_twistFactor (i : ℕ) (d : ℤ) :
    starRingEnd ℂ ((twistFactor A i ^ d : ℂˣ) : ℂ) = ((twistFactor A i ^ (-d) : ℂˣ) : ℂ) := by
  have h : Units.map (starRingEnd ℂ : ℂ →* ℂ) (twistFactor A i) = (twistFactor A i)⁻¹ := by
    rw [← Checks.WRT.twistFactor_inv, ← map_conj hA]
    exact Units.ext (by simp [twistFactor])
  rw [zpow_neg, ← inv_zpow, ← h, ← map_zpow]
  rfl

/-- The value of an unknot is real. -/
theorem conj_loopValue : starRingEnd ℂ (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) =
    -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) := by
  have h : starRingEnd ℂ ((A ^ 2 : ℂˣ) : ℂ) = ((A ^ 2)⁻¹ : ℂˣ) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hA, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [map_sub, map_neg, ← h, Complex.conj_conj]
  ring

/-- The complex conjugate of the Kirby colour has the opposite twists. -/
theorem map_conj_twistedColor (s : Finset ℕ) (d : ℤ) :
    (twistedColor A s d).map (starRingEnd ℂ) = twistedColor A s (-d) := by
  rw [twistedColor, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, map_mul, Chebyshev.map_S, conj_twistFactor hA,
    ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Chebyshev.map_S, conj_loopValue hA]

omit hA in
/-- The constant `κ` has absolute value one. -/
theorem conj_kappa {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) (hr : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    starRingEnd ℂ (kappa p A) = (kappa p A)⁻¹ := by
  have hA := conj_coe_eq_inv (by omega) hr
  rw [inv_kappa_eq hp h3 A (Or.inl hr), kappa, map_mul, conj_eta (by omega) hr, colouredStabilizer,
    colouredStabilizer, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    map_conj_twistedColor hA, conj_loopValue hA]

end Colours

/-! ### The value of the mirror diagram -/

section Diagram

variable (D : Diagram.PD) (o : D.Orientation)

/-- The linking numbers of the mirror diagram. -/
theorem linking_mirror (a b : D.Component) :
    D.mirror.linking ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ a b = -D.linking o b a := by
  have h (c : D.Crossing) : D.mirror.overComponent c = a ∧ D.mirror.underComponent c = b ↔
      D.overComponent c = b ∧ D.underComponent c = a := by
    have h1 : D.mirror.overComponent c = D.underComponent c := by
      show D.componentOf (c, if (!D.oddOver c) = true then 1 else 0) =
        D.componentOf (c, if D.oddOver c = true then 0 else 1)
      cases D.oddOver c <;> rfl
    have h2 : D.mirror.underComponent c = D.overComponent c := by
      show D.componentOf (c, if (!D.oddOver c) = true then 0 else 1) =
        D.componentOf (c, if D.oddOver c = true then 1 else 0)
      cases D.oddOver c <;> rfl
    rw [h1, h2]
    exact and_comm
  unfold Diagram.PD.linking
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_equiv (Equiv.refl D.Crossing : D.mirror.Crossing ≃ D.Crossing)
    (fun c => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h c)
    fun c _ => D.mirror_sign o _ rfl c

/-- The linking matrix of the mirror diagram with the opposite framings. -/
theorem framedLinkingMatrix_mirror (f : D.Component → ℤ) :
    framedLinkingMatrix D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (fun a => -f a) =
      -(framedLinkingMatrix D o f).transpose := by
  ext a b
  by_cases h : a = b
  · subst h
    exact (if_pos rfl).trans (congrArg Neg.neg (if_pos rfl).symm)
  · exact (if_neg h).trans ((linking_mirror D o a b).trans
      (congrArg Neg.neg (if_neg fun h' => h h'.symm).symm))

/-- The signature of the opposite of the transpose of a matrix, for all ways to list and to compare
the indices. -/
theorem signature_neg_transpose {ι : Type*} (i₁ i₂ : Fintype ι) (d₁ d₂ : DecidableEq ι)
    (B : Matrix ι ι ℝ) :
    @Matrix.signature ι i₁ d₁ (-B.transpose) = -@Matrix.signature ι i₂ d₂ B := by
  obtain rfl := Subsingleton.elim i₁ i₂
  obtain rfl := Subsingleton.elim d₁ d₂
  rw [Matrix.signature_neg, Matrix.signature, Matrix.signature, Matrix.posInertia,
    Matrix.negInertia, Matrix.charpoly_transpose]
  rfl

/-- The value of the mirror diagram with the opposite framings is the complex conjugate. -/
theorem pairDiagramValue_mirror {p : ℕ} {A : ℂˣ} (hp : Odd p) (h3 : 3 ≤ p)
    (hr : IsPrimitiveRoot (A : ℂ) (2 * p)) (f : D.Component → ℤ) (c : D.Component → Bool) :
    pairDiagramValue p A D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (fun a => -f a) c =
      starRingEnd ℂ (pairDiagramValue p A D o f c) := by
  have hA := conj_coe_eq_inv (by omega) hr
  have hM : ((framedLinkingMatrix D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩
        fun a => -f a).submatrix (Subtype.val : {a // c a = true} → D.Component)
          Subtype.val).map (Int.cast : ℤ → ℝ) =
      -(((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
        Subtype.val).map (Int.cast : ℤ → ℝ)).transpose := by
    rw [framedLinkingMatrix_mirror]
    ext i j
    exact Int.cast_neg _
  unfold pairDiagramValue
  rw [map_mul, map_mul, map_pow, map_zpow₀, conj_eta (by omega) hr, conj_kappa hp h3 hr,
    LinkPoly.map_multiBracketAt, map_conj hA, ← LinkPoly.multiBracketAt_mirror]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (WRT.eta p A ^ ·) (congrArg (1 + ·)
    (@Fintype.card_congr _ _ (_) (_) (Equiv.refl _)))) ?_) (congrArg _ (funext fun a => ?_))
  · exact (congrArg (fun n : ℤ => kappa p A ^ (-n)) ((congrArg (@Matrix.signature _ (_) (_))
      hM).trans (signature_neg_transpose _ _ _ _ _))).trans (by rw [inv_zpow'])
  · have hd : -f a - D.mirror.linking ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ a a =
        -(f a - D.linking o a a) :=
      (congrArg (fun n : ℤ => -f a - n) (linking_mirror D o a a)).trans ((neg_sub_neg _ _).trans
        (neg_sub _ _).symm)
    simp only [hd]
    split_ifs
    · exact (map_conj_twistedColor hA _ _).symm
    · rw [Polynomial.map_mul, map_C, map_X, conj_twistFactor hA]

end Diagram

/-! ### The mirror presentation -/

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M} {Λ : Skein.FramedLink I M}

/-- The mirror diagram with the opposite framings is a diagram of the mirror image of the link. -/
theorem isFramedDiagramVia_mirror {k : ℕ} {D : Diagram.PD} {o : D.Orientation}
    {f : D.Component → ℤ} {e : D.Component → Fin k}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : IsFramedDiagramVia D o f e L) :
    IsFramedDiagramVia D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (fun a => -f a) e
      ⟨L.toLink.mapDiffeo Braid.reflectDiffeomorph, fun i => -L.framing i⟩ := by
  obtain ⟨he, K, P, comp, par, hL, hP, hm, hc, hf⟩ := h
  refine ⟨he, K.mirror, P.mirror, comp, par, ?_, hP.mirror, hm.mirror, hc,
    fun s => congrArg Neg.neg (hf s)⟩
  rw [Braid.mirror_toSphere_eq_mapDiffeo]
  exact hL.mapDiffeo _

/-- **The mirror image of a presentation.**  If a framed link diagram presents a 3-manifold with a
framed link, then the mirror diagram with the opposite framings presents the manifold with the
opposite orientation and with the same link. -/
theorem isPairDiagram_mirror {D : Diagram.PD} {o : D.Orientation} {f : D.Component → ℤ}
    {c : D.Component → Bool} (h : IsPairDiagram D o f c M oM Λ) :
    IsPairDiagram D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (fun a => -f a) c M (-oM)
      Λ := by
  obtain ⟨k, l, L, T, e, g, hT, hD, hc, ⟨h, hg, hsm, hor⟩, hΛ⟩ := h
  obtain ⟨h', hg', hsm', hmem⟩ := Kirby.Trace.exists_homeomorph_boundary_mapDiffeo
    (T.sublink (Fin.castAddEmb l)) Braid.reflectDiffeomorph h g hg hsm
  refine ⟨k, l, ⟨L.toLink.mapDiffeo Braid.reflectDiffeomorph, fun i => -L.framing i⟩,
    T.mapDiffeo Braid.reflectDiffeomorph, e, g ∘ Braid.reflectDiffeomorph.symm, fun i => ?_,
    isFramedDiagramVia_mirror hD, hc, ⟨h', hg', hsm', fun x hx => ?_⟩, ?_⟩
  · rw [show (T.mapDiffeo Braid.reflectDiffeomorph).corePair i =
        (T.corePair i).mapDiffeo Braid.reflectDiffeomorph from Knot.Link.ext fun _ _ => rfl,
      Knot.Link.sphereLinkingNumber_mapDiffeo_of_reverses _ _ Braid.reflectDiffeomorph_reverses,
      hT i]
  · have hy := hmem x hx
    exact Manifold.Orientation.PreservesAt.comp (g := g) (f := Braid.reflectDiffeomorph.symm)
      (hor _ hy).neg_neg (Braid.reflectDiffeomorph_reverses.diffeomorph_symm x).of_neg_left
      ((hsm.contMDiffAt ((T.sublink (Fin.castAddEmb l)).isCompact_closedTube.isClosed.isOpen_compl
        |>.mem_nhds hy)).mdifferentiableAt (by simp))
      (Braid.reflectDiffeomorph.symm.mdifferentiable (by simp) x)
  · rw [hΛ, Set.image_comp]
    refine congrArg (g '' ·) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨_, ⟨i, s, t, ht, rfl⟩, Braid.reflectDiffeomorph.symm_apply_apply _⟩
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, (Braid.reflectDiffeomorph.symm_apply_apply _).symm⟩

/-- **The opposite orientation.**  The invariant of a 3-manifold with a framed link and with the
opposite orientation is the complex conjugate. -/
theorem isPairValue_neg {p : ℕ} {A : ℂˣ} (hp : Odd p) (h3 : 3 ≤ p)
    (hr : IsPrimitiveRoot (A : ℂ) (2 * p)) {z : ℂ} (h : IsPairValue p A M oM Λ z) :
    IsPairValue p A M (-oM) Λ (starRingEnd ℂ z) := by
  obtain ⟨D, o, f, c, hD, rfl⟩ := h
  exact ⟨D.mirror, _, _, c, isPairDiagram_mirror hD,
    (pairDiagramValue_mirror D o hp h3 hr f c).symm⟩

end Pair

/-- The invariant of a closed extended 3-manifold with a framed link and with the opposite
orientation and weight is the complex conjugate. -/
theorem isExtendedValue_reverse {p : ℕ} {A : ℂˣ} (hp : Odd p) (h3 : 3 ≤ p)
    (hr : IsPrimitiveRoot (A : ℂ) (2 * p)) {E E' : BordismB.ExtendedSurface}
    {X : BordismB.ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue p A X L z) : IsExtendedValue p A X.reverse L (starRingEnd ℂ z) := by
  obtain ⟨hE, hE', n, U, v, hU, hd, hu, hv, rfl⟩ := h
  have h (i : Fin n) : ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (U i))
      (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (U i)),
      oU.Preserves (-X.toBordismB.orientation) Subtype.val ∧
        (Λ : Set (U i)) = Subtype.val ⁻¹' (L : Set X.toBordismB.carrier) ∧
        IsPairValue p A (U i) oU Λ (starRingEnd ℂ (v i)) := by
    obtain ⟨oU, Λ, ho, hΛ, hz⟩ := hv i
    exact ⟨-oU, Λ, Manifold.Orientation.preserves_neg_neg_iff.2 ho, hΛ, isPairValue_neg hp h3 hr hz⟩
  refine ⟨hE', hE, n, U, fun i => starRingEnd ℂ (v i), hU, hd, hu, h, ?_⟩
  rw [map_mul, map_prod, map_zpow₀, conj_kappa hp h3 hr, inv_zpow']
  rfl

end FurtherTheorems.IntegralForm

end
