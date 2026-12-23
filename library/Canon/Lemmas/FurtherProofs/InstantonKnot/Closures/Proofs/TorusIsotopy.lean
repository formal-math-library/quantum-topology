/-
Homeomorphisms of a torus that fix a closed curve and a dual class.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.FurtherTheory.TorusAction.LoopMatrix
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Homeomorphisms of a torus

A homeomorphism of the torus that preserves orientation, fixes the class of a closed curve and fixes
the class of a map to the circle that turns once on the curve is isotopic to the identity.

## Main results

* `InstantonKnot.exists_isotopy_id_of_torus`
-/

open scoped Manifold ContDiff
open Matrix Torus

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A matrix of determinant one that fixes a vector and a covector, with value one on it up to sign,
is the identity. -/
theorem eq_one_of_mulVec_eq {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1) {v w : Fin 2 → ℤ}
    (hv : A *ᵥ v = v) (hw : w ᵥ* A = w) (h : IsUnit (w ⬝ᵥ v)) : A = 1 := by
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  simp only [mulVec, vecMul, dotProduct, Fin.sum_univ_two, det_fin_two] at hv0 hv1 hw0 hw1 hA h
  have key {x : ℤ} (hx : x * (w 0 * v 0 + w 1 * v 1) = 0) : x = 0 :=
    (mul_eq_zero.1 hx).resolve_right h.ne_zero
  have ht : A 0 0 + A 1 1 - 2 = 0 := key (by
    linear_combination -w 0 * ((A 1 1 - 1) * hv0 - A 0 1 * hv1) -
      w 1 * ((A 0 0 - 1) * hv1 - A 1 0 * hv0) + (w 0 * v 0 + w 1 * v 1) * hA)
  have h00 : A 0 0 - 1 = 0 := key (by linear_combination v 0 * hw0 - w 1 * hv1 + w 1 * v 1 * ht)
  have h01 : A 0 1 = 0 := key (by linear_combination v 0 * hw1 + w 1 * hv0 - w 1 * v 0 * ht)
  have h10 : A 1 0 = 0 := key (by linear_combination w 0 * hv1 + v 1 * hw0 - w 0 * v 1 * ht)
  have h11 : A 1 1 - 1 = 0 := by linear_combination ht - h00
  ext i j
  fin_cases i <;> fin_cases j
  exacts [sub_eq_zero.1 h00, h01, h10, sub_eq_zero.1 h11]

/-- A homeomorphism of the torus whose matrix is the identity is isotopic to the identity. -/
private theorem isotopicThrough_one {f : Circle × Circle ≃ₜ Circle × Circle}
    (h : loopMatrix f = 1) : Homeomorph.IsotopicThrough ⊤ f 1 := by
  obtain ⟨q, hq⟩ := Canon.exists_mulEquiv_of_homotopic
    (loopMatrix_eq_iff.1 (h.trans loopMatrix_id.symm)) (x := 1) rfl rfl
  refine Surface.isOfType_torus.isotopicThrough_one_of_conj le_rfl f q 1 fun a => ?_
  have hm (F : C(Circle × Circle, Circle × Circle)) :
      FundamentalGroup.mapOfEq F (rfl : F 1 = F 1) a = FundamentalGroup.map F 1 a :=
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have h' := hq a
  rw [hm, hm, Canon.fundamentalGroup_map_id] at h'
  exact h'.trans (DFunLike.congr_fun (map_one MulAut.conj) a).symm

/-- A homeomorphism of the torus that preserves orientation has determinant one: otherwise it is
isotopic to a monomial map that reverses orientation. -/
private theorem det_loopMatrix {f : Circle × Circle ≃ₜ Circle × Circle}
    (hf : Surface.torusOrientation.HomeomorphPreserves Surface.torusOrientation f) :
    (loopMatrix f).det = 1 := by
  refine (det_loopMatrix_homeomorph f).resolve_right fun hd => ?_
  have hi {x : Circle × Circle} : ((𝓡 1).prod (𝓡 1)).IsInteriorPoint x :=
    BoundarylessManifold.isInteriorPoint
  let A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := (loopMatrix f).nonsingInvUnit (by simp [hd])
  let k := f.trans (monomialHomeo A).symm
  have hk : loopMatrix k = 1 := by
    rw [loopMatrix_trans]
    exact (congrArg (· * loopMatrix f) (loopMatrix_monomialMap _)).trans A.inv_mul
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 (isotopicThrough_one hk).symm
  choose F _ hF using hK
  have h1 := Surface.homeomorphPreserves_of_isotopy (o := Surface.torusOrientation) (F := F)
    (by simpa only [hF] using K.continuous) (Homeomorph.ext fun y => (hF 0 y).trans (hK0 y))
    (fun _ _ _ => hi) 1
  rw [show F 1 = k from Homeomorph.ext fun y => (hF 1 y).trans (hK1 y)] at h1
  have h2 := (h1.symm_of_isInteriorPoint fun _ _ => hi).trans_of_isInteriorPoint hf fun _ _ => hi
  have h3 := Surface.reverses_torusOrientation_linMap (a := loopMatrix f 0 0)
    (b := loopMatrix f 0 1) (c := loopMatrix f 1 0) (d := loopMatrix f 1 1)
      (by rw [← Matrix.det_fin_two, hd]; norm_num)
  have h4 : (k.symm.trans f : Circle × Circle → Circle × Circle) = linMap (loopMatrix f 0 0)
      (loopMatrix f 0 1) (loopMatrix f 1 0) (loopMatrix f 1 1) :=
    funext fun x => f.apply_symm_apply (monomialHomeo A x)
  rw [← h4] at h3
  obtain ⟨B, hB, -⟩ := h3 1
  refine (BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves h2 hi ?_ ?_).not_neg
    (h3 1)
  · rw [h4]
    exact (contMDiff_linMap _ _ _ _).mdifferentiable (by simp) 1
  · exact fun v w h => B.injective ((hB v).trans (h.trans (hB w).symm))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A torus is diffeomorphic to the product of two circles. -/
theorem exists_diffeomorph_circle_prod (s : Surface.ClosedOriented S 1) :
    ∃ e : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle,
      s.orientation.Preserves Surface.torusOrientation e := by
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType s.orientation
    Surface.flatTorusClosedOriented.orientation s.isOfType Surface.flatTorusClosedOriented.isOfType
  exact ⟨e.trans Manifold.FlatTorus.circleProd,
    he.diffeomorph_trans Manifold.FlatTorus.preserves_circleProd⟩

/-- **Homeomorphisms of a torus**: one that preserves orientation, and fixes the class of a curve
and the class of a map that turns once on the curve, is isotopic to the identity. -/
theorem exists_isotopy_id_of_torus [T2Space S] (s : Surface.ClosedOriented S 1) {φ : S ≃ₜ S}
    (hφ : s.orientation.HomeomorphPreserves s.orientation φ) {q : C(Circle, S)}
    (hq : ∀ f : C(S, Circle), Circle.degree (f.comp ((φ : C(S, S)).comp q)) =
      Circle.degree (f.comp q)) {c : C(S, Circle)}
    (hc : ∀ γ : C(Circle, S), Circle.degree (c.comp ((φ : C(S, S)).comp γ)) =
      Circle.degree (c.comp γ)) (h : IsUnit (Circle.degree (c.comp q))) :
    ∃ H : C(unitInterval × S, S), (∀ p, H (0, p) = φ p) ∧ (∀ p, H (1, p) = p) ∧
      ∀ t, Function.Bijective fun p => H (t, p) := by
  obtain ⟨e, he⟩ := exists_diffeomorph_circle_prod s
  let E : S ≃ₜ Circle × Circle := e.toHomeomorph
  have hE : s.orientation.HomeomorphPreserves Surface.torusOrientation E :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => e.mdifferentiable (by simp) x) fun x _ => he x
  let ψ : Circle × Circle ≃ₜ Circle × Circle := E.symm.trans (φ.trans E)
  have hi {x : S} : (𝓡 2).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hψ : Surface.torusOrientation.HomeomorphPreserves Surface.torusOrientation ψ :=
    (hE.symm_of_isInteriorPoint fun _ _ => hi).trans_of_isInteriorPoint
      (hφ.trans_of_isInteriorPoint hE fun _ _ => hi) fun _ _ => hi
  have hψE (γ : C(Circle, S)) : (ψ : C(Circle × Circle, Circle × Circle)).comp
      ((E : C(S, Circle × Circle)).comp γ) =
        (E : C(S, Circle × Circle)).comp ((φ : C(S, S)).comp γ) :=
    ContinuousMap.ext fun z => congrArg (fun x => E (φ x)) (E.symm_apply_apply (γ z))
  have h1 : loopMatrix (ψ : C(Circle × Circle, Circle × Circle)) = 1 := by
    let f : C(Circle × Circle, Circle × Circle) :=
      (c.comp (E.symm : C(Circle × Circle, S))).prodMk (.const _ 1)
    have hf (γ : C(Circle, S)) : loopClass (f.comp ((E : C(S, Circle × Circle)).comp γ)) 0 =
        Circle.degree (c.comp γ) :=
      congrArg Circle.degree (ContinuousMap.ext fun z => congrArg c (E.symm_apply_apply (γ z)))
    refine eq_one_of_mulVec_eq (det_loopMatrix hψ)
      (v := loopClass ((E : C(S, Circle × Circle)).comp q)) (w := loopMatrix f 0) ?_ ?_ ?_
    · rw [← loopClass_comp, hψE]
      ext i
      fin_cases i
      exacts [hq (ContinuousMap.fst.comp (E : C(S, Circle × Circle))),
        hq (ContinuousMap.snd.comp (E : C(S, Circle × Circle)))]
    · rw [← mul_apply_eq_vecMul, ← loopMatrix_comp]
      ext j
      set g : C(Circle, Circle × Circle) := ![loopFst, loopSnd] j
      have h3 : g = (E : C(S, Circle × Circle)).comp ((E.symm : C(Circle × Circle, S)).comp g) :=
        ContinuousMap.ext fun z => (E.apply_symm_apply (g z)).symm
      show loopClass (f.comp ((ψ : C(Circle × Circle, Circle × Circle)).comp g)) 0 =
        loopClass (f.comp g) 0
      rw [h3, hψE, hf, hf, hc]
    · rw [show loopMatrix f 0 ⬝ᵥ loopClass ((E : C(S, Circle × Circle)).comp q) =
        loopClass (f.comp ((E : C(S, Circle × Circle)).comp q)) 0 by rw [loopClass_comp]; rfl, hf]
      exact h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    ((isotopicThrough_one h1).transfer E (f := φ) fun x => by simp [ψ])
  refine ⟨F, h0, h1, fun t => ?_⟩
  obtain ⟨k, -, hk⟩ := hF t
  rw [show (fun p => F (t, p)) = k from funext fun p => (hk p).symm]
  exact k.bijective

end FurtherProofs.InstantonKnot
