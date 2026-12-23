/-
A count is at most the order of the first homology, by descent on linking matrices.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorKnot
import Canon.Bridge.Proofs.Export.Surgery.SplitPresentation
import Canon.Bridge.Proofs.Kirby.SurgeryExistence
import Canon.Lemmas.FloerTheory.SlopeFillings.Coefficients
import Canon.Lemmas.FloerTheory.SlopeFillings.CoreSlopes
import Canon.Lemmas.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.FloerTheory.SurgeryChain.RationalSphere
import Canon.Lemmas.FloerTheory.UpperBound.Bordered
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# An upper bound from surgery triangles

Let a count of closed oriented 3-manifolds be invariant and subadditive in surgery triangles of
rational homology spheres, be at most one on those with trivial first homology, and at least
double under surgery with coefficient `2` on a component that links no other.  Every rational
homology sphere is the surgery on a framed link with non-singular linking matrix, and beside the
link there is a knot with any linking numbers, so bordered matrices are realised and the induction
on them bounds the count by the order of the first homology.

## Main results

* `FloerTheory.UpperBound.count_le_firstHomologyOrder`
-/

open scoped Manifold ContDiff
open Set Metric Manifold3 Knot

noncomputable section

namespace FloerTheory.UpperBound

section Presentation

variable {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The relation matrix of a zero-framed tube is the linking matrix with the coefficients. -/
theorem surgeryRelationMatrix_eq_linkingMatrix
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Tube K}
    (hT : T.IsZeroFramed) (f : Fin m → ℤ) :
    surgeryRelationMatrix T f (fun _ => 1) = K.linkingMatrix f := by
  ext a b
  rw [surgeryRelationMatrix_apply]
  rcases eq_or_ne a b with rfl | h
  · rw [if_pos rfl, Link.linkingMatrix_apply_self, Link.linkingMatrix_apply_self,
      (T.isZeroFramed_iff_corePair).1 hT a]
    simp
  · rw [if_neg h, Link.linkingMatrix_apply_of_ne _ _ h, Link.linkingMatrix_apply_of_ne _ _ h]
    simp

/-- Surgeries on zero-framed tubes about one link with the same coefficients are diffeomorphic. -/
theorem exists_diffeomorph_of_isZeroFramed
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (hK : K = L.toSphere)
    {U : Tube K} (hU : U.IsZeroFramed) {T : Tube L.toSphere} (hT : T.IsZeroFramed)
    {f f' : Fin m → ℤ} (hf : f = f') {M N : BordismB.ClosedOrientedManifold 3}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U f (fun _ => 1) M.orientation)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f' (fun _ => 1) N.orientation) :
    ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ := by
  subst hK hf
  exact Export.diffeomorphic_of_isSurgery
    (SlopeFillings.isSurgery_toSphere_of_eq_one hM hU fun _ => rfl)
    (SlopeFillings.isSurgery_toSphere_of_eq_one hN hT fun _ => rfl)

variable (L) in
/-- A link of space extends by one knot with prescribed linking numbers: the knot can be taken
outside thin solid tori about the link. -/
theorem exists_knot_linkingVector (v : Fin m → ℤ) :
    ∃ J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1), (∀ i t, J i.castSucc t = L i t) ∧
      ∀ i, J.toSphere.sphereLinkingNumber (Fin.last m) i.castSucc = v i := by
  obtain ⟨T, -⟩ := Tube.exists_closedTube_subset L isOpen_univ (subset_univ _)
  obtain ⟨l, -, hl, hlk⟩ := CGP.ExteriorCharge.exists_knot_linking (C := L.sublink
    (⟨Fin.elim0, fun a => a.elim0⟩ : Fin 0 ↪ Fin m)) T (R := 1 / 2) (R' := 1) (by norm_num)
    (by norm_num) (fun _ _ c => c.elim0) v
  refine ⟨L.append l fun i j s t e => hl i (s, 0) t (by simp)
    ((T.core i s).trans (Fin.fin_one_eq_zero j ▸ e)), fun i t => Link.append_castAdd _ _ _ i t,
    fun i => ?_⟩
  rw [Link.sphereLinkingNumber_toSphere, Link.linkingNumber, if_neg (Fin.castSucc_ne_last i).symm,
    ← hlk i]
  congr 1 <;> funext t
  exacts [Link.append_natAdd _ _ _ 0 t, Link.append_castAdd _ _ _ i t]

/-- **Realising a bordered matrix.**  Beside a framed link is a knot with which it realises the
linking matrix bordered by any vector and number; forgetting the knot gives the same manifold. -/
theorem exists_bordered_presentation {T : Tube L.toSphere} (hT : T.IsZeroFramed) (f : Fin m → ℤ)
    (v : Fin m → ℤ) :
    ∃ (J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)) (U : Tube J.toSphere),
      U.IsZeroFramed ∧ U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i, J.toSphere.sphereLinkingNumber (Fin.last m) i.castSucc = v i) ∧
      (∀ a, surgeryRelationMatrix U (Fin.snoc f a) (fun _ => 1) =
        bordered (surgeryRelationMatrix T f (fun _ => 1)) v a) ∧
      ∀ (a : ℤ) (e : Fin m ↪ Fin (m + 1)) (M N : BordismB.ClosedOrientedManifold 3),
        (∀ i, e i = i.castSucc) →
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (U.sublink e) (Fin.snoc f a ∘ e)
          (fun _ => 1) M.orientation →
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation →
        ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ := by
  obtain ⟨J, hJ, hlk⟩ := exists_knot_linkingVector L v
  obtain ⟨U, hU, hUo, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere J.toSphere
    isOpen_univ (subset_univ _)
  have hsub : ∀ e : Fin m ↪ Fin (m + 1), (∀ i, e i = i.castSucc) →
      J.toSphere.sublink e = L.toSphere := fun e he =>
    Link.ext fun b t => by
      rw [Link.sublink_apply, Link.toSphere_apply, Link.toSphere_apply, he, hJ]
  refine ⟨J, U, hU, hUo, hlk, fun a => ?_, fun a e M N he hM hN => ?_⟩
  · rw [surgeryRelationMatrix_eq_linkingMatrix hU, surgeryRelationMatrix_eq_linkingMatrix hT,
      ← hsub Fin.castSuccEmb fun _ => rfl]
    have hsymm := J.toSphere.linkingMatrix_isSymm (Fin.snoc f a)
    ext p q
    induction p using Fin.lastCases with
    | last =>
      induction q using Fin.lastCases with
      | last => simp [Link.linkingMatrix_apply_self]
      | cast q =>
        rw [Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_ne_last q).symm, hlk,
          bordered_last_castSucc]
    | cast p =>
      induction q using Fin.lastCases with
      | last =>
        rw [← hsymm.apply, Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_ne_last p).symm, hlk,
          bordered_castSucc_last]
      | cast q =>
        rw [bordered_castSucc_castSucc]
        rcases eq_or_ne p q with rfl | h
        · simp [Link.linkingMatrix_apply_self]
        · rw [Link.linkingMatrix_apply_of_ne _ _ h,
            Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_injective m |>.ne h),
            Link.sphereLinkingNumber_sublink]
          rfl
  · refine exists_diffeomorph_of_isZeroFramed (hsub e he) ?_ hT ?_ hM hN
    · rw [Tube.isZeroFramed_iff_corePair]
      intro i
      rw [Tube.corePair_sublink]
      exact (U.isZeroFramed_iff_corePair).1 hU (e i)
    · funext i
      simp [he]

end Presentation

variable (n : BordismB.ClosedOrientedManifold 3 → ℤ)

/-- **The upper bound.** -/
theorem count_le_firstHomologyOrder
    (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
      n M = n N)
    (htri : ∀ (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Link (𝓡 3) Y.carrier 1)
      (T : Tube K) (a : ℤ), IsRationalHomologySphere (𝓡 3) Y.carrier →
      IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
      n N' ≤ n Y + n N)
    (hone : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      firstHomologyOrder M.carrier = 1 → n M ≤ 1)
    (htwo : ∀ (m : ℕ) (J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
      (T : Tube J.toSphere) (f : Fin (m + 1) → ℤ) (M N : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed → (∀ i, J.toSphere.sphereLinkingNumber (Fin.last m) (Fin.castSucc i) = 0) →
      f (Fin.last m) = 2 →
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.sublink Fin.castSuccEmb)
        (f ∘ Fin.castSuccEmb) (fun _ => 1) M.orientation →
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
      2 * n M ≤ n N)
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    n M ≤ firstHomologyOrder M.carrier := by
  let sphereThree : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let R : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℤ → Prop := fun m A =>
    ∀ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : Tube L.toSphere) (f : Fin m → ℤ)
      (N : BordismB.ClosedOrientedManifold 3), T.IsZeroFramed →
      A = surgeryRelationMatrix T f (fun _ => 1) →
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation →
      n N ≤ A.det.natAbs
  have hR : ∀ m (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → A.det ≠ 0 → R m A := by
    intro m A hA hdet
    refine forall_of_bordered (R := R) ?_ ?_ ?_ hA hdet
    · intro m A _ h1 L T f N _ hAT hN
      have hq := (SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hN).2
        (by rw [← hAT]; omega)
      have := hq.2.2.2.2.1
      have := hN.pathConnectedSpace
      have ho := hN.firstHomologyOrder_eq_natAbs_det
      rw [← hAT, h1] at ho
      rw [h1]
      exact hone N hq ho
    · intro m A v a _ h0 ha ha' hsum hRa hRa' L T f N hT hAT hN
      obtain ⟨J, U, hU, hUo, -, hmat, hsub⟩ := exists_bordered_presentation hT f v
      rw [← hAT] at hmat
      obtain ⟨e, M', K, V, he, hM', hV⟩ := SurgeryChain.exists_knot_surgery sphereThree U hUo
        (Fin.snoc f a) (Fin.last m)
      replace he : ∀ i, e i = i.castSucc := fun i => (he i).trans (Fin.succAbove_last_apply i)
      obtain ⟨φ, hφ⟩ := hsub a e M' N he hM' hN
      have hNq := (SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hN).2 (by rwa [← hAT])
      have hM'q := (isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).2 hNq
      have side : ∀ b, (bordered A v b).det ≠ 0 → R (m + 1) (bordered A v b) →
          ∃ W : BordismB.ClosedOrientedManifold 3,
            IsOrientedDehnSurgery M'.orientation V (fun _ => b) (fun _ => 1) W.orientation ∧
            IsRationalHomologySphere (𝓡 3) W.carrier ∧
            n W ≤ (bordered A v b).det.natAbs := by
        intro b hb hRb
        obtain ⟨P, hP⟩ := exists_closed_isOrientedDehnSurgery sphereThree U hUo
          (p := Fin.snoc f b) (q := fun _ => 1) fun _ => isCoprime_one_right
        obtain ⟨W, hW, ψ, hψ⟩ := hV b P (by rwa [Fin.update_snoc_last])
        refine ⟨W, hW, (isRationalHomologySphere_iff_of_homeomorph ψ.toHomeomorph).2
          ((SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hP).2 (by rwa [hmat b])), ?_⟩
        rw [hdiffeo W P ⟨ψ, hψ⟩]
        exact hRb J U _ P hU (hmat b).symm hP
      obtain ⟨W, hW, hWq, hWn⟩ := side a ha hRa
      obtain ⟨W', hW', hWq', hWn'⟩ := side (a + 1) ha' hRa'
      obtain ⟨K', U', c, -, hc⟩ := SlopeFillings.exists_coreTube_adjacent hW
        (g₁ := -(a + 1)) (g₂ := -1) (by ring)
      have hmid := htri W W' M' K' U' c hWq hWq' hM'q
        (by
          have := (hc 0 W'.orientation).2 (by
            simpa using (SlopeFillings.isOrientedDehnSurgery_neg_iff (a + 1) 1).2 hW')
          simpa using this)
        ((hc 1 M'.orientation).2 (by
          simpa using (SlopeFillings.isOrientedDehnSurgery_neg_iff 1 0).2
            (isOrientedDehnSurgery_one_zero M'.orientation V hW.2.1)))
      rw [← hdiffeo M' N ⟨φ, hφ⟩, ← hsum, Nat.cast_add]
      linarith
    · intro m A _ h0 hR2 L T f N hT hAT hN
      obtain ⟨J, U, hU, hUo, hlk, hmat, hsub⟩ := exists_bordered_presentation hT f 0
      rw [← hAT] at hmat
      obtain ⟨M', hM'⟩ := exists_closed_isOrientedDehnSurgery sphereThree
        (U.sublink Fin.castSuccEmb) (fun j => hUo _)
        (p := Fin.snoc f 2 ∘ Fin.castSuccEmb) (q := fun _ => 1) fun _ => isCoprime_one_right
      obtain ⟨φ, hφ⟩ := hsub 2 _ M' N (fun _ => rfl) hM' hN
      obtain ⟨P, hP⟩ := exists_closed_isOrientedDehnSurgery sphereThree U hUo
        (p := Fin.snoc f 2) (q := fun _ => 1) fun _ => isCoprime_one_right
      have hd : (bordered A 0 2).det = A.det * 2 := by
        rw [det_bordered h0]
        simp
      have hPn := hR2 J U _ P hU (hmat 2).symm hP
      have hNq := (SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hN).2 (by rwa [← hAT])
      have h2 := htwo m J U _ M' P hU hlk (Fin.snoc_last _ _) hM' hP
        ((isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).2 hNq)
        ((SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hP).2
          (by rw [hmat 2, hd]; exact mul_ne_zero h0 two_ne_zero))
      rw [hd, Int.natAbs_mul] at hPn
      rw [← hdiffeo M' N ⟨φ, hφ⟩]
      simp only [Int.reduceAbs, Nat.cast_mul, Nat.cast_ofNat] at hPn
      linarith
  have := hM.2.2.2.2.1
  obtain ⟨m, ⟨L, f⟩, hL⟩ := Aarhus.exists_isSurgery M
  obtain ⟨T, hT, hTo, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere L.toSphere
    isOpen_univ (subset_univ _)
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery sphereThree T hTo (p := f)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨φ, hφ⟩ := Export.diffeomorphic_of_isSurgery
    (SlopeFillings.isSurgery_toSphere_of_eq_one hN hT fun _ => rfl) hL
  have hdet := (SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hN).1
    ((isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).2 hM)
  have hsymm : (surgeryRelationMatrix T f fun _ => 1).IsSymm := by
    rw [surgeryRelationMatrix_eq_linkingMatrix hT]
    exact L.toSphere.linkingMatrix_isSymm f
  have hle := hR _ _ hsymm hdet L T f N hT rfl hN
  have := hN.pathConnectedSpace
  have ho : firstHomologyOrder N.carrier = firstHomologyOrder M.carrier :=
    Nat.card_congr ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of N.carrier)
        (Y := TopCat.of M.carrier) φ.toHomeomorph)).toLinearEquiv.toEquiv)
  rw [← hdiffeo N M ⟨φ, hφ⟩, ← ho, hN.firstHomologyOrder_eq_natAbs_det]
  exact hle

end FloerTheory.UpperBound

end
