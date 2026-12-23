import Canon.Lemmas.FloerTheory.SurgeryChain.RationalSphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorKnot
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Kirby.SurgeryExistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.SurgeryChain.KnotStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.KnotCount
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.StableInduction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.SurgeryUnique

/-!
# Counts that are the order of the first homology

Let a count of closed oriented 3-manifolds be invariant, one on the 3-sphere, subadditive in
surgery triangles, blind to the orientation, and under a positive surgery on a Seifert framed tube
at least multiply by the coefficient.  Beside a framed link with non-singular linking matrix there
is a knot whose linking numbers are a combination of the columns; it is null-homologous in the
surgery on the link, so its surgeries multiply the count and the determinant by the same number.
By the induction on symmetric matrices the count of every surgery on a framed link of the 3-sphere
is the absolute value of the determinant, which is the order of the first homology.

## Main results

* `FurtherProofs.DInvariant.SurgeryCounts.count_eq_firstHomologyOrder`
-/

open scoped Manifold ContDiff

open Set Metric Matrix Manifold3 FurtherProofs.DInvariant.Manifold3 Knot
  FurtherProofs.DInvariant.Knot FloerTheory FurtherProofs.DInvariant.FloerTheory
  FurtherProofs.DInvariant.FloerTheory.InfinityLarge FurtherProofs.DInvariant.FloerTheory.UpperBound

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryCounts

open FurtherProofs.DInvariant

section Presentation

variable {m : ℕ}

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

/-- The tube about some of the components is zero-framed too. -/
theorem isZeroFramed_sublink {k : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Tube K}
    (hT : T.IsZeroFramed) (e : Fin k ↪ Fin m) : (T.sublink e).IsZeroFramed := by
  rw [Tube.isZeroFramed_iff_corePair]
  intro i
  rw [Tube.corePair_sublink]
  exact (T.isZeroFramed_iff_corePair).1 hT _

/-- The linking matrix is bordered by the linking numbers of the last component. -/
theorem linkingMatrix_snoc (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    (f : Fin m → ℤ) (a : ℤ) :
    K.linkingMatrix (Fin.snoc f a) = bordered ((K.sublink Fin.castSuccEmb).linkingMatrix f)
      (fun i => K.sphereLinkingNumber (Fin.last m) i.castSucc) a := by
  have hsymm := K.linkingMatrix_isSymm (Fin.snoc f a)
  ext p q
  induction p using Fin.lastCases with
  | last =>
    induction q using Fin.lastCases with
    | last => simp [Link.linkingMatrix_apply_self]
    | cast q =>
      rw [Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_ne_last q).symm, bordered_last_castSucc]
  | cast p =>
    induction q using Fin.lastCases with
    | last =>
      rw [← hsymm.apply, Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_ne_last p).symm,
        bordered_castSucc_last]
    | cast q =>
      rw [bordered_castSucc_castSucc]
      rcases eq_or_ne p q with rfl | h
      · simp [Link.linkingMatrix_apply_self]
      · rw [Link.linkingMatrix_apply_of_ne _ _ h,
          Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_injective m |>.ne h),
          Link.sphereLinkingNumber_sublink]
        rfl

/-- Surgeries on zero-framed tubes about one link with the same coefficients are diffeomorphic. -/
theorem exists_diffeomorph_of_isZeroFramed {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (hK : K = L.toSphere)
    (hK' : K' = L.toSphere) {U : Tube K} (hU : U.IsZeroFramed) {T : Tube K'} (hT : T.IsZeroFramed)
    {f : Fin m → ℤ} {M N : BordismB.ClosedOrientedManifold 3}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U f (fun _ => 1) M.orientation)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation) :
    ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ := by
  subst hK hK'
  exact diffeomorphic_of_isSurgery
    (SlopeFillings.isSurgery_toSphere_of_eq_one hM hU fun _ => rfl)
    (SlopeFillings.isSurgery_toSphere_of_eq_one hN hT fun _ => rfl)

/-- A link of space extends by one knot with prescribed linking numbers: the knot can be taken
outside thin solid tori about the link. -/
theorem exists_knot_linkingVector (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (v : Fin m → ℤ) :
    ∃ J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1),
      J.toSphere.sublink Fin.castSuccEmb = L.toSphere ∧
      ∀ i, J.toSphere.sphereLinkingNumber (Fin.last m) i.castSucc = v i := by
  obtain ⟨T, -⟩ := Tube.exists_closedTube_subset L isOpen_univ (subset_univ _)
  obtain ⟨l, -, hl, hlk⟩ := CGP.ExteriorCharge.exists_knot_linking (C := L.sublink
    (⟨Fin.elim0, fun a => a.elim0⟩ : Fin 0 ↪ Fin m)) T (R := 1 / 2) (R' := 1) (by norm_num)
    (by norm_num) (fun _ _ c => c.elim0) v
  refine ⟨L.append l fun i j s t e => hl i (s, 0) t (by simp)
    ((T.core i s).trans (Fin.fin_one_eq_zero j ▸ e)), Link.ext fun i t => ?_, fun i => ?_⟩
  · rw [Link.sublink_apply, Link.toSphere_apply, Link.toSphere_apply]
    exact congrArg _ (Link.append_castAdd _ _ _ i t)
  rw [Link.sphereLinkingNumber_toSphere, Link.linkingNumber, if_neg (Fin.castSucc_ne_last i).symm,
    ← hlk i]
  congr 1 <;> funext t
  exacts [Link.append_natAdd _ _ _ 0 t, Link.append_castAdd _ _ _ i t]

end Presentation

/-- The combination `-p` of the columns and the last one. -/
theorem bordered_mulVec_neg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} (p : Fin m → ℤ) :
    bordered A (A *ᵥ p) 0 *ᵥ Fin.snoc (fun i => -p i) 1 =
      Pi.single (Fin.last m) (-(p ⬝ᵥ A *ᵥ p)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
  | cast i =>
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

variable (n : BordismB.ClosedOrientedManifold 3 → ℤ)

/-- The surgeries on the framed links with the linking matrix have as count the absolute value of
its determinant. -/
def HasDetCount (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∀ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Tube K) (f : Fin m → ℤ)
    (N : BordismB.ClosedOrientedManifold 3), K = L.toSphere → T.IsZeroFramed →
    K.linkingMatrix f = A →
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T f (fun _ => 1) N.orientation →
    n N = A.det.natAbs

variable {n}

/-- The order of the components does not matter. -/
theorem HasDetCount.submatrix {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} (h : HasDetCount n m A)
    (σ : Equiv.Perm (Fin m)) : HasDetCount n m (A.submatrix σ σ) := by
  intro L K T f N hK hT hf hN
  rw [det_submatrix_equiv_self]
  have hU := isZeroFramed_sublink hT σ.symm.toEmbedding
  refine h (L.sublink σ.symm.toEmbedding) _ (T.sublink σ.symm.toEmbedding) (f ∘ σ.symm) N
    (hK ▸ rfl) hU ?_ (SurgeryChain.isOrientedDehnSurgery_sublink_perm hN σ.symm)
  rw [← surgeryRelationMatrix_eq_linkingMatrix hU]
  refine (SurgeryChain.surgeryRelationMatrix_sublink T σ.symm.toEmbedding f).trans ?_
  rw [surgeryRelationMatrix_eq_linkingMatrix hT, hf]
  ext i j
  simp

variable
  (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
    (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
    n M = n N)
  (hsphere : n { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                 orientation := Manifold.sphereOrientation 3 } = 1)
  (hneg : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
    n { carrier := M.carrier, orientation := -M.orientation } = n M)
  (hlarge : ∀ (Y N : BordismB.ClosedOrientedManifold 3) (K : Link (𝓡 3) Y.carrier 1)
    (T : Tube K) (u : C(↥K.complement, Circle)) (c : ℕ),
    IsRationalHomologySphere (𝓡 3) Y.carrier → T.PreservesOrientation Y.orientation →
    IsSeifertMap T u → 0 < c →
    IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
    (c : ℤ) * n Y ≤ n N)
  (htri : ∀ (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Link (𝓡 3) Y.carrier 1)
    (T : Tube K) (a : ℤ), IsRationalHomologySphere (𝓡 3) Y.carrier →
    IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
    IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
    IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
    n N' ≤ n Y + n N)

include hdiffeo

include hsphere in
/-- The 3-sphere is the surgery on the empty link. -/
theorem hasDetCount_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : HasDetCount n 0 A := by
  intro L K T f N _ _ _ hN
  have h₀ := isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) T hN.2.1
  rw [Subsingleton.elim f fun _ => 1,
    Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at hN
  rw [Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at h₀
  rw [← hdiffeo { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                  orientation := Manifold.sphereOrientation 3 } N (h₀.exists_diffeomorph hN),
    hsphere, det_fin_zero]
  rfl

include hneg hlarge htri

/-- A further component whose linking numbers are a combination of the columns multiplies the
count. -/
theorem count_snoc {m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    {U : Tube K} (hU : U.IsZeroFramed) {f : Fin m → ℤ} {A : Matrix (Fin m) (Fin m) ℤ}
    (hA : (K.sublink Fin.castSuccEmb).linkingMatrix f = A) (hdet : A.det ≠ 0) {p : Fin m → ℤ}
    (hp : (fun i => K.sphereLinkingNumber (Fin.last m) (Fin.castSucc i)) = A *ᵥ p) {c : ℤ}
    (hc : c ≠ 0) {M N : BordismB.ClosedOrientedManifold 3}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (U.sublink Fin.castSuccEmb) f
      (fun _ => 1) M.orientation)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U
      (Fin.snoc f (p ⬝ᵥ A *ᵥ p + c)) (fun _ => 1) N.orientation) :
    n N = c.natAbs * n M := by
  have hMq := (SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hM).2 (by
    rwa [surgeryRelationMatrix_eq_linkingMatrix (isZeroFramed_sublink hU _), hA])
  obtain ⟨J, V, u, hV, hu, hW⟩ := MeridianDescent.exists_isSeifertMap (T := U) hN.2.1 hM
    (fun i => -p i) (c := -(p ⬝ᵥ A *ᵥ p)) (by
      rw [surgeryRelationMatrix_eq_linkingMatrix hU, linkingMatrix_snoc, hA, hp]
      exact bordered_mulVec_neg p)
  obtain ⟨W, hW, φ, hφ⟩ := hW _ N hN
  rw [add_neg_cancel_comm] at hW
  rw [← hdiffeo W N ⟨φ, hφ⟩]
  exact count_eq_natAbs_mul n hneg hlarge htri hMq hu hc hW

/-- **Bordering by a combination of the columns.** -/
theorem hasDetCount_iff_bordered {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} (hdet : A.det ≠ 0)
    (p : Fin m → ℤ) {c : ℤ} (hc : c ≠ 0) :
    HasDetCount n m A ↔ HasDetCount n (m + 1) (bordered A (A *ᵥ p) (p ⬝ᵥ A *ᵥ p + c)) := by
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  constructor
  · intro h L K U f N hK hU hf hN
    obtain ⟨f, a, rfl⟩ : ∃ (f' : Fin m → ℤ) (a : ℤ), f = Fin.snoc f' a :=
      ⟨Fin.init f, f (Fin.last m), (Fin.snoc_init_self f).symm⟩
    rw [linkingMatrix_snoc] at hf
    have hA : (K.sublink Fin.castSuccEmb).linkingMatrix f = A := Matrix.ext fun i j => by
      simpa using congrFun (congrFun hf i.castSucc) j.castSucc
    have hp : (fun i => K.sphereLinkingNumber (Fin.last m) (Fin.castSucc i)) = A *ᵥ p :=
      funext fun i => by simpa using congrFun (congrFun hf (Fin.last m)) i.castSucc
    obtain rfl : a = p ⬝ᵥ A *ᵥ p + c := by
      simpa using congrFun (congrFun hf (Fin.last m)) (Fin.last m)
    obtain ⟨M, hM⟩ := exists_closed_isOrientedDehnSurgery S (U.sublink Fin.castSuccEmb)
      (fun j => hN.2.1 _) (p := f) (q := fun _ => 1) fun _ => isCoprime_one_right
    rw [det_bordered_mulVec, Int.natAbs_mul, Nat.cast_mul,
      ← h (L.sublink Fin.castSuccEmb) _ _ f M (hK ▸ rfl) (isZeroFramed_sublink hU _) hA hM]
    exact count_snoc hdiffeo hneg hlarge htri hU hA hdet hp hc hM hN
  · intro h L K T f N hK hT hA hN
    obtain ⟨J, hJ, hlk⟩ := exists_knot_linkingVector L (A *ᵥ p)
    obtain ⟨U, hU, hUo, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere J.toSphere
      isOpen_univ (subset_univ _)
    obtain ⟨M, hM⟩ := exists_closed_isOrientedDehnSurgery S (U.sublink Fin.castSuccEmb)
      (fun j => hUo _) (p := f) (q := fun _ => 1) fun _ => isCoprime_one_right
    obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery S U hUo
      (p := Fin.snoc f (p ⬝ᵥ A *ᵥ p + c)) (q := fun _ => 1) fun _ => isCoprime_one_right
    have hA' : (J.toSphere.sublink Fin.castSuccEmb).linkingMatrix f = A := by rw [hJ, ← hK, hA]
    have h₁ := h J _ U _ N' rfl hU (by rw [linkingMatrix_snoc, hA', funext hlk]) hN'
    rw [det_bordered_mulVec, Int.natAbs_mul, Nat.cast_mul,
      count_snoc hdiffeo hneg hlarge htri hU hA' hdet (funext hlk) hc hM hN'] at h₁
    rw [← hdiffeo M N (exists_diffeomorph_of_isZeroFramed hJ hK (isZeroFramed_sublink hU _) hT
      hM hN)]
    exact mul_left_cancel₀ (by simpa using hc) h₁

include hsphere

/-- **A count is the order of the first homology.** -/
theorem count_eq_firstHomologyOrder {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) : n M = firstHomologyOrder M.carrier := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hM.2.2.2.2.1
  obtain ⟨m, ⟨L, f⟩, hL⟩ := Aarhus.exists_isSurgery M
  obtain ⟨T, hT, hTo, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere L.toSphere
    isOpen_univ (subset_univ _)
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hTo (p := f)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨φ, hφ⟩ := diffeomorphic_of_isSurgery
    (SlopeFillings.isSurgery_toSphere_of_eq_one hN hT fun _ => rfl) hL
  have hdet := (SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hN).1
    ((isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).2 hM)
  have := hN.pathConnectedSpace
  have ho : firstHomologyOrder N.carrier = firstHomologyOrder M.carrier :=
    Nat.card_congr ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of N.carrier)
        (Y := TopCat.of M.carrier) φ.toHomeomorph)).toLinearEquiv.toEquiv)
  rw [← hdiffeo N M ⟨φ, hφ⟩, ← ho, hN.firstHomologyOrder_eq_natAbs_det]
  rw [surgeryRelationMatrix_eq_linkingMatrix hT] at hdet ⊢
  exact forall_of_orthogonal (R := HasDetCount n) (fun _ _ σ h => h.submatrix σ)
    (fun _ _ p _ _ hdet hc => hasDetCount_iff_bordered hdiffeo hneg hlarge htri hdet p hc)
    (hasDetCount_zero hdiffeo hsphere) (L.toSphere.linkingMatrix_isSymm f) hdet L _ T f N rfl hT
    rfl hN

end FurtherProofs.DInvariant.SurgeryCounts
