/-
The subdivided tetrahedra of an ideal triangulation as a cycle of decorated tetrahedra.
-/
import Canon.Lemmas.ExtendedBloch.AdmissibleVertexMap
import Canon.Lemmas.FurtherNotions.UnorderedGluing.DecoratedCycle
import Canon.Lemmas.FurtherNotions.UnorderedGluing.FlagCells
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# The cycle of the flags

The numbers of the vertices of two tetrahedra of an ideal triangulation need not agree on a common
face, so the tetrahedra form no cycle of singular simplices. Those of the barycentric subdivision
do, and vectors over generic points of the sphere at their corners, equivariant under the group,
decorate them.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.exists_generic_vectors`: equivariant vectors.
* `FurtherNotions.UnorderedGluing.flagPair`: the sides in common.
-/

noncomputable section

open Set Topology TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping Hyperbolic
open Hyperbolic.CompleteStructure SingularSubdivision CuspChains DecoratedSimplex
open scoped MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

/-- Principal decorations are carried to each other on sides whose vertices are. -/
theorem smul_face_ofVertices {V V' : Fin 4 → SignedVec} (hV : ∀ i j, i ≠ j → areaSq (V i) (V j) ≠ 0)
    (hV' : ∀ i j, i ≠ j → areaSq (V' i) (V' j) ≠ 0) {A : SL(2, ℂ)} {i i' : Fin 4}
    (h : ∀ n : Fin 3, A • V (i.succAbove n) = V' (i'.succAbove n)) :
    A • (Simplex.ofVertices V hV).face i = (Simplex.ofVertices V' hV').face i' := by
  refine Simplex.ext (funext h) fun n n' hn => ?_
  have e : areaSq (V' (i'.succAbove n)) (V' (i'.succAbove n')) =
      areaSq (V (i.succAbove n)) (V (i.succAbove n')) := by rw [← h, ← h, areaSq_smul]
  simp only [Simplex.smul_len, Simplex.face_len, Simplex.ofVertices,
    if_neg (fun h => hn (Fin.succAbove_right_injective h)), e]

/-- **Equivariant vectors in general position**: they extend given ones over the parabolic fixed
points, and the vectors at finitely many pairs of different points are independent. -/
theorem exists_generic_vectors {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
    {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b)
    {v : S.Cusp → SignedVec}
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) :
    letI := cuspAction hΓ
    ∀ F : Set ((h.ballSystem hΓ).Hat × (h.ballSystem hΓ).Hat), F.Finite → (∀ e ∈ F, e.1 ≠ e.2) →
    ∃ u : (h.ballSystem hΓ).Hat → SignedVec,
      (∀ (γ : S.Γ) x, u (γ • x) = (lift hΓ).toFun γ • u x) ∧
      (∀ p, u ((h.ballSystem hΓ).ideal p) = v p) ∧ ∀ e ∈ F, areaSq (u e.1) (u e.2) ≠ 0 := by
  let _ := cuspAction hΓ
  intro F hF hne
  let _ : MulAction S.Γ SignedVec := (lift hΓ).compAction neg_one_smul_signedVec
  have hfree : ∀ (γ : S.Γ) (x : Hyperbolic.UpperHalfSpace), γ • x = x → γ = 1 := fun γ x hx =>
    Subtype.ext (S.free γ.1 γ.2 x hx)
  obtain ⟨ψ, hψ, hψp, hψF⟩ := (h.ballSystem hΓ).exists_admissible_map (lift hΓ) hfree
    (fun γ hγ => Subtype.ext ((moebius_lift hΓ γ).symm.trans ((moebius_eq_one_iff _).2 hγ)))
    (fun p => p.1) (fun γ p => rfl) Subtype.val_injective hF hne
  obtain ⟨u, hu, hux⟩ := EquivariantChain.exists_equivariant_section (G := S.Γ)
    (fun (x : (h.ballSystem hΓ).Hat) (y : SignedVec) =>
      y.point = ψ x ∧ ∀ p, x = (h.ballSystem hΓ).ideal p → y = v p)
    (fun γ x y hy => ⟨by
      show ((lift hΓ).toFun γ • y).point = _
      rw [SignedVec.point_smul, hy.1, hψ], fun p hp => by
      rw [hy.2 (γ⁻¹ • p) ((eq_inv_smul_iff.2 hp).trans rfl)]
      exact (hv γ (γ⁻¹ • p)).symm.trans (congrArg v (smul_inv_smul γ p))⟩)
    (fun x => by
      rcases x with y | p
      · exact ⟨.mk (PreBloch.coord (ψ ((h.ballSystem hΓ).incl y))) (coord_ne_zero _),
          ⟨(SignedVec.point_mk _ _).trans (pointOf_coord _),
            fun q hq => (Sum.inl_ne_inr hq).elim⟩,
          fun γ hγ => by rw [hfree γ y (Sum.inl_injective hγ), one_smul]⟩
      · exact ⟨v p, ⟨(hvp p).trans (hψp p).symm, fun q hq => congrArg v (Sum.inr_injective hq)⟩,
          fun γ hγ => (hv γ p).symm.trans (congrArg v (Sum.inr_injective hγ))⟩)
  exact ⟨u, fun γ x => hu γ x, fun p => (hux _).2 p rfl, fun e he => SignedVec.areaSq_ne_zero (by
    rw [(hux _).1, (hux _).1]
    exact hψF e he)⟩

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}

/-- The side opposite to the first corner is glued to one of the neighbouring tetrahedron, the other
sides are common to two tetrahedra of the subdivision. -/
def flagPair (T : GluedTetrahedra N) (f : (T.Tet × Equiv.Perm (Fin 4)) × Fin 4) :
    (T.Tet × Equiv.Perm (Fin 4)) × Fin 4 :=
  (Fin.cases (motive := fun _ => T.Tet × Equiv.Perm (Fin 4))
    ((T.neighbourSide f.1.1 (f.1.2 0)).1, T.gluingPerm f.1.1 (f.1.2 0) * f.1.2)
    (fun j => (f.1.1, f.1.2 * Equiv.swap j.castSucc j.succ)) f.2, f.2)

/-- The pairing of the sides is an involution. -/
theorem flagPair_flagPair (f : (T.Tet × Equiv.Perm (Fin 4)) × Fin 4) :
    flagPair T (flagPair T f) = f := by
  obtain ⟨⟨t, π⟩, k⟩ := f
  induction k using Fin.cases with
  | zero =>
    have h := T.neighbourSide_neighbourSide t (π 0)
    have h' := T.gluingPerm_neighbourSide t (π 0)
    simp only [flagPair, Fin.cases_zero, Equiv.Perm.mul_apply, gluingPerm_apply_self, h, h']
    rw [← mul_assoc, show (T.gluingPerm t (π 0)).symm * T.gluingPerm t (π 0) = 1 from
      inv_mul_cancel _, one_mul]
  | succ j => simp [flagPair, mul_assoc]

/-- The pairing reverses the signs of the sides. -/
theorem sign_flagPair (hT : T.IsOrientedIdeal) (f : (T.Tet × Equiv.Perm (Fin 4)) × Fin 4) :
    (Equiv.Perm.sign (flagPair T f).1.2 : ℤ) * (-1) ^ ((flagPair T f).2 : ℕ) =
      -((Equiv.Perm.sign f.1.2 : ℤ) * (-1) ^ (f.2 : ℕ)) := by
  obtain ⟨⟨t, π⟩, k⟩ := f
  induction k using Fin.cases with
  | zero => simp [flagPair, hT.sign_gluingPerm]
  | succ j => simp [flagPair, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := j)).ne]

/-- The coordinate of a side is zero. -/
theorem face_apply_self (i : Fin 4) (x : Splx 2) : SingularSubdivision.face 2 i x i = 0 := by
  by_contra h0
  obtain ⟨j, -, hj⟩ := (stdSimplex.support_map i.succAbove x).le h0
  exact Fin.succAbove_ne i j hj

variable {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b} {p : T.Tet → Fin 4 → S.Cusp}
  {L : letI := cuspAction hΓ; T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)}

/-- The sides of the subdivided lifts are glued by the group. -/
theorem IsCompleted.exists_smul_flag (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q)
    (hp : ∀ t a, (p t a).1 = q t a) (f : (T.Tet × Equiv.Perm (Fin 4)) × Fin 4) :
    letI := cuspAction hΓ
    ∃ γ : S.Γ, γ • ((L f.1.1).comp (flagCell f.1.2)).comp (SingularSubdivision.face 2 f.2) =
      ((L (flagPair T f).1.1).comp (flagCell (flagPair T f).1.2)).comp
        (SingularSubdivision.face 2 (flagPair T f).2) := by
  let _ := cuspAction hΓ
  obtain ⟨⟨t, π⟩, k⟩ := f
  induction k using Fin.cases with
  | zero =>
    obtain ⟨γ, hγ⟩ := hC.exists_smul_eq hL hp t (π 0)
    refine ⟨γ, ContinuousMap.ext fun x => ?_⟩
    exact (hγ _ (flagCell_apply_zero π (face_apply_self 0 x))).trans
      (congrArg _ (map_flagCell _ _ _))
  | succ j =>
    refine ⟨1, ContinuousMap.ext fun x => ?_⟩
    rw [one_smul]
    exact congrArg (L t) (flagCell_mul_swap π (face_apply_self j.succ x)).symm

/-- **The subdivided lifts with equivariant vectors at their corners form a decorated cycle.** -/
theorem IsCompleted.isDecoratedCycle_flag (hT : T.IsOrientedIdeal) (hC : IsCompleted hΓ h str p L)
    (hL : IsLifted hI S str q) (hp : ∀ t a, (p t a).1 = q t a) {v : S.Cusp → SignedVec}
    {u : letI := cuspAction hΓ; (h.ballSystem hΓ).Hat → SignedVec}
    (hu : letI := cuspAction hΓ; ∀ (γ : S.Γ) x, u (γ • x) = (lift hΓ).toFun γ • u x)
    (huv : letI := cuspAction hΓ; ∀ p, u ((h.ballSystem hΓ).ideal p) = v p)
    (hne : ∀ t s s', s.Nonempty → s'.Nonempty → s ≠ s' →
      areaSq (u (L t (centre s))) (u (L t (centre s'))) ≠ 0) :
    letI := cuspAction hΓ
    IsDecoratedCycle (h.ballSystem hΓ) (lift hΓ) v
      (fun j : T.Tet × Equiv.Perm (Fin 4) => (L j.1).comp (flagCell j.2))
      (fun j => DecoratedSimplex.Simplex.ofVertices (fun k => u (L j.1 (centre (flagSet j.2 k))))
        fun _ _ hik => hne j.1 _ _ (flagSet_nonempty _ _) (flagSet_nonempty _ _)
          ((flagSet_injective j.2).ne hik))
      fun j => Equiv.Perm.sign j.2 := by
  let _ := cuspAction hΓ
  refine ⟨fun j => ⟨fun x hx => ?_, fun i p hp => ?_⟩, flagPair T, flagPair_flagPair,
    sign_flagPair hT, fun f => ?_⟩
  · exact ⟨_, (hC.of_ne j.1 _ (flagCell_ne_one j.2 hx)).symm⟩
  · rw [← huv p, ← hp]
    exact congrArg (fun x => u (L j.1 x)) (flagCell_vertex j.2 i).symm
  · obtain ⟨γ, hγ⟩ := hC.exists_smul_flag hL hp f
    refine ⟨γ, hγ, smul_face_ofVertices _ _ fun n => ?_⟩
    have e := DFunLike.congr_fun hγ (stdSimplex.vertex n)
    simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, SingularSubdivision.face,
      ContinuousMap.coe_mk, stdSimplex.map_vertex, flagCell_vertex] at e
    exact (hu γ _).symm.trans (congrArg u e)

end FurtherNotions.UnorderedGluing
