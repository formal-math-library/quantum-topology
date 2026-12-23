/-
Every picture is a rotation of its source followed by a framed picture.
-/
import Canon.HigherFusion.Ribbon.Picture
import Canon.Lemmas.Matrix.DetPosConnected

/-!
# Pictures as rotations followed by framed pictures

Over an extended simplex a family of rotations is joined to the identity through matrices of
positive determinant, because the simplex is convex and these matrices are path connected.  Such
a homotopy is a picture from a cell to itself with the identity tube, an isomorphism.  So a
picture is, uniquely for each choice of these isomorphisms, a rotation followed by a framed
picture: the category of pictures is the framed one twisted by the rotations.

## Main results

* `HigherFusion.Ribbon.exists_rotationPath`: the homotopies.
* `HigherFusion.Ribbon.exists_rotationIso`: the isomorphisms.
* `HigherFusion.Ribbon.existsUnique_framed_factorisation`, `exists_framed_factorisation`: the
  factorisations.
-/

open scoped Matrix

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion.Ribbon

/-- The point at time `t` of the segment between two points of an extended simplex. -/
def simplexSegment {l : ℕ} (a b : ExtSimplex l) (t : unitInterval) : ExtSimplex l :=
  ⟨(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, a.2, b.2]⟩

/-- The segment is continuous in its end and the time. -/
theorem continuous_simplexSegment {l : ℕ} (a : ExtSimplex l) :
    Continuous fun p : ExtSimplex l × unitInterval => simplexSegment a p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub (continuous_subtype_val.comp' continuous_snd)).smul
    continuous_const).add ((continuous_subtype_val.comp' continuous_snd).smul
      (continuous_subtype_val.comp' continuous_fst))

/-- The matrix of a rotation has determinant one. -/
theorem det_rotationMatrix (g : Matrix.rotationGroup 3) : (rotationMatrix g).det = 1 :=
  g.2

/-- The matrix of a product of rotations is the product of the matrices. -/
theorem rotationMatrix_mul (g h : Matrix.rotationGroup 3) :
    rotationMatrix (g * h) = rotationMatrix g * rotationMatrix h :=
  rfl

/-- The matrix of a rotation depends continuously on it. -/
theorem continuous_rotationMatrix : Continuous rotationMatrix :=
  continuous_subtype_val.comp' continuous_subtype_val

/-- A family of rotations over an extended simplex is joined to the identity through matrices of
positive determinant. -/
theorem exists_rotationPath {l : ℕ} (γ : C(ExtSimplex l, Matrix.rotationGroup 3)) :
    ∃ P : C(ExtSimplex l × unitInterval, Matrix (Fin 3) (Fin 3) ℝ),
      (∀ s, P (s, 0) = 1) ∧ (∀ s, P (s, 1) = rotationMatrix (γ s)) ∧
        ∀ s t, 0 < (P (s, t)).det := by
  let a : ExtSimplex l := retractToSimplex 0
  have ha : rotationMatrix (γ a) ∈ Matrix.DetPos (Fin 3) := by
    change 0 < (rotationMatrix (γ a)).det
    rw [det_rotationMatrix]
    exact one_pos
  obtain ⟨q, hq⟩ := (Matrix.joinedIn_detPos_one ha).symm
  have h0 : ∀ s, simplexSegment a s 0 = a := fun s => Subtype.ext (by simp [simplexSegment])
  have h1 : ∀ s, simplexSegment a s 1 = s := fun s => Subtype.ext (by simp [simplexSegment])
  have hm : ∀ g : Matrix.rotationGroup 3, rotationMatrix (γ a) * rotationMatrix ((γ a)⁻¹ * g) =
      rotationMatrix g := fun g => by rw [← rotationMatrix_mul, mul_inv_cancel_left]
  refine ⟨⟨fun p => q p.2 * rotationMatrix ((γ a)⁻¹ * γ (simplexSegment a p.1 p.2)), ?_⟩,
    fun s => ?_, fun s => ?_, fun s t => ?_⟩
  · exact (q.continuous.comp' continuous_snd).mul (continuous_rotationMatrix.comp'
      (continuous_const.mul (γ.continuous.comp' (continuous_simplexSegment a))))
  · change q 0 * rotationMatrix _ = 1
    rw [q.source, h0, inv_mul_cancel, one_mul]
    rfl
  · change q 1 * rotationMatrix _ = _
    rw [q.target, h1, hm]
  · change 0 < (q t * rotationMatrix _).det
    rw [Matrix.det_mul, det_rotationMatrix, mul_one]
    exact hq t

/-- The picture from a cell to itself with the identity tube and a given homotopy from the
identity to a family of rotations. -/
def rotationPicture (J : Cell) (γ : C(ExtSimplex J.dim, Matrix.rotationGroup 3))
    (P : C(ExtSimplex J.dim × unitInterval, Matrix (Fin 3) (Fin 3) ℝ))
    (h0 : ∀ s, P (s, 0) = 1) (h1 : ∀ s, P (s, 1) = rotationMatrix (γ s))
    (hdet : ∀ s t, 0 < (P (s, t)).det) : Picture J J :=
  ⟨(𝟙 J, γ, J.tubeSpace.indicator fun x t => P (x.2, t)), by
    dsimp only [IsFraming]
    refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
    · rw [Set.indicator_of_notMem fun h => hx ((TubeMap.id_U J).symm ▸ h)]
      rfl
    · refine ((P.continuous.comp' ((continuous_snd.comp' continuous_fst).prodMk
        continuous_snd)).continuousOn).congr fun p hp => ?_
      exact congrFun (Set.indicator_of_mem ((TubeMap.id_U J).le hp.1) _) p.2
    · rw [Set.indicator_of_mem ((TubeMap.id_U J).le hx)]
      exact (h0 x.2).trans (TubeMap.spaceJacobian_indicator_fst (TubeMap.id J).isOpen hx).symm
    · rw [Set.indicator_of_mem ((TubeMap.id_U J).le hx)]
      exact hdet _ _
    · rw [Set.indicator_of_mem ((TubeMap.id_U J).le hx)]
      exact h1 _⟩

/-- Rotation pictures of inverse homotopies compose to the identity picture. -/
theorem rotationPicture_comp_eq_id (J : Cell)
    {γ δ : C(ExtSimplex J.dim, Matrix.rotationGroup 3)}
    {P Q : C(ExtSimplex J.dim × unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (p0 : ∀ s, P (s, 0) = 1) (p1 : ∀ s, P (s, 1) = rotationMatrix (γ s))
    (pd : ∀ s t, 0 < (P (s, t)).det)
    (q0 : ∀ s, Q (s, 0) = 1) (q1 : ∀ s, Q (s, 1) = rotationMatrix (δ s))
    (qd : ∀ s t, 0 < (Q (s, t)).det)
    (hγ : δ * γ = 1) (hP : ∀ p, Q p * P p = 1) :
    (rotationPicture J γ P p0 p1 pd).comp (rotationPicture J δ Q q0 q1 qd) = Picture.id J := by
  have ht : ((rotationPicture J γ P p0 p1 pd).comp (rotationPicture J δ Q q0 q1 qd)).tube = 𝟙 J :=
    Category.id_comp _
  refine Picture.ext ht (ContinuousMap.ext fun s => ?_) (funext fun x => funext fun t => ?_)
  · change δ (ExtSimplex.map OrderHom.id s) * γ s = 1
    rw [OrderHom.id_coe, ExtSimplex.map_id]
    exact congr($hγ s)
  · by_cases hx : x ∈ J.tubeSpace
    · have hx' : x ∈ ((rotationPicture J γ P p0 p1 pd).comp
          (rotationPicture J δ Q q0 q1 qd)).tube.U := by
        rw [ht]
        exact (TubeMap.id_U J).symm.le hx
      refine (Picture.compFrame_of_mem _ _ hx' t).trans ?_
      have e : (rotationPicture J γ P p0 p1 pd).tube.toTarget x = x :=
        Prod.ext (TubeMap.id_ψ _ hx) (ExtSimplex.map_id x.2)
      rw [e]
      change J.tubeSpace.indicator (fun y u => Q (y.2, u)) x t *
        J.tubeSpace.indicator (fun y u => P (y.2, u)) x t = J.tubeSpace.indicator
          (1 : SpacePoint _ → unitInterval → Matrix _ _ ℝ) x t
      simp only [Set.indicator_of_mem hx]
      exact hP (x.2, t)
    · refine (Picture.frame_eq_zero _ x ?_ t).trans ((Picture.id J).frame_eq_zero x ?_ t).symm
      · rw [ht]
        exact fun h => hx ((TubeMap.id_U J).le h)
      · exact fun h => hx ((TubeMap.id_U J).le h)

/-- Every family of rotations of the parameters of a cell is the rotation of an automorphism of
the cell that keeps the points. -/
theorem exists_rotationIso (J : PictureCell)
    (γ : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) :
    ∃ r : J ≅ J, r.hom.tube = 𝟙 J.cell ∧ r.hom.rot = γ := by
  obtain ⟨P, h0, h1, hd⟩ := exists_rotationPath γ
  have hu : ∀ p, IsUnit (P p).det := fun p => isUnit_iff_ne_zero.2 (hd p.1 p.2).ne'
  let Q : C(ExtSimplex J.cell.dim × unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨fun p => (P p)⁻¹, continuous_iff_continuousAt.2 fun p =>
      (continuousAt_matrix_inv (P p) (by
        simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hd p.1 p.2).ne')).comp
        P.continuous.continuousAt⟩
  have q0 : ∀ s, Q (s, 0) = 1 := fun s => by
    change (P (s, 0))⁻¹ = 1
    rw [h0, inv_one]
  have q1 : ∀ s, Q (s, 1) = rotationMatrix (γ⁻¹ s) := fun s => by
    change (P (s, 1))⁻¹ = _
    rw [h1]
    refine Matrix.inv_eq_left_inv ?_
    change rotationMatrix ((γ s)⁻¹ * γ s) = 1
    rw [inv_mul_cancel]
    rfl
  have qd : ∀ s t, 0 < (Q (s, t)).det := fun s t => by
    change 0 < ((P (s, t))⁻¹).det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hd s t)
  exact ⟨⟨rotationPicture J.cell γ P h0 h1 hd, rotationPicture J.cell γ⁻¹ Q q0 q1 qd,
    rotationPicture_comp_eq_id _ h0 h1 hd q0 q1 qd (inv_mul_cancel γ)
      fun p => Matrix.nonsing_inv_mul _ (hu p),
    rotationPicture_comp_eq_id _ q0 q1 qd h0 h1 hd (mul_inv_cancel γ)
      fun p => Matrix.mul_nonsing_inv _ (hu p)⟩, rfl, rfl⟩

/-- For a chosen automorphism with the rotation of a picture, the picture is that automorphism
followed by a unique framed picture. -/
theorem existsUnique_framed_factorisation {J K : FramedPictureCell}
    (r : FramedPictureCell.incl.obj J ≅ FramedPictureCell.incl.obj J)
    (hr : r.hom.tube = 𝟙 J.cell) (f : FramedPictureCell.incl.obj J ⟶ FramedPictureCell.incl.obj K)
    (hf : f.rot = r.hom.rot) :
    ∃! g : J ⟶ K, r.hom ≫ FramedPictureCell.incl.map g = f := by
  have hrot : (r.inv ≫ f).rot = 1 := by
    refine ContinuousMap.ext fun s => ?_
    change f.rot (ExtSimplex.map r.inv.tube.param s) * r.inv.rot s = 1
    have hp : r.inv.tube.param = OrderHom.id := by
      have h : (r.inv ≫ r.hom).tube = 𝟙 J.cell := by rw [r.inv_hom_id]; rfl
      change r.inv.tube ≫ r.hom.tube = 𝟙 J.cell at h
      have e : r.inv.tube ≫ r.hom.tube = r.inv.tube :=
        (congrArg (r.inv.tube ≫ ·) hr).trans
          (Category.comp_id (X := J.cell) (Y := J.cell) r.inv.tube)
      exact congrArg TubeMap.param (e.symm.trans h)
    have h2 : (r.inv ≫ r.hom).rot s = 1 := by rw [r.inv_hom_id]; rfl
    change r.hom.rot (ExtSimplex.map r.inv.tube.param s) * r.inv.rot s = 1 at h2
    rw [hp, OrderHom.id_coe, ExtSimplex.map_id] at h2 ⊢
    rw [hf]
    exact h2
  refine ⟨⟨r.inv ≫ f, hrot⟩, ?_, fun g hg => Subtype.ext ?_⟩
  · change r.hom ≫ r.inv ≫ f = f
    rw [Iso.hom_inv_id_assoc]
  · exact (r.eq_inv_comp.2 hg)

/-- Every picture is an automorphism of its source that keeps the points, followed by a framed
picture. -/
theorem exists_framed_factorisation {J K : FramedPictureCell}
    (f : FramedPictureCell.incl.obj J ⟶ FramedPictureCell.incl.obj K) :
    ∃ (r : FramedPictureCell.incl.obj J ≅ FramedPictureCell.incl.obj J) (g : J ⟶ K),
      r.hom.tube = 𝟙 J.cell ∧ r.hom ≫ FramedPictureCell.incl.map g = f := by
  obtain ⟨r, hr, hrot⟩ := exists_rotationIso (FramedPictureCell.incl.obj J) f.rot
  obtain ⟨g, hg, -⟩ := existsUnique_framed_factorisation r hr f hrot.symm
  exact ⟨r, g, hr, hg⟩

end HigherFusion.Ribbon

end
