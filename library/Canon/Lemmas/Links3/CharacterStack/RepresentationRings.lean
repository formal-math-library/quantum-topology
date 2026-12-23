import Canon.Lemmas.SharedLemmasB.RepresentationRings
import Canon.Published3.CharacterStack.UniversalRepresentation

/-!
# Other forms of the representation algebra

The library has the algebra of functions on the representations of a group in several special cases.
Each of them is the representation algebra of `Published3.CharacterStack.RepAlgebra`.

## Main statements

* `Published3.CharacterStack.existsUnique_algEquiv_slRepRing`: representations in `SL_n`.
* `Published3.CharacterStack.existsUnique_algEquiv_surfaceGroup`: representations of the group of a
  closed surface.
* `Published3.CharacterStack.exists_algEquiv_representationAlgebra`: representations in an algebraic
  group of matrices.
-/

noncomputable section

namespace Published3.CharacterStack

open AffineGroup HopfAlgebra RepAlgebra

universe u w

section SpecialLinear

open SpecialLinearFunctions

variable {k : Type u} [CommRing k] {n : ℕ} {Γ : Type w} [Group Γ]

/-- The entries of a product of points of `SL_n`. -/
theorem mul_hom_entry {A : Type*} [CommRing A] [Algebra k A]
    (p q : Points k (SpecialLinearFunctions k n) A) (i j : Fin n) :
    (p * q).hom (entry k n i j) = ∑ l, p.hom (entry k n i l) * q.hom (entry k n l j) := by
  have h : Bialgebra.comulAlgHom k (SpecialLinearFunctions k n) (entry k n i j) =
    comulAlg k n (entry k n i j) := rfl
  rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, h, comulAlg_entry]
  simp

variable (k n Γ)

/-- The matrix of the indeterminates of an element of the group. -/
def slMatrix (γ : Γ) : Matrix (Fin n) (Fin n) (Skein.SLRepRing k n Γ) :=
  Matrix.of fun i j => Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j))

theorem det_slMatrix (γ : Γ) : (slMatrix k n Γ γ).det = 1 := by
  have h := Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inr ⟨γ, rfl⟩) :
    (Matrix.of fun i j => (MvPolynomial.X (γ, i, j) : MvPolynomial (Γ × Fin n × Fin n) k)).det - 1 ∈
      Skein.slRepIdeal k n Γ)
  rw [RingHom.map_det, map_one] at h
  exact h

/-- Points of `SL_n` are determined by their entries. -/
theorem ext_entry {A : Type*} [CommRing A] [Algebra k A]
    {p q : Points k (SpecialLinearFunctions k n) A}
    (h : ∀ i j, p.hom (entry k n i j) = q.hom (entry k n i j)) : p = q :=
  Points.ext (DFunLike.congr_fun (SpecialLinearFunctions.algHom_ext h))

theorem slMatrix_mul (γ δ : Γ) :
    slMatrix k n Γ (γ * δ) = slMatrix k n Γ γ * slMatrix k n Γ δ := by
  ext i j
  have h := Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl ⟨γ, δ, i, j, rfl⟩) :
    (MvPolynomial.X (γ * δ, i, j) : MvPolynomial (Γ × Fin n × Fin n) k) -
      ∑ l, MvPolynomial.X (γ, i, l) * MvPolynomial.X (δ, l, j) ∈ Skein.slRepIdeal k n Γ)
  rw [map_sum] at h
  exact h

/-- The tautological representation in `SL_n`. -/
def slRep : Γ →* Points k (SpecialLinearFunctions k n) (Skein.SLRepRing k n Γ) :=
  MonoidHom.mk' (fun γ => Points.of (lift (slMatrix k n Γ γ) (det_slMatrix k n Γ γ))) fun γ δ =>
    ext_entry k n fun i j => by
      rw [mul_hom_entry]
      simp only [Points.hom_of, lift_entry, slMatrix_mul, Matrix.mul_apply]

theorem slRep_entry (γ : Γ) (i j : Fin n) : (slRep k n Γ γ).hom (entry k n i j) =
    Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j)) :=
  lift_entry _ (det_slMatrix k n Γ γ) i j

/-- The map from the ring of `SL_n`-representations to the representation algebra. -/
def ofSLRepRing : Skein.SLRepRing k n Γ →ₐ[k] RepAlgebra k (SpecialLinearFunctions k n) Γ :=
  Ideal.Quotient.liftₐ (Skein.slRepIdeal k n Γ)
    (MvPolynomial.aeval fun x => coord x.1 (entry k n x.2.1 x.2.2)) fun p hp => by
      refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := k)
        fun x : Γ × Fin n × Fin n => coord x.1 (entry k n x.2.1 x.2.2)))).2 ?_ hp
      rintro p (⟨γ, δ, i, j, rfl⟩ | ⟨γ, rfl⟩)
      · have h := mul_hom_entry (universalRep γ) (universalRep (H := SpecialLinearFunctions k n)
          (k := k) δ) i j
        rw [← map_mul] at h
        simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, map_mul,
          MvPolynomial.aeval_X]
        exact sub_eq_zero.2 h
      · have h := congrArg (coordHom (k := k) γ) (det_generic k n)
        rw [AlgHom.map_det, map_one] at h
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, AlgHom.map_det, sub_eq_zero]
        refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans h
        exact MvPolynomial.aeval_X _ _

theorem ofSLRepRing_mk (γ : Γ) (i j : Fin n) :
    ofSLRepRing k n Γ (Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j))) = coord γ (entry k n i j) :=
  MvPolynomial.aeval_X _ _

/-- Maps of algebras out of the functions on the `SL_n`-representations are determined by the
entries. -/
theorem algHom_ext_entry {B : Type*} [CommRing B] [Algebra k B]
    {f f' : RepAlgebra k (SpecialLinearFunctions k n) Γ →ₐ[k] B}
    (h : ∀ γ i j, f (coord γ (entry k n i j)) = f' (coord γ (entry k n i j))) : f = f' :=
  RepAlgebra.algHom_ext fun γ x => DFunLike.congr_fun
    (SpecialLinearFunctions.algHom_ext (f := f.comp (coordHom γ)) (g := f'.comp (coordHom γ))
      (h γ)) x

/-- **Representations in `SL_n`.** The ring `Skein.SLRepRing k n Γ` is the representation algebra of
`Γ` in `SL_n`. -/
theorem existsUnique_algEquiv_slRepRing :
    ∃! e : RepAlgebra k (SpecialLinearFunctions k n) Γ ≃ₐ[k] Skein.SLRepRing k n Γ,
      ∀ γ i j, e (coord γ (entry k n i j)) = Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j)) := by
  have h1 (γ i j) : eval (slRep k n Γ) (coord γ (entry k n i j)) =
      Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j)) :=
    (eval_coord _ _ _).trans (slRep_entry k n Γ γ i j)
  refine ⟨AlgEquiv.ofAlgHom (eval (slRep k n Γ)) (ofSLRepRing k n Γ)
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_))
    (algHom_ext_entry k n Γ fun γ i j => ?_), h1, fun e he => ?_⟩
  · obtain ⟨γ, i, j⟩ := x
    exact (congrArg _ (ofSLRepRing_mk k n Γ γ i j)).trans (h1 γ i j)
  · exact (congrArg _ (h1 γ i j)).trans (ofSLRepRing_mk k n Γ γ i j)
  · have h : e.toAlgHom = eval (slRep k n Γ) :=
      algHom_ext_entry k n Γ fun γ i j => (he γ i j).trans (h1 γ i j).symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

end SpecialLinear

section Surface

open ChainFactorization ClassicalCharacterVariety

variable (H : Type u) [CommRing H] [HopfAlgebra ℂ H] (g : ℕ)

/-- The tautological representation of the surface group in the functions on its representations. -/
def surfaceRep : SurfaceGroup g →* Points ℂ H (ClassicalCharacterVariety.RepRing H g) :=
  PresentedGroup.toGroup (f := repPoint H g) (by
    rintro _ rfl
    rw [SharedLemmasB.lift_relator, commutatorProduct_repPoint])

/-- Maps of algebras out of the functions on the representations of a surface group are determined
by the images of the generators. -/
theorem repRing_algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B]
    {f f' : ClassicalCharacterVariety.RepRing H g →ₐ[ℂ] B}
    (h : ∀ i, Points.map f (repPoint H g i) = Points.map f' (repPoint H g i)) : f = f' :=
  (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal H g) :
    Function.Surjective (ClassicalCharacterVariety.RepRing.mk H g))).1
    (PiTensorProduct.algHom_ext fun i => congrArg Points.hom (h i))

/-- Maps of algebras out of the representation algebra of a surface group are determined by the
images of the generators. -/
theorem algHom_ext_surface {B : Type*} [CommRing B] [Algebra ℂ B]
    {f f' : RepAlgebra ℂ H (SurfaceGroup g) →ₐ[ℂ] B}
    (h : ∀ i, Points.map f (universalRep (PresentedGroup.of i)) =
      Points.map f' (universalRep (PresentedGroup.of i))) : f = f' :=
  RepAlgebra.algHom_ext fun γ x => congrArg (fun p => Points.hom p x) (DFunLike.congr_fun
    (PresentedGroup.ext h : (Points.map f).comp universalRep = (Points.map f').comp universalRep) γ)

/-- **Representations of a surface group.** The ring
`ChainFactorization.ClassicalCharacterVariety.RepRing` is the representation algebra of the surface
group. -/
theorem existsUnique_algEquiv_surfaceGroup :
    ∃! e : RepAlgebra ℂ H (SurfaceGroup g) ≃ₐ[ℂ] ClassicalCharacterVariety.RepRing H g,
      ∀ i x, e (coord (PresentedGroup.of i) x) = (repPoint H g i).hom x := by
  have hρ : commutatorProduct (fun i => universalRep (k := ℂ) (H := H)
      (PresentedGroup.of i : SurfaceGroup g)) = 1 := by
    rw [← map_commutatorProduct, SharedLemmasB.commutatorProduct_of, map_one]
  have h1 (i) : Points.map (eval (surfaceRep H g)) (universalRep (PresentedGroup.of i)) =
      repPoint H g i := (map_eval_coordHom _ _).trans (PresentedGroup.toGroup.of _)
  have h2 (i) : Points.map (repLift _ hρ) (repPoint H g i) =
      universalRep (PresentedGroup.of i) := map_framedLift_universalPoint _ i
  refine ⟨AlgEquiv.ofAlgHom (eval (surfaceRep H g)) (repLift _ hρ)
    (repRing_algHom_ext H g fun i => ?_) (algHom_ext_surface H g fun i => ?_),
    fun i x => congrArg (fun p => Points.hom p x) (h1 i), fun e he => ?_⟩
  · rw [Points.map_comp, h2, h1]
    rfl
  · rw [Points.map_comp, h1, h2]
    rfl
  · have h : e.toAlgHom = eval (surfaceRep H g) :=
      algHom_ext_surface H g fun i => (Points.ext (he i)).trans (h1 i).symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

end Surface

section Matrices

open Matrix.GeneralLinearGroup

/-- For an algebraic group of matrices the representation algebra is that by the matrix entries, and
the universal representation is that by the matrices of coordinates. -/
theorem exists_algEquiv_representationAlgebra {n k Γ H : Type u} [Fintype n] [DecidableEq n]
    [Field k] [Group Γ] [CommRing H] [HopfAlgebra k H] (G : Subgroup (GL n k))
    (e : ∀ (A : Type u) [CommRing A] [Algebra k A], points G A ≃* Points k H A)
    (he : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (M : points G A) (N : points G B), (N : GL n B) = map (f : A →+* B) M →
        e B N = Points.map f (e A M)) :
    ∃ a : RepresentationAlgebra Γ G ≃ₐ[k] RepAlgebra k H Γ, ∀ γ,
      Points.map (a : RepresentationAlgebra Γ G →ₐ[k] RepAlgebra k H Γ)
        (e _ (RepresentationAlgebra.universalRep γ)) = universalRep γ := by
  let f₁ : RepAlgebra k H Γ →ₐ[k] RepresentationAlgebra Γ G :=
    eval ((e _).toMonoidHom.comp RepresentationAlgebra.universalRep)
  let ρ : Γ →* points G (RepAlgebra k H Γ) := (e _).symm.toMonoidHom.comp universalRep
  let f₂ : RepresentationAlgebra Γ G →ₐ[k] RepAlgebra k H Γ := RepresentationAlgebra.lift ρ
  have hρ (γ : Γ) : e _ (ρ γ) = universalRep γ := (e _).apply_symm_apply _
  have h₁ (γ : Γ) : Points.map f₁ (universalRep γ) = e _ (RepresentationAlgebra.universalRep γ) :=
    map_eval_coordHom _ γ
  have hf₂ (γ : Γ) (i j : n) : f₂ (Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j))) =
      ((ρ γ : GL n (RepAlgebra k H Γ)) : Matrix n n (RepAlgebra k H Γ)) i j :=
    MvPolynomial.aeval_X _ _
  have h₂ (γ : Γ) : Points.map f₂ (e _ (RepresentationAlgebra.universalRep γ)) = universalRep γ :=
    (he _ _ f₂ (RepresentationAlgebra.universalRep γ) (ρ γ)
      (Units.ext (Matrix.ext fun i j => (hf₂ γ i j).symm))).symm.trans (hρ γ)
  refine ⟨AlgEquiv.ofAlgHom f₂ f₁ (algHom_ext fun γ h => ?_) ?_, h₂⟩
  · exact congrArg (fun g => Points.hom g h) ((congrArg (Points.map f₂) (h₁ γ)).trans (h₂ γ))
  · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_)
    obtain ⟨γ, i, j⟩ := x
    have hM : map (f₁ : RepAlgebra k H Γ →+* _) (ρ γ) ∈ points G (RepresentationAlgebra Γ G) := by
      intro q hq
      have h := congrArg f₁ ((ρ γ).2 q hq)
      rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
      exact h
    have h := he _ _ f₁ (ρ γ) ⟨_, hM⟩ rfl
    rw [hρ, h₁] at h
    have h3 := congrArg (fun M : points G (RepresentationAlgebra Γ G) =>
      ((M : GL n (RepresentationAlgebra Γ G)) : Matrix n n (RepresentationAlgebra Γ G)) i j)
      ((e _).injective h)
    exact (congrArg f₁ (hf₂ γ i j)).trans h3

end Matrices

end Published3.CharacterStack
