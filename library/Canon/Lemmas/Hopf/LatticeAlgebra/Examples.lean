/-
Gauge transformations with values in `ℤ/2 × ℤ/2` on the path with three vertices.
-/
import Canon.Lemmas.Hopf.LatticeAlgebra.GaugeGroup

/-!
# The lattice algebra of a path

On the path `0 — 1 — 2` with the group algebra of `ℤ/2 × ℤ/2` and its sign R-matrix at every
vertex, `Hopf.LatticeAlgebra.pathModel` represents the lattice algebra by matrices over the gauge
algebra. In it the gauge algebra is embedded and the generators of the two links that point to
the middle vertex are exchanged with the sign `(-1)^{I₁ J₂}`.
-/

open TensorProduct

noncomputable section

namespace Hopf

section Translation

variable {Λ B : Type*} [DecidableEq Λ] [Fintype Λ] [AddCommGroup Λ] [Semiring B]

/-- The matrix that sends the basis vector `e_l` to `w l • e_{l + v}`. -/
def translMatrix (v : Λ) (w : Λ → B) : Matrix Λ Λ B :=
  Matrix.of fun l' l => if l' = l + v then w l else 0

/-- The product of the matrices `translMatrix v w` and `translMatrix v' w'` is the matrix
`translMatrix (v' + v)` with the weights `l ↦ w (l + v') * w' l`. -/
theorem translMatrix_mul (v v' : Λ) (w w' : Λ → B) :
    translMatrix v w * translMatrix v' w' = translMatrix (v' + v) fun l => w (l + v') * w' l := by
  ext l' l
  rw [Matrix.mul_apply, Finset.sum_eq_single (l + v')]
  · simp only [translMatrix, Matrix.of_apply, if_true, add_assoc]
    split_ifs <;> simp
  · intro m _ hm
    simp [translMatrix, hm]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype Λ] in
/-- The matrix `translMatrix 0 w` is the diagonal matrix with the entries `w`. -/
theorem translMatrix_zero (w : Λ → B) : translMatrix 0 w = Matrix.diagonal w := by
  ext l' l
  simp only [translMatrix, Matrix.of_apply, add_zero, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

omit [Fintype Λ] in
/-- The matrix `translMatrix 0` with all weights equal to `1` is the identity matrix. -/
theorem translMatrix_zero_one : translMatrix (0 : Λ) (fun _ => (1 : B)) = 1 := by
  rw [translMatrix_zero]
  exact Matrix.diagonal_one

omit [Fintype Λ] in
/-- Multiplying the matrix `translMatrix v w` by a number `c` multiplies its weights `w` by `c`. -/
theorem smul_translMatrix [Algebra ℂ B] (c : ℂ) (v : Λ) (w : Λ → B) :
    c • translMatrix v w = translMatrix v fun l => c • w l := by
  ext l' l
  simp only [translMatrix, Matrix.smul_apply, Matrix.of_apply, smul_ite, smul_zero]

end Translation

namespace LatticeAlgebra

/-- The homomorphism of the gauge algebra to itself that is the twist by `(-1)^{c z}` on the
factor of every vertex `z`. -/
abbrev chargeTwist (c : Fin 3 → ZMod 2 × ZMod 2 →+ ZMod 2) :
    (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) →ₐ[ℂ] (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) :=
  twistAll fun z => zsignChar (c z)

/-- The twists add their charges. -/
theorem chargeTwist_comp (c c' : Fin 3 → ZMod 2 × ZMod 2 →+ ZMod 2) :
    (chargeTwist c).comp (chargeTwist c') = chargeTwist (c + c') := by
  refine PiTensorProduct.algHom_ext fun z => AlgHom.ext fun a => ?_
  change chargeTwist c (chargeTwist c' (PiTensorProduct.singleAlgHom z a)) =
    chargeTwist (c + c') (PiTensorProduct.singleAlgHom z a)
  rw [chargeTwist, chargeTwist, chargeTwist, twistAll_single, twistAll_single, twistAll_single,
    ← AlgHom.comp_apply (charTwist _) (charTwist _), charTwist_zsignChar_comp]
  rfl

/-- The twist with the charge `0` is the identity. -/
theorem chargeTwist_zero : chargeTwist 0 = AlgHom.id ℂ (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) := by
  refine PiTensorProduct.algHom_ext fun z => AlgHom.ext fun a => ?_
  change chargeTwist 0 (PiTensorProduct.singleAlgHom z a) = PiTensorProduct.singleAlgHom z a
  rw [chargeTwist, twistAll_single, Pi.zero_apply, charTwist_zsignChar_zero, AlgHom.id_apply]

/-- For the gauge group `ℤ/2 × ℤ/2` the twist of a link and a label is given by its charges. -/
theorem twistAll_localChar (i : Bool × Bool) (I : ZMod 2 × ZMod 2) :
    twistAll (localChar pathGraph (fun I => zsignChar (pairingHom I)) i I) =
      chargeTwist (localCharge pathGraph i I) :=
  congrArg twistAll (funext (localChar_signData pathGraph i I))

/-- The charge of the basis vector `U^{l.1}(a) U^{l.2}(b)` of the representation of the
lattice algebra of the path, where `a` and `b` are the links from `0` and from `2` to `1`. -/
def pathCharge (l : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    Fin 3 → ZMod 2 × ZMod 2 →+ ZMod 2 :=
  localCharge pathGraph (false, true) l.1 + localCharge pathGraph (true, true) l.2

/-- On the path `0 — 1 — 2`, the charges of a link are those of the link on the same edge that
points to the middle vertex. -/
theorem localCharge_pathGraph (e o : Bool) (I : ZMod 2 × ZMod 2) :
    localCharge pathGraph (e, o) I = localCharge pathGraph (e, true) I := by
  cases o
  · exact congrFun (localCharge_reverse pathGraph (e, true)) I
  · rfl

/-- Adding `I` to the first label of `l` adds the charge of the first edge. -/
theorem pathCharge_add_fst (l : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) (I : ZMod 2 × ZMod 2) :
    pathCharge (l + (I, 0)) = pathCharge l + localCharge pathGraph (false, true) I := by
  rw [pathCharge, pathCharge, Prod.fst_add, Prod.snd_add, add_zero, localCharge_add]
  abel

/-- Adding `I` to the second label of `l` adds the charge of the second edge. -/
theorem pathCharge_add_snd (l : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) (I : ZMod 2 × ZMod 2) :
    pathCharge (l + (0, I)) = pathCharge l + localCharge pathGraph (true, true) I := by
  rw [pathCharge, pathCharge, Prod.fst_add, Prod.snd_add, add_zero, localCharge_add]
  abel

/-- The gauge transformations in the representation of the lattice algebra of the path: they
act on the basis vector `e_l` through the twist by its charge. -/
noncomputable def pathModelGauge : (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) →ₐ[ℂ]
    Matrix ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
      (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) :=
  (Matrix.diagonalAlgHom ℂ).comp (AlgHom.pi fun l => chargeTwist (pathCharge l))

/-- The matrix `pathModelGauge ξ` is the diagonal matrix whose entry at `l` is the twist of `ξ` by
the charge `pathCharge l`. -/
theorem pathModelGauge_apply (ξ : (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2))) :
    pathModelGauge ξ = translMatrix 0 fun l => chargeTwist (pathCharge l) ξ := by
  rw [translMatrix_zero]
  rfl

/-- The exchange coefficients of the links of the path: two links on different edges with
labels `I` and `J` have the coefficient `(-1)^{I₁ J₂}`, two links on one edge the coefficient
`1`. -/
theorem prod_charPair_pathGraph (i j : Bool × Bool) (I J : ZMod 2 × ZMod 2) :
    ∏ z, charPair (localChar pathGraph (fun I => zsignChar (pairingHom I)) i I z)
        (localChar pathGraph (fun I => zsignChar (pairingHom I)) j J z) signR.1 =
      if i.1 = j.1 then 1 else zsign (I.1 * J.2) := by
  simp only [localChar_signData, charPair_signR]
  rw [Fin.prod_univ_three]
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [localCharge, pairingHom, pathGraph_target, pathGraph_reverse, ← zsign_add,
      CharTwo.add_self_eq_zero]

/-- The link generators in the representation of the lattice algebra of the path: `U^I` of a
link on the first edge shifts the first label, `U^I` of a link on the second edge shifts the
second label with the sign `(-1)^{l₁₁ I₂}`. -/
noncomputable def pathModelLink (i : Bool × Bool) (I : ZMod 2 × ZMod 2) :
    Matrix ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
      (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) :=
  if i.1 then translMatrix ((0 : ZMod 2 × ZMod 2), I) fun l =>
    algebraMap ℂ (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) (zsign (l.1.1 * I.2))
  else translMatrix (I, (0 : ZMod 2 × ZMod 2)) fun _ => 1

/-- The matrices of a link of the path multiply as their labels add: `pathModelLink i I *
pathModelLink i J = pathModelLink i (I + J)`. -/
theorem pathModelLink_mul_self (i : Bool × Bool) (I J : ZMod 2 × ZMod 2) :
    pathModelLink i I * pathModelLink i J = pathModelLink i (I + J) := by
  rcases i with ⟨_ | _, o⟩
  · simp only [pathModelLink, Bool.false_eq_true, if_false, translMatrix_mul, mul_one]
    congr 1
    exact Prod.ext (add_comm J I) (add_zero 0)
  · simp only [pathModelLink, if_true, translMatrix_mul, Prod.fst_add, add_zero, ← map_mul]
    congr 1
    · exact Prod.ext (add_zero 0) (add_comm J I)
    · funext l
      rw [← zsign_add, ← mul_add, Prod.snd_add]

/-- The matrix `pathModelLink i 0` of the label `0` is the identity matrix. -/
theorem pathModelLink_zero (i : Bool × Bool) : pathModelLink i 0 = 1 := by
  rcases i with ⟨_ | _, o⟩
  · simp only [pathModelLink, Bool.false_eq_true, if_false]
    exact translMatrix_zero_one
  · simp only [pathModelLink, if_true, Prod.snd_zero, mul_zero, zsign_zero, map_one]
    exact translMatrix_zero_one

/-- The matrix `pathModelLink i I` of a link of the path times the matrix of the reversed link with
the same label is the identity matrix. -/
theorem pathModelLink_mul_reverse (i : Bool × Bool) (I : ZMod 2 × ZMod 2) :
    pathModelLink i I * pathModelLink (pathGraph.reverse i) I = 1 := by
  have h : pathModelLink (pathGraph.reverse i) I = pathModelLink i I := rfl
  rw [h, pathModelLink_mul_self,
    show I + I = 0 from Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _),
    pathModelLink_zero]

/-- The covariance relation for the matrices of the path. -/
theorem pathModelGauge_mul_link (ξ : (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)))
    (i : Bool × Bool) (I : ZMod 2 × ZMod 2) :
    pathModelGauge ξ * pathModelLink i I = pathModelLink i I *
      pathModelGauge (twistAll (localChar pathGraph (fun I => zsignChar (pairingHom I)) i I) ξ) := by
  rw [twistAll_localChar, pathModelGauge_apply, pathModelGauge_apply]
  rcases i with ⟨_ | _, o⟩
  · simp only [pathModelLink, Bool.false_eq_true, if_false, translMatrix_mul, mul_one, one_mul,
      add_zero, zero_add, pathCharge_add_fst, localCharge_pathGraph false o,
      ← chargeTwist_comp, AlgHom.comp_apply]
  · simp only [pathModelLink, if_true, translMatrix_mul, add_zero, zero_add,
      pathCharge_add_snd, localCharge_pathGraph true o, ← chargeTwist_comp,
      AlgHom.comp_apply]
    congr 1
    funext l
    exact (Algebra.commutes _ _).symm

/-- Two link generators on different edges of the path are exchanged with the sign
`(-1)^{I₁ J₂}`. -/
theorem pathModelLink_mul_of_edge (o o' : Bool) (I J : ZMod 2 × ZMod 2) :
    pathModelLink (false, o) I * pathModelLink (true, o') J =
      zsign (I.1 * J.2) • (pathModelLink (true, o') J * pathModelLink (false, o) I) := by
  simp only [pathModelLink, Bool.false_eq_true, if_false, if_true, translMatrix_mul, mul_one,
    one_mul, smul_translMatrix, Prod.fst_add]
  congr 1
  · exact add_comm _ _
  · funext l
    have h : I.1 * J.2 + (l.1.1 + I.1) * J.2 = l.1.1 * J.2 := by
      rw [add_mul, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    rw [Algebra.smul_def, ← map_mul, ← zsign_add, h]

/-- The braid relation for the matrices of two links `i < j` of the path with the same target:
exchanging the two factors of `pathModelLink i I * pathModelLink j J` multiplies the product by the
exchange coefficient of the two links. -/
theorem pathModelLink_mul_of_lt (i j : Bool × Bool) (h : pathGraph.target i = pathGraph.target j)
    (hij : (pathGraph.order (pathGraph.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩) (I J : ZMod 2 × ZMod 2) :
    pathModelLink i I * pathModelLink j J =
      (∏ z, charPair (localChar pathGraph (fun I => zsignChar (pairingHom I)) i I z)
        (localChar pathGraph (fun I => zsignChar (pairingHom I)) j J z) signR.1) •
          (pathModelLink j J * pathModelLink i I) := by
  rw [prod_charPair_pathGraph]
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩
  · exact absurd (show (0 : ℕ) < 0 from hij) (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd (show (2 : ℕ) < 2 from hij) (by decide)
  · exact absurd h (by decide)
  · rw [if_neg (by decide)]; exact pathModelLink_mul_of_edge _ _ I J
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd (show (1 : ℕ) < 1 from hij) (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd (show (3 : ℕ) < 2 from hij) (by decide)
  · exact absurd h (by decide)
  · exact absurd (show (3 : ℕ) < 3 from hij) (by decide)

/-- The braid relation for the matrices of two links of the path without a common end point:
exchanging the two factors of `pathModelLink i I * pathModelLink j J` multiplies the product by the
exchange coefficient of the two links. -/
theorem pathModelLink_mul_of_apart (i j : Bool × Bool)
    (htt : pathGraph.target i ≠ pathGraph.target j)
    (hts : pathGraph.target i ≠ pathGraph.target (pathGraph.reverse j))
    (hst : pathGraph.target (pathGraph.reverse i) ≠ pathGraph.target j)
    (hss : pathGraph.target (pathGraph.reverse i) ≠ pathGraph.target (pathGraph.reverse j))
    (I J : ZMod 2 × ZMod 2) :
    pathModelLink i I * pathModelLink j J =
      (∏ z, charPair (localChar pathGraph (fun I => zsignChar (pairingHom I)) i I z)
        (localChar pathGraph (fun I => zsignChar (pairingHom I)) j J z) signR.1) • (pathModelLink j J * pathModelLink i I) := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩
  · exact absurd rfl hss
  · exact absurd rfl hst
  · exact absurd rfl hss
  · exact absurd rfl hst
  · exact absurd rfl hts
  · exact absurd rfl htt
  · exact absurd rfl hts
  · exact absurd rfl htt
  · exact absurd rfl hss
  · exact absurd rfl hst
  · exact absurd rfl hss
  · exact absurd rfl hst
  · exact absurd rfl hts
  · exact absurd rfl htt
  · exact absurd rfl hts
  · exact absurd rfl htt

/-- The representation of the lattice algebra of the path `0 — 1 — 2`, with gauge
transformations with values in `ℤ/2 × ℤ/2`, by matrices over the gauge algebra. -/
noncomputable def pathModel :
    LatticeAlgebra pathGraph pathGraph_simple (signData (Fin 3)) →ₐ[ℂ]
    Matrix ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
      (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) :=
  liftChar pathGraph pathGraph_simple pathModelGauge pathModelLink pathModelGauge_mul_link
    pathModelLink_mul_self pathModelLink_mul_reverse pathModelLink_mul_of_lt
    pathModelLink_mul_of_apart

/-- The representation `pathModel` sends the gauge transformation of `ξ` to the matrix
`pathModelGauge ξ`. -/
theorem pathModel_gauge (ξ : (⨂[ℂ] _ : Fin 3, AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2))) :
    pathModel (gauge pathGraph pathGraph_simple (signData (Fin 3)) ξ) = pathModelGauge ξ :=
  liftChar_gauge ξ

/-- The representation `pathModel` sends the generator `U^I(i)` to the matrix `pathModelLink i I`.
-/
theorem pathModel_link (i : Bool × Bool) (I : ZMod 2 × ZMod 2) (α : Unit × Unit) :
    pathModel (link pathGraph pathGraph_simple (signData (Fin 3)) i I α) =
      pathModelLink i I :=
  liftChar_link i I α

/-- On the path, the generators of the two links that point to the middle vertex are exchanged
with the sign `(-1)^{I₁ J₂}`. -/
theorem link_mul_link_pathGraph (I J : ZMod 2 × ZMod 2) (α β : Unit × Unit) :
    link pathGraph pathGraph_simple (signData (Fin 3)) (false, true)
        I α *
        link pathGraph pathGraph_simple (signData (Fin 3))
          (true, true) J β =
      zsign (I.1 * J.2) •
        (link pathGraph pathGraph_simple (signData (Fin 3))
            (true, true) J β *
          link pathGraph pathGraph_simple (signData (Fin 3))
            (false, true) I α) := by
  have h := link_mul_link_of_lt_charData pathGraph pathGraph_simple
    (R := signR) (χ := fun I => zsignChar (pairingHom I))
    (hχ := fun I J => by rw [pairingHom_add, zsignChar_add])
    (hR := fun I J => by
      rw [charPair_signR]
      exact norm_zsign _) (false, true) (true, true) rfl
    (show (2 : ℕ) < 3 by decide) I J α β
  rw [prod_charPair_pathGraph, if_neg (by decide)] at h
  exact h

/-- In the lattice algebra of the path `0 — 1 — 2`, the generator with the label `(1, 0)` of the
link from `0` to `1` and the generator with the label `(0, 1)` of the link from `2` to `1` do not
commute. -/
theorem link_mul_link_pathGraph_ne (α β : Unit × Unit) :
    link pathGraph pathGraph_simple (signData (Fin 3)) (false, true)
        (1, 0) α *
        link pathGraph pathGraph_simple (signData (Fin 3))
          (true, true) (0, 1) β ≠
      link pathGraph pathGraph_simple (signData (Fin 3))
          (true, true) (0, 1) β *
        link pathGraph pathGraph_simple (signData (Fin 3))
          (false, true) (1, 0) α := by
  intro h
  have h' := congrArg pathModel h
  rw [map_mul, map_mul, pathModel_link, pathModel_link, pathModelLink_mul_of_edge, mul_one,
    zsign_one] at h'
  simp only [pathModelLink, Bool.false_eq_true, if_false, if_true, translMatrix_mul,
    smul_translMatrix] at h'
  have h2 := congrArg (liftCommuting (G := fun _ : Fin 3 => AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2))
    (fun _ => Bialgebra.counitAlgHom ℂ _) fun _ _ _ _ _ => Commute.all _ _)
      (congrFun (congrFun h' ((0 : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) + (((1, 0), 0) + (0, (0, 1))))) 0)
  simp only [translMatrix, Matrix.of_apply, if_true, mul_one, map_smul, AlgHom.commutes] at h2
  norm_num at h2

/-- The gauge algebra is embedded in the lattice algebra of the path. -/
theorem gauge_injective_pathGraph :
    Function.Injective
      (gauge pathGraph pathGraph_simple (signData (Fin 3))) := by
  intro ξ η h
  have h' := congrArg pathModel h
  rw [pathModel_gauge, pathModel_gauge, pathModelGauge_apply, pathModelGauge_apply] at h'
  have h0 := congrFun (congrFun h' 0) 0
  simp only [translMatrix, Matrix.of_apply, add_zero, if_true] at h0
  have hc : pathCharge 0 = 0 :=
    funext fun z => AddMonoidHom.ext fun g => by
      simp only [pathCharge, localCharge, Pi.add_apply]
      split_ifs <;> simp [pairingHom]
  rwa [hc, chargeTwist_zero, AlgHom.id_apply, AlgHom.id_apply] at h0

end LatticeAlgebra

end Hopf
