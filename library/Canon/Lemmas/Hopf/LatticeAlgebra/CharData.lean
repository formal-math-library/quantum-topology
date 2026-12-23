/-
Lattice gauge theories with one Hopf algebra at every vertex and characters as labels.
-/
import Canon.Lemmas.Hopf.LatticeAlgebra.Basic
import Canon.Lemmas.Hopf.GaugeData.CharData
import Canon.Lemmas.Hopf.LatticeAlgebra.LocalData

/-!
# Lattice algebras with one-dimensional representations

Let `A` be a Hopf algebra over `ℂ` with a universal R-matrix `R`, let the labels form a
commutative monoid and let `χ I` be characters of `A` with `χ (I + J) = χ I · χ J`. Putting `A`
at every vertex gives local data `Hopf.LatticeAlgebra.charData`, for which there is one generator
`U^I(i)` for every link and every label. With the local character `ψ_z` of a link and a label,
which is `χ I ∘ S` at the source, `χ I` at the target and the counit elsewhere, the relations read

* `ξ U^I(i) = U^I(i) (⊗_z (ψ_z ⊗ id) Δ)(ξ)`;
* `U^I(i) U^J(i) = U^{I+J}(i)` and `U^I(i) U^I(-i) = 1`;
* `U^I(i) U^J(j) = (∏_z (ψ_z ⊗ ψ'_z)(R)) U^J(j) U^I(i)` in the two cases of the braid relation.
-/

open TensorProduct Coalgebra
open scoped Kronecker

noncomputable section

namespace Hopf.LatticeAlgebra

variable {A : Type*} [Ring A] [HopfAlgebra ℂ A] {S L ι : Type*} [AddCommMonoid ι]

variable [Fintype S] [DecidableEq S] (Γ : Combinatorics.CiliatedLinkGraph S L)
  (hΓ : (∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) ∧
    Function.Injective fun i => (Γ.target (Γ.reverse i), Γ.target i))
  {R : {R : A ⊗[ℂ] A // IsUniversalRMatrix ℂ R}} {χ : ι → A →ₐ[ℂ] ℂ}
  {hχ : ∀ I J, χ (I + J) = charMul (χ I) (χ J)}
  {hR : ∀ I J, ‖charPair (χ I) (χ J) R.1‖ = 1}

/-- The homomorphism of `⨂_z A` to itself that is `(ψ z ⊗ id) Δ` on the factor of `z`. -/
def twistAll (ψ : S → A →ₐ[ℂ] ℂ) : (⨂[ℂ] _ : S, A) →ₐ[ℂ] ⨂[ℂ] _ : S, A :=
  liftCommuting (G := fun _ : S => A)
    (fun z => (PiTensorProduct.singleAlgHom (A := fun _ : S => A) z).comp (charTwist (ψ z)))
    fun _ _ h _ _ => commute_singleAlgHom (G := fun _ : S => A) h _ _

/-- On the factor of `z` the map `twistAll ψ` is `(ψ z ⊗ id) Δ`. -/
theorem twistAll_single (ψ : S → A →ₐ[ℂ] ℂ) (z : S) (a : A) :
    twistAll ψ (PiTensorProduct.singleAlgHom z a) =
      PiTensorProduct.singleAlgHom z (charTwist (ψ z) a) :=
  liftCommuting_single (G := fun _ : S => A) _ _ z a

variable (χ) in
/-- The character of a link and a label on the factor of a vertex `z`: `χ I ∘ S` at the source,
`χ I` at the target and the counit elsewhere. -/
def localChar (i : L) (I : ι) (z : S) : A →ₐ[ℂ] ℂ :=
  if z = Γ.target (Γ.reverse i) then
    AlgHom.ofLinearMap ((χ I).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) (by simp)
      (fun a b => by simp [HopfAlgebra.antipode_mul_antidistrib, mul_comm])
  else if z = Γ.target i then χ I else Bialgebra.counitAlgHom ℂ A

/-- The link representation on the factor of a vertex is given by `localChar`. -/
theorem edgeRep_charData_single (i : L) (I : ι) (z : S) (a : A) (p q : Unit × Unit) :
    (charData S R χ hχ hR).edgeRep Γ i I (PiTensorProduct.singleAlgHom z a) p q =
      localChar Γ χ i I z a := by
  obtain rfl : p = q := Subsingleton.elim p q
  refine (congrFun₂ (liftCommuting_single (G := fun _ : S => A)
    ((charData S R χ hχ hR).linkFactor Γ i I)
    (fun _ _ h => (charData S R χ hχ hR).commute_linkFactor Γ i I h) z a) p p).trans ?_
  rw [GaugeData.linkFactor, localChar]
  split_ifs <;>
    simp [charData, kronLeft_apply, kronRight_apply, contragredient_apply, unitRep_apply,
      Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]
  all_goals rfl

/-- For characters `(τ^{I,i} ⊗ id) Δ` is `twistAll` of the local characters. -/
theorem coeffComul_charData (i : L) (I : ι) (β α : Unit × Unit) (ξ : ⨂[ℂ] _ : S, A) :
    coeffComul Γ (charData S R χ hχ hR) i I β α ξ = twistAll (localChar Γ χ i I) ξ := by
  obtain rfl : β = α := Subsingleton.elim β α
  have hP : ∀ ξ η, coeffComul Γ (charData S R χ hχ hR) i I β β (ξ * η) =
      coeffComul Γ (charData S R χ hχ hR) i I β β ξ * coeffComul Γ (charData S R χ hχ hR) i I β β η :=
    fun ξ η => by rw [coeffComul_mul, Fintype.sum_subsingleton _ β]
  have h1 : coeffComul Γ (charData S R χ hχ hR) i I β β 1 = 1 := by
    rw [coeffComul_one, Matrix.one_apply_eq, one_smul]
  let f : (⨂[ℂ] _ : S, A) →ₐ[ℂ] ⨂[ℂ] _ : S, A :=
    AlgHom.ofLinearMap (coeffComul Γ (charData S R χ hχ hR) i I β β) h1 hP
  have htop : AlgHom.equalizer f (twistAll (localChar Γ χ i I)) = ⊤ :=
    eq_top_of_single_mem (G := fun _ : S => A) _ fun z a => ?_
  · exact (htop ▸ Algebra.mem_top : ξ ∈ AlgHom.equalizer f (twistAll (localChar Γ χ i I)))
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset (comul (R := ℂ) a)
  change coeffComul Γ (charData S R χ hχ hR) i I β β (PiTensorProduct.singleAlgHom z a) =
    twistAll (localChar Γ χ i I) (PiTensorProduct.singleAlgHom z a)
  refine (coeffComul_single (G := fun _ : S => A) Γ (charData S R χ hχ hR) i I β β z a ht).trans
    (.trans ?_ (twistAll_single _ z a).symm)
  simp only [edgeRep_charData_single, charTwist, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ht,
    map_sum, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.lid_tmul]

/-- For characters the exchange coefficient is the product over the vertices of the values of the
local characters on the R-matrix. -/
theorem braidCoeff_charData (i j : L) (I J : ι) (δ α γ β : Unit × Unit) :
    braidCoeff Γ (charData S R χ hχ hR) i j I J δ α γ β =
      ∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R.1 := by
  obtain rfl : δ = α := Subsingleton.elim _ _
  obtain rfl : γ = β := Subsingleton.elim _ _
  let e : Matrix ((Unit × Unit) × (Unit × Unit)) ((Unit × Unit) × (Unit × Unit)) ℂ →* ℂ :=
    { toFun := fun M => M (δ, γ) (δ, γ)
      map_one' := Matrix.one_apply_eq _
      map_mul' := fun M N => by rw [Matrix.mul_apply, Fintype.sum_subsingleton _ (δ, γ)] }
  rw [braidCoeff_eq]
  change (e.comp (tensorMatrix ((charData S R χ hχ hR).edgeRep Γ i I)
    ((charData S R χ hχ hR).edgeRep Γ j J)).toMonoidHom) _ = _
  refine ((Finset.map_noncommProd _ _ _ _).trans (Finset.noncommProd_eq_prod _ _)).trans ?_
  refine Finset.prod_congr rfl fun z _ => ?_
  change tensorMatrix _ _ (Algebra.TensorProduct.map _ _ R.1) (δ, γ) (δ, γ) = _
  generalize R.1 = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Matrix.add_apply, ha, hb]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, tensorMatrix_tmul, Matrix.kronecker_apply,
      edgeRep_charData_single, charPair_tmul]

/-- Covariance in the lattice algebra of a family of characters. -/
theorem gauge_mul_link_charData (ξ : ⨂[ℂ] _ : S, A) (i : L) (I : ι) (α : Unit × Unit) :
    gauge Γ hΓ (charData S R χ hχ hR) ξ * link Γ hΓ (charData S R χ hχ hR) i I α =
      link Γ hΓ (charData S R χ hχ hR) i I α *
        gauge Γ hΓ (charData S R χ hχ hR) (twistAll (localChar Γ χ i I) ξ) := by
  rw [gauge_mul_link, Fintype.sum_subsingleton _ α, coeffComul_charData]

omit [Fintype S] [DecidableEq S] in
/-- The Clebsch–Gordan maps of the links of a family of characters are `1`. -/
theorem edgeCg_charData (i : L) (I J K : ι) (a : Fin ((charData S R χ hχ hR).mult I J K))
    (γ : Unit × Unit) (x : (Unit × Unit) × (Unit × Unit)) :
    (charData S R χ hχ hR).edgeCg Γ i I J K a γ x = 1 := by
  simp [GaugeData.edgeCg, charData]

omit [Fintype S] [DecidableEq S] in
/-- Functoriality on a link: only the label `I + J` occurs. -/
theorem sum_edgeCg_charData {M : Type*} [AddCommMonoid M] [Module ℂ M] (i : L) (I J : ι)
    (α β : Unit × Unit) (f : ι → Unit × Unit → M) :
    ∑ K ∈ ((charData S R χ hχ hR).mult I J).support,
      ∑ a : Fin ((charData S R χ hχ hR).mult I J K), ∑ γ,
        (charData S R χ hχ hR).edgeCg Γ i I J K a γ (α, β) • f K γ = f (I + J) ((), ()) := by
  simp only [edgeCg_charData, one_smul, Fintype.sum_subsingleton _ ((), ())]
  exact sum_single_mult (fun K => f K ((), ())) I J

/-- Functoriality on a link in the lattice algebra of a family of characters. -/
theorem link_mul_link_self_charData (i : L) (I J : ι) (α β : Unit × Unit) :
    link Γ hΓ (charData S R χ hχ hR) i I α * link Γ hΓ (charData S R χ hχ hR) i J β =
      link Γ hΓ (charData S R χ hχ hR) i (I + J) ((), ()) := by
  rw [link_mul_link_self]
  exact sum_edgeCg_charData Γ i I J α β fun K γ => link Γ hΓ (charData S R χ hχ hR) i K γ

/-- In the lattice algebra of a family of characters, the generator of a link times the generator of
the reversed link with the same label is `1`. -/
theorem link_mul_link_reverse_charData (i : L) (I : ι) (α β : Unit × Unit) :
    link Γ hΓ (charData S R χ hχ hR) i I α *
      link Γ hΓ (charData S R χ hχ hR) (Γ.reverse i) I β = 1 := by
  have h := sum_link_mul_link_reverse Γ hΓ (charData S R χ hχ hR) i I () ()
  rwa [Fintype.sum_subsingleton _ (), if_pos rfl] at h

/-- The braid relation at a vertex in the lattice algebra of a family of characters. -/
theorem link_mul_link_of_lt_charData (i j : L) (h : Γ.target i = Γ.target j)
    (hij : (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩) (I J : ι) (α β : Unit × Unit) :
    link Γ hΓ (charData S R χ hχ hR) i I α * link Γ hΓ (charData S R χ hχ hR) j J β =
      (∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R.1) •
        (link Γ hΓ (charData S R χ hχ hR) j J β * link Γ hΓ (charData S R χ hχ hR) i I α) := by
  rw [link_mul_link_of_lt Γ hΓ _ i j h hij, Fintype.sum_subsingleton _ β,
    Fintype.sum_subsingleton _ α, braidCoeff_charData]

section Lift

variable {B : Type*} [Ring B] [Algebra ℂ B] (φ : (⨂[ℂ] _ : S, A) →ₐ[ℂ] B) (u : L → ι → B)

/-- A homomorphism out of the lattice algebra of a family of characters: a homomorphism `φ`
of the gauge algebra and elements `u i I` that satisfy the relations. -/
def liftChar
    (hcov : ∀ ξ (i : L) (I : ι), φ ξ * u i I = u i I * φ (twistAll (localChar Γ χ i I) ξ))
    (hfus : ∀ (i : L) (I J : ι), u i I * u i J = u i (I + J))
    (hrev : ∀ (i : L) (I : ι), u i I * u (Γ.reverse i) I = 1)
    (hlt : ∀ (i j : L) (h : Γ.target i = Γ.target j),
      (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩ → ∀ I J : ι, u i I * u j J =
        (∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R.1) • (u j J * u i I))
    (hap : ∀ i j : L, Γ.target i ≠ Γ.target j → Γ.target i ≠ Γ.target (Γ.reverse j) →
      Γ.target (Γ.reverse i) ≠ Γ.target j → Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j) →
        ∀ I J : ι, u i I * u j J =
          (∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R.1) • (u j J * u i I)) :
    LatticeAlgebra Γ hΓ (charData S R χ hχ hR) →ₐ[ℂ] B :=
  lift Γ hΓ (charData S R χ hχ hR) φ (fun i I _ => u i I)
    (fun ξ i I α => by rw [Fintype.sum_subsingleton _ α, hcov, coeffComul_charData])
    (fun i I J α β => by
      rw [hfus]
      exact (sum_edgeCg_charData Γ i I J α β fun K _ => u i K).symm)
    (fun i I a c => by rw [Fintype.sum_subsingleton _ (), if_pos (Subsingleton.elim a c), hrev])
    (fun i I a c => by
      have h := hrev (Γ.reverse i) I
      rw [Γ.reverse_reverse] at h
      rw [Fintype.sum_subsingleton _ (), if_pos (Subsingleton.elim a c), h])
    (fun i j h hij I J α β => by
      rw [Fintype.sum_subsingleton _ β, Fintype.sum_subsingleton _ α, braidCoeff_charData,
        hlt i j h hij])
    (fun i j htt hts hst hss I J α β => by
      rw [Fintype.sum_subsingleton _ β, Fintype.sum_subsingleton _ α, braidCoeff_charData,
        hap i j htt hts hst hss])

variable {Γ hΓ φ u}
  {hcov : ∀ ξ (i : L) (I : ι), φ ξ * u i I = u i I * φ (twistAll (localChar Γ χ i I) ξ)}
  {hfus : ∀ (i : L) (I J : ι), u i I * u i J = u i (I + J)}
  {hrev : ∀ (i : L) (I : ι), u i I * u (Γ.reverse i) I = 1}
  {hlt : ∀ (i j : L) (h : Γ.target i = Γ.target j),
      (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩ → ∀ I J : ι, u i I * u j J =
        (∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R.1) • (u j J * u i I)}
  {hap : ∀ i j : L, Γ.target i ≠ Γ.target j → Γ.target i ≠ Γ.target (Γ.reverse j) →
      Γ.target (Γ.reverse i) ≠ Γ.target j → Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j) →
        ∀ I J : ι, u i I * u j J =
          (∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R.1) • (u j J * u i I)}

/-- The homomorphism `liftChar` sends the gauge transformation of `ξ` to `φ ξ`. -/
@[simp]
theorem liftChar_gauge (ξ : ⨂[ℂ] _ : S, A) :
    liftChar Γ hΓ (R := R) (hχ := hχ) φ u hcov hfus hrev hlt hap
      (gauge Γ hΓ (charData S R χ hχ hR) ξ) = φ ξ :=
  lift_gauge ξ

/-- The homomorphism `liftChar` sends the generator `U^I(i)` to `u i I`. -/
@[simp]
theorem liftChar_link (i : L) (I : ι) (α : Unit × Unit) :
    liftChar Γ hΓ (R := R) (hχ := hχ) φ u hcov hfus hrev hlt hap
      (link Γ hΓ (charData S R χ hχ hR) i I α) = u i I := by
  rw [liftChar, lift_link]

end Lift

end Hopf.LatticeAlgebra
