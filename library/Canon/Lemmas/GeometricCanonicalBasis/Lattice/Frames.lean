import Canon.Lemmas.GeometricCanonicalBasis.Lattice.Congruence
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.LisseDescent

/-!
# Local bases with congruent transition matrices

Let `E` be an extension of `ℚ_ℓ`. A locally free sheaf of `ℚ̄_ℓ`-modules with local bases whose
transition matrices are congruent to the unit matrix modulo the maximal ideal of `E` has a lattice
with constant reduction. Such bases are constructed here from a basis on a covering `f : Y ⟶ X` that
is closed and surjective: the transition matrices between a basis on `X` and the given one are
functions on `Y`, and they only have to be congruent at the points with the same image.

## Main definitions

* `CongruentFrames`: classes of local bases with congruent transition matrices.

## Main results

* `IsLocalBasis.exists_isCongruent_matrix`: a basis can be changed by a constant matrix to one that
  is congruent to the given one.
* `IsLocalBasis.congruentFrames`: the bases that are congruent to a given one on `Y`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- A reduction of a locally free sheaf of `ℚ̄_ℓ`-modules to the congruence subgroup: a class of
local bases that exist locally and differ by matrices congruent to the unit matrix. -/
structure CongruentFrames (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (F : AdicSheaf ℓ X)
    (I : Type*) [Fintype I] [DecidableEq I] where
  /-- The bases over an object. -/
  frames (V : X.ProEt) : Set (I → F.val.obj (op V))
  restrict_mem {V W : X.ProEt} (g : W ⟶ V) {e : I → F.val.obj (op V)} (he : e ∈ frames V) :
    (fun i ↦ restrictHom F g (e i)) ∈ frames W
  isLocalBasis {V : X.ProEt} {e : I → F.val.obj (op V)} (he : e ∈ frames V) : IsLocalBasis e
  isCongruent {V : X.ProEt} {e e' : I → F.val.obj (op V)} (he : e ∈ frames V) (he' : e' ∈ frames V)
    (x : V.left) : IsCongruent E (.of fun i ↦ (isLocalBasis he').value (𝟙 V) x (e i))
  exists_mem (V : X.ProEt) : ∃ S ∈ Scheme.ProEt.topology X V, ∀ ⦃W : X.ProEt⦄ (g : W ⟶ V), S g →
    (frames W).Nonempty

variable {f : Y ⟶ X} {F : AdicSheaf ℓ X} {I : Type*} [Fintype I] [DecidableEq I]
  {e : I → ((AdicSheaf.pullback ℓ f).obj F).val.obj (op (.mk (𝟙 Y)))}
  (he : IsLocalBasis e) {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}

omit [DecidableEq I] in
/-- The transition matrices of three bases. -/
theorem IsLocalBasis.matrix_eq_mul {V : X.ProEt} {n n' : I → F.val.obj (op V)}
    (hn' : IsLocalBasis n') (y : ((proEtBaseChange f).obj V).left) :
    he.matrix n y = (Matrix.of fun i ↦ hn'.value (𝟙 V) (proEtBaseChangeFst f V y) (n i)) *
      he.matrix n' y := by
  refine Matrix.ext fun i j ↦ ?_
  have h := hn'.sum_coord (𝟙 V) (n i)
  simp only [restrictHom_id] at h
  refine (congrFun (congrArg (fun s ↦ he.value (proEtToTop _) y (F.pullbackMap f (𝟙 _) s)) h.symm)
    j).trans ?_
  exact congrFun (he.value_pullbackMap_sum n' _) j

omit [DecidableEq I] in
/-- The sections with given constant coordinates. -/
theorem IsLocalBasis.matrix_sum_smul {V : X.ProEt} (m : I → F.val.obj (op V))
    (g : Matrix I I (PadicAlgCl ℓ)) (y : ((proEtBaseChange f).obj V).left) :
    he.matrix (fun i ↦ ∑ j, coefficientConst V (g i j) • m j) y = g * he.matrix m y :=
  Matrix.ext fun i j ↦ congrFun (he.value_pullbackMap_sum m fun j ↦ coefficientConst V (g i j)) j

/-- If the transition matrix is congruent at the points with the same image, then near every point a
constant change of the basis makes it congruent to the unit matrix. -/
theorem IsLocalBasis.exists_isCongruent_matrix [UniversallyClosed f] {U : X.ProEt}
    {m : I → F.val.obj (op U)} (hm : ∀ y i j, he.matrix m y i j ∈ E)
    (hE : ∀ y y', proEtBaseChangeFst f U y = proEtBaseChangeFst f U y' →
      IsCongruent E ((he.matrix m y)⁻¹ * he.matrix m y'))
    (y₀ : ((proEtBaseChange f).obj U).left) :
    ∃ (O : U.left.Opens) (n : I → F.val.obj (op (proEtOpen U O))),
      proEtBaseChangeFst f U y₀ ∈ O ∧ ∀ y, IsCongruent E (he.matrix n y) := by
  let g := (he.matrix m y₀)⁻¹
  let Z : Set ((proEtBaseChange f).obj U).left :=
    {y | ¬ ∀ i j, ‖(g * he.matrix m y) i j - (1 : Matrix I I (PadicAlgCl ℓ)) i j‖ < 1}
  have hZ : IsClosed Z := by
    refine isOpen_compl_iff.1 ?_
    simp only [Z, Set.compl_ofPred, not_not, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (((continuous_const.matrix_mul (he.continuous_matrix m)).matrix_elem i j).sub
        continuous_const).norm continuous_const
  have hE' (y i j) : (g * he.matrix m y) i j ∈ E :=
    sum_mem fun k _ ↦ mul_mem (inv_apply_mem (hm y₀) i k) (hm y k j)
  let O : U.left.Opens := ⟨(proEtBaseChangeFst f U '' Z)ᶜ,
    ((proEtBaseChangeFst f U).isClosedMap Z hZ).isOpen_compl⟩
  refine ⟨O, fun i ↦ ∑ j, coefficientConst (proEtOpen U O) (g i j) •
    restrictHom F (proEtOpenι U O) (m j), ?_, fun y ↦ ?_⟩
  · rintro ⟨y, hy, h⟩
    exact hy fun i j ↦ (isCongruent_iff.1 (hE y₀ y h.symm) i j).2
  · rw [he.matrix_sum_smul, he.matrix_restrict, isCongruent_iff]
    refine fun i j ↦ ⟨hE' _ i j, ?_⟩
    by_contra h
    refine (proEtBaseChangeFst f (proEtOpen U O) y).2 ⟨_, fun h' ↦ h (h' i j), ?_⟩
    exact congrArg (fun c : ((proEtBaseChange f).obj (proEtOpen U O)).left ⟶ U.left ↦ c y)
      (isPullback_proEtBaseChangeFst f (proEtOpenι U O)).w

/-- The sections that are congruent to a basis on a covering are congruent frames if they exist
locally. -/
def IsLocalBasis.congruentFrames [UniversallyClosed f] [Surjective f]
    (h : ∀ V : X.ProEt, ∃ S ∈ Scheme.ProEt.topology X V, ∀ ⦃W : X.ProEt⦄ (g : W ⟶ V), S g →
      ∃ n : I → F.val.obj (op W), ∀ y, IsCongruent E (he.matrix n y)) : CongruentFrames E F I where
  frames V := {n | ∀ y, IsCongruent E (he.matrix n y)}
  restrict_mem g n hn y := by
    rw [he.matrix_restrict]
    exact hn _
  isLocalBasis hn := he.of_det_ne_zero fun y ↦ (hn y).isUnit_det.ne_zero
  isCongruent hn hn' x := by
    obtain ⟨y, rfl⟩ := (proEtBaseChangeFst f _).surjective x
    have h₁ := (hn y).mul (hn' y).inv
    rwa [he.matrix_eq_mul, Matrix.mul_nonsing_inv_cancel_right _ _ (hn' y).isUnit_det] at h₁
  exists_mem V := h V

end ComparisonTheorems.GeometricCanonicalBasis
