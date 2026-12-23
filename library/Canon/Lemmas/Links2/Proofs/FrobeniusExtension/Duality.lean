import Canon.Lemmas.Links2.Proofs.FrobeniusExtension.Reciprocity
import Canon.Lemmas.Subfactor.SubalgebraPairing
import Canon.Published2.FrobeniusExtension.Duality

/-!
# The self-duality of an algebra over a subalgebra

In the proofs every bimodule map `E` of an algebra `M` to a subalgebra `N` has an evaluation. With a
finite dual basis for `E` there are a coevaluation and the duality of `M` with itself among the
bimodules over `N`. These are the official ones, for the inclusion of `N`.

## Main results

* `evaluation_eq`: the evaluation of any bimodule map to `N`.
* `coevaluation_eq`, `exactPairing_eq`: the coevaluation and the duality.
-/

open CategoryTheory MonoidalCategory TensorProduct ModuleCat.Algebra Subfactor

universe w u

namespace Published2.Links.FrobeniusExtension

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)
  {E : M →ₗ[k] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)

/-- A linear map on `M` with values in `N`, as a map to `N`. -/
def toSubalgebra : M →ₗ[k] N where
  toFun x := ⟨E x, hEN x⟩
  map_add' x y := Subtype.ext (map_add E x y)
  map_smul' c x := Subtype.ext (map_smul E c x)

/-- A map `E` of `N`-`N`-bimodules from `M` to its subalgebra `N`, as a morphism. -/
noncomputable def subalgebraHom : algBimod N.val N.val ⟶ regularBimod k N :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun a => regularBimod.equiv k N (toSubalgebra N hEN
        ((algBimod.equiv N.val N.val).symm a))) fun a b => by rw [map_add, map_add, map_add])
    fun s t a => by
      simp only [AddMonoidHom.mk'_apply]
      rw [algBimod.equiv_symm_smul, regularBimod.smul_equiv]
      exact congrArg _ (Subtype.ext ((hEr _ t.unop.2 _).trans (congrArg (· * _) (hEl _ s.2 _))))

/-- The evaluation `M ⊗ M ⟶ N` of the proofs, `x ⊗ y ↦ E (x y)`, is the official one of `E`, for
every map `E` of `N`-`N`-bimodules from `M` to its subalgebra `N`. -/
theorem evaluation_eq :
    subalgebraBimod.evaluation N hEN hEl hEr =
      Published2.evaluation N.val (subalgebraHom N hEN hEl hEr) := by
  refine bimodTensor.hom_ext (A := N) (B := N) (C := N) fun x y => ?_
  obtain ⟨x, rfl⟩ := (algBimod.equiv N.val N.val).surjective x
  obtain ⟨y, rfl⟩ := (algBimod.equiv N.val N.val).surjective y
  exact (subalgebraBimod.evaluation_tmul N hEN hEl hEr x y).trans
    (evaluation_tmul N.val (subalgebraHom N hEN hEl hEr) x y).symm

variable {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

/-- The official Frobenius system, for the inclusion of the subalgebra `N` in `M`, of a bimodule map
`E` onto `N` and a finite dual basis. -/
noncomputable def subalgebraSystem : FrobeniusSystem N.val :=
  frobeniusSystem N.val (toSubalgebra N hEN) b bs (fun c b => Subtype.ext (hEl c c.2 b))
    (fun b c => Subtype.ext (hEr c c.2 b)) hb hbs

/-- The coevaluation `N ⟶ M ⊗ M` of the proofs, `a ↦ ∑ a b j ⊗ bs j`, is the official one. -/
theorem coevaluation_eq :
    subalgebraBimod.coevaluation N hEN b bs hb hbs =
      (subalgebraSystem N hEN hEl hEr b bs hb hbs).coevaluation := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a
  exact (subalgebraBimod.coevaluation_apply N hEN b bs hb hbs a).trans
    ((Fintype.equivFin ι).symm.sum_comp fun j => bimodTensor.tmul
      (algBimod.equiv N.val N.val (a * b j)) (algBimod.equiv N.val N.val (bs j))).symm

/-- The duality of the bimodule `M` with itself in the proofs is the official one. -/
theorem exactPairing_eq :
    subalgebraBimod.exactPairing N hEN hEl hEr b bs hb hbs =
      (subalgebraSystem N hEN hEl hEr b bs hb hbs).exactPairing := by
  unfold subalgebraBimod.exactPairing FrobeniusSystem.exactPairing
  congr 1
  · exact coevaluation_eq N hEN hEl hEr b bs hb hbs
  · exact evaluation_eq N hEN hEl hEr

end Published2.Links.FrobeniusExtension
