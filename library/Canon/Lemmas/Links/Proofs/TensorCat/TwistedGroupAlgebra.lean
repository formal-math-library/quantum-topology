import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink

/-!
# Twisted group algebras in graded vector spaces

The twisted group algebra `A(L, ψ)` of a finite subgroup `L` of `G` in the category `Vec_G^ω` of
graded vector spaces is in the library an algebra, `TensorCat.VecG.twistedGroupAlgebra`, and a
condition on the basis and the multiplication of an algebra,
`TensorCat.RightAction.IsTwistedGroupAlgebra`. The condition says that the algebra is `A(L, ψ)` up
to the names of the basis vectors.

## Main results

* `Published.Links.TensorCat.isTwistedGroupAlgebra_iff`: an algebra meets the condition exactly when
  an isomorphism of algebras takes its basis to the basis of `A(L, ψ)`.
* `Published.Links.TensorCat.nonempty_iso_twistedGroupAlgebra_iff`: an algebra is isomorphic to
  `A(L, ψ)` exactly when it is isomorphic to one that meets the condition.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped MonObj

noncomputable section

namespace Published.Links.TensorCat

open _root_.TensorCat _root_.TensorCat.VecG _root_.TensorCat.RightAction

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {A : VecG k ω} {L : Subgroup G} [Finite L]

/-- A bijection of `L` with the basis of an object that gives the degrees, back. -/
theorem degPreserving_symm (e : L ≃ A.ι) (h : ∀ a : L, A.deg (e a) = a) :
    Obj.DegPreserving A (subgroupObj ω L) e.symm := fun i => by
  obtain ⟨a, rfl⟩ := e.surjective i
  exact (congrArg Subtype.val (e.symm_apply_apply a)).trans (h a).symm

/-- An object with one basis vector in each degree of `L` is the object `⊕_{a ∈ L} δ_a`. -/
def subgroupIso (e : L ≃ A.ι) (h : ∀ a : L, A.deg (e a) = a) : A ≅ subgroupObj ω L :=
  monoIso (X := A) (Y := subgroupObj ω L) e.symm (degPreserving_symm e h) fun _ => 1

/-- The structure constants of an algebra do not change when its basis vectors are renamed. -/
theorem subgroupIso_mul [MonObj A] (e : L ≃ A.ι) (h : ∀ a : L, A.deg (e a) = a) (a b c : L) :
    mat (((subgroupIso e h).inv ⊗ₘ (subgroupIso e h).inv) ≫ μ[A] ≫ (subgroupIso e h).hom)
      (a, b) c = mat μ[A] ((e a, e b) : A.ι × A.ι) (e c) := by
  have hs := (degPreserving_symm e h).symm
  have h1 : (subgroupIso e h).inv ⊗ₘ (subgroupIso e h).inv =
      mono (Equiv.prodCongr e.symm.symm e.symm.symm) (degPreserving_prodCongr hs hs)
        fun _ => 1 * 1 := by
    refine (tensorHom_mono_mono _ hs _ _ hs _).trans ?_
    exact mono_congr (fun _ => rfl) fun _ => by simp
  rw [h1]
  refine (mat_mono_comp _ _ _ _ _ _).trans ?_
  rw [mul_one, one_mul]
  exact (mat_comp_mono _ _ (degPreserving_symm e h) _ _ _).trans (mul_one _)

/-- The condition on an algebra says that its multiplication is that of `A(L, ψ)` after its basis
vectors have been renamed. -/
theorem isTwistedGroupAlgebra_iff_mul [MonObj A] {ψ : L → L → kˣ} (e : L ≃ A.ι)
    (h : ∀ a : L, A.deg (e a) = a) : IsTwistedGroupAlgebra A L ψ e ↔
      ((subgroupIso e h).inv ⊗ₘ (subgroupIso e h).inv) ≫ μ[A] ≫ (subgroupIso e h).hom =
        twistedMul ω L ψ := by
  classical
  constructor
  · intro hA
    apply hom_ext
    rintro ⟨a, b⟩ c
    refine (subgroupIso_mul e h a b c).trans ((hA.mat_mul_apply a b (e c)).trans ?_)
    refine Eq.trans ?_ (mat_twistedMul ω L ψ (a, b) c).symm
    exact if_congr (by rw [e.apply_eq_iff_eq, eq_comm]) rfl rfl
  · intro hm
    refine ⟨h, fun a b => ?_⟩
    rw [← subgroupIso_mul e h a b (a * b), hm]
    exact (mat_twistedMul ω L ψ (a, b) (a * b)).trans (if_pos rfl)

/-- The function `ψ` of an algebra that meets the condition trivialises the cocycle: this is the
associativity of the algebra. -/
theorem isTwistedCochain_of_isTwistedGroupAlgebra [MonObj A] {ψ : L → L → kˣ} {e : L ≃ A.ι}
    (hA : IsTwistedGroupAlgebra A L ψ e) : IsTwistedCochain ω L ψ := by
  have hm := (isTwistedGroupAlgebra_iff_mul e hA.deg_eq).1 hA
  let _ := MonObj.ofIso (subgroupIso e hA.deg_eq)
  have h : twistedMul ω L ψ ▷ subgroupObj ω L ≫ twistedMul ω L ψ =
      (α_ _ _ _).hom ≫ subgroupObj ω L ◁ twistedMul ω L ψ ≫ twistedMul ω L ψ := by
    rw [← hm]
    exact MonObj.mul_assoc (subgroupObj ω L)
  intro a b c
  classical
  have h' := congrArg (fun f => mat f ((a, b), c) (a * b * c)) h
  have h1 := mat_whiskerRight_twistedMul ω L ψ (twistedMul ω L ψ) ((a, b), c) (a * b * c)
  have h2 := mat_whiskerLeft_twistedMul ω L ψ (twistedMul ω L ψ) (a, b, c) (a * b * c)
  rw [mat_twistedMul, if_pos rfl] at h1
  rw [mat_twistedMul, if_pos (mul_assoc a b c).symm] at h2
  refine Units.ext (h1.symm.trans (h'.trans ?_))
  refine (mat_associator_hom_comp _ _ _ _ _ _).trans ?_
  exact congrArg (fun t => (ω.1 a b c : k) * t) h2

/-- The renaming of the basis takes the basis vector `e a` to the basis vector `a`. -/
theorem mat_subgroupIso_hom (e : L ≃ A.ι) (h : ∀ a : L, A.deg (e a) = a) (a : L) :
    mat (subgroupIso e h).hom (e a) a = 1 :=
  if_pos (e.symm_apply_apply a)

/-- **Twisted group algebras.** An algebra in `Vec_G^ω` meets the condition
`TensorCat.RightAction.IsTwistedGroupAlgebra` for a finite subgroup `L`, a function `ψ` and a
bijection `e` of `L` with its basis exactly when `ψ` trivialises the cocycle on `L` and an
isomorphism of algebras to the twisted group algebra `TensorCat.VecG.twistedGroupAlgebra` takes the
basis vector `e a` to the basis vector `a`, for every `a` in `L`. Here `G` is a group in the lowest
universe, where the second algebra is defined. -/
theorem isTwistedGroupAlgebra_iff [MonObj A] {ψ : L → L → kˣ} {e : L ≃ A.ι} :
    IsTwistedGroupAlgebra A L ψ e ↔
      ∃ (hψ : IsTwistedCochain ω L ψ) (i : Mon.mk A ≅ twistedGroupAlgebra ω L ψ hψ),
        ∀ a : L, mat i.hom.hom (e a) a = 1 := by
  constructor
  · intro hA
    have hψ := isTwistedCochain_of_isTwistedGroupAlgebra hA
    have hm := (isTwistedGroupAlgebra_iff_mul e hA.deg_eq).1 hA
    have h1 : MonObj.ofIso (subgroupIso e hA.deg_eq) = (twistedGroupAlgebra ω L ψ hψ).mon :=
      MonObj.ext _ _ hm
    have h2 : η[A] ≫ (subgroupIso e hA.deg_eq).hom = twistedOne ω L ψ :=
      congrArg (fun m : MonObj (subgroupObj ω L) => m.one) h1
    have h3 : μ[A] ≫ (subgroupIso e hA.deg_eq).hom =
        ((subgroupIso e hA.deg_eq).hom ⊗ₘ (subgroupIso e hA.deg_eq).hom) ≫ twistedMul ω L ψ := by
      rw [← hm, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]
    exact ⟨hψ, Mon.mkIso (M := Mon.mk A) (N := twistedGroupAlgebra ω L ψ hψ)
      (subgroupIso e hA.deg_eq) h2 h3, mat_subgroupIso_hom e hA.deg_eq⟩
  · rintro ⟨hψ, i, hi⟩
    have h : ∀ a : L, A.deg (e a) = a := fun a => by
      by_contra hne
      exact one_ne_zero ((hi a).symm.trans (mat_eq_zero i.hom.hom hne))
    have hf : i.hom.hom = (subgroupIso e h).hom := by
      apply hom_ext
      intro p b
      obtain ⟨a, rfl⟩ := e.surjective p
      by_cases hab : a = b
      · subst hab
        exact (hi a).trans (mat_subgroupIso_hom e h a).symm
      · have hd : A.deg (e a) ≠ (subgroupObj ω L).deg b := fun hd =>
          hab (Subtype.ext ((h a).symm.trans hd))
        exact (mat_eq_zero i.hom.hom hd).trans (mat_eq_zero (subgroupIso e h).hom hd).symm
    refine (isTwistedGroupAlgebra_iff_mul e h).2 ?_
    have hm : μ[A] ≫ i.hom.hom = (i.hom.hom ⊗ₘ i.hom.hom) ≫ twistedMul ω L ψ :=
      i.hom.isMonHom_hom.mul_hom
    rw [hf] at hm
    refine (congrArg (fun t => ((subgroupIso e h).inv ⊗ₘ (subgroupIso e h).inv) ≫ t) hm).trans ?_
    change ((subgroupIso e h).inv ⊗ₘ (subgroupIso e h).inv) ≫
      ((subgroupIso e h).hom ⊗ₘ (subgroupIso e h).hom) ≫ twistedMul ω L ψ = _
    rw [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

/-- The algebras isomorphic to `TensorCat.VecG.twistedGroupAlgebra` are those isomorphic to an
algebra that meets the condition `TensorCat.RightAction.IsTwistedGroupAlgebra`, for the same
subgroup and the same function. -/
theorem nonempty_iso_twistedGroupAlgebra_iff (B : Mon (VecG k ω)) (ψ : L → L → kˣ) :
    (∃ hψ : IsTwistedCochain ω L ψ, Nonempty (B ≅ twistedGroupAlgebra ω L ψ hψ)) ↔
      ∃ (A : Mon (VecG k ω)) (e : L ≃ A.X.ι),
        IsTwistedGroupAlgebra A.X L ψ e ∧ Nonempty (B ≅ A) := by
  constructor
  · rintro ⟨hψ, ⟨i⟩⟩
    exact ⟨_, _, isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ, ⟨i⟩⟩
  · rintro ⟨A, e, hA, ⟨i⟩⟩
    obtain ⟨hψ, j, -⟩ := isTwistedGroupAlgebra_iff.1 hA
    exact ⟨hψ, ⟨i ≪≫ j⟩⟩

end Published.Links.TensorCat
