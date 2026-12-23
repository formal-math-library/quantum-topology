import Canon.FoamCategories.Webster.Cups
import Canon.Lemmas.FurtherTheory.Webster.EmptyRowBimodule
import Canon.Lemmas.FloerLinks.Webster.Moves.CastBlocks
import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.KTheory.GradedSum

/-!
# A cup over the empty row is the coevaluation

Over the ground field, tensoring with a finite-dimensional bimodule is taking linear maps out of its
dual. So a functor of a cup with no strand outside it takes a complex of vector spaces to the linear
maps out of the module `L_λ` of its two ends, up to the shifts, as soon as `L_λ` is isomorphic to
its reflected dual: then it is the coevaluation of Webster's Definition 7.4. A line is isomorphic to
its reflected dual, because a character takes the same value at a diagram and at its reflection.

## Main results

* `FurtherTheory.WebsterCups.tensorIsoLinearMaps`: tensoring with a bimodule over the ground field.
* `FurtherTheory.WebsterCups.character_flip`: characters do not see the reflection of diagrams.
* `FurtherTheory.WebsterCups.nonempty_iso_derivedHom_of_isCup`: the functor of a cup, for any
  isomorphism of `L_λ` with its reflected dual.
* `FurtherTheory.WebsterCups.nonempty_iso_coevaluationFunctor_of_isCup`: the case of a line.
-/

universe u v

open CategoryTheory MulOpposite
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.WebsterCups

section Scalars

open FoamCat.Webster
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : GradedBimodule 𝒜 ℬ ℤ) (L : GradedModuleCatB ℬ)
  (hA : Function.Surjective (algebraMap k A))
  (η : L →+ (RestrictScalars k A P.carrier →ₗ[k] k))
  (hη : ∀ (b : B) (y : L) (p : P.carrier), η (b • y) p = η y (op b • p : P.carrier))

omit [GradedAlgebra 𝒜] in
include hη in
/-- A pairing of a bimodule with a left module respects the scalars. -/
theorem dual_smul (r : k) (y : L) : η (algebraMap k B r • y) = r • η y :=
  LinearMap.ext fun p => by
    refine (hη _ y p).trans (Eq.trans ?_ ((η y).map_smul r p))
    exact congrArg (η y) (P.central r p).symm

/-- A tensor `m ⊗ p` gives the linear map `y ↦ ⟨y, p⟩ m`. -/
def dualMap (M : GradedModuleCatB 𝒜) (x : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    GradedModuleCatB.linearMaps k B A L M :=
  ⟨AddMonoidHom.mk' (fun y => tensorFormMap φ hφ ψ hψ P hA (η y) M x) fun y y' =>
      DFunLike.congr_fun (balanced_ext (f := tensorFormMap φ hφ ψ hψ P hA (η (y + y')) M)
        (g := tensorFormMap φ hφ ψ hψ P hA (η y) M + tensorFormMap φ hφ ψ hψ P hA (η y') M)
        fun m p => (congrArg (algebraMap k A · • (show M from m))
          (LinearMap.congr_fun (map_add η y y') p)).trans
            ((congrArg (· • (show M from m)) (map_add (algebraMap k A) _ _)).trans
              (add_smul _ _ _))) x,
    fun r y => DFunLike.congr_fun (balanced_ext
        (f := tensorFormMap φ hφ ψ hψ P hA (η (algebraMap k B r • y)) M)
        (g := (DistribSMul.toAddMonoidHom M.carrier (algebraMap k A r)).comp
          (tensorFormMap φ hφ ψ hψ P hA (η y) M)) fun m p =>
          (congrArg (algebraMap k A · • (show M from m))
            (LinearMap.congr_fun (dual_smul P L η hη r y) p)).trans
            ((congrArg (· • (show M from m)) (map_mul (algebraMap k A) r _)).trans
              (mul_smul _ _ _))) x⟩

variable [Module.Finite k (RestrictScalars k A P.carrier)]

/-- It is injective when the left module is the dual of the bimodule. -/
theorem dualMap_injective (hbij : Function.Bijective η) (M : GradedModuleCatB 𝒜) :
    Function.Injective (dualMap φ hφ ψ hψ P L hA η hη M) := by
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_restrictScalars P
  choose y hy using fun a => hbij.2 (b.coord a)
  intro x x' h
  have key : ∀ a, tensorFormMap φ hφ ψ hψ P hA (b.coord a) M x =
      tensorFormMap φ hφ ψ hψ P hA (b.coord a) M x' := fun a => by
    rw [← hy a]
    exact congrArg (fun f : GradedModuleCatB.linearMaps k B A L M => f.1 (y a)) h
  refine (sum_tensorOf_tensorFormMap φ hφ ψ hψ P hA b M x).symm.trans
    (Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
      (sum_tensorOf_tensorFormMap φ hφ ψ hψ P hA b M x'))
  exact congrArg (fun m => tensorOf φ hφ ψ hψ P M m (b a)) (key a)

/-- It is surjective when the left module is the dual of the bimodule. -/
theorem dualMap_surjective (hbij : Function.Bijective η) (M : GradedModuleCatB 𝒜) :
    Function.Surjective (dualMap φ hφ ψ hψ P L hA η hη M) := by
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_restrictScalars P
  choose y hy using fun a => hbij.2 (b.coord a)
  intro f
  refine ⟨∑ a, tensorOf φ hφ ψ hψ P M (f.1 (y a)) (b a), Subtype.ext (AddMonoidHom.ext fun z => ?_)⟩
  have hz : ∑ a, algebraMap k B (η z (b a)) • y a = z := hbij.1 (b.ext fun c => by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single c]
    · rw [dual_smul P L η hη, hy, LinearMap.smul_apply, Module.Basis.coord_apply, b.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro a _ hac
      rw [dual_smul P L η hη, hy, LinearMap.smul_apply, Module.Basis.coord_apply, b.repr_self,
        Finsupp.single_eq_of_ne hac, smul_zero]
    · exact fun h => absurd (Finset.mem_univ c) h)
  refine (map_sum (tensorFormMap φ hφ ψ hψ P hA (η z) M) _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun a _ => (f.2 (η z (b a)) (y a)).symm) ?_
  rw [← map_sum, hz]

omit [Module.Finite k (RestrictScalars k A P.carrier)] in
/-- It respects the actions. -/
theorem dualMap_smul (M : GradedModuleCatB 𝒜) (b : B) (x : (bimoduleFunctor φ hφ ψ hψ P).obj M)
    (y : L) : (dualMap φ hφ ψ hψ P L hA η hη M (b • x)).1 y =
      (dualMap φ hφ ψ hψ P L hA η hη M x).1 (unop (ψ b) • y) :=
  DFunLike.congr_fun (balanced_ext
    (f := (tensorFormMap φ hφ ψ hψ P hA (η y) M).comp (rightAct (A := A) (ψ b)))
    (g := tensorFormMap φ hφ ψ hψ P hA (η (unop (ψ b) • y)) M) fun m p =>
      congrArg (algebraMap k A · • (show M from m)) (hη (unop (ψ b)) y p).symm) x

omit [Module.Finite k (RestrictScalars k A P.carrier)] in
/-- It keeps degrees when the degrees that pair add up to `0`. -/
theorem dualMap_mem (hdeg : ∀ i j, i + j ≠ 0 → ∀ y ∈ L.deg i, ∀ p ∈ P.deg j, η y p = 0)
    (M : GradedModuleCatB 𝒜) {n : ℤ} {x : (bimoduleFunctor φ hφ ψ hψ P).obj M}
    (hx : x ∈ ((bimoduleFunctor φ hφ ψ hψ P).obj M).deg n) :
    dualMap φ hφ ψ hψ P L hA η hη M x ∈ GradedModuleCatB.linearMapsDeg L M n := by
  intro j y hy
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
    suffices h : algebraMap k A (η y p) • (show M from m) ∈ M.deg (j + (a + b)) from h
    by_cases hj : j + b = 0
    · rw [add_left_comm, hj, add_comm]
      exact M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 _) hm
    · rw [hdeg j b hj y hy p hp, map_zero, zero_smul]
      exact zero_mem _
  | zero =>
    exact (congrArg (· ∈ M.deg (j + n)) (map_zero (tensorFormMap φ hφ ψ hψ P hA (η y) M))).mpr
      (zero_mem _)
  | add x x' _ _ hx hx' =>
    exact (congrArg (· ∈ M.deg (j + n)) (map_add (tensorFormMap φ hφ ψ hψ P hA (η y) M) x x')).mpr
      (add_mem hx hx')
  | neg x _ hx =>
    exact (congrArg (· ∈ M.deg (j + n)) (map_neg (tensorFormMap φ hφ ψ hψ P hA (η y) M) x)).mpr
      (neg_mem hx)

variable [Module.Finite k (RestrictScalars k B L)]

/-- **Tensoring with a bimodule is taking linear maps out of its dual**, over an algebra of
scalars. -/
def tensorIsoLinearMaps (hbij : Function.Bijective η)
    (hdeg : ∀ i j, i + j ≠ 0 → ∀ y ∈ L.deg i, ∀ p ∈ P.deg j, η y p = 0) :
    finiteBimoduleFunctor φ hφ ψ hψ P ≅ GradedModuleCatB.linearMapsFunctor ψ hψ L :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (GradedModuleCatB.isoOfBijective
      (GradedModuleCatB.ofLinearMap
        { toFun := dualMap φ hφ ψ hψ P L hA η hη M.obj
          map_add' := fun x x' => Subtype.ext (AddMonoidHom.ext fun y =>
            map_add (tensorFormMap φ hφ ψ hψ P hA (η y) M.obj) x x')
          map_smul' := fun b x => Subtype.ext (AddMonoidHom.ext fun y =>
            dualMap_smul φ hφ ψ hψ P L hA η hη M.obj b x y) }
        fun _ _ hx => dualMap_mem φ hφ ψ hψ P L hA η hη hdeg M.obj hx)
      ⟨dualMap_injective φ hφ ψ hψ P L hA η hη hbij M.obj,
        dualMap_surjective φ hφ ψ hψ P L hA η hη hbij M.obj⟩))
    fun f => ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x =>
      Subtype.ext (AddMonoidHom.ext fun y =>
        tensorFormMap_natural φ hφ ψ hψ P hA (η y) f.hom x))

end Scalars

section Characters

open KLR

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}
  {ls : Fin n → I → ℕ} {ν : Multiset I} (χ : StendhalAlgebra Q ls ν →ₐ[k] k)

/-- A character is zero on the diagrams between different arrangements. -/
theorem character_eq_zero {s t : StendhalTriple ls ν} (h : s ≠ t) {x : StendhalAlgebra Q ls ν}
    (hx : StendhalAlgebra.idem Q ls t * x * StendhalAlgebra.idem Q ls s = x) : χ x = 0 := by
  rw [← hx, map_mul, map_mul, mul_right_comm, ← map_mul,
    StendhalAlgebra.idem_mul_idem_of_ne Q ls h.symm, map_zero, zero_mul]

/-- **A character does not see the reflection of diagrams.** -/
theorem character_flip (x : StendhalAlgebra Q ls ν) :
    χ (StendhalAlgebra.flip Q ls x) = χ x := by
  obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q ls x
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, StendhalAlgebra.flip_algebraMap]
  | grade1 g =>
    have hstep : ∀ {m : Fin n} {s t : StendhalTriple ls ν} (h : s.Step m t),
        χ (StendhalAlgebra.up Q ls h) = 0 ∧ χ (StendhalAlgebra.down Q ls h) = 0 := by
      intro m s t h
      have hne : s ≠ t := fun e => by
        have := h.kappa_eq
        rw [e] at this
        omega
      exact ⟨character_eq_zero χ hne (StendhalAlgebra.idem_mul_up_mul_idem Q ls h),
        character_eq_zero χ hne.symm (StendhalAlgebra.idem_mul_down_mul_idem Q ls h)⟩
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact congrArg χ (StendhalAlgebra.flip_idem Q ls s)
    · exact congrArg χ (StendhalAlgebra.flip_dot Q ls a s)
    · refine (congrArg χ (StendhalAlgebra.flip_cross Q ls a s h)).trans ?_
      suffices e : χ (StendhalAlgebra.cross Q ls a (s.swap a) h) =
        χ (StendhalAlgebra.cross Q ls a s h) from e
      by_cases hs : s.swap a = s
      · rw [StendhalAlgebra.cross_cast Q ls hs]
      · rw [character_eq_zero χ (Ne.symm hs) (StendhalAlgebra.idem_mul_cross_mul_idem Q ls a s h),
          character_eq_zero χ (s := s.swap a) (by rwa [ne_eq, StendhalTriple.swap_swap])
            (StendhalAlgebra.idem_mul_cross_mul_idem Q ls a (s.swap a) h)]
    · exact (congrArg χ (StendhalAlgebra.flip_up Q ls h)).trans ((hstep h).2.trans (hstep h).1.symm)
    · exact (congrArg χ (StendhalAlgebra.flip_down Q ls h)).trans
        ((hstep h).1.trans (hstep h).2.symm)
  | mul p q hp hq => rw [map_mul, StendhalAlgebra.flip_mul, map_mul, map_mul, hp, hq, mul_comm]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

end Characters

section Line

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M] {g : M}

/-- An algebra acts on a line by a character. -/
theorem exists_character_of_line (hne : g ≠ 0)
    (hspan : ∀ x : M, ∃ r : k, x = algebraMap k A r • g) :
    ∃ (χ : A →ₐ[k] k) (c : RestrictScalars k A M ≃ₗ[k] k),
      ∀ (a : A) (x : M), c (a • x : M) = χ a * c x := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  let e : k ≃ₗ[k] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k M g)
    ⟨smul_left_injective k hne, fun x => (hspan x).imp fun _ h => h.symm⟩
  let c : M ≃ₗ[k] k := e.symm
  have hc : ∀ r : k, c (r • g) = r := e.symm_apply_apply
  have h1 : c g = 1 := by rw [← hc 1, one_smul]
  have hcomm : ∀ (a : A) (r : k) (x : M), a • r • x = r • a • x := fun a r x => by
    show a • algebraMap k A r • x = algebraMap k A r • a • x
    rw [← mul_smul, ← Algebra.commutes, mul_smul]
  have hac : ∀ (a : A) (x : M), c (a • x) = c (a • g) * c x := fun a x => by
    obtain ⟨r, hr⟩ := hspan x
    obtain rfl : x = r • g := hr
    rw [hcomm, map_smul, hc, smul_eq_mul, mul_comm]
  exact ⟨AlgHom.ofLinearMap
    { toFun := fun a => c (a • g)
      map_add' := fun a b => by rw [add_smul, map_add]
      map_smul' := fun r a => by rw [Algebra.smul_def, mul_smul]; exact c.map_smul r _ }
    (by simpa using h1) fun a b => by
      show c ((a * b) • g) = c (a • g) * c (b • g)
      rw [mul_smul, hac], c, hac⟩

end Line

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (castBlock)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] {w : List I}
  {lam mu : I → ℕ}

/-- The inverse of a bijection that keeps degrees keeps degrees. -/
theorem symm_mem_deg {k : Type*} {A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B}
    [GradedAlgebra ℬ] {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (e : M.carrier ≃+ N.carrier) (he : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → e x ∈ N.deg n)
    {n : ℤ} {y : N.carrier} (hy : y ∈ N.deg n) : e.symm y ∈ M.deg n := by
  obtain ⟨x, rfl⟩ := e.surjective y
  have h := component_map M.isInternal N.isInternal (e : M.carrier →+ N.carrier)
    (fun _ _ => he) n x
  rw [AddMonoidHom.coe_coe, GradedModule.component_of_mem N.isInternal hy] at h
  rw [e.symm_apply_apply, e.injective h]
  exact GradedModule.component_mem M.isInternal n x

/-- A functor isomorphic to the linear maps out of `L_λ`, applied to each term of a complex and
shifted, is the complex of linear maps. -/
def termwiseShiftIso {F : EmptyMod C Q D ⥤ Mod C Q D ![lam, mu] (content C w lam)} [F.Additive]
    (hF : IsDegreeBounded C Q D F)
    (e : F ≅ GradedModuleCatB.linearMapsFunctor (TensorProductAlgebra.flipHom Q ![lam, mu])
      (unop_flipHom_mem_grading C Q D w lam mu) (pairModule C Q D w lam mu)) (a t : ℤ) :
    termwise F hF ⋙ shiftComplex C Q D ![lam, mu] (content C w lam) a t ≅
      homComplex C Q D w lam mu a t :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
    (Functor.isoWhiskerLeft (scaledComplexes C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0).ι
      (Functor.isoWhiskerRight ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso t).symm
          ((gradingShift C Q D ![lam, mu] (content C w lam) (-a)).mapHomologicalComplex
            (ComplexShape.up ℤ)) ≪≫
        Functor.isoWhiskerLeft (shiftFunctor (CochainComplex (EmptyMod C Q D) ℤ) t)
          (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
            ((gradingShift C Q D ![lam, mu] (content C w lam) (-a)).mapHomologicalComplex
              (ComplexShape.up ℤ)))))

/-- The derived tensor product with a bimodule whose dual is `L_λ`, shifted, is the functor of the
linear maps out of `L_λ`. -/
theorem nonempty_shift_iso_derivedHom
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0)
      (grading C Q D ![lam, mu] (content C w lam)) ℤ}
    {K : ScaledDerivedCategory C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0 ⥤
      ScaledDerivedCategory C Q D ![lam, mu] (content C w lam)} (hK : IsDerivedTensor P K)
    (η : pairModule C Q D w lam mu →+ (RestrictScalars k
      (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) (0 : Multiset I)) P.carrier →ₗ[k] k))
    (hη : ∀ (b : Block C Q w lam mu) y (p : P.carrier),
      η (b • y) p = η y (MulOpposite.op b • p : P.carrier)) (hbij : Function.Bijective η)
    (hdeg : ∀ i j, i + j ≠ 0 → ∀ y ∈ (pairModule C Q D w lam mu).deg i, ∀ p ∈ P.deg j,
      η y p = 0) (a t : ℤ) :
    Nonempty (K ⋙ shift C Q D ![lam, mu] (content C w lam) a t ≅
      derivedHom C Q D w lam mu a t) := by
  obtain ⟨hP, α, hα⟩ := hK
  have hA : Function.Surjective (algebraMap k
    (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) (0 : Multiset I))) :=
      surjective_algebraMap_empty Q _ _
  obtain ⟨_, β, hβ⟩ := isDerivedTensor_scalarTensor P hA
  let W := scaledQuasiIso C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0
  let W' := scaledQuasiIso C Q D ![lam, mu] (content C w lam)
  let T := termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)
  let S := shift C Q D ![lam, mu] (content C w lam) a t
  let e₁ : K ≅ scalarTensor P hA :=
    Functor.leftDerivedUnique (LF := K) (LF' := scalarTensor P hA) (α := α) (α'₂ := β) (W := W)
  let e := termwiseShiftIso (isDegreeBounded_tensorWith C Q D P)
    (tensorIsoLinearMaps _ _ _ _ P (pairModule C Q D w lam mu) hA η hη hbij hdeg) a t
  let e₂ : W.Q ⋙ scalarTensor P hA ≅ T ⋙ W'.Q := eqToIso (Localization.Construction.fac _ _)
  let e₃ : W'.Q ⋙ S ≅ shiftComplex C Q D ![lam, mu] (content C w lam) a t ⋙ W'.Q :=
    eqToIso (Localization.Construction.fac _ _)
  let e₄ : W.Q ⋙ derivedHom C Q D w lam mu a t ≅ homComplex C Q D w lam mu a t ⋙ W'.Q :=
    eqToIso (Localization.Construction.fac _ _)
  let _ : Localization.Lifting W.Q W (T ⋙ W'.Q ⋙ S) (scalarTensor P hA ⋙ S) :=
    ⟨Functor.isoWhiskerRight e₂ S⟩
  let _ : Localization.Lifting W.Q W (homComplex C Q D w lam mu a t ⋙ W'.Q)
    (derivedHom C Q D w lam mu a t) := ⟨e₄⟩
  exact ⟨Functor.isoWhiskerRight e₁ S ≪≫ Localization.liftNatIso W.Q W (T ⋙ W'.Q ⋙ S)
    (homComplex C Q D w lam mu a t ⋙ W'.Q) _ _
    (Functor.isoWhiskerLeft T e₃ ≪≫ Functor.isoWhiskerRight e W'.Q)⟩

/-- The same for one block of a functor, along a renaming of the blocks. -/
theorem nonempty_eval_iso_derivedHom {ν : Multiset I} {ls : Fin 0 → I → ℕ}
    (hν : ν = content C w lam) (hls : ls = Fin.elim0)
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls 0) (grading C Q D ![lam, mu] ν) ℤ}
    {K : ScaledDerivedCategory C Q D ls 0 ⥤ ScaledDerivedCategory C Q D ![lam, mu] ν}
    (hK : IsDerivedTensor P K)
    (η : pairModule C Q D w lam mu →+
      (RestrictScalars k (TensorProductAlgebra Q ls (0 : Multiset I)) P.carrier →ₗ[k] k))
    (hη : ∀ b y (p : P.carrier), η (blockEquiv Q ![lam, mu] hν b • y) p =
      η y (MulOpposite.op b • p : P.carrier)) (hbij : Function.Bijective η)
    (hdeg : ∀ i j, i + j ≠ 0 → ∀ y ∈ (pairModule C Q D w lam mu).deg i, ∀ p ∈ P.deg j,
      η y p = 0) {a t : ℤ} {Φ : Cat C Q D ls ⥤ Cat C Q D ![lam, mu]}
    (e : Φ ⋙ Pi.eval _ ν ≅ Pi.eval _ 0 ⋙ K ⋙ shift C Q D ![lam, mu] ν a t) :
    Nonempty (Φ ⋙ Pi.eval _ (content C w lam) ≅
      Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D hls (rfl : (0 : Multiset I) = 0) ⋙
        derivedHom C Q D w lam mu a t) := by
  subst hν hls
  obtain ⟨e'⟩ := nonempty_shift_iso_derivedHom hK η hη hbij hdeg a t
  exact ⟨e ≪≫ Functor.isoWhiskerLeft _ (e' ≪≫ (Functor.leftUnitor _).symm)⟩

variable [DecidableEq I]

variable (C Q D w lam mu) in
/-- The bimodule of a cup over the empty row and `L_λ` are the same vector space. -/
def cupVector :
    RestrictScalars k (TensorProductAlgebra Q (![lam, mu] ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
        (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0).carrier ≃ₗ[k]
      RestrictScalars k (Block C Q w lam mu) (pairModule C Q D w lam mu) where
  toAddEquiv := (pairEquiv Q C D w lam mu).symm
  map_smul' r p := (pairEquiv Q C D w lam mu).symm_apply_eq.2 (by
    have h := pairEquiv_smul Q C D w lam mu (algebraMap k _ r) ((pairEquiv Q C D w lam mu).symm p)
    rw [AlgEquiv.commutes] at h
    exact (h.trans (congrArg (algebraMap k (EmptyRowAlgebra Q C w lam mu) r • ·)
      ((pairEquiv Q C D w lam mu).apply_symm_apply p))).symm)

/-- A diagram below the cup acts on `L_λ` as its reflection. -/
theorem cupVector_op_smul (hν : 0 + capContent C w ![lam, mu] (0 : Fin 1) = content C w lam)
    (b : BelowBlock Q C w lam mu) (p : (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0).carrier) :
    cupVector C Q D w lam mu (MulOpposite.op b • p :
        (cupBimodule C Q D w ![lam, mu] (0 : Fin 1) 0).carrier) =
      (TensorProductAlgebra.flip Q ![lam, mu] (blockEquiv Q ![lam, mu] hν b) •
        (show pairModule C Q D w lam mu from cupVector C Q D w lam mu p) :
          pairModule C Q D w lam mu) := by
  refine (pairEquiv Q C D w lam mu).symm_apply_eq.2 (Eq.symm ?_)
  have h := pairEquiv_smul Q C D w lam mu (1 ⊗ₜ TensorProductAlgebra.flip Q ![lam, mu] b)
    ((pairEquiv Q C D w lam mu).symm p)
  rw [emptyRowEquiv_one_tmul, belowEquiv_flip] at h
  exact h.trans (congrArg ((1 ⊗ₜ TensorProductAlgebra.flip Q ![lam, mu] b :
    EmptyRowAlgebra Q C w lam mu) • ·) ((pairEquiv Q C D w lam mu).apply_symm_apply p))

/-- **A cup over the empty row is the functor of the linear maps out of `L_λ`**, when `L_λ` is
isomorphic to its reflected dual. -/
theorem nonempty_iso_derivedHom_of_isCup [Fintype I]
    (δ : pairModule C Q D w lam mu →+
      (RestrictScalars k (Block C Q w lam mu) (pairModule C Q D w lam mu) →ₗ[k] k))
    (hδ : ∀ (b : Block C Q w lam mu) y (x : pairModule C Q D w lam mu), δ (b • y) x =
      δ y (TensorProductAlgebra.flip Q ![lam, mu] b • x : pairModule C Q D w lam mu))
    (hbij : Function.Bijective δ)
    (hdeg : ∀ i j, i + j ≠ 0 → ∀ y ∈ (pairModule C Q D w lam mu).deg i,
      ∀ x ∈ (pairModule C Q D w lam mu).deg j, δ y x = 0)
    {Φ : Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ![lam, mu]}
    (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ) :
    Nonempty (Φ ⋙ Pi.eval _ (content C w lam) ≅
      Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D
          (Subsingleton.elim (![lam, mu] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
          (rfl : (0 : Multiset I) = 0) ⋙
        derivedHom C Q D w lam mu (D * twoRho C w lam) (-(twoRhoCheck C w lam : ℤ))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h.1 0
  have hν : 0 + capContent C w ![lam, mu] (0 : Fin 1) = content C w lam := zero_add _
  exact nonempty_eval_iso_derivedHom hν (Subsingleton.elim _ _) hK
    ((cupVector C Q D w lam mu).dualMap.toLinearMap.toAddMonoidHom.comp δ)
    (fun b y p => (hδ _ y _).trans (congrArg (δ y) (cupVector_op_smul hν b p).symm))
    ((cupVector C Q D w lam mu).dualMap.bijective.comp hbij)
    (fun i j hij y hy p hp => hdeg i j hij y hy _ (symm_mem_deg (pairEquiv Q C D w lam mu)
      (pairEquiv_mem_deg Q C D w lam mu) hp)) e

/-- **A cup over the empty row is the coevaluation**, when `L_λ` is a line in degree `0`. -/
theorem nonempty_iso_coevaluationFunctor_of_isCup [Fintype I] {lam : I → ℕ}
    {g : (pairModule C Q D w lam (dualWeight C w lam)).carrier} (hg : g ≠ 0)
    (hgd : g ∈ (pairModule C Q D w lam (dualWeight C w lam)).deg 0)
    (hspan : ∀ x : (pairModule C Q D w lam (dualWeight C w lam)).carrier,
      ∃ r : k, x = algebraMap k (Block C Q w lam (dualWeight C w lam)) r • g)
    {Φ : Cat C Q D (![lam, dualWeight C w lam] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D ![lam, dualWeight C w lam]}
    (h : IsCup C D Q w ![lam, dualWeight C w lam] (0 : Fin 1) Φ) :
    Nonempty (Φ ⋙ Pi.eval _ (content C w lam) ≅
      Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D
          (Subsingleton.elim (![lam, dualWeight C w lam] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
          (rfl : (0 : Multiset I) = 0) ⋙ coevaluationFunctor C Q D w lam) := by
  let L := pairModule C Q D w lam (dualWeight C w lam)
  obtain ⟨χ, c, hc⟩ := exists_character_of_line hg hspan
  have hflip : ∀ b, χ (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam] b) = χ b := by
    intro b
    obtain ⟨b, rfl⟩ := TensorProductAlgebra.mk_surjective Q _ b
    rw [TensorProductAlgebra.flip_mk]
    exact character_flip (χ.comp (TensorProductAlgebra.mk Q _)) b
  have h0 : ∀ n, n ≠ 0 → ∀ x ∈ L.deg n, x = 0 := fun n hn x hx => by
    obtain ⟨r, rfl⟩ := hspan x
    have hr := L.smul_mem (SetLike.algebraMap_mem_graded
      (grading C Q D ![lam, dualWeight C w lam] (content C w lam)) r) hgd
    rw [← GradedModule.component_of_mem L.isInternal hx]
    exact GradedModule.component_of_mem_ne L.isInternal hr (by omega)
  refine nonempty_iso_derivedHom_of_isCup (AddMonoidHom.mk' (fun y => c y • c.toLinearMap)
    fun y y' => ?_) (fun b y x => ?_) ⟨fun y y' hy => ?_, fun θ => ?_⟩
    (fun i j hij y hy x hx => ?_) h
  · exact (congrArg (· • c.toLinearMap) (map_add c y y')).trans (add_smul _ _ _)
  · suffices e : c (b • y : L) * c x =
        c y * c (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam] b • x : L) from e
    rw [hc, hc, hflip, mul_left_comm, mul_assoc]
  · have e := LinearMap.congr_fun hy (c.symm 1)
    have e : c y * c (c.symm 1) = c y' * c (c.symm 1) := e
    rw [c.apply_symm_apply, mul_one, mul_one] at e
    exact c.injective e
  · refine ⟨c.symm (θ (c.symm 1)), LinearMap.ext fun x => ?_⟩
    suffices e : c (c.symm (θ (c.symm 1))) * c x = θ x from e
    rw [c.apply_symm_apply, mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      c.symm_apply_apply]
  · suffices e : c y * c x = 0 from e
    by_cases hi : i = 0
    · rw [h0 j (by omega) x hx]
      exact (congrArg (c y * ·) (map_zero c)).trans (mul_zero _)
    · rw [h0 i hi y hy]
      exact (congrArg (· * c x) (map_zero c)).trans (zero_mul _)

end FurtherTheory.WebsterCups
