/-
The Grothendieck group of Webster's tensor product algebra, formed with right modules.
-/
import Canon.Lemmas.KLR.TensorProductEuler
import Canon.Lemmas.KTheory.GradedK0Equiv
import Canon.RepresentationTheory.Modular.Graded

/-!
# Webster's right modules

Webster forms the Grothendieck group of the algebra `T^λ` with graded right modules, the library
with left modules. The reflection of diagrams is an anti-automorphism of `T^λ` and takes one to the
other.

## Main results

* `KLR.TensorProductAlgebra.K0.exists_addEquiv_rightModules`: it identifies the two Grothendieck
  groups, the projective modules of the Stendhal triples and the Euler forms.
-/

universe u v

open CategoryTheory DirectSum LaurentPolynomial MulOpposite GradedModuleCatB

namespace KLR.TensorProductAlgebra

section Reflection

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The reflection of diagrams, as an isomorphism of `T^λ` with its opposite. -/
private noncomputable def flipEquiv :
    TensorProductAlgebra Q lam ν ≃+* (TensorProductAlgebra Q lam ν)ᵐᵒᵖ where
  toFun x := op (flip Q lam x)
  invFun y := flip Q lam (unop y)
  left_inv x := flip_flip Q lam x
  right_inv y := unop_injective (flip_flip Q lam (unop y))
  map_mul' x y := unop_injective (flip_mul Q lam x y)
  map_add' x y := unop_injective (map_add (flip Q lam) x y)

/-- The reflection fixes the scalars. -/
private theorem flipEquiv_algebraMap (r : k) :
    flipEquiv Q lam (algebraMap k (TensorProductAlgebra Q lam ν) r) =
      algebraMap k (TensorProductAlgebra Q lam ν)ᵐᵒᵖ r :=
  (flipHom Q lam).commutes r

end Reflection

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

section Conjugation

variable {Q lam} {M N P P' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup P'] [Module (TensorProductAlgebra Q lam ν)ᵐᵒᵖ M]
  [Module (TensorProductAlgebra Q lam ν)ᵐᵒᵖ N] [Module (TensorProductAlgebra Q lam ν) P]
  [Module (TensorProductAlgebra Q lam ν) P']

/-- A linear map between right modules, as a linear map between the left modules on which diagrams
act through their reflections. -/
private noncomputable def toLeft (e : M ≃+ P)
    (hs : ∀ (a : TensorProductAlgebra Q lam ν) x, e (flipEquiv Q lam a • x) = a • e x)
    (e' : N ≃+ P')
    (hs' : ∀ (a : TensorProductAlgebra Q lam ν) x, e' (flipEquiv Q lam a • x) = a • e' x)
    (f : M →ₗ[(TensorProductAlgebra Q lam ν)ᵐᵒᵖ] N) : P →ₗ[TensorProductAlgebra Q lam ν] P' where
  toFun x := e' (f (e.symm x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← hs, e.symm_apply_apply, e.symm_apply_apply, map_smul, hs', RingHom.id_apply]

/-- A linear map between the left modules, as a linear map between the right modules. -/
private noncomputable def toRight (e : M ≃+ P)
    (hs : ∀ (a : TensorProductAlgebra Q lam ν) x, e (flipEquiv Q lam a • x) = a • e x)
    (e' : N ≃+ P')
    (hs' : ∀ (a : TensorProductAlgebra Q lam ν) x, e' (flipEquiv Q lam a • x) = a • e' x)
    (f : P →ₗ[TensorProductAlgebra Q lam ν] P') : M →ₗ[(TensorProductAlgebra Q lam ν)ᵐᵒᵖ] N where
  toFun x := e'.symm (f (e x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' b x := e'.injective (by
    obtain ⟨a, rfl⟩ := (flipEquiv Q lam).surjective b
    rw [e'.apply_symm_apply, hs, map_smul, RingHom.id_apply, hs', e'.apply_symm_apply])

end Conjugation

variable {c d Q lam} in
/-- The maps between two right modules that raise degrees by `n` are those between the left modules
on which diagrams act through their reflections. -/
private noncomputable def homEquiv
    {M N : GradedModuleCatB (GradedAlgebra.opGrading (grading c d Q lam ν))}
    {P P' : GradedModuleCatB (grading c d Q lam ν)} (e : M ≃+ P)
    (he : ∀ n x, e x ∈ P.deg n ↔ x ∈ M.deg n)
    (hs : ∀ (a : TensorProductAlgebra Q lam ν) x, e (flipEquiv Q lam a • x) = a • e x)
    (e' : N ≃+ P') (he' : ∀ n x, e' x ∈ P'.deg n ↔ x ∈ N.deg n)
    (hs' : ∀ (a : TensorProductAlgebra Q lam ν) x, e' (flipEquiv Q lam a • x) = a • e' x) (n : ℤ) :
    (M ⟶ N⟦-n⟧) ≃ₗ[k] (P⟦n⟧ ⟶ P') where
  toFun f := ⟨toLeft e hs e' hs' f.1, fun m (x : P) hx => by
    obtain ⟨x, rfl⟩ := e.surjective x
    have h : f.1 x ∈ N.deg (m - n - -n) := f.2 (m - n) x ((he _ x).1 hx)
    rw [sub_neg_eq_add, sub_add_cancel] at h
    exact (congrArg (fun y => e' (f.1 y) ∈ P'.deg m) (e.symm_apply_apply x)).mpr ((he' m _).2 h)⟩
  map_add' f g := hom_ext_apply fun x => map_add e' _ _
  map_smul' r f := hom_ext_apply fun (x : P) =>
    (congrArg (fun b => e' (b • f.1 (e.symm x))) (flipEquiv_algebraMap Q lam r).symm).trans
      (hs' (algebraMap k _ r) (f.1 (e.symm x)))
  invFun f := ⟨toRight e hs e' hs' f.1, fun m (x : M) hx => by
    have h : f.1 (e x) ∈ P'.deg (m + n) := f.2 (m + n) (e x) (by
      have h : e x ∈ P.deg (m + n - n) := by rwa [add_sub_cancel_right, he]
      exact h)
    have h' : e'.symm (f.1 (e x)) ∈ N.deg (m + n) := (he' _ _).1 (by rwa [e'.apply_symm_apply])
    have h'' : e'.symm (f.1 (e x)) ∈ N.deg (m - -n) := by rwa [sub_neg_eq_add]
    exact h''⟩
  left_inv f := hom_ext_apply fun (x : M) =>
    (e'.symm_apply_apply _).trans (congrArg f.1 (e.symm_apply_apply x))
  right_inv f := hom_ext_apply fun (x : P) =>
    (e'.apply_symm_apply _).trans (congrArg f.1 (e.apply_symm_apply x))

open KTheory in
/-- **Webster forms the Grothendieck group with right modules.** If the pairing `c` is symmetric,
the reflection of diagrams identifies the Grothendieck group of the finitely generated graded
projective right modules over each block of `T^λ` with that of the left modules, compatibly with the
shifts of the grading. The class of the right module `e(s) T^λ` of a Stendhal triple `s` goes to the
class of `projModule`. A biadditive map `B` is the Euler form exactly if different blocks are
orthogonal and the coefficient of `q ^ n` in `B [M] [N]` is the dimension of the space of
homomorphisms `M → N⟨n⟩`, for all such right modules `M` and `N` over one block. Here `N⟨n⟩` is `N`
with the elements of degree `j + n` in degree `j`, the shift `N⟦-n⟧`. -/
theorem K0.exists_addEquiv_rightModules {I : Type u} [DecidableEq I] {k : Type v} [Field k]
    (c : I → I → ℤ) (d : I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)] {l : ℕ}
    (lam : Fin l → I → ℕ) (hc : ∀ i j, c i j = c j i) :
    ∃ Φ : ∀ ν : Multiset I, GradedK0 (GradedAlgebra.opGrading (grading c d Q lam ν)) ≃+
        GradedK0 (grading c d Q lam ν),
      (∀ ν (n : ℤ) x, Φ ν ((T n : LaurentPolynomial ℤ) • x) =
        (T n : LaurentPolynomial ℤ) • Φ ν x) ∧
      (∀ ν (s : StendhalTriple lam ν)
        (M : GradedModuleCatB (GradedAlgebra.opGrading (grading c d Q lam ν))) hM
        (f : M →ₗ[(TensorProductAlgebra Q lam ν)ᵐᵒᵖ] TensorProductAlgebra Q lam ν),
        Function.Injective f → Set.range f = {y | idem Q lam s * y = y} →
        (∀ n x, f x ∈ grading c d Q lam ν n ↔ x ∈ M.deg n) →
        Φ ν (GradedK0.of M hM) = SplitK0.of (projModule c d Q lam s)) ∧
      ∀ B, K0.IsEulerForm c d Q lam B ↔
        (∀ ν ν' x y, ν ≠ ν' → B (of (fun ν => GradedK0 (grading c d Q lam ν)) ν x)
          (of (fun ν => GradedK0 (grading c d Q lam ν)) ν' y) = 0) ∧
        ∀ ν M N hM hN (n : ℤ), Module.Finite k (M ⟶ N⟦-n⟧) ∧
          (B (of (fun ν => GradedK0 (grading c d Q lam ν)) ν (Φ ν (GradedK0.of M hM)))
            (of (fun ν => GradedK0 (grading c d Q lam ν)) ν (Φ ν (GradedK0.of N hN)))).coeff n =
            (Module.finrank k (M ⟶ N⟦-n⟧) : ℤ) := by
  have hφ (ν : Multiset I) (n : ℤ) (a : TensorProductAlgebra Q lam ν) :
      flipEquiv Q lam a ∈ GradedAlgebra.opGrading (grading c d Q lam ν) n ↔
        a ∈ grading c d Q lam ν n := by
    refine ⟨fun ⟨b, hb, h⟩ => ?_, fun h => ⟨_, flip_mem_grading Q lam c d hc h, rfl⟩⟩
    obtain rfl : b = flip Q lam a := op_injective h
    rw [← flip_flip Q lam a]
    exact flip_mem_grading Q lam c d hc hb
  choose Φ hT hΦ using fun ν => GradedK0.exists_addEquiv_of_ringEquiv (flipEquiv Q lam) (hφ ν)
  refine ⟨Φ, hT, fun ν s M hM f hf hr hd => ?_, fun B => ?_⟩
  · obtain ⟨ψ, hψ⟩ : ∃ ψ : (projModule c d Q lam s).obj ≃ₗ[TensorProductAlgebra Q lam ν]
        Submodule.span (TensorProductAlgebra Q lam ν) {idem Q lam s},
        ∀ n x, x ∈ (projModule c d Q lam s).obj.deg n ↔
          (ψ x : TensorProductAlgebra Q lam ν) ∈ grading c d Q lam ν n := by
      obtain ⟨ψ, hψ⟩ := IdemModule.Datum.exists_linearEquiv_single (idem_mul_idem Q lam s)
        (idem_mem_grading c d Q lam s) 0
      exact ⟨ψ, fun n x => (hψ n x).trans (iff_of_eq (congrArg
        (fun m => (ψ x : TensorProductAlgebra Q lam ν) ∈ grading c d Q lam ν m) (sub_zero n)))⟩
    have hflip (n : ℤ) (y : TensorProductAlgebra Q lam ν) :
        flip Q lam y ∈ grading c d Q lam ν n ↔ y ∈ grading c d Q lam ν n :=
      ⟨fun h => flip_flip Q lam y ▸ flip_mem_grading Q lam c d hc h,
        flip_mem_grading Q lam c d hc⟩
    have hspan (y : TensorProductAlgebra Q lam ν) : y ∈ Submodule.span
        (TensorProductAlgebra Q lam ν) {idem Q lam s} ↔ flip Q lam y ∈ Set.range f := by
      rw [hr, Submodule.mem_span_singleton, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, rfl⟩
        rw [smul_eq_mul, flip_mul, flip_idem, ← mul_assoc, idem_mul_idem]
      · intro h
        have h' := congrArg (flip Q lam) h
        rw [flip_mul, flip_flip, flip_idem] at h'
        exact ⟨y, h'⟩
    let e : M ≃+ (projModule c d Q lam s).obj := (AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun x => (⟨flip Q lam (f x), (hspan _).2 ⟨x, (flip_flip Q lam _).symm⟩⟩ :
        Submodule.span (TensorProductAlgebra Q lam ν) {idem Q lam s})) fun x y =>
          Subtype.ext (by simp)) ⟨fun x y h => hf ?_, fun y => ?_⟩).trans ψ.symm.toAddEquiv
    · have hψe (x : M) : (ψ (e x) : TensorProductAlgebra Q lam ν) = flip Q lam (f x) :=
        congrArg Subtype.val (ψ.apply_symm_apply _)
      refine hΦ ν M hM _ (projModule c d Q lam s).property e (fun n x => ?_) fun a x =>
        ψ.injective (Subtype.ext ?_)
      · rw [hψ, hψe, hflip, hd]
      · have hfa : f (flipEquiv Q lam a • x) = f x * flip Q lam a := map_smul f _ x
        rw [hψe, hfa, flip_mul, flip_flip, map_smul, Submodule.coe_smul, hψe, smul_eq_mul]
    · exact (flip_flip Q lam (f x)).symm.trans ((congrArg (flip Q lam)
        (congrArg Subtype.val h)).trans (flip_flip Q lam (f y)))
    · obtain ⟨x, hx⟩ := (hspan y).1 y.2
      exact ⟨x, Subtype.ext ((congrArg (flip Q lam) hx).trans (flip_flip Q lam _))⟩
  · refine and_congr_right fun _ => forall_congr' fun ν => ⟨fun h M N hM hN n => ?_,
      fun h P P' hP hP' n => ?_⟩
    · obtain ⟨P, hP, e, he, hs⟩ :=
        GradedK0.exists_addEquiv_module (flipEquiv Q lam) (fun n a => (hφ ν n a).2) hM
      obtain ⟨P', hP', e', he', hs'⟩ :=
        GradedK0.exists_addEquiv_module (flipEquiv Q lam) (fun n a => (hφ ν n a).2) hN
      rw [hΦ ν M hM P hP e he hs, hΦ ν N hN P' hP' e' he' hs',
        (homEquiv e he hs e' he' hs' n).finrank_eq]
      have := (h P P' hP hP' n).1
      exact ⟨Module.Finite.equiv (homEquiv e he hs e' he' hs' n).symm, (h P P' hP hP' n).2⟩
    · have key (P : GradedModuleCatB (grading c d Q lam ν)) (hP : isFGProjective _ P) :
          ∃ (M : GradedModuleCatB (GradedAlgebra.opGrading (grading c d Q lam ν)))
            (_ : isFGProjective _ M) (e : M ≃+ P), (∀ n x, e x ∈ P.deg n ↔ x ∈ M.deg n) ∧
            ∀ (a : TensorProductAlgebra Q lam ν) x, e (flipEquiv Q lam a • x) = a • e x := by
        obtain ⟨M, hM, e, he, hs⟩ := GradedK0.exists_addEquiv_module
          (ℬ := grading c d Q lam ν) (𝒜 := GradedAlgebra.opGrading (grading c d Q lam ν))
          (flipEquiv Q lam).symm (fun n b hb => (hφ ν n _).1 (by
            rwa [RingEquiv.apply_symm_apply])) hP
        refine ⟨M, hM, e.symm, fun n x => ?_, fun a x => e.injective ?_⟩
        · rw [← he, e.apply_symm_apply]
        · rw [e.apply_symm_apply]
          have h := hs (flipEquiv Q lam a) (e.symm x)
          rw [RingEquiv.symm_apply_apply, e.apply_symm_apply] at h
          exact h.symm
      obtain ⟨M, hM, e, he, hs⟩ := key P hP
      obtain ⟨N, hN, e', he', hs'⟩ := key P' hP'
      have h' := h M N hM hN n
      rw [hΦ ν M hM P hP e he hs, hΦ ν N hN P' hP' e' he' hs',
        (homEquiv e he hs e' he' hs' n).finrank_eq] at h'
      have := h'.1
      exact ⟨Module.Finite.equiv (homEquiv e he hs e' he' hs' n), h'.2⟩

end KLR.TensorProductAlgebra
