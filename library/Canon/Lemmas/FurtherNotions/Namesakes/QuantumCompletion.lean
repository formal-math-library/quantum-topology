/-
Natural endomorphisms of the forgetful functor and the product of the endomorphism algebras.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.EndomorphismTrace
import Canon.Lemmas.QuantumGroup.KMatrix.Integrable
import Canon.QuantumGroup.QuantumWeylGroup

/-!
# The two descriptions of the completion of a quantum group

Let `C` be a Cartan datum of finite type and `q` not a root of unity.  The library has two
completions of the quantum group `U = U_q(𝔤)`: the algebra `QuantumGroup.OIntRep.completion C q`
of the natural endomorphisms of the forgetful functor from the finite-dimensional modules of
type 1 to vector spaces, and the product `QuantumGroup.Uq.Completion k q C` of the endomorphism
algebras of the simple modules `V_λ` of dominant highest weight.

* `FurtherNotions.QuantumCompletion.existsUnique_algEquiv`: over a field in which `2 ≠ 0` exactly one
  isomorphism of algebras from the first to the second is compatible with all homomorphisms
  `V_λ → M`.
-/

universe u

namespace FurtherNotions

namespace QuantumCompletion

open QuantumGroup
open RootDatum (rootLattice)

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

/-- An element of the completion `∏_λ End V_λ` commutes with every homomorphism between two of
the simple modules. -/
theorem apply_comm (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (W : Uq.Completion k q C) (x y : {x : I → ℤ // C.IsDominant x})
    (g : SimpleModule q (rootLattice C) (C.weight x) →ₗ[Uq k q (rootLattice C)]
      SimpleModule q (rootLattice C) (C.weight y))
    (v : SimpleModule q (rootLattice C) (C.weight x)) : g (W x v) = W y (g v) := by
  by_cases h0 : g (simpleVac q (rootLattice C) (C.weight x)) = 0
  · have hg : g = 0 := LinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
        ((span_simpleVac q (rootLattice C) (C.weight x)).ge (Submodule.mem_top (x := w)))
      rw [map_smul, h0, smul_zero, LinearMap.zero_apply]
    rw [hg, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · have hmem : g (simpleVac q (rootLattice C) (C.weight x)) ∈ highestSpace q (rootLattice C)
        (SimpleModule q (rootLattice C) (C.weight y)) (C.weight x) :=
      mem_highestSpace.2 ⟨map_mem_weightSpace g (K_smul_simpleVac q (rootLattice C) _), fun i => by
        rw [← map_smul, E_smul_simpleVac, map_zero]⟩
    obtain rfl : x = y :=
      Subtype.ext (eq_of_mem_highestSpace_simpleModule hC hq x.2 y.2 hmem h0).1
    obtain ⟨a, ha⟩ := exists_smul_of_linearMap_simpleModule hC hq x.2 g
    rw [ha, ha, map_smul]

variable [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- A homomorphism of representations from a simple module to an object of `O_int`, as a
homomorphism of modules. -/
noncomputable def toHom {M : OIntRep C q} {x : I → ℤ}
    {φ : SimpleModule q (rootLattice C) (C.weight x) →ₗ[k] M.V}
    (hφ : Hopf.IsRepHom (Algebra.lsmul k k _) M.ρ φ) :
    SimpleModule q (rootLattice C) (C.weight x) →ₗ[Uq k q (rootLattice C)] RepModule M.ρ where
  toFun := φ
  map_add' := φ.map_add
  map_smul' a v := LinearMap.congr_fun (hφ a) v

/-- The simple module of a dominant highest weight is isomorphic to an object of `O_int`. -/
theorem exists_isRepHom_equiv (x : {x : I → ℤ // C.IsDominant x}) :
    ∃ (M : OIntRep C q) (φ : SimpleModule q (rootLattice C) (C.weight x) ≃ₗ[k] M.V),
      Hopf.IsRepHom (Algebra.lsmul k k _) M.ρ φ.toLinearMap := by
  classical
  have hx := finiteDimensional_simpleModule (k := k) (q := q) hfin.out hq.out x.2
  let e := (Module.finBasis k (SimpleModule q (rootLattice C) (C.weight x))).equivFun
  let ρ := (e.conjAlgEquiv k).toAlgHom.comp
    (Algebra.lsmul (A := Uq k q (rootLattice C)) k k (SimpleModule q (rootLattice C) (C.weight x)))
  have hρ : ∀ a w, ρ a (e w) = e (a • w) := fun a w => by
    change e (a • e.symm (e w)) = _
    rw [e.symm_apply_apply]
  refine ⟨{ V := Fin _ → k, ρ := ρ, iSup_weightSpace := ?_, finiteDimensional := inferInstance },
    e, fun a => LinearMap.ext fun w => (hρ a w).symm⟩
  have htop : (⊤ : Submodule k (RepModule ρ)) = Submodule.map e.toLinearMap ⊤ :=
    (LinearMap.range_eq_top.2 e.surjective).symm.trans (LinearMap.range_eq_map _)
  rw [eq_top_iff, htop, ← Uq.iSup_weightSpace_of_span
    (K_smul_simpleVac q (rootLattice C) (C.weight x)) (E_smul_simpleVac q (rootLattice C) _)
    (span_simpleVac q (rootLattice C) _), Submodule.map_iSup]
  refine iSup_le fun wt => ?_
  rw [Submodule.map_iSup]
  refine iSup_le ?_
  rintro ⟨ν, -, rfl⟩
  refine le_iSup_of_le (x.1 - C.toWeight ν) ?_
  rintro _ ⟨w, hw, rfl⟩ μ
  change ρ _ (e w) = _
  rw [hρ, hw μ, map_smul]
  rfl

/-- An object of `O_int` is isomorphic to a product of simple modules of dominant highest
weights. -/
theorem exists_equiv_pi (h2 : (2 : k) ≠ 0) (M : OIntRep C q) :
    ∃ (n : ℕ) (x : Fin n → {x : I → ℤ // C.IsDominant x}),
      Nonempty (RepModule M.ρ ≃ₗ[Uq k q (rootLattice C)]
        ((j : Fin n) → SimpleModule q (rootLattice C) (C.weight (x j)))) := by
  classical
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  have : IsSemisimpleModule (Uq k q (rootLattice C)) (RepModule M.ρ) :=
    Uq.isSemisimpleModule_of_two_ne_zero h2 hfin.out hq.out (addSubgroup_closure_range_single_one I)
  obtain ⟨n, x, hx, he⟩ := exists_equiv_pi_simpleModule hfin.out hq.out M.isTypeOne
  exact ⟨n, fun j => ⟨x j, hx j⟩, he⟩

/-- Two linear maps from an object of `O_int` that agree on the image of every homomorphism from
a simple module of dominant highest weight are equal. -/
theorem linearMap_ext (h2 : (2 : k) ≠ 0) {M : OIntRep C q} {V : Type*} [AddCommGroup V]
    [Module k V] {S T : M.V →ₗ[k] V} (h : ∀ (x : {x : I → ℤ // C.IsDominant x})
      (φ : SimpleModule q (rootLattice C) (C.weight x) →ₗ[k] M.V),
        Hopf.IsRepHom (Algebra.lsmul k k _) M.ρ φ → S ∘ₗ φ = T ∘ₗ φ) : S = T := by
  obtain ⟨n, x, ⟨e⟩⟩ := exists_equiv_pi h2 M
  refine LinearMap.ext fun u => ?_
  let ι : (j : Fin n) → SimpleModule q (rootLattice C) (C.weight (x j)) →ₗ[Uq k q (rootLattice C)]
      RepModule M.ρ := fun j => e.symm.toLinearMap ∘ₗ
    LinearMap.single _ (fun j => SimpleModule q (rootLattice C) (C.weight (x j))) j
  let φ : (j : Fin n) → SimpleModule q (rootLattice C) (C.weight (x j)) →ₗ[k] M.V := fun j =>
    (ι j).restrictScalars k
  have hu : u = ∑ j, φ j (e u j) := by
    refine (e.symm_apply_apply u).symm.trans ?_
    conv_lhs => rw [← Finset.univ_sum_single (e u)]
    exact map_sum e.symm _ _
  rw [hu, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun
    (h _ (φ j) fun a => LinearMap.ext fun v => (ι j).map_smul a v) (e u j)

/-- An element of the completion `∏_λ End V_λ` acts on an object of `O_int` so that all
homomorphisms from the modules `V_λ` commute with it. -/
theorem exists_end (h2 : (2 : k) ≠ 0) (W : Uq.Completion k q C) (M : OIntRep C q) :
    ∃ T : Module.End k M.V, ∀ (x : {x : I → ℤ // C.IsDominant x})
      (φ : SimpleModule q (rootLattice C) (C.weight x) →ₗ[k] M.V),
        Hopf.IsRepHom (Algebra.lsmul k k _) M.ρ φ → T ∘ₗ φ = φ ∘ₗ W x := by
  obtain ⟨n, x, ⟨e⟩⟩ := exists_equiv_pi h2 M
  refine ⟨(e.symm.restrictScalars k).toLinearMap ∘ₗ
    (LinearMap.pi fun j => W (x j) ∘ₗ LinearMap.proj j) ∘ₗ (e.restrictScalars k).toLinearMap,
    fun y φ hφ => LinearMap.ext fun v => e.injective <| (e.apply_symm_apply _).trans <|
      funext fun j => ?_⟩
  exact (apply_comm hfin.out hq.out W y (x j)
    (LinearMap.proj j ∘ₗ e.toLinearMap ∘ₗ toHom hφ) v).symm

/-- Exactly one isomorphism of algebras from the natural endomorphisms of the forgetful functor
of `O_int` to the product `∏_λ End V_λ` is compatible with all homomorphisms of representations
`V_λ → M`. -/
theorem existsUnique_algEquiv (h2 : (2 : k) ≠ 0) :
    ∃! e : OIntRep.completion C q ≃ₐ[k] Uq.Completion k q C,
      ∀ (X : OIntRep.completion C q) (x : {x : I → ℤ // C.IsDominant x}) (M : OIntRep C q)
        (φ : SimpleModule q (rootLattice C) (C.weight x) →ₗ[k] M.V),
          Hopf.IsRepHom (Algebra.lsmul k k _) M.ρ φ → X.1 M ∘ₗ φ = φ ∘ₗ e X x := by
  choose N f hf using exists_isRepHom_equiv (C := C) (k := k) (q := q)
  let r : OIntRep.completion C q →ₐ[k] Uq.Completion k q C :=
    AlgHom.pi fun x => ((f x).symm.conjAlgEquiv k).toAlgHom.comp
      ((Pi.evalAlgHom k (fun M : OIntRep C q => Module.End k M.V) (N x)).comp
        (OIntRep.completion C q).val)
  have hr : ∀ X x, X.1 (N x) ∘ₗ (f x).toLinearMap = (f x).toLinearMap ∘ₗ r X x := fun X x =>
    LinearMap.ext fun v => ((f x).apply_symm_apply _).symm
  have hrφ : ∀ (X : OIntRep.completion C q) (x : {x : I → ℤ // C.IsDominant x}) (M : OIntRep C q)
      (φ : SimpleModule q (rootLattice C) (C.weight x) →ₗ[k] M.V),
        Hopf.IsRepHom (Algebra.lsmul k k _) M.ρ φ → X.1 M ∘ₗ φ = φ ∘ₗ r X x := by
    intro X x M φ hφ
    have h : Hopf.IsRepHom (N x).ρ M.ρ (φ ∘ₗ (f x).symm.toLinearMap) := fun a =>
      LinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := (f x).surjective w
        have h1 : f x (a • v) = (N x).ρ a (f x v) := LinearMap.congr_fun (hf x a) v
        change φ ((f x).symm ((N x).ρ a (f x v))) = M.ρ a (φ ((f x).symm (f x v)))
        rw [← h1, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun (hφ a) v
    refine LinearMap.ext fun v => ?_
    have h1 : φ ((f x).symm (X.1 (N x) (f x v))) = X.1 M (φ ((f x).symm (f x v))) :=
      LinearMap.congr_fun (X.2 (N x) M _ h) (f x v)
    rw [LinearEquiv.symm_apply_apply] at h1
    exact h1.symm
  refine ⟨AlgEquiv.ofBijective r ⟨(injective_iff_map_eq_zero _).2 fun X hX => ?_, fun W => ?_⟩,
    hrφ, fun e he => AlgEquiv.ext fun X => funext fun x => LinearMap.ext fun v =>
      (f x).injective ?_⟩
  · refine Subtype.ext (funext fun M => linearMap_ext h2 fun x φ hφ => ?_)
    rw [hrφ X x M φ hφ, hX]
    exact LinearMap.ext fun v => map_zero φ
  · choose T hT using exists_end (C := C) (q := q) h2 W
    refine ⟨⟨T, fun M M' g hg => linearMap_ext h2 fun x φ hφ => ?_⟩,
      funext fun x => LinearMap.ext fun v => (f x).injective ?_⟩
    · rw [LinearMap.comp_assoc, hT M x φ hφ, LinearMap.comp_assoc, ← LinearMap.comp_assoc,
        hT M' x (g ∘ₗ φ) fun a => ?_]
      rw [LinearMap.comp_assoc, hφ a, ← LinearMap.comp_assoc, hg a, LinearMap.comp_assoc]
    · exact (LinearMap.congr_fun (hr _ x) v).symm.trans (LinearMap.congr_fun (hT _ x _ (hf x)) v)
  · exact (LinearMap.congr_fun (he X x _ _ (hf x)) v).symm.trans (LinearMap.congr_fun (hr X x) v)

end QuantumCompletion

end FurtherNotions
