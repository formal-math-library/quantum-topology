/-
The simple objects of the category of representations of the double of a finite group.
-/
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.Hopf.GroupDoubleSimples
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The simple representations of the double of a finite group

Over a field of characteristic zero the simple objects of the category of finite-dimensional
representations of the Drinfeld double of a finite group `G` are, for a choice of an element in
each conjugacy class, labelled by a class `K` and a simple representation `π` of the centraliser
of the chosen element: `π` is the part on which the coefficient form of that element acts as the
identity, and the dimension is `|K| dim π`.

## Main results

* `Hopf.DrinfeldDouble.fluxRep`: the functions on the group, as an object of the category.
* `Hopf.DrinfeldDouble.exists_fluxRep_iso`: every simple object is one of them.
* `Hopf.DrinfeldDouble.exists_simpleClass_equiv_groupDouble`: the labelling.
-/

universe u

open CategoryTheory TensorCat

namespace Hopf.DrinfeldDouble

noncomputable section

variable {k G : Type u} [Field k] [Group G] [Fintype G] {x : G} {W : Type u} [AddCommGroup W]
  [Module k W] [FiniteDimensional k W]

/-- The functions of flux in the class of `x` and charge `π`, as a representation of the double. -/
abbrev fluxRep (π : Representation k (Subgroup.centralizer ({x} : Set G)) W) :
    Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G)) where
  V := FluxModule π
  ρ := Algebra.lsmul k k (FluxModule π)

/-- The value at a point, as a linear map on the functions. -/
def fluxEval (π : Representation k (Subgroup.centralizer ({x} : Set G)) W) (g : G) :
    FluxModule π →ₗ[k] W where
  toFun f := f.toFun g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The representation of the functions of an irreducible charge is simple. -/
theorem simple_fluxRep [Nontrivial W]
    (π : Representation k (Subgroup.centralizer ({x} : Set G)) W)
    (hπ : ∀ U : Submodule k W, (∀ z, ∀ w ∈ U, π z w ∈ U) → U = ⊥ ∨ U = ⊤) :
    Simple (fluxRep π) := by
  have h := isSimpleModule_fluxModule π hπ
  refine (Hopf.FDRep.simple_iff _).2 ⟨(fluxSpaceEquiv π).toEquiv.nontrivial, fun N hN => ?_⟩
  let N' : Submodule (DrinfeldDouble k (MonoidAlgebra k G)) (FluxModule π) :=
    { carrier := (N : Set (FluxModule π))
      add_mem' := fun ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun a f hf => hN a f hf }
  rcases eq_bot_or_eq_top N' with e | e
  · exact Or.inl (SetLike.ext fun f => SetLike.ext_iff.1 e f)
  · exact Or.inr (SetLike.ext fun f => SetLike.ext_iff.1 e f)

/-- An isomorphism of the representations of two fluxes is one of the modules. -/
def fluxModuleEquivOfIso {x' : G} {W' : Type u} [AddCommGroup W'] [Module k W']
    [FiniteDimensional k W'] {π : Representation k (Subgroup.centralizer ({x} : Set G)) W}
    {π' : Representation k (Subgroup.centralizer ({x'} : Set G)) W'}
    (i : fluxRep π ≅ fluxRep π') :
    FluxModule π ≃ₗ[DrinfeldDouble k (MonoidAlgebra k G)] FluxModule π' where
  toFun := i.hom.1
  map_add' := i.hom.1.map_add
  map_smul' a f := i.hom.2.apply a f
  invFun := i.inv.1
  left_inv f := LinearMap.congr_fun (congrArg Subtype.val i.hom_inv_id) f
  right_inv f := LinearMap.congr_fun (congrArg Subtype.val i.inv_hom_id) f

/-- A linear map commuting with the forms and the group elements commutes with the double. -/
theorem isRepHom_of_inl_of_inr
    {M N : Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G))} (f : M.V →ₗ[k] N.V)
    (hl : ∀ φ v, f (M.ρ (inl k (MonoidAlgebra k G) φ) v) =
      N.ρ (inl k (MonoidAlgebra k G) φ) (f v))
    (hr : ∀ y v, f (M.ρ (inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1)) v) =
      N.ρ (inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1)) (f v)) :
    IsRepHom M.ρ N.ρ f := by
  intro d
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply]
  induction d using induction_inl_mul_inr generalizing v with
  | h0 => simp
  | hadd a b ha hb => simp [ha v, hb v]
  | hmul φ a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, LinearMap.add_apply, ha, hb]
    | single y r =>
      rw [← mul_one r, ← MonoidAlgebra.smul_single']
      simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, map_mul, Module.End.mul_apply]
      rw [hl, hr]

/-- Isomorphic charges give isomorphic representations. -/
def fluxRepIsoOfIso {V V' : _root_.FDRep k (Subgroup.centralizer ({x} : Set G))} (j : V ≅ V') :
    fluxRep V.ρ ≅ fluxRep V'.ρ :=
  have hT : ∀ z w, _root_.FDRep.isoToLinearEquiv j (V.ρ z w) =
      V'.ρ z (_root_.FDRep.isoToLinearEquiv j w) := fun z w => by
    rw [_root_.FDRep.Iso.conj_ρ j z, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  let T := _root_.FDRep.isoToLinearEquiv j
  let e : FluxModule V.ρ ≃ₗ[k] FluxModule V'.ρ :=
    { toFun := fun f => (⟨fun g => T (f.toFun g), fun g z => by
          simp only [T, f.toFun_mul, hT]⟩ : fluxSpace V'.ρ)
      map_add' := fun f f' => FluxModule.ext fun g => T.map_add (f.toFun g) (f'.toFun g)
      map_smul' := fun a f => FluxModule.ext fun g => T.map_smul a (f.toFun g)
      invFun := fun f => (⟨fun g => T.symm (f.toFun g), fun g z => T.injective (by
          simp only [T, f.toFun_mul, hT, LinearEquiv.apply_symm_apply])⟩ : fluxSpace V.ρ)
      left_inv := fun f => FluxModule.ext fun g => T.symm_apply_apply (f.toFun g)
      right_inv := fun f => FluxModule.ext fun g => T.apply_symm_apply (f.toFun g) }
  Hopf.FDRep.isoOfLinearEquiv e (isRepHom_of_inl_of_inr (M := fluxRep V.ρ) (N := fluxRep V'.ρ) _
    (fun φ f => FluxModule.ext fun g => (congrArg T (inl_smul V.ρ φ f g)).trans
      ((T.map_smul _ _).trans (inl_smul V'.ρ φ (e f) g).symm))
    fun y f => FluxModule.ext fun g => (congrArg T (inr_single_smul V.ρ y f g)).trans
      (inr_single_smul V'.ρ y (e f) g).symm)

variable [DecidableEq G]

omit [FiniteDimensional k W] in
/-- Two functions fixed by the form of `x` with the same value at `1` are equal. -/
theorem eq_of_fixed_of_apply_one {π : Representation k (Subgroup.centralizer ({x} : Set G)) W}
    {f f' : FluxModule π} (hf : inl k (MonoidAlgebra k G) (groupForm k G x) • f = f)
    (hf' : inl k (MonoidAlgebra k G) (groupForm k G x) • f' = f')
    (h : f.toFun 1 = f'.toFun 1) : f = f' := by
  rw [eq_centralFun π f hf, eq_centralFun π f' hf', h]

/-- The charge as the part of the functions supported on the centraliser. -/
def centralFunLin (π : Representation k (Subgroup.centralizer ({x} : Set G)) W) :
    W →ₗ[k] FluxModule π where
  toFun := centralFun π
  map_add' w w' := eq_of_fixed_of_apply_one (inl_smul_centralFun π _)
    (by rw [smul_add, inl_smul_centralFun, inl_smul_centralFun])
    ((centralFun_one π _).trans (congrArg₂ (· + ·) (centralFun_one π w) (centralFun_one π w')).symm)
  map_smul' c w := eq_of_fixed_of_apply_one (inl_smul_centralFun π _)
    (((fluxHom π (inl k (MonoidAlgebra k G) (groupForm k G x))).map_smul c
      (centralFun π w)).trans (congrArg (c • ·) (inl_smul_centralFun π w)))
    ((centralFun_one π _).trans (congrArg (c • ·) (centralFun_one π w)).symm)

omit [FiniteDimensional k W] in
/-- The charge embeds into the functions. -/
theorem centralFunLin_injective (π : Representation k (Subgroup.centralizer ({x} : Set G)) W) :
    Function.Injective (centralFunLin π) := fun w w' h => by
  rw [← centralFun_one π w, ← centralFun_one π w']
  exact congrArg (fun f : FluxModule π => f.toFun 1) h

/-- The charge is the image of the form of `x`. -/
theorem range_centralFunLin (π : Representation k (Subgroup.centralizer ({x} : Set G)) W) :
    LinearMap.range (centralFunLin π) = LinearMap.range ((fluxRep π).ρ
      (dualInclusion k (MonoidAlgebra k G) ((MonoidAlgebra.basis G k).coord x))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨centralFunLin π w, inl_smul_centralFun π w⟩
  · rintro _ ⟨f, rfl⟩
    let f' : FluxModule π := f
    refine ⟨(inl k (MonoidAlgebra k G) (groupForm k G x) • f').toFun 1, ?_⟩
    refine (eq_centralFun π (inl k (MonoidAlgebra k G) (groupForm k G x) • f')
      (FluxModule.ext fun g => ?_)).symm
    rw [inl_smul, inl_smul, groupForm_single]
    split_ifs <;> simp

/-- The centraliser acts on the charge inside the functions by translation. -/
theorem centralFunLin_comp (π : Representation k (Subgroup.centralizer ({x} : Set G)) W)
    (z : Subgroup.centralizer ({x} : Set G)) :
    centralFunLin π ∘ₗ π z = (fluxRep π).ρ (inrBialgHom k (MonoidAlgebra k G)
      (MonoidAlgebra.single (z : G) 1)) ∘ₗ centralFunLin π := by
  refine LinearMap.ext fun w => ?_
  refine eq_of_fixed_of_apply_one (inl_smul_centralFun π _) ?_
    ((centralFun_one π _).trans ((inr_single_smul_apply_one π z (centralFun π w)).trans
      (congrArg (π z) (centralFun_one π w))).symm)
  change inl k (MonoidAlgebra k G) (groupForm k G x) •
    (inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) • centralFun π w) =
      inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) • centralFun π w
  have hc : inl k (MonoidAlgebra k G) (groupForm k G x) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) =
      inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) *
        inl k (MonoidAlgebra k G) (groupForm k G x) := by
    rw [inr_single_mul_inl_groupForm, Subgroup.mem_centralizer_singleton_iff.1 z.2,
      mul_inv_cancel_right]
  rw [← mul_smul, hc, mul_smul, inl_smul_centralFun]

omit [Group G] [Fintype G] in
/-- A form times the coefficient form of `a` is a multiple of that coefficient form. -/
theorem mul_groupForm (φ : Dual k (MonoidAlgebra k G)) (a : G) :
    φ * groupForm k G a = φ (MonoidAlgebra.single a 1) • groupForm k G a := by
  refine dual_ext_single fun g => ?_
  rw [Dual.mul_apply_eq_dualDistrib,
    (MonoidAlgebra.isGroupLikeElem_single_one g).comul_eq_tmul_self]
  change φ (MonoidAlgebra.single g 1) * groupForm k G a (MonoidAlgebra.single g 1) =
    φ (MonoidAlgebra.single a 1) * groupForm k G a (MonoidAlgebra.single g 1)
  rw [groupForm_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- A simple representation of a group has no stable subspaces but zero and the whole space. -/
theorem eq_bot_or_eq_top_of_simple {H : Type u} [Group H] (V : _root_.FDRep k H) [Simple V]
    (U : Submodule k V) (hU : ∀ z, ∀ w ∈ U, V.ρ z w ∈ U) : U = ⊥ ∨ U = ⊤ := by
  let σ : Representation k H U :=
    { toFun := fun z => (V.ρ z).restrict (hU z)
      map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
      map_mul' := fun y z => LinearMap.ext fun w => Subtype.ext (by simp) }
  let i : _root_.FDRep.of σ ⟶ V :=
    { hom := InducedCategory.homMk (ModuleCat.ofHom U.subtype)
      comm := fun _ => InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) }
  have : Mono i := ⟨fun a b e => fdRepLin_injective (LinearMap.ext fun w =>
    Subtype.ext (LinearMap.congr_fun (congrArg fdRepLin e) w))⟩
  by_cases h0 : i = 0
  · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
    exact LinearMap.congr_fun (congrArg fdRepLin h0) ⟨w, hw⟩
  · have := (Simple.mono_isIso_iff_nonzero i).2 h0
    refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    obtain ⟨u, rfl⟩ := fdRep_surjective_of_epi i w
    exact u.2

/-- The space of a simple representation of a group is not zero. -/
theorem nontrivial_of_simple {H : Type u} [Group H] (V : _root_.FDRep k H) [Simple V] :
    Nontrivial V :=
  Module.nontrivial_of_finrank_pos (R := k) (fdRep_finrank_pos V (Simple.not_isZero V))

/-- The form of `a` followed by a form multiplies by the value of the form at `a`. -/
theorem inl_comp_groupForm (M : Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G)))
    (φ : Dual k (MonoidAlgebra k G)) (a : G) (v : M.V) :
    M.ρ (inl k (MonoidAlgebra k G) φ) (M.ρ (inl k (MonoidAlgebra k G) (groupForm k G a)) v) =
      φ (MonoidAlgebra.single a 1) •
        M.ρ (inl k (MonoidAlgebra k G) (groupForm k G a)) v := by
  rw [← Module.End.mul_apply, ← map_mul, inl_mul_inl, mul_groupForm, map_smul, map_smul]
  rfl

/-- A group element carries the part of degree `a` to that of its conjugate. -/
theorem inr_comp_groupForm (M : Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G)))
    (y a : G) (v : M.V) :
    M.ρ (inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1))
        (M.ρ (inl k (MonoidAlgebra k G) (groupForm k G a)) v) =
      M.ρ (inl k (MonoidAlgebra k G) (groupForm k G (y * a * y⁻¹)))
        (M.ρ (inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1)) v) := by
  rw [← Module.End.mul_apply, ← map_mul, inr_single_mul_inl_groupForm, map_mul]
  rfl

/-- Some chosen element has a part of its degree that is not zero. -/
theorem exists_groupForm_ne_zero (M : Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G)))
    [Simple M] (c : ConjClasses G → G) (hc : ∀ K, ConjClasses.mk (c K) = K) :
    ∃ (K : ConjClasses G) (v : M.V),
      M.ρ (inl k (MonoidAlgebra k G) (groupForm k G (c K))) v ≠ 0 := by
  have := ((Hopf.FDRep.simple_iff M).1 inferInstance).1
  obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
  by_contra hall
  push Not at hall
  refine hv ?_
  have h1 : M.ρ (inl k (MonoidAlgebra k G) 1) v = v := by rw [inl_one, map_one]; rfl
  rw [← h1, ← sum_groupForm, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨g, hg⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1
    (hc (ConjClasses.mk a)).symm)
  have h2 := inr_comp_groupForm M g a v
  rw [hg, hall] at h2
  have h3 := congrArg (M.ρ (inr k (MonoidAlgebra k G) (MonoidAlgebra.single g⁻¹ 1))) h2
  rw [map_zero, ← Module.End.mul_apply, ← map_mul, inr_mul_inr,
    MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul] at h3
  rwa [← MonoidAlgebra.one_def, inr_one, map_one] at h3

variable [CharZero k]

/-- **Every simple representation of the double is the one of a flux and a charge.** -/
theorem exists_fluxRep_iso (M : Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G))) [Simple M]
    (c : ConjClasses G → G) (hc : ∀ K, ConjClasses.mk (c K) = K) :
    ∃ (K : ConjClasses G) (S : _root_.FDRep k (Subgroup.centralizer ({c K} : Set G))),
      Simple S ∧ Nonempty (fluxRep S.ρ ≅ M) := by
  obtain ⟨K, v, hv⟩ := exists_groupForm_ne_zero M c hc
  refine ⟨K, ?_⟩
  generalize c K = x at hv ⊢
  let P := M.ρ (inl k (MonoidAlgebra k G) (groupForm k G x))
  let U : G →* Module.End k M.V :=
    (M.ρ.toMonoidHom.comp
      (inrBialgHom k (MonoidAlgebra k G) : MonoidAlgebra k G →ₐ[k]
        DrinfeldDouble k (MonoidAlgebra k G)).toMonoidHom).comp (MonoidAlgebra.of k G)
  have hU : ∀ (z : Subgroup.centralizer ({x} : Set G)), ∀ w ∈ LinearMap.range P,
      U z w ∈ LinearMap.range P := by
    rintro z _ ⟨w, rfl⟩
    refine ⟨U z w, ?_⟩
    have h := inr_comp_groupForm M (z : G) x w
    rw [Subgroup.mem_centralizer_singleton_iff.1 z.2, mul_inv_cancel_right] at h
    exact h.symm
  let σ : Representation k (Subgroup.centralizer ({x} : Set G)) (LinearMap.range P) :=
    { toFun := fun z => (U z).restrict (hU z)
      map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
      map_mul' := fun y z => LinearMap.ext fun w => Subtype.ext (by simp) }
  have hne : ¬ Limits.IsZero (_root_.FDRep.of σ) := fun h0 => hv (congrArg Subtype.val
    (LinearMap.congr_fun (congrArg fdRepLin (h0.eq_zero_of_src (𝟙 _))) ⟨P v, v, rfl⟩))
  obtain ⟨S, i, hS, hi⟩ := fdRep_exists_simple_mono _ hne
  refine ⟨S, hS, ?_⟩
  let j : S →ₗ[k] M.V := (LinearMap.range P).subtype ∘ₗ fdRepLin i
  have hj : ∀ z w, j (S.ρ z w) = U z (j w) := fun z w =>
    congrArg Subtype.val (LinearMap.congr_fun (congrArg (fun t => t.hom.hom) (i.comm z)) w)
  have hjl : ∀ (y : G) φ w, M.ρ (inl k (MonoidAlgebra k G) φ) (U y (j w)) =
      φ (MonoidAlgebra.single (y * x * y⁻¹) 1) • U y (j w) := by
    intro y φ w
    obtain ⟨u, hu⟩ := (fdRepLin i w).2
    have h1 : U y (j w) = M.ρ (inl k (MonoidAlgebra k G) (groupForm k G (y * x * y⁻¹))) (U y u) :=
      (congrArg (U y) hu.symm).trans (inr_comp_groupForm M y x u)
    rw [h1, inl_comp_groupForm]
  let Φ : FluxModule S.ρ →ₗ[k] M.V := ∑ g : G, U g ∘ₗ j ∘ₗ fluxEval S.ρ g
  have hΦ : ∀ f : FluxModule S.ρ, Φ f = ∑ g : G, U g (j (f.toFun g)) := fun f => by
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hrep : IsRepHom (fluxRep S.ρ).ρ M.ρ Φ := by
    refine isRepHom_of_inl_of_inr (M := fluxRep S.ρ) Φ (fun φ f => ?_) fun y f => ?_
    · refine (hΦ _).trans ?_
      rw [hΦ f, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show FluxModule.toFun ((fluxRep S.ρ).ρ (inl k (MonoidAlgebra k G) φ) f) g =
        φ (MonoidAlgebra.single (g * x * g⁻¹) 1) • f.toFun g from inl_smul S.ρ φ f g,
        map_smul, map_smul, hjl]
    · refine (hΦ _).trans ?_
      rw [hΦ f, map_sum, ← Equiv.sum_comp (Equiv.mulLeft y)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show FluxModule.toFun ((fluxRep S.ρ).ρ (inr k (MonoidAlgebra k G)
        (MonoidAlgebra.single y 1)) f) (Equiv.mulLeft y g) = f.toFun (y⁻¹ * (y * g))
        from inr_single_smul S.ρ y f (y * g),
        inv_mul_cancel_left, Equiv.coe_mulLeft, map_mul]
      rfl
  let F : fluxRep S.ρ ⟶ M := ⟨Φ, Hopf.FDRep.mem_intertwiners hrep⟩
  have hSnt := nontrivial_of_simple S
  have := simple_fluxRep S.ρ (eq_bot_or_eq_top_of_simple S)
  have hF : F ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : S)
    intro h0
    have h1 : Φ (centralFunLin S.ρ w) = 0 := LinearMap.congr_fun (congrArg Subtype.val h0) _
    classical
    have h2 : ∀ g : G, U g (j ((centralFun S.ρ w).toFun g)) =
        if g ∈ Subgroup.centralizer ({x} : Set G) then j w else 0 := by
      intro g
      show U g (j (dite _ _ _)) = _
      split_ifs with hg
      · exact (hj ⟨g, hg⟩ _).symm.trans (congrArg j (Representation.self_inv_apply _ _ _))
      · rw [map_zero, map_zero]
    rw [hΦ] at h1
    change ∑ g : G, U g (j ((centralFun S.ρ w).toFun g)) = 0 at h1
    simp only [h2] at h1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul k, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp [one_mem]⟩) h1
    · have := fdRep_injective_of_mono i
      exact hw (this ((Subtype.ext h1).trans (map_zero (fdRepLin i)).symm))
  have := Hopf.FDRep.isIso_of_simple F hF
  exact ⟨asIso F⟩

omit [CharZero k] [DecidableEq G] in
/-- The labels of the simple representations of fluxes are determined by their isomorphism
classes. -/
theorem fluxRep_iso_injective (c : ConjClasses G → G) (hc : ∀ K, ConjClasses.mk (c K) = K)
    (p q : (K : ConjClasses G) ×
      SimpleClass (_root_.FDRep k (Subgroup.centralizer ({c K} : Set G))))
    (i : fluxRep p.2.out.ρ ≅ fluxRep q.2.out.ρ) : p = q := by
  obtain ⟨K, a⟩ := p
  obtain ⟨L, b⟩ := q
  have := nontrivial_of_simple a.out
  obtain rfl : K = L := by
    rw [← hc K, ← hc L, ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_of_fluxModule_linearEquiv _ _ (fluxModuleEquivOfIso i)
  obtain ⟨T, hT⟩ := exists_equiv_of_fluxModule_linearEquiv _ _ (fluxModuleEquivOfIso i)
  refine congrArg (Sigma.mk K) (SimpleClass.eq_of_nonempty_out_iso ⟨?_⟩)
  exact Action.mkIso (LinearEquiv.toFGModuleCatIso T) fun z =>
    InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun w => hT z w))

/-- **The simple representations of the double of a finite group**: for a choice of an element in
each conjugacy class they are labelled by a class `K` and a class `π` of simple representations of
the centraliser of the chosen element, `π` being the image of the coefficient form of that element
with the translations of the centraliser, and the dimension is `|K| dim π`. -/
theorem exists_simpleClass_equiv_groupDouble (c : ConjClasses G → G)
    (hc : ∀ K, ConjClasses.mk (c K) = K) :
    ∃ φ : ((K : ConjClasses G) ×
        SimpleClass (_root_.FDRep k (Subgroup.centralizer ({c K} : Set G)))) ≃
        SimpleClass (Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G))),
      ∀ p, Module.finrank k (φ p).out.V =
          Nat.card p.1.carrier * Module.finrank k p.2.out ∧
        ∃ ι : p.2.out →ₗ[k] (φ p).out.V, Function.Injective ι ∧
          LinearMap.range ι = LinearMap.range ((φ p).out.ρ
            (dualInclusion k (MonoidAlgebra k G) ((MonoidAlgebra.basis G k).coord (c p.1)))) ∧
          ∀ h, ι ∘ₗ p.2.out.ρ h = (φ p).out.ρ (inrBialgHom k (MonoidAlgebra k G)
            (MonoidAlgebra.single (h : G) 1)) ∘ₗ ι := by
  have hsimple : ∀ p : (K : ConjClasses G) ×
      SimpleClass (_root_.FDRep k (Subgroup.centralizer ({c K} : Set G))),
      Simple (fluxRep p.2.out.ρ) := fun p =>
    have := nontrivial_of_simple p.2.out
    simple_fluxRep _ (eq_bot_or_eq_top_of_simple p.2.out)
  let f := fun p => @SimpleClass.mk _ _ _ _ (hsimple p)
  have hbij : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun s => ?_⟩
    · obtain ⟨i⟩ := (@SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hsimple p) (hsimple q)).1 h
      exact fluxRep_iso_injective c hc p q i
    · obtain ⟨K, S, hS, ⟨e⟩⟩ := exists_fluxRep_iso s.out c hc
      refine ⟨⟨K, SimpleClass.mk S⟩, ?_⟩
      rw [← SimpleClass.mk_out s]
      refine (@SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hsimple _) _).2 ⟨?_ ≪≫ e⟩
      exact fluxRepIsoOfIso (SimpleClass.nonempty_out_mk_iso S).some
  refine ⟨Equiv.ofBijective f hbij, fun p => ?_⟩
  obtain ⟨j⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _ (fluxRep p.2.out.ρ) (hsimple p)
  have hjb := Hopf.FDRep.bijective_of_isIso j.inv
  rw [Equiv.ofBijective_apply]
  refine ⟨?_, j.inv.1 ∘ₗ centralFunLin p.2.out.ρ, hjb.1.comp (centralFunLin_injective _), ?_,
    fun h => ?_⟩
  · rw [Hopf.FDRep.finrank_eq_of_iso j]
    refine (finrank_fluxModule p.2.out.ρ).trans ?_
    rw [index_centralizer_singleton, hc]
  · rw [LinearMap.range_comp, range_centralFunLin, ← LinearMap.range_comp]
    refine (congrArg LinearMap.range (j.inv.2 _ :)).trans ?_
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hjb.2)
  · rw [LinearMap.comp_assoc, centralFunLin_comp]
    refine LinearMap.ext fun w => ?_
    exact j.inv.2.apply (inrBialgHom k (MonoidAlgebra k G) (MonoidAlgebra.single (h : G) 1))
      (centralFunLin p.2.out.ρ w)

end

end Hopf.DrinfeldDouble
