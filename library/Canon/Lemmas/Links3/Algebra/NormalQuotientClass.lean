import Canon.Published3.Algebra.NormalQuotientClass

/-!
# The obstruction class of a module over a quotient by a normal regular element

Let `B = A / z A` for a normal regular element `z`. The obstruction class of a `B`-module `X` can be
computed from any `A`-module onto `X` in which only zero is killed by `z`.

## Main results

* `Published3.IsNormalQuotient.presentationClass_eq`: the class does not depend on the module.
-/

noncomputable section

universe u

open CategoryTheory Abelian

namespace Published3.IsNormalQuotient

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {z : A} (h : IsNormalQuotient π z)
  {X X' : ModuleCat.{u} B} {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q]
  [Module A Q]
  {p : P →ₛₗ[π] X} {q : Q →ₛₗ[π] X}

/-- The map of the kernels induced by a map over `X`. -/
def mapKer (f : P →ₗ[A] Q) (hf : ∀ x, q (f x) = p x) : LinearMap.ker p →ₗ[A] LinearMap.ker q :=
  f.restrict fun x hx => (hf x).trans hx

/-- The map of the kernels over `B` induced by a map over `X`. -/
def mapBaseKer (f : P →ₗ[A] Q) (hf : ∀ x, q (f x) = p x) :
    LinearMap.ker (base p) →ₗ[B] LinearMap.ker (base q) :=
  (ExtendScalars.map π f).restrict fun x hx => by
    have h0 : base q ∘ₗ ExtendScalars.map π f = base p :=
      ExtendScalars.hom_ext π fun k => (base_mk q (f k)).trans ((hf k).trans (base_mk p k).symm)
    exact (LinearMap.congr_fun h0 x).trans hx

/-- The map of the sequences `0 → L → B ⊗ P → X → 0`. -/
def mapBase (f : P →ₗ[A] Q) (hf : ∀ x, q (f x) = p x) :
    (base p).shortComplexKer ⟶ (base q).shortComplexKer where
  τ₁ := ModuleCat.ofHom (mapBaseKer f hf)
  τ₂ := ModuleCat.ofHom (ExtendScalars.map π f)
  τ₃ := 𝟙 X
  comm₁₂ := rfl
  comm₂₃ := ModuleCat.hom_ext <| ExtendScalars.hom_ext π fun k =>
    (base_mk q (f k)).trans ((hf k).trans (base_mk p k).symm)

variable (hp : Function.Surjective p) (hq : Function.Surjective q) (t : X ≃+ X')
  (ht : ∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x)

/-- The map of the sequences `0 → X' → B ⊗ K → L → 0`. -/
def mapKerSequence (f : P →ₗ[A] Q) (hf : ∀ x, q (f x) = p x) :
    h.kerSequence hp t ht ⟶ h.kerSequence hq t ht where
  τ₁ := 𝟙 X'
  τ₂ := ModuleCat.ofHom (ExtendScalars.map π (mapKer f hf))
  τ₃ := ModuleCat.ofHom (mapBaseKer f hf)
  comm₁₂ := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    have h1 : ExtendScalars.map π (mapKer f hf) (h.mulClass p (Function.surjInv hp (t.symm x))) =
        h.mulClass q (f (Function.surjInv hp (t.symm x))) :=
      congrArg (ExtendScalars.mk π) (Subtype.ext (map_smul f z _))
    refine Eq.trans (h.mulClass_eq ?_) h1.symm
    rw [hf, Function.surjInv_eq hp, Function.surjInv_eq hq]
    rfl
  comm₂₃ := ModuleCat.hom_ext <| ExtendScalars.hom_ext π fun _ => rfl

/-- The class does not change if the presentation is mapped to another one over `X`. -/
theorem presentationClass_eq_of_map (f : P →ₗ[A] Q) (hf : ∀ x, q (f x) = p x)
    (hP : ∀ x : P, z • x = 0 → x = 0) (hQ : ∀ x : Q, z • x = 0 → x = 0) :
    h.presentationClass hp t ht hP = h.presentationClass hq t ht hQ := by
  have h1 := (shortExact_base hp).extClass_naturality (shortExact_base hq) (mapBase f hf)
  have h2 := (h.shortExact_kerSequence hp t ht hP).extClass_naturality
    (h.shortExact_kerSequence hq t ht hQ) (h.mapKerSequence hp hq t ht f hf)
  have h3 := (Ext.comp_mk₀_id (h.shortExact_kerSequence hp t ht hP).extClass).symm.trans h2
  have h4 := h1.trans (Ext.mk₀_id_comp (shortExact_base hq).extClass)
  refine (congrArg (Ext.comp _ · rfl) h3).trans ?_
  refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ?_
  exact congrArg (Ext.comp · _ rfl) h4

/-- **The obstruction class can be computed from any module onto `X` in which only zero is killed by
`z`.** -/
theorem presentationClass_eq (hP : ∀ x : P, z • x = 0 → x = 0) :
    h.presentationClass hp t ht hP = h.obstructionClass t ht := by
  refine (h.presentationClass_eq_of_map _ hp t ht
    (Finsupp.linearCombination A (Function.surjInv hp)) (fun x => ?_) _ hP).symm
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy, LinearMap.map_add]
  | single x a =>
    rw [Finsupp.linearCombination_single, LinearMap.map_smulₛₗ, Function.surjInv_eq hp,
      freeCover_single]

/-- The class of a short exact sequence vanishes exactly if the sequence splits. -/
theorem extClass_eq_zero_iff {S : ShortComplex (ModuleCat.{u} B)} (hS : S.ShortExact) :
    hS.extClass = 0 ↔ ∃ r : S.X₂ →ₗ[B] S.X₁, ∀ x, r (S.f x) = x := by
  constructor
  · intro h0
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS S.X₁ (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1)
      ((Ext.comp_mk₀_id _).trans h0)
    obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    exact ⟨r.hom, fun x => ConcreteCategory.congr_hom ((Ext.mk₀_bijective _ _).1 hy) x⟩
  · rintro ⟨r, hr⟩
    have h1 : S.f ≫ ModuleCat.ofHom r = 𝟙 S.X₁ := ModuleCat.hom_ext (LinearMap.ext hr)
    have h2 := hS.extClass_comp_assoc (Ext.mk₀ (ModuleCat.ofHom r)) (h := add_zero 1)
    rwa [Ext.mk₀_comp_mk₀, h1, Ext.comp_mk₀_id] at h2

/-- The sequence `0 → X' → B ⊗ K → L → 0` splits exactly if there is a map `r` from `B ⊗ K` to `X'`
that sends `1 ⊗ z x` to `t (p x)`. -/
theorem extClass_kerSequence_eq_zero_iff (hP : ∀ x : P, z • x = 0 → x = 0) :
    (h.shortExact_kerSequence hp t ht hP).extClass = 0 ↔
      ∃ r : ExtendScalars π (LinearMap.ker p) →ₗ[B] X', ∀ x, r (h.mulClass p x) = t (p x) := by
  rw [extClass_eq_zero_iff]
  refine exists_congr fun r => ⟨fun hr x => ?_, fun hr x => ?_⟩
  · rw [← hr (t (p x))]
    refine congrArg r (h.mulClass_eq ?_)
    rw [Function.surjInv_eq hp, t.symm_apply_apply]
  · exact (hr _).trans ((congrArg t (Function.surjInv_eq hp _)).trans (t.apply_symm_apply x))

/-- The class of a presentation by a free module vanishes exactly if the sequence
`0 → X' → B ⊗ K → L → 0` splits. -/
theorem presentationClass_eq_zero_iff [Module.Free A P] (hP : ∀ x : P, z • x = 0 → x = 0) :
    h.presentationClass hp t ht hP = 0 ↔
      ∃ r : ExtendScalars π (LinearMap.ker p) →ₗ[B] X', ∀ x, r (h.mulClass p x) = t (p x) := by
  rw [← h.extClass_kerSequence_eq_zero_iff hp t ht hP]
  constructor
  · intro h0
    have : Module.Free B (ExtendScalars π P) :=
      Module.Free.of_basis (ExtendScalars.basis π (Module.Free.chooseBasis A P))
    have : Projective (ModuleCat.of B (ExtendScalars π P)) := inferInstance
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ (shortExact_base hp) X' _ rfl h0
    exact hy.symm.trans ((congrArg (Ext.comp _ · _) (Ext.eq_zero_of_projective y)).trans
      (Ext.comp_zero _ _ _ _ _))
  · intro h0
    exact (congrArg (Ext.comp _ · _) h0).trans (Ext.comp_zero _ _ _ _ _)

include hp in
/-- A splitting of the sequence `0 → X' → B ⊗ K → L → 0` gives a module `M` with `M / z M = X` in
which the elements killed by `z` are those of `z M`. -/
theorem exists_lift_of_splitting {r : ExtendScalars π (LinearMap.ker p) →ₗ[B] X'}
    (hr : ∀ x, r (h.mulClass p x) = t (p x)) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (q : M →ₛₗ[π] X), Function.Surjective q ∧
      (∀ m, q m = 0 ↔ ∃ n : M, z • n = m) ∧ ∀ m : M, z • m = 0 ↔ ∃ n, z • n = m := by
  let r' : LinearMap.ker p →ₛₗ[π] X' :=
    { toFun k := r (ExtendScalars.mk π k)
      map_add' k l := by rw [map_add, map_add]
      map_smul' a k := by rw [ExtendScalars.mk_smul, map_smul] }
  have hr' (x : P) : r' ⟨z • x, h.smul_mem_ker x⟩ = t (p x) := hr x
  let N : Submodule A P := (LinearMap.ker r').map (LinearMap.ker p).subtype
  have hN (x : P) : N.mkQ x = 0 ↔ ∃ hx : x ∈ LinearMap.ker p, r' ⟨x, hx⟩ = 0 := by
    refine (Submodule.Quotient.mk_eq_zero N).trans ⟨?_, fun ⟨hx, h0⟩ => ⟨⟨x, hx⟩, h0, rfl⟩⟩
    rintro ⟨k, hk, rfl⟩
    exact ⟨k.2, hk⟩
  have hq0 (x : P) : p x = 0 ↔ ∃ y : P ⧸ N, z • y = N.mkQ x := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hp (t.symm (r' ⟨x, hx⟩))
      refine ⟨N.mkQ y, ?_⟩
      rw [← map_smul, ← sub_eq_zero, ← map_sub, hN]
      refine ⟨sub_mem (h.smul_mem_ker y) hx, ?_⟩
      refine (map_sub r' ⟨_, h.smul_mem_ker y⟩ ⟨x, hx⟩).trans ?_
      rw [hr', hy, t.apply_symm_apply, sub_self]
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := N.mkQ_surjective y
      rw [← map_smul, ← sub_eq_zero, ← map_sub, hN] at hy
      have h1 := sub_mem (h.smul_mem_ker w) hy.1
      rwa [sub_sub_cancel] at h1
  refine ⟨P ⧸ N, inferInstance, inferInstance,
    N.liftQ p fun x hx => ((hN x).1 ((Submodule.Quotient.mk_eq_zero N).2 hx)).1,
    fun x => ?_, fun m => ?_, fun m => ?_⟩
  · obtain ⟨y, hy⟩ := hp x
    exact ⟨N.mkQ y, hy⟩
  · obtain ⟨x, rfl⟩ := N.mkQ_surjective m
    exact hq0 x
  · obtain ⟨x, rfl⟩ := N.mkQ_surjective m
    rw [← hq0, ← map_smul, hN]
    refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ⟨h.smul_mem_ker x, ?_⟩⟩
    · exact t.injective (((hr' x).symm.trans hx).trans (map_zero t).symm)
    · rw [hr', hx, map_zero]

/-- A module `X` with such a module `M` has a vanishing obstruction class. -/
theorem obstructionClass_eq_zero_of_lift {M : Type u} [AddCommGroup M] [Module A M] {q : M →ₛₗ[π] X}
    (hq : Function.Surjective q) (hq0 : ∀ m, q m = 0 ↔ ∃ n : M, z • n = m)
    (hz : ∀ m : M, z • m = 0 ↔ ∃ n, z • n = m) : h.obstructionClass t ht = 0 := by
  let f : (M →₀ A) →ₗ[A] M := Finsupp.linearCombination A id
  have hf : Function.Surjective f := Finsupp.linearCombination_id_surjective A M
  have hP (x : M →₀ A) (hx : z • x = 0) : x = 0 :=
    Finsupp.ext fun i => h.regular ((DFunLike.congr_fun hx i).trans (mul_zero z).symm)
  have key {m n : M} (hmn : z • m = z • n) : q m = q n := by
    rw [← sub_eq_zero, ← map_sub, hq0, ← hz, smul_sub, hmn, sub_self]
  choose! g hg using fun m => (hq0 m).1
  let r' : LinearMap.ker (q.comp f) →+ X' :=
    AddMonoidHom.mk' (fun k => t (q (g (f k.1)))) fun k l => by
      rw [← map_add, ← map_add]
      refine congrArg t (key ?_)
      rw [smul_add, hg _ k.2, hg _ l.2, hg _ (k + l).2]
      exact map_add f k.1 l.1
  have hr' (a : A) (k : LinearMap.ker (q.comp f)) : r' (a • k) = π a • r' k := by
    obtain ⟨b, hb⟩ := (h.mem_ker_iff (a * z)).1 ((RingHom.ker π).mul_mem_left a h.map_eq_zero)
    refine Eq.trans (congrArg t ?_) (ht a b hb.symm _)
    rw [← LinearMap.map_smulₛₗ]
    refine key ?_
    rw [hg _ (a • k).2, smul_smul, hb, mul_smul, hg _ k.2]
    exact map_smul f a k.1
  have hqf : Function.Surjective (q.comp f) := hq.comp hf
  rw [← h.presentationClass_eq hqf t ht hP, presentationClass_eq_zero_iff]
  refine ⟨ExtendScalars.lift π r' hr', fun x => (ExtendScalars.lift_mk π r' hr' _).trans ?_⟩
  exact congrArg t (key ((hg _ (h.smul_mem_ker (p := q.comp f) x)).trans (map_smul f z x)))

end Published3.IsNormalQuotient
