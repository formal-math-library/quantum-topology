import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacter

/-!
# Serre duality on two charts

A section of a vector bundle on the intersection of two opens of a curve has a class in the first
cohomology, that of its adele. So a functional on these sections that vanishes on the sections of
the opens is a map to the canonical bundle followed by a trace.

## Main definition

* `ClassicalLanglands.CurveBridge.cechAdele`: the adele of a section.

## Main results

* `ClassicalLanglands.CurveBridge.exists_sub_eq_of_adeleClass_eq_zero`: sections without class.
* `LanglandsStatement.IsCechTrace.exists_hom`: functionals are maps to the canonical bundle.
-/

noncomputable section

universe w w' u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules (sectionRes cohomologyModule cohomologyFunctor)

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] (M : X.Modules) (U V : X.Opens)
  [Nonempty (U ⊓ V : X.Opens)]

open Classical in
/-- The adele of a section on the intersection of two opens. It is zero at the points of the first
one. -/
def cechAdele :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    letI := Scheme.Modules.sectionsModuleOver f M (U ⊓ V)
    Γ(M, U ⊓ V) →ₗ[k] CurveField.adeles (lattice f M) :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  letI := Scheme.Modules.sectionsModuleOver f M (U ⊓ V)
  { toFun := fun c ↦ ⟨fun P ↦ if ((placeEquiv f).symm P).1 ∈ U then 0 else toFibre M (U ⊓ V) c,
      CurveField.mem_adeles.mpr <| ((finite_compl_of_nonempty f U
        ((nonempty_subtype.mp ‹Nonempty (U ⊓ V : X.Opens)›).imp fun _ h ↦ h.1)).preimage
          (Subtype.val_injective.comp (placeEquiv f).symm.injective).injOn).subset fun P hP ↦
            ⟨trivial, fun h ↦ hP ((if_pos h).symm ▸ zero_mem _)⟩⟩
    map_add' := fun c d ↦ Subtype.ext <| funext fun P ↦ by
      by_cases h : ((placeEquiv f).symm P).1 ∈ U <;> simp [h]
    map_smul' := fun a c ↦ Subtype.ext <| funext fun P ↦ by
      change (if ((placeEquiv f).symm P).1 ∈ U then 0 else
        toFibre M (U ⊓ V) (Scheme.Modules.baseToSections f (U ⊓ V) a • c)) =
          a • (if ((placeEquiv f).symm P).1 ∈ U then 0 else toFibre M (U ⊓ V) c)
      split_ifs
      · exact (smul_zero a).symm
      · refine (toFibre_smul _ c).trans (congrArg (· • toFibre M (U ⊓ V) c) ?_)
        refine Eq.trans (congrArg _ ?_) (germToFunctionField_constants f (U ⊓ V) a)
        simp [constants, Scheme.Modules.baseToSections] }

include f in
omit [Nonempty (U ⊓ V : X.Opens)] in
/-- A vector in the stalks at the closed points of an open is a section there. -/
theorem exists_toFibre_eq_of_isClosed {M : X.Modules} (hM : HasFrames M) {W : X.Opens} [Nonempty W]
    {v : GenericFibre M} (hv : ∀ x ∈ W, IsClosed ({x} : Set X) → v ∈ stalkSubgroup M x) :
    ∃ s : Γ(M, W), toFibre M W s = v := by
  refine exists_toFibre_eq hM W fun x hx ↦ ?_
  rcases eq_genericPoint_or_isClosed f x with rfl | hcl
  · obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    exact toFibre_mem_stalkSubgroup s hU
  · exact hv x hx hcl

variable [NoetherianSpace X] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] {M U V}

open Classical in
/-- A section without class on the intersection of two opens is a difference of sections on them. -/
theorem exists_sub_eq_of_adeleClass_eq_zero (hM : HasFrames M) {c : Γ(M, U ⊓ V)}
    (hc : adeleClass f hM (cechAdele f M U V c) = 0) :
    ∃ p q, sectionRes M inf_le_left p - sectionRes M inf_le_right q = c := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have : Nonempty U := ‹Nonempty (U ⊓ V : X.Opens)›.map fun x ↦ ⟨x.1, x.2.1⟩
  have : Nonempty V := ‹Nonempty (U ⊓ V : X.Opens)›.map fun x ↦ ⟨x.1, x.2.2⟩
  obtain ⟨b, hb, _, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp
    ((ker_adeleClass f hM).le hc))
  have hv (x : closedPoints X) :
      v - (if x.1 ∈ U then 0 else toFibre M (U ⊓ V) c) ∈ stalkSubgroup M x.1 := by
    have hx : b (toPlace f x) + v = if x.1 ∈ U then 0 else toFibre M (U ⊓ V) c := by
      refine (congrFun hab (toPlace f x)).trans ?_
      change (if ((placeEquiv f).symm (placeEquiv f x)).1 ∈ U then 0 else _) = _
      rw [Equiv.symm_apply_apply]
    rw [← hx, sub_add_cancel_right]
    exact neg_mem ((mem_lattice_toPlace f).mp (CurveField.mem_boundedAdeles.mp hb (toPlace f x)))
  obtain ⟨p, hp⟩ := exists_toFibre_eq_of_isClosed f hM (W := U) (v := v) fun x hx hcl ↦ by
    simpa only [if_pos hx, sub_zero] using hv ⟨x, hcl⟩
  obtain ⟨q, hq⟩ := exists_toFibre_eq_of_isClosed f hM (W := V)
    (v := v - toFibre M (U ⊓ V) c) fun x hx hcl ↦ by
      by_cases h : x ∈ U
      · have := hv ⟨x, hcl⟩
        rw [if_pos h, sub_zero] at this
        exact sub_mem this (toFibre_mem_stalkSubgroup c ⟨h, hx⟩)
      · simpa only [if_neg h] using hv ⟨x, hcl⟩
  refine ⟨p, q, toFibre_injective hM _ ?_⟩
  rw [map_sub]
  exact (congrArg₂ (· - ·) ((toFibre_res _ p).trans hp) ((toFibre_res _ q).trans hq)).trans
    (sub_sub_cancel _ _)

/-- The class is natural. -/
theorem cohomologyFunctor_map_adeleClass_cechAdele {N : X.Modules} (φ : M ⟶ N) (hM : HasFrames M)
    (hN : HasFrames N) (c : Γ(M, U ⊓ V)) :
    (cohomologyFunctor f 1).map φ (adeleClass f hM (cechAdele f M U V c)) =
      adeleClass f hN (cechAdele f N U V (φ.app _ c)) := by
  classical
  refine (cohomologyFunctor_map_adeleClass φ f hM hN _).trans (congrArg _ ?_)
  refine Subtype.ext (funext fun P ↦ ?_)
  change fibreMap φ (if ((placeEquiv f).symm P).1 ∈ U then 0 else toFibre M (U ⊓ V) c) =
    if ((placeEquiv f).symm P).1 ∈ U then 0 else toFibre N (U ⊓ V) (φ.app _ c)
  split_ifs
  exacts [map_zero _, fibreMap_toFibre φ _ c]

/-- A functional that vanishes on the sections of the opens is one on the first cohomology. -/
theorem exists_forall_adeleClass_eq (hM : HasFrames M) {l : Γ(M, U ⊓ V) → k}
    (hadd : ∀ x y, l (x + y) = l x + l y)
    (hsmul : ∀ (a : k) x, l (Scheme.Modules.baseToSections f (U ⊓ V) a • x) = a * l x)
    (hl : ∀ p q, l (sectionRes M inf_le_left p - sectionRes M inf_le_right q) = 0) :
    ∃ m : cohomologyModule f M 1 →ₗ[k] k, ∀ c, m (adeleClass f hM (cechAdele f M U V c)) = l c := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  let _ := Scheme.Modules.sectionsModuleOver f M (U ⊓ V)
  let l' : Γ(M, U ⊓ V) →ₗ[k] k := { toFun := l, map_add' := hadd, map_smul' := hsmul }
  obtain ⟨m, hm⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker
    (adeleClass f hM ∘ₗ cechAdele f M U V)).ge
      ((Submodule.mem_dualAnnihilator l').mpr fun c hc ↦ by
        obtain ⟨p, q, rfl⟩ := exists_sub_eq_of_adeleClass_eq_zero f hM hc
        exact hl p q)
  exact ⟨m, LinearMap.congr_fun hm⟩

end ClassicalLanglands.CurveBridge

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {U₀ U₁ : C.left.Opens}
  {t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k}

/-- **Serre duality on two charts.** A functional that vanishes on the sections of the charts is a
map to the canonical bundle followed by the trace. -/
theorem IsCechTrace.exists_hom (ht : IsCechTrace U₀ U₁ t) {n : ℕ} {E : C.left.Modules}
    (hE : Scheme.Modules.IsLocallyFreeOfRank n E) {l : Γ(E, U₀ ⊓ U₁) → k}
    (hadd : ∀ x y, l (x + y) = l x + l y) (hsmul : ∀ (a : k) x, l ((show Γ(C.left, U₀ ⊓ U₁) from
      algebraMap k (overSections C.hom (U₀ ⊓ U₁)) a) • x) = a * l x)
    (h₀ : ∀ p : Γ(E, U₀), l (sectionRes E inf_le_left p) = 0)
    (h₁ : ∀ q : Γ(E, U₁), l (sectionRes E inf_le_right q) = 0) :
    ∃ f : E ⟶ Scheme.canonicalBundle C.hom, ∀ x, t (f.app (U₀ ⊓ U₁) x) = l x := by
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : IsNoetherian C.left := ⟨⟩
  obtain ⟨x₁, hx₁⟩ := ht.surjective 1
  have : Nonempty (U₀ ⊓ U₁ : C.left.Opens) := by
    by_contra h
    have h₀₁ : U₀ ⊓ U₁ = ⊥ := by
      rwa [← Opens.not_nonempty_iff_eq_bot, ← Set.nonempty_coe_sort]
    have : Subsingleton Γ(C.left, U₀ ⊓ U₁) := h₀₁ ▸ inferInstance
    have h₁ := ht.map_smul 1 x₁
    rw [Subsingleton.elim (show Γ(C.left, U₀ ⊓ U₁) from algebraMap k (overSections C.hom _) 1)
      (algebraMap k (overSections C.hom _) 0), one_mul, hx₁] at h₁
    exact one_ne_zero (h₁.symm.trans ((ht.map_smul 0 x₁).trans (zero_mul _)))
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have hE' := CurveBridge.hasFrames_of_isLocallyFreeOfRank hE
  have hω := CurveBridge.hasFrames_canonicalBundle C.hom
  obtain ⟨e, he⟩ := CurveBridge.exists_trace_isPerfPair_cup C.hom
  obtain ⟨-, B, hB, hBe⟩ := he n E hE
  obtain ⟨m, hm⟩ := CurveBridge.exists_forall_adeleClass_eq C.hom hE' hadd hsmul fun p q ↦ by
    have := hadd (sectionRes E inf_le_left p - sectionRes E inf_le_right q)
      (sectionRes E inf_le_right q)
    rwa [sub_add_cancel, h₀, h₁, add_zero, eq_comm] at this
  obtain ⟨m', hm'⟩ := CurveBridge.exists_forall_adeleClass_eq C.hom hω ht.map_add ht.map_smul
    fun p q ↦ (ht.eq_zero_iff _).mpr ⟨p, q, rfl⟩
  have hm'e (z) : m' z = e z * m' (e.symm 1) :=
    (congrArg m' ((e.symm_apply_apply z).symm.trans ((congrArg e.symm (mul_one (e z)).symm).trans
      (e.symm.map_smul (e z) 1)))).trans (m'.map_smul (e z) _)
  have hne : m' (e.symm 1) ≠ 0 := fun h ↦ by
    rw [← hm', hm'e, h, mul_zero] at hx₁
    exact zero_ne_one hx₁
  obtain ⟨b, hb⟩ := hB.bijective_right.surjective ((m' (e.symm 1))⁻¹ • m)
  refine ⟨Scheme.Modules.tensorSection E (Scheme.Modules.zeroClassSection C.hom b) ≫
    Scheme.Modules.dualEvalTwist E _, fun x ↦ ?_⟩
  have hx := (hBe (CurveBridge.adeleClass C.hom hE' (CurveBridge.cechAdele C.hom E U₀ U₁ x))
    b).trans (congrArg e (ConcreteCategory.congr_hom
      ((cohomologyFunctor C.hom 1).map_comp _ _) _).symm)
  rw [← hm', ← CurveBridge.cohomologyFunctor_map_adeleClass_cechAdele C.hom _ hE' hω]
  refine ((hm'e _).trans (congrArg (· * _) (hx.symm.trans (LinearMap.congr_fun hb _)))).trans ?_
  rw [LinearMap.smul_apply, hm, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hne, one_mul]

end LanglandsStatement

end
