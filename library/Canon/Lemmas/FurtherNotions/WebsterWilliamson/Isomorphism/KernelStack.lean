import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Dimension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveNaturality

/-!
# The quotient of a variety by the kernel of a map of groups

Let two quotient stacks be equivalent, where a map back is a left inverse on the groups. Then the
space of the source is the quotient of the space of the target by the kernel of the map back.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.kernelStack ψ`: the quotient by the kernel.

## Main results

* `WebsterWilliamson.QuotientStack.Map.isEquivalence_toKernelStack`: the space of the source.
* `WebsterWilliamson.QuotientStack.Map.isAlgebraic_kernelStack`: the quotient is algebraic.
* `WebsterWilliamson.QuotientStack.Map.exists_hasRelativeDim_toKernelStack`: the dimensions.
-/

open AlgebraicGeometry CategoryTheory FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack.Map

section Kernel

variable {k : Type} [CommRing k] {S T : QuotientStack k} (ψ : Map S T)

/-- The quotient of the space by the kernel of a map of the groups. -/
def kernelStack : QuotientStack k :=
  .mk
    { obj A := .of (ψ.onGroup A).ker
      map f := GrpCat.ofHom (((mapGroup f.hom).comp (ψ.onGroup _).ker.subtype).codRestrict _
        fun g ↦ (ψ.onGroup_mapGroup f.hom g.1).trans ((congrArg _ g.2).trans (map_one _)))
      map_id _ := GrpCat.hom_ext (MonoidHom.ext fun g ↦ Subtype.ext (mapGroup_id g.1))
      map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun h ↦
        Subtype.ext (mapGroup_comp g.hom f.hom h.1)) }
    S.space (fun A ↦ inferInstanceAs (MulAction (ψ.onGroup A).ker (S.Points A)))
    fun f g x ↦ mapPoint_smul (S := S) f.hom g.1 x

/-- The map to the quotient by the whole group. -/
def fromKernelStack : Map ψ.kernelStack S where
  onGroup A _ _ := (ψ.onGroup A).ker.subtype
  onPoints x := x
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

variable {ψ} (φ : Map T S)

variable (ψ) in
/-- A map to the space of `S`, as a map to the quotient by the kernel. -/
def toKernelStack : Map T.spaceStack ψ.kernelStack where
  onGroup _ _ _ := 1
  onPoints x := φ.onPoints x
  onGroup_mapGroup _ _ := (map_one _).symm
  onPoints_mapPoint f x := φ.onPoints_mapPoint f x
  onPoints_smul _ _ := (one_smul _ _).symm

variable {φ}

/-- Let an equivalence `φ` have a left inverse on the groups. Then the space of its source is the
quotient of the space of its target by the kernel. -/
theorem isEquivalence_toKernelStack (hφ : φ.IsEquivalence)
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : T.Group A),
      ψ.onGroup A (φ.onGroup A g) = g) : (ψ.toKernelStack φ).IsEquivalence := by
  intro A _ _
  refine ⟨fun x y ⟨g, hg⟩ hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := (hφ A).1 x y g hxy
    obtain rfl : t = 1 := (h A t).symm.trans hg
    exact ⟨1, ⟨(one_smul (T.Group A) (show T.Points A from x)).symm,
      Subtype.ext (map_one (φ.onGroup A)).symm⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨x, g, rfl⟩ := (hφ A).2 y
    have hg : g * (φ.onGroup A (ψ.onGroup A g))⁻¹ ∈ (ψ.onGroup A).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    refine ⟨(ψ.onGroup A g • x : T.Points A), ⟨_, hg⟩, ?_⟩
    change (g * (φ.onGroup A (ψ.onGroup A g))⁻¹) • φ.onPoints (ψ.onGroup A g • x) = _
    rw [φ.onPoints_smul, mul_smul, inv_smul_smul]

end Kernel

/-- The map between the quotients by the kernel and by the whole group is smooth. -/
theorem isSmooth_fromKernelStack {k : Type} [Field k] {S T : QuotientStack k} [S.IsAlgebraic]
    (ψ : Map S T) : ψ.fromKernelStack.IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g h
  obtain ⟨g, rfl⟩ := Supplements.WebsterWilliamson.surjective_mapGroup (S := S) hI g
  have h₁ : mapPoint f (ψ.fromKernelStack.onPoints x) =
      mapPoint (Ideal.Quotient.mkₐ k I) (g⁻¹ • y) := by
    rw [mapPoint_smul, ← h, map_inv, inv_smul_smul]
  obtain ⟨f', g', hf', hg', h₂⟩ := hx B I hI (show ψ.kernelStack.Points B from g⁻¹ • y) f 1
    ((one_smul _ _).trans h₁)
  refine ⟨f', g * g'.1, hf', ?_, ?_⟩
  · have h₃ : mapGroup (Ideal.Quotient.mkₐ k I) g'.1 = 1 := congrArg Subtype.val hg'
    rw [map_mul, h₃, mul_one]
  · rw [mul_smul]
    exact smul_eq_iff_eq_inv_smul _ |>.2 h₂

section Field

variable {k : Type} [Field k] {S T : QuotientStack k} [S.IsAlgebraic] {ψ : Map S T} {φ : Map T S}
  (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : T.Group A), ψ.onGroup A (φ.onGroup A g) = g)

include h

/-- The kernel of a map of algebraic groups with a section is an algebraic group. -/
theorem exists_universal_kernelStack : ∃ (H : Type) (_ : CommRing H) (_ : Algebra k H)
    (g : ψ.kernelStack.Group H), Algebra.Smooth k H ∧
      ∀ (B : Type) [CommRing B] [Algebra k B] (y : ψ.kernelStack.Group B),
        ∃! f : H →ₐ[k] B, mapGroup f g = y := by
  obtain ⟨H, _, _, g, _, hg⟩ := exists_universal_group S
  let r (A : Type) [CommRing A] [Algebra k A] (y : S.Group A) : S.Group A :=
    y * (φ.onGroup A (ψ.onGroup A y))⁻¹
  have hr (A : Type) [CommRing A] [Algebra k A] (y : S.Group A) : ψ.onGroup A (r A y) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hr' (A : Type) [CommRing A] [Algebra k A] (y : S.Group A) (hy : ψ.onGroup A y = 1) :
      r A y = y := by
    change y * _ = y
    rw [hy, map_one, inv_one, mul_one]
  have hf {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (y : S.Group A) : mapGroup f (r A y) = r B (mapGroup f y) := by
    change mapGroup f (y * _) = mapGroup f y * _
    rw [map_mul, map_inv, ψ.onGroup_mapGroup, φ.onGroup_mapGroup]
  obtain ⟨e, he, -⟩ := hg H (r H g)
  let p := e.rangeRestrict
  let i := e.range.val
  have he' : e.comp e = e := (hg H (r H g)).unique (by
    rw [mapGroup_comp, he, hf, he, hr' _ _ (hr _ _)]) he
  have hpi : p.comp i = .id k _ := by
    ext ⟨_, x, rfl⟩
    exact congr($he' x)
  have hp : mapGroup p g ∈ (ψ.onGroup _).ker := by
    have h₁ : ψ.onGroup _ (mapGroup i (mapGroup p g)) = 1 := by
      rw [← mapGroup_comp]
      exact (congrArg (ψ.onGroup H) he).trans (hr _ _)
    have h₂ := congrArg (mapGroup p) h₁
    rwa [← ψ.onGroup_mapGroup, ← mapGroup_comp, hpi, mapGroup_id, map_one] at h₂
  refine ⟨e.range, inferInstance, inferInstance, ⟨mapGroup p g, hp⟩, ?_, fun B _ _ ⟨y, hy⟩ ↦ ?_⟩
  · have : Algebra.FiniteType k e.range := .of_surjective p e.rangeRestrict_surjective
    refine ⟨.of_comp_surjective fun C _ _ I hI f ↦ ?_, .of_finiteType.1 inferInstance⟩
    obtain ⟨f', hf'⟩ := Algebra.FormallySmooth.comp_surjective k H I hI (f.comp p)
    exact ⟨f'.comp i, by
      change (Ideal.Quotient.mkₐ k I).comp f' = _ at hf'
      change (Ideal.Quotient.mkₐ k I).comp (f'.comp i) = f
      rw [← AlgHom.comp_assoc, hf', AlgHom.comp_assoc, hpi, AlgHom.comp_id]⟩
  · obtain ⟨f, rfl, hf'⟩ := hg B y
    refine ⟨f.comp i, Subtype.ext ?_, fun f'' hf'' ↦ ?_⟩
    · change mapGroup (f.comp i) (mapGroup p g) = mapGroup f g
      rw [mapGroup_comp, ← mapGroup_comp i]
      exact (congrArg (mapGroup f) he).trans ((hf f g).trans (hr' _ _ hy))
    · have h₃ : f''.comp p = f := hf' _ ((mapGroup_comp f'' p g).trans congr(($hf'').1))
      rw [← h₃, AlgHom.comp_assoc, hpi, AlgHom.comp_id]

/-- The quotient by such a kernel is algebraic. -/
theorem isAlgebraic_kernelStack : ψ.kernelStack.IsAlgebraic := by
  obtain ⟨H, _, _, g, _, hg⟩ := exists_universal_kernelStack h
  let i : (ψ.kernelStack.group ⋙ forget GrpCat).CorepresentableBy (.of k H) :=
    corepresentableByOfExistsUnique g fun B y ↦
      let ⟨f, hf, hf'⟩ := hg B y
      ⟨CommAlgCat.ofHom f, hf, fun f' h ↦ CommAlgCat.hom_ext (hf' f'.hom h)⟩
  have : Algebra.Smooth k (CommAlgCat.of k H) := ‹_›
  exact ⟨⟨_, isAffine_algSpec _, smooth_algSpec _, ⟨isoAlgSpec i⟩⟩,
    IsAlgebraic.exists_space (S := S)⟩

/-- The dimensions of corresponding closed substacks of affine varieties differ by a constant. -/
theorem exists_hasRelativeDim_toKernelStack (hφ : φ.IsEquivalence) {A B : Type} [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    {x : T.Points A} (hx : ∀ (C : Type) [CommRing C] [Algebra k C] (z : T.Points C),
      ∃! f : A →ₐ[k] C, mapPoint f x = z)
    {y : S.Points B} (hy : ∀ (C : Type) [CommRing C] [Algebra k C] (z : S.Points C),
      ∃! f : B →ₐ[k] C, mapPoint f y = z) :
    ∃ c : ℤ, HasRelativeDim (ψ.toKernelStack φ) c := by
  obtain ⟨H, _, _, g, _, hg⟩ := exists_universal_kernelStack h
  obtain ⟨_, _, -, -, hc⟩ := exists_hasRelativeDim
    (isEquivalence_toKernelStack hφ h) (x := x) hx (y := y) hy (G := k) (g := 1)
      (fun C _ _ _ ↦ ⟨Algebra.ofId k C, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩) hg
  exact ⟨_, hc⟩

end Field

/-- An isomorphism keeps the dimensions of closed substacks. -/
theorem hasRelativeDim_toKernelStack_inverseMap {k : Type} [Field k] {S T : QuotientStack k}
    {φ : Map S T} (hφ : IsIsomorphism φ) :
    HasRelativeDim
      ((inverseMap hφ).toKernelStack φ) 0 :=
  IsIsomorphism.hasRelativeDim fun A _ _ ↦
    ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun ⟨_, hg⟩ ↦ ⟨1, Subtype.ext
      ((isIsomorphism_inverseMap hφ A).1.1 (hg.trans
        (map_one _).symm)).symm⟩⟩, (hφ A).2⟩

end WebsterWilliamson.QuotientStack.Map
