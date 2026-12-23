import Canon.Lemmas.LanglandsTheory.DetRatio.InclusionClasses
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.SquareMap

/-!
# Shrinking the lattice of a modification

For a larger exponent the lattice of a modification on two charts is a subcomplex of the one for a
smaller exponent, with classes the multiples between the two on the disc.  The ratios of a bundle
with itself and with a second at the two exponents are carried into each other by wedging with
these classes, a multiple going to its partner.

## Main definitions

* `LanglandsTheory.classFactor`: from the classes at the larger exponent to those at the smaller.

## Main results

* `LanglandsTheory.exists_kerEquiv_carriesWedge`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open _root_.DetCohomology _root_.DetCohomology.Inclusion
open LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S : Over (Spec (CommRingCat.of k))} {c : DiscSquare H (C ⊗ S)} {F G : c.Side}
  {V : FDComod.{u, u} k H} {M M₂ : ℕ}

/-- Restricting a map to submodules commutes with inclusions of submodules. -/
theorem codRestrict_prodMap_inclusion {R A B N : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid B] [AddCommMonoid N] [Module R A] [Module R B] [Module R N]
    (f : A × B →ₗ[R] N) {p₀ q₀ : Submodule R A} {p₁ q₁ : Submodule R B} {p q : Submodule R N}
    (h₀ : p₀ ≤ q₀) (h₁ : p₁ ≤ q₁) (h : p ≤ q)
    (hp : ∀ x, (f ∘ₗ p₀.subtype.prodMap p₁.subtype) x ∈ p)
    (hq : ∀ x, (f ∘ₗ q₀.subtype.prodMap q₁.subtype) x ∈ q) (x : p₀ × p₁) :
    (f ∘ₗ q₀.subtype.prodMap q₁.subtype).codRestrict q hq
        ((Submodule.inclusion h₀).prodMap (Submodule.inclusion h₁) x) =
      Submodule.inclusion h ((f ∘ₗ p₀.subtype.prodMap p₁.subtype).codRestrict p hp x) :=
  Subtype.ext rfl

/-- A side is its own lattice at every exponent. -/
theorem isLattice_self (F : c.Side) (V : FDComod.{u, u} k H) (e : ℕ) : F.IsLattice F V e e :=
  ⟨fun x _ => ⟨x, rfl⟩, fun x hx => mem_discImage.2 ⟨x, hx, rfl⟩⟩

/-- The powers of the ideal on the disc decrease. -/
theorem ideal_comap_pow_le (h : M ≤ M₂) (A : c.D.left.affineOpens) :
    ((c.I ^ M₂).comap c.j.left).ideal A ≤ ((c.I ^ M).comap c.j.left).ideal A := by
  rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow]
  exact ideal_pow_le _ h A

/-- The images of the multiples decrease with the exponent. -/
theorem image_anti (h : M ≤ M₂) (A : c.D.left.affineOpens) :
    F.image G V M₂ A ≤ F.image G V M A := fun x hx => by
  obtain ⟨n, hn, hp⟩ := mem_discImage.1 hx
  exact mem_discImage.2 ⟨n, Submodule.smul_mono_left (ideal_comap_pow_le h A) hn, hp⟩

variable {W : S.left.affineOpens}

/-- The multiples on a box decrease with the exponent. -/
theorem latticeBox_anti (h : M ≤ M₂) (U : C.left.affineOpens) :
    latticeBox c F V M₂ W U ≤ latticeBox c F V M W U :=
  fun _ hs => (show boxMultiples c F V M₂ W U ≤ boxMultiples c F V M W U from
    Submodule.smul_mono_left (ideal_pow_le c.I h _)) hs

/-- The inclusion of a smaller lattice is the restriction of that of a larger. -/
theorem latticeMap_inclusion {M' M₂' : ℕ} (hL : F.IsLattice G V M M')
    (hL₂ : F.IsLattice G V M₂ M₂') (h : M ≤ M₂) (U : C.left.affineOpens)
    (s : latticeBox c F V M₂ W U) :
    latticeMap hL₂ U s = latticeMap hL U (Submodule.inclusion (latticeBox_anti h U) s) :=
  latticeMap_eq hL₂ (Submodule.coe_inclusion (latticeBox_anti h U) s ▸ latticeMap_mem hL U _)

variable [IsSeparated C.hom] [IsAffine S.left] [(C ⊗ S).left.IsSeparated]

/-- The map from the classes at the larger exponent to those at the smaller, additively. -/
def classFactorAddHom (F G : c.Side) (V : FDComod.{u, u} k H) (W : S.left.affineOpens)
    (h : M ≤ M₂) : ClassModule c F G V M₂ W →+ ClassModule c F G V M W :=
  QuotientAddGroup.lift (F.image G V M₂ (discBase c W)).toAddSubgroup (classMk c F G V M W)
    fun _ hx => classMk_eq_zero.2 (image_anti h (discBase c W) hx)

/-- The map from the classes at the larger exponent to those at the smaller. -/
def classFactor (F G : c.Side) (V : FDComod.{u, u} k H) (W : S.left.affineOpens) (h : M ≤ M₂) :
    ClassModule c F G V M₂ W →ₗ[Γ(S.left, W.1)] ClassModule c F G V M W where
  toFun := classFactorAddHom F G V W h
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨n, rfl⟩ := classMk_surjective x
    rfl

omit [IsSeparated C.hom] [(C ⊗ S).left.IsSeparated] in
/-- It keeps the class of a section. -/
theorem classFactor_classMk (h : M ≤ M₂) (n : Γ(G.Q.associatedBundle V, (discBase c W).1)) :
    classFactor F G V W h (classMk c F G V M₂ W n) = classMk c F G V M W n :=
  rfl

omit [IsSeparated C.hom] [(C ⊗ S).left.IsSeparated] in
/-- It is onto. -/
theorem surjective_classFactor (h : M ≤ M₂) : Function.Surjective (classFactor F G V W h) := by
  intro x
  obtain ⟨n, rfl⟩ := classMk_surjective x
  exact ⟨classMk c F G V M₂ W n, rfl⟩

variable {U₀ U₁ : C.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)

include hcov in
/-- The classes of pairs are compatible with it. -/
private theorem pairClass_classFactor {M' M₂' : ℕ} (hL : F.IsLattice G V M M')
    (hL₂ : F.IsLattice G V M₂ M₂') (h : M ≤ M₂)
    (x : Submodule.comap (pairDiff (bundle G V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hL₂).i₁))
    (hx : x.1 ∈ Submodule.comap (pairDiff (bundle G V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hL).i₁)) :
    (latticeClasses hcov hL).cls ⟨x.1, hx⟩ =
      classFactor F G V W h ((latticeClasses hcov hL₂).cls x) := by
  obtain ⟨n, hn⟩ := exists_isClassOf hcov hL₂ x
  show pairClass hcov hL _ = classFactor F G V W h (pairClass hcov hL₂ x)
  rw [pairClass_eq hcov hL₂ x hn, classFactor_classMk]
  exact pairClass_eq hcov hL ⟨x.1, hx⟩ ⟨image_anti h _ hn.1, image_anti h _ hn.2⟩

/-- The inclusion of the smaller lattice in degree `0`. -/
abbrev shrink₀ (h : M ≤ M₂) :
    latticeBox c F V M₂ W U₀ × latticeBox c F V M₂ W U₁ →ₗ[Γ(S.left, W.1)]
      latticeBox c F V M W U₀ × latticeBox c F V M W U₁ :=
  (Submodule.inclusion (latticeBox_anti h U₀)).prodMap
    (Submodule.inclusion (latticeBox_anti h U₁))

include hcov in
/-- The smaller lattice is included in the larger with cokernel in degree zero. -/
theorem exists_shrinkInclusion {M' M₂' : ℕ} (hL : F.IsLattice G V M M')
    (hL₂ : F.IsLattice G V M₂ M₂') (h : M ≤ M₂) :
    ∃ J : Inclusion (latticeDiff c F V M₂ W U₀ U₁) (latticeDiff c F V M W U₀ U₁),
      J.i₀ = shrink₀ h ∧ J.i₁ = Submodule.inclusion (latticeBox_anti h (infOpen U₀ U₁)) := by
  refine exists_inclusion_of_classes (latticeClasses (W := W) hcov hL) (latticeClasses hcov hL₂)
    (q := classFactor F G V W h) (shrink₀ h) (Submodule.inclusion (latticeBox_anti h _))
    (fun x => codRestrict_prodMap_inclusion (pairDiff (bundle F V) W.1 U₀.1 U₁.1)
      (latticeBox_anti h U₀) (latticeBox_anti h U₁) (latticeBox_anti h (infOpen U₀ U₁)) _ _ x)
    (fun x => Prod.ext (latticeMap_inclusion hL hL₂ h U₀ x.1)
      (latticeMap_inclusion hL hL₂ h U₁ x.2))
    (fun x => latticeMap_inclusion hL hL₂ h (infOpen U₀ U₁) x) (surjective_classFactor h)
    fun x hx => pairClass_classFactor hcov hL hL₂ h x hx

omit [IsSeparated C.hom] [IsAffine S.left] [(C ⊗ S).left.IsSeparated] in
/-- On the disc over an open of the curve a section is its only partner among those of one side. -/
theorem eq_of_mem_partners_self {Z : (C ⊗ S).left.Opens}
    {x z : Γ(F.Q.associatedBundle V, c.j.left ⁻¹ᵁ Z)}
    (h : (x, z) ∈ partners F.d F.d V (c.j.left ⁻¹ᵁ Z)) : x = z :=
  c.isDiscAlong.injective_on_punctured V c.opensRange_κ F.d ((mem_partners (V := V)).1 h)

omit [IsSeparated C.hom] [(C ⊗ S).left.IsSeparated] in
/-- The kernel between the exponents consists of the classes of the multiples by the smaller. -/
theorem classFactor_self_eq_zero (h : M ≤ M₂) (n : Γ(F.Q.associatedBundle V, (discBase c W).1)) :
    classFactor F F V W h (classMk c F F V M₂ W n) = 0 ↔
      n ∈ ((c.I ^ M).comap c.j.left).ideal (discBase c W) • (⊤ : Submodule
        Γ(c.D.left, (discBase c W).1) Γ(F.Q.associatedBundle V, (discBase c W).1)) := by
  rw [classFactor_classMk, classMk_eq_zero]
  refine ⟨fun hn => ?_, fun hn => mem_discImage.2 ⟨n, hn, rfl⟩⟩
  obtain ⟨x, hx, hp⟩ := mem_discImage.1 hn
  rwa [eq_of_mem_partners_self (Z := pullback.snd C.hom S.hom ⁻¹ᵁ W.1) hp] at hx

omit [IsSeparated C.hom] [(C ⊗ S).left.IsSeparated] in
/-- On a box, a multiple and a section near it go together to their partners. -/
theorem sub_mem_image_of_partners {M' : ℕ} (hL : F.IsLattice G V M M') (U : C.left.affineOpens)
    (s : latticeBox c F V M W U) {n : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    {n' : Γ(G.Q.associatedBundle V, (discBase c W).1)}
    (hp : (n, n') ∈ partners F.d G.d V (discBase c W).1)
    (hs : (F.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) n -
          comparisonHom F.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U.1 W.1))
            (s : Γ(bundle F V, box C.hom S U.1 W.1)) ∈
        F.image F V M₂ (discOpen c.isDiscAlong (boxOpen U W))) :
    (G.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) n' -
          comparisonHom G.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U.1 W.1)) (latticeMap hL U s) ∈
        F.image G V M₂ (discOpen c.isDiscAlong (boxOpen U W)) := by
  obtain ⟨x, hx, hxp⟩ := mem_discImage.1 hs
  rw [eq_of_mem_partners_self (Z := box C.hom S U.1 W.1) hxp] at hx
  refine mem_discImage.2 ⟨_, hx, ?_⟩
  have h₁ := partners_res V (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) hp
  have h₂ := partners_comparisonHom (m := F.m) (m' := G.m) (d := F.d) (d' := G.d) V c.comm F.comm
    G.comm (latticeMap_mem hL U s)
  rw [mem_partners] at h₁ h₂ ⊢
  rw [map_sub, map_sub]
  exact congrArg₂ (· - ·) h₁ h₂

include hcov in
/-- A pair of multiples whose class is that of a section has as partners a pair whose class is
that of the partner of the section. -/
private theorem pairClass_latticeMap {M' M₂' : ℕ} (hL : F.IsLattice G V M M')
    (hL₂ : F.IsLattice G V M₂ M₂') (m : latticeBox c F V M W U₀ × latticeBox c F V M W U₁)
    (x : Submodule.comap (pairDiff (bundle F V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov (isLattice_self F V M₂)).i₁))
    (x' : Submodule.comap (pairDiff (bundle G V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hL₂).i₁))
    (hx : x.1 = (latticeInclusion (W := W) hcov (isLattice_self F V M)).i₀ m)
    (hx' : x'.1 = (latticeInclusion (W := W) hcov hL).i₀ m)
    {n : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    {n' : Γ(G.Q.associatedBundle V, (discBase c W).1)}
    (hp : (n, n') ∈ partners F.d G.d V (discBase c W).1)
    (ha : pairClass hcov (isLattice_self F V M₂) x = classMk c F F V M₂ W n) :
    pairClass hcov hL₂ x' = classMk c F G V M₂ W n' := by
  obtain ⟨n₀, hn₀⟩ := exists_isClassOf hcov (isLattice_self F V M₂) x
  rw [pairClass_eq hcov (isLattice_self F V M₂) x hn₀, eq_comm, ← sub_eq_zero, ← map_sub,
    classMk_eq_zero] at ha
  refine pairClass_eq hcov hL₂ x' ⟨?_, ?_⟩
  · rw [hx']
    refine sub_mem_image_of_partners hL U₀ m.1 hp ?_
    have h := add_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₀ W))
      (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) ha) hn₀.1
    rw [res_sub, hx, sub_add_sub_cancel] at h
    rw [← latticeMap_eq (isLattice_self F V M) (s := m.1) rfl]
    exact h
  · rw [hx']
    refine sub_mem_image_of_partners hL U₁ m.2 hp ?_
    have h := add_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₁ W))
      (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) ha) hn₀.2
    rw [res_sub, hx, sub_add_sub_cancel] at h
    rw [← latticeMap_eq (isLattice_self F V M) (s := m.2) rfl]
    exact h

include hcov in
/-- **The ratios at two exponents are carried into each other** along an identification of the
classes between them under which a multiple goes to its partner. -/
theorem exists_kerEquiv_carriesWedge {M' M₂' : ℕ} (hL : F.IsLattice G V M M')
    (hL₂ : F.IsLattice G V M₂ M₂') (h : M ≤ M₂) :
    ∃ ε : LinearMap.ker (classFactor F F V W h) ≃ₗ[Γ(S.left, W.1)]
        LinearMap.ker (classFactor F G V W h),
      (∀ (n : Γ(F.Q.associatedBundle V, (discBase c W).1))
        (n' : Γ(G.Q.associatedBundle V, (discBase c W).1))
        (a : LinearMap.ker (classFactor F F V W h)),
        (n, n') ∈ partners F.d G.d V (discBase c W).1 →
          (a : ClassModule c F F V M₂ W) = classMk c F F V M₂ W n →
            (ε a : ClassModule c F G V M₂ W) = classMk c F G V M₂ W n') ∧
      ∀ {n m : ℕ} (_ : Module.Basis (Fin m) Γ(S.left, W.1) (LinearMap.ker (classFactor F F V W h)))
        (a : Res (latticeDiff c F V M W U₀ U₁)) (a'' : Res (latticeDiff c F V M₂ W U₀ U₁))
        (b : Res (pairDiff (bundle F V) W.1 U₀.1 U₁.1))
        (b' : Res (pairDiff (bundle G V) W.1 U₀.1 U₁.1))
        (β : Module.Basis (Fin n) Γ(S.left, W.1) (ClassModule c F F V M W))
        (β' : Module.Basis (Fin n) Γ(S.left, W.1) (ClassModule c F G V M W))
        (γ : Module.Basis (Fin (n + m)) Γ(S.left, W.1) (ClassModule c F F V M₂ W))
        (γ' : Module.Basis (Fin (n + m)) Γ(S.left, W.1) (ClassModule c F G V M₂ W)),
        CarriesWedge (classFactor F F V W h) (classFactor F G V W h) ε
          (ratioMap (latticeClasses hcov (isLattice_self F V M)) (latticeClasses hcov hL)
            a b b' β β')
          (ratioMap (latticeClasses hcov (isLattice_self F V M₂)) (latticeClasses hcov hL₂)
            a'' b b' γ γ') := by
  obtain ⟨J, hJ₀, hJ₁⟩ := exists_shrinkInclusion (W := W) hcov hL hL₂ h
  let P := latticeClasses (W := W) hcov (isLattice_self F V M)
  let P' := latticeClasses (W := W) hcov hL
  let Pc := latticeClasses (W := W) hcov (isLattice_self F V M₂)
  let Pc' := latticeClasses (W := W) hcov hL₂
  have hL₀ : ∀ x, (latticeInclusion (W := W) hcov (isLattice_self F V M₂)).i₀ x =
      (latticeInclusion hcov (isLattice_self F V M)).i₀ (J.i₀ x) := fun x => by
    rw [hJ₀]
    exact Prod.ext (latticeMap_inclusion (isLattice_self F V M) (isLattice_self F V M₂) h U₀ x.1)
      (latticeMap_inclusion (isLattice_self F V M) (isLattice_self F V M₂) h U₁ x.2)
  have hL₁ : ∀ x, (latticeInclusion (W := W) hcov (isLattice_self F V M₂)).i₁ x =
      (latticeInclusion hcov (isLattice_self F V M)).i₁ (J.i₁ x) := fun x => by
    rw [hJ₁]
    exact latticeMap_inclusion (isLattice_self F V M) (isLattice_self F V M₂) h (infOpen U₀ U₁) x
  have hL₀' : ∀ x, (latticeInclusion (W := W) hcov hL₂).i₀ x =
      (latticeInclusion hcov hL).i₀ (J.i₀ x) := fun x => by
    rw [hJ₀]
    exact Prod.ext (latticeMap_inclusion hL hL₂ h U₀ x.1) (latticeMap_inclusion hL hL₂ h U₁ x.2)
  have hL₁' : ∀ x, (latticeInclusion (W := W) hcov hL₂).i₁ x =
      (latticeInclusion hcov hL).i₁ (J.i₁ x) := fun x => by
    rw [hJ₁]
    exact latticeMap_inclusion hL hL₂ h (infOpen U₀ U₁) x
  have hq := pairClass_classFactor (W := W) hcov (isLattice_self F V M) (isLattice_self F V M₂) h
  have hq' := pairClass_classFactor (W := W) hcov hL hL₂ h
  obtain ⟨ε, hε⟩ := exists_classesEquiv (kerClasses P Pc hL₀ hL₁ hq)
    (kerClasses P' Pc' hL₀' hL₁' hq')
  refine ⟨ε, fun n n' a hp ha => ?_, fun ξ a a'' b b' β β' γ γ' =>
    carriesWedge_ratioMap_of_basis P P' Pc Pc' hL₀ hL₁ hL₀' hL₁' hq hq'
      (surjective_classFactor h) (surjective_classFactor h) ε hε ξ a a'' b b' β β' γ γ'⟩
  obtain ⟨m, rfl⟩ := (kerClasses P Pc hL₀ hL₁ hq).surjective a
  rw [← hε m]
  exact pairClass_latticeMap hcov hL hL₂ m.1
    ⟨_, map_mem_comap (I := latticeInclusion (W := W) hcov (isLattice_self F V M)) (J := J) hL₁ m⟩
    ⟨_, map_mem_comap (I := latticeInclusion (W := W) hcov hL) (J := J) hL₁' m⟩ rfl rfl hp ha

end LanglandsTheory

end
