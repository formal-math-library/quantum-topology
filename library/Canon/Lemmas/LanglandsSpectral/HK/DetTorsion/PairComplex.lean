import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.DiscSquare
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Twist
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistScalar

/-!
# The two-chart complex of a lattice in a bundle

On `C × S`, over an affine open `V` of `S`, the multiples by a power of the ideal of a modification
form a subcomplex of the two-chart complex of the first bundle which partners include in that of
the second, with classes the sections on the disc over `V` modulo the lattice.

## Main results

* `LanglandsSpectral.latticeInclusion`
* `LanglandsSpectral.latticeClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S : Over (Spec (CommRingCat.of k))}

/-- The product of two affine opens. -/
abbrev boxOpen (U : C.left.affineOpens) (V : S.left.affineOpens) : (C ⊗ S).left.affineOpens :=
  ⟨box C.hom S U.1 V.1, isAffineOpen_box U.2 V.2⟩

variable [IsSeparated C.hom]

/-- The overlap of two affine opens of the curve. -/
abbrev infOpen (U₀ U₁ : C.left.affineOpens) : C.left.affineOpens :=
  ⟨U₀.1 ⊓ U₁.1, by
    have : IsSeparated (terminal.from C.left) := by
      rw [Subsingleton.elim (terminal.from C.left) (C.hom ≫ terminal.from _)]
      infer_instance
    exact U₀.2.inf U₁.2⟩

variable {c : DiscSquare H (C ⊗ S)}

/-- The bundle of a side, on the product. -/
abbrev bundle (F : c.Side) (V : FDComod.{u, u} k H) : (Total C.hom S).Modules :=
  F.P.associatedBundle V

omit [IsSeparated C.hom] in
/-- The differential of two opens is the difference of the restrictions. -/
theorem pairDiff_apply (E : (Total C.hom S).Modules) (W : S.left.Opens) (U₀ U₁ : C.left.Opens)
    (p : Γ(E, box C.hom S U₀ W) × Γ(E, box C.hom S U₁ W)) :
    pairDiff E W U₀ U₁ p = E.res (box_mono inf_le_right le_rfl) p.2 -
      E.res (box_mono inf_le_left le_rfl) p.1 :=
  rfl

variable (c : DiscSquare H (C ⊗ S)) (F F' : c.Side) (V : FDComod.{u, u} k H) (M : ℕ)
  (W : S.left.affineOpens)

/-- The multiples by a power of the ideal on a box. -/
abbrev boxMultiples (U : C.left.affineOpens) :
    Submodule Γ((C ⊗ S).left, (boxOpen U W).1) Γ(F.P.associatedBundle V, (boxOpen U W).1) :=
  (c.I ^ M).ideal (boxOpen U W) • ⊤

/-- The multiples by a power of the ideal on a box, over the functions on the base. -/
def latticeBox (U : C.left.affineOpens) : Submodule Γ(S.left, W.1)
    Γ(bundle F V, box C.hom S U.1 W.1) where
  carrier := (boxMultiples c F V M W U : Set Γ(F.P.associatedBundle V, (boxOpen U W).1))
  add_mem' h h' := (boxMultiples c F V M W U).add_mem h h'
  zero_mem' := (boxMultiples c F V M W U).zero_mem
  smul_mem' r _ h := (boxMultiples c F V M W U).smul_mem
    ((pullback.snd C.hom S.hom).appLE W.1 (box C.hom S U.1 W.1) (box_le_preimage U.1 W.1) r) h

omit [IsSeparated C.hom] in
variable {c F V M W} in
/-- Multiples restrict to multiples. -/
theorem resBox_mem_latticeBox {U U' : C.left.affineOpens} (h : U'.1 ≤ U.1)
    {s : Γ(bundle F V, box C.hom S U.1 W.1)} (hs : s ∈ latticeBox c F V M W U) :
    resBox (E := bundle F V) h s ∈ latticeBox c F V M W U' :=
  res_mem_smul (Q := F.P) (J := c.I ^ M) (A := boxOpen U W) (B := boxOpen U' W)
    (box_mono h le_rfl) hs

variable (U₀ U₁ : C.left.affineOpens)

/-- The two-chart complex of the multiples. -/
def latticeDiff : latticeBox c F V M W U₀ × latticeBox c F V M W U₁ →ₗ[Γ(S.left, W.1)]
    latticeBox c F V M W (infOpen U₀ U₁) :=
  ((pairDiff (bundle F V) W.1 U₀.1 U₁.1).comp
    ((Submodule.subtype _).prodMap (Submodule.subtype _))).codRestrict _ fun s =>
      sub_mem (resBox_mem_latticeBox (U := U₁) (U' := infOpen U₀ U₁) inf_le_right s.2.2)
        (resBox_mem_latticeBox (U := U₀) (U' := infOpen U₀ U₁) inf_le_left s.1.2)

variable {c F F' V M W U₀ U₁}

/-- The underlying pair differential. -/
theorem coe_latticeDiff (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    (latticeDiff c F V M W U₀ U₁ s : Γ(bundle F V, box C.hom S (U₀.1 ⊓ U₁.1) W.1)) =
      pairDiff (bundle F V) W.1 U₀.1 U₁.1 (s.1, s.2) :=
  rfl

variable {M' : ℕ} (hL : F.IsLattice F' V M M')

include hL in
omit [IsSeparated C.hom] in
/-- A multiple has exactly one partner. -/
theorem existsUnique_partner_box (U : C.left.affineOpens) (s : latticeBox c F V M W U) :
    ∃! s', ((s : Γ(bundle F V, box C.hom S U.1 W.1)), s') ∈
      partners F.e F'.e V (box C.hom S U.1 W.1) :=
  existsUnique_partner c.isDiscAlong c.opensRange_ι c.opensRange_κ c.comm F.comm F'.comm
    hL.partner (boxOpen U W) s.2

omit [IsSeparated C.hom] in
/-- The inclusion of the lattice in the second bundle: the partner. -/
def latticeMap (hL : F.IsLattice F' V M M') (U : C.left.affineOpens) :
    latticeBox c F V M W U →ₗ[Γ(S.left, W.1)] Γ(bundle F' V, box C.hom S U.1 W.1) where
  toFun s := (existsUnique_partner_box hL U s).choose
  map_add' s t := ((existsUnique_partner_box hL U (s + t)).choose_spec.2 _
    (add_mem (existsUnique_partner_box hL U s).choose_spec.1
      (existsUnique_partner_box hL U t).choose_spec.1)).symm
  map_smul' r s := ((existsUnique_partner_box hL U (r • s)).choose_spec.2 _
    (Submodule.smul_mem _
      ((pullback.snd C.hom S.hom).appLE W.1 (box C.hom S U.1 W.1) (box_le_preimage U.1 W.1) r)
      (existsUnique_partner_box hL U s).choose_spec.1)).symm

omit [IsSeparated C.hom] in
/-- The inclusion gives partners. -/
theorem latticeMap_mem (U : C.left.affineOpens) (s : latticeBox c F V M W U) :
    ((s : Γ(bundle F V, box C.hom S U.1 W.1)), latticeMap hL U s) ∈
      partners F.e F'.e V (box C.hom S U.1 W.1) :=
  (existsUnique_partner_box hL U s).choose_spec.1

omit [IsSeparated C.hom] in
/-- A partner of a multiple is its inclusion. -/
theorem latticeMap_eq {U : C.left.affineOpens} {s : latticeBox c F V M W U}
    {s' : Γ(bundle F' V, box C.hom S U.1 W.1)}
    (h : ((s : Γ(bundle F V, box C.hom S U.1 W.1)), s') ∈
      partners F.e F'.e V (box C.hom S U.1 W.1)) : latticeMap hL U s = s' :=
  ((existsUnique_partner_box hL U s).choose_spec.2 _ h).symm

omit [IsSeparated C.hom] in
/-- The inclusion is injective. -/
theorem injective_latticeMap (U : C.left.affineOpens) :
    Function.Injective (latticeMap (W := W) hL U) :=
  fun s t h => Subtype.ext (c.isDiscAlong.eq_of_mem_partners V c.opensRange_ι
    ((mem_partners_comm V).1 (latticeMap_mem hL U s))
    (h ▸ (mem_partners_comm V).1 (latticeMap_mem hL U t)))

omit [IsSeparated C.hom] in
/-- The inclusion lands in the image on the disc, and what does is included. -/
theorem comparisonHom_mem_image_iff (hL : F.IsLattice F' V M M') (U : C.left.affineOpens)
    (s' : Γ(bundle F' V, box C.hom S U.1 W.1)) :
    comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U.1 W.1)) s' ∈
        F.image F' V M (discOpen c.isDiscAlong (boxOpen U W)) ↔
      s' ∈ LinearMap.range (latticeMap (W := W) hL U) := by
  refine (comparisonHom_mem_discImage_iff c.isDiscAlong c.opensRange_ι c.opensRange_κ c.comm
    F.comm F'.comm (boxOpen U W) s').trans ⟨fun ⟨s, hs, hp⟩ => ⟨⟨s, hs⟩, latticeMap_eq hL hp⟩,
      fun ⟨s, hs⟩ => ⟨s.1, s.2, hs ▸ latticeMap_mem hL U s⟩⟩

omit [IsSeparated C.hom] in
/-- The opens of the disc over an affine open of the base are affine. -/
theorem isAffineOpen_discBase [IsAffine S.left] :
    IsAffineOpen (c.j.left ⁻¹ᵁ (pullback.snd C.hom S.hom ⁻¹ᵁ W.1)) := by
  have : IsAffineHom (c.j.left ≫ pullback.snd C.hom S.hom) := inferInstance
  exact W.2.preimage (c.j.left ≫ pullback.snd C.hom S.hom)

omit [IsSeparated C.hom] in
/-- The two boxes cover the inverse image of the open of the base. -/
theorem preimage_le_box_sup (hcov : U₀.1 ⊔ U₁.1 = ⊤) :
    pullback.snd C.hom S.hom ⁻¹ᵁ W.1 ≤ box C.hom S U₀.1 W.1 ⊔ box C.hom S U₁.1 W.1 :=
  fun x hx => (hcov.ge (show (pullback.fst C.hom S.hom) x ∈ (⊤ : C.left.Opens) from trivial)).imp
    (fun h => ⟨h, hx⟩) fun h => ⟨h, hx⟩

variable [IsAffine S.left]

omit [IsSeparated C.hom] in
/-- The open of the disc over an affine open of the base. -/
abbrev discBase (c : DiscSquare H (C ⊗ S)) (W : S.left.affineOpens) : c.D.left.affineOpens :=
  ⟨_, isAffineOpen_discBase (c := c) (W := W)⟩

variable [(C ⊗ S).left.IsSeparated]

omit [IsAffine S.left] [(C ⊗ S).left.IsSeparated] in
/-- The inclusion commutes with the differentials. -/
theorem latticeMap_latticeDiff (hL : F.IsLattice F' V M M')
    (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    latticeMap hL (infOpen U₀ U₁) (latticeDiff c F V M W U₀ U₁ s) =
      pairDiff (bundle F' V) W.1 U₀.1 U₁.1 (latticeMap hL U₀ s.1, latticeMap hL U₁ s.2) := by
  refine latticeMap_eq hL (U := infOpen U₀ U₁) ?_
  have h₁ := partners_res V (box_mono (inf_le_right : U₀.1 ⊓ U₁.1 ≤ U₁.1) (le_refl W.1))
    (latticeMap_mem hL U₁ s.2)
  have h₀ := partners_res V (box_mono (inf_le_left : U₀.1 ⊓ U₁.1 ≤ U₀.1) (le_refl W.1))
    (latticeMap_mem hL U₀ s.1)
  have h := sub_mem h₁ h₀
  rw [Prod.mk_sub_mk] at h
  rw [coe_latticeDiff, pairDiff_apply, pairDiff_apply]
  exact h

/-- The inclusion of the two-chart complex of the lattice in that of the second bundle. -/
def latticeInclusion (hcov : U₀.1 ⊔ U₁.1 = ⊤) (hL : F.IsLattice F' V M M') :
    _root_.DetCohomology.Inclusion (latticeDiff c F V M W U₀ U₁)
      (pairDiff (bundle F' V) W.1 U₀.1 U₁.1) where
  i₀ := (latticeMap hL U₀).prodMap (latticeMap hL U₁)
  i₁ := latticeMap hL (infOpen U₀ U₁)
  comm s := (latticeMap_latticeDiff hL s).symm
  injective₀ := (injective_latticeMap hL U₀).prodMap (injective_latticeMap hL U₁)
  injective₁ := injective_latticeMap hL (infOpen U₀ U₁)
  surjective₁ s' := by
    have := F'.Q.isQuasicoherent_associatedBundle V
    obtain ⟨n₀, n₁, hn⟩ := exists_res_sub_res (F'.Q.associatedBundle V) (discBase c W).2
      (discOpen c.isDiscAlong (boxOpen U₀ W)).2 (discOpen c.isDiscAlong (boxOpen U₁ W)).2
      (discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W)).2
      (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1))
      (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1))
      (c.j.left.preimage_mono (preimage_le_box_sup hcov))
      (c.j.left.preimage_mono (box_mono inf_le_left le_rfl))
      (c.j.left.preimage_mono (box_mono inf_le_right le_rfl))
      (fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩)
      (comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S (U₀.1 ⊓ U₁.1) W.1)) s')
    obtain ⟨t₀, ht₀⟩ := exists_sub_mem_discImage c.isDiscAlong hL.contains F'.m (boxOpen U₀ W) n₀
    obtain ⟨t₁, ht₁⟩ := exists_sub_mem_discImage c.isDiscAlong hL.contains F'.m (boxOpen U₁ W) n₁
    have h := sub_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W))
      (c.j.left.preimage_mono (box_mono inf_le_right le_rfl)) ht₁)
      (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W))
      (c.j.left.preimage_mono (box_mono inf_le_left le_rfl)) ht₀)
    rw [res_sub, res_sub, res_comparisonHom, res_comparisonHom, sub_sub_sub_comm, hn,
      ← map_sub, ← map_sub] at h
    have h' := neg_mem h
    rw [← map_neg, neg_sub] at h'
    obtain ⟨m₁, hm₁⟩ := (comparisonHom_mem_image_iff hL (infOpen U₀ U₁) _).1 h'
    exact ⟨m₁, (t₀, t₁), by
      rw [hm₁]
      exact (sub_add_cancel s' _).symm⟩

variable (c F F' V M W)

/-- The sections on the disc over an affine open of the base modulo the lattice. -/
def ClassModule : Type u :=
  Γ(F'.Q.associatedBundle V, (discBase c W).1) ⧸ F.image F' V M (discBase c W)

instance : AddCommGroup (ClassModule c F F' V M W) :=
  inferInstanceAs (AddCommGroup
    (Γ(F'.Q.associatedBundle V, (discBase c W).1) ⧸ F.image F' V M (discBase c W)))

/-- The functions on an open of the base, on the disc over it. -/
abbrev discBaseHom : Γ(S.left, W.1) →+* Γ(c.D.left, (discBase c W).1) :=
  ((c.j.left ≫ pullback.snd C.hom S.hom).appLE W.1 (discBase c W).1 le_rfl).hom

instance : Module Γ(S.left, W.1) (ClassModule c F F' V M W) :=
  Module.compHom (Γ(F'.Q.associatedBundle V, (discBase c W).1) ⧸ F.image F' V M (discBase c W))
    (discBaseHom c W)

/-- The class of a section on the disc. -/
def classMk : Γ(F'.Q.associatedBundle V, (discBase c W).1) →+ ClassModule c F F' V M W :=
  (F.image F' V M (discBase c W)).mkQ.toAddMonoidHom

variable {c F F' V M W}

omit [(C ⊗ S).left.IsSeparated] [IsSeparated C.hom] in
/-- The class is zero on the lattice only. -/
theorem classMk_eq_zero {n : Γ(F'.Q.associatedBundle V, (discBase c W).1)} :
    classMk c F F' V M W n = 0 ↔ n ∈ F.image F' V M (discBase c W) :=
  Submodule.Quotient.mk_eq_zero _

omit [(C ⊗ S).left.IsSeparated] [IsSeparated C.hom] in
/-- The class is onto. -/
theorem classMk_surjective : Function.Surjective (classMk c F F' V M W) :=
  Submodule.mkQ_surjective _

/-- A section on the disc over the base open is the class of a pair: on each chart it agrees with
the pair modulo the lattice. -/
def IsClassOf (p : Γ(bundle F' V, box C.hom S U₀.1 W.1) ×
      Γ(bundle F' V, box C.hom S U₁.1 W.1))
    (n : Γ(F'.Q.associatedBundle V, (discBase c W).1)) : Prop :=
  (F'.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) n -
      comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U₀.1 W.1)) p.1 ∈
    F.image F' V M (discOpen c.isDiscAlong (boxOpen U₀ W)) ∧
  (F'.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) n -
      comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U₁.1 W.1)) p.2 ∈
    F.image F' V M (discOpen c.isDiscAlong (boxOpen U₁ W))

omit [(C ⊗ S).left.IsSeparated] [IsSeparated C.hom] in
/-- Two classes of one pair differ by the lattice. -/
theorem IsClassOf.classMk_eq (hcov : U₀.1 ⊔ U₁.1 = ⊤)
    {p : Γ(bundle F' V, box C.hom S U₀.1 W.1) ×
      Γ(bundle F' V, box C.hom S U₁.1 W.1)}
    {n n' : Γ(F'.Q.associatedBundle V, (discBase c W).1)} (h : IsClassOf (F := F) (M := M) p n)
    (h' : IsClassOf (F := F) (M := M) p n') :
    classMk c F F' V M W n = classMk c F F' V M W n' := by
  rw [← sub_eq_zero, ← map_sub, classMk_eq_zero]
  refine class_unique c.isDiscAlong c.opensRange_κ (discBase c W).2
    (W₀ := boxOpen U₀ W) (W₁ := boxOpen U₁ W) (box_le_preimage U₀.1 W.1)
    (box_le_preimage U₁.1 W.1) (preimage_le_box_sup hcov) ?_ ?_
  · rw [res_sub]
    simpa using sub_mem h.1 h'.1
  · rw [res_sub]
    simpa using sub_mem h.2 h'.2

omit [(C ⊗ S).left.IsSeparated] [IsSeparated C.hom] in
/-- Classes add. -/
theorem IsClassOf.add {p q : Γ(bundle F' V, box C.hom S U₀.1 W.1) ×
      Γ(bundle F' V, box C.hom S U₁.1 W.1)}
    {n l : Γ(F'.Q.associatedBundle V, (discBase c W).1)} (h : IsClassOf (F := F) (M := M) p n)
    (h' : IsClassOf (F := F) (M := M) q l) : IsClassOf (F := F) (M := M) (p + q) (n + l) := by
  refine ⟨?_, ?_⟩
  · rw [res_add, Prod.fst_add, map_add, add_sub_add_comm]
    exact add_mem h.1 h'.1
  · rw [res_add, Prod.snd_add, map_add, add_sub_add_comm]
    exact add_mem h.2 h'.2

omit [(C ⊗ S).left.IsSeparated] [IsSeparated C.hom] in
/-- Classes commute with the functions on the base. -/
theorem IsClassOf.smul (r : Γ(S.left, W.1))
    {p : Γ(bundle F' V, box C.hom S U₀.1 W.1) ×
      Γ(bundle F' V, box C.hom S U₁.1 W.1)}
    {n : Γ(F'.Q.associatedBundle V, (discBase c W).1)} (h : IsClassOf (F := F) (M := M) p n) :
    IsClassOf (F := F) (M := M) (r • p) (discBaseHom c W r • n) := by
  have key : ∀ (U : C.left.Opens),
      c.D.left.presheaf.map (homOfLE (c.j.left.preimage_mono (box_le_preimage U W.1))).op
          (discBaseHom c W r) =
        c.j.left.appLE (box C.hom S U W.1) (c.j.left ⁻¹ᵁ box C.hom S U W.1) le_rfl
          ((pullback.snd C.hom S.hom).appLE W.1 (box C.hom S U W.1) (box_le_preimage U W.1) r) := by
    intro U
    have e := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE c.j.left
      (pullback.snd C.hom S.hom) W.1 (box C.hom S U W.1) (c.j.left ⁻¹ᵁ box C.hom S U W.1)
      (box_le_preimage U W.1) le_rfl) r
    rw [CommRingCat.comp_apply] at e
    refine Eq.trans ?_ e.symm
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
  refine ⟨?_, ?_⟩
  · have e₁ : comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U₀.1 W.1)) (r • p).1 = _ :=
      comparisonHom_smul F'.m V _ _ p.1
    have e₂ := Submodule.smul_mem _
      (c.j.left.appLE (box C.hom S U₀.1 W.1) (c.j.left ⁻¹ᵁ box C.hom S U₀.1 W.1) le_rfl
        ((pullback.snd C.hom S.hom).appLE W.1 (box C.hom S U₀.1 W.1) (box_le_preimage U₀.1 W.1) r))
      h.1
    rw [smul_sub] at e₂
    rw [e₁, Scheme.Modules.res_smul, key]
    exact e₂
  · have e₁ : comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U₁.1 W.1)) (r • p).2 = _ :=
      comparisonHom_smul F'.m V _ _ p.2
    have e₂ := Submodule.smul_mem _
      (c.j.left.appLE (box C.hom S U₁.1 W.1) (c.j.left ⁻¹ᵁ box C.hom S U₁.1 W.1) le_rfl
        ((pullback.snd C.hom S.hom).appLE W.1 (box C.hom S U₁.1 W.1) (box_le_preimage U₁.1 W.1) r))
      h.2
    rw [smul_sub] at e₂
    rw [e₁, Scheme.Modules.res_smul, key]
    exact e₂

variable (hcov : U₀.1 ⊔ U₁.1 = ⊤)

include hcov in
/-- A pair with difference in the lattice has a class. -/
theorem exists_isClassOf (hL : F.IsLattice F' V M M')
    (p : Submodule.comap (pairDiff (bundle F' V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hL).i₁)) :
    ∃ n, IsClassOf (F := F) (M := M) p.1 n := by
  have h := (comparisonHom_mem_image_iff (W := W) hL (infOpen U₀ U₁)
    (pairDiff (bundle F' V) W.1 U₀.1 U₁.1 p.1)).2 p.2
  rw [pairDiff_apply, map_sub,
    ← res_comparisonHom, ← res_comparisonHom] at h
  exact exists_class c.isDiscAlong c.opensRange_κ hL.partner (discBase c W).2
    (W₀ := boxOpen U₀ W) (W₁ := boxOpen U₁ W) (W₀₁ := boxOpen (infOpen U₀ U₁) W)
    (box_le_preimage U₀.1 W.1) (box_le_preimage U₁.1 W.1) (preimage_le_box_sup hcov)
    (box_mono inf_le_left le_rfl) (box_mono inf_le_right le_rfl)
    (fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩) _ _ h

/-- The class of a pair with difference in the lattice. -/
def pairClass (hL : F.IsLattice F' V M M') :
    Submodule.comap (pairDiff (bundle F' V) W.1 U₀.1 U₁.1)
        (LinearMap.range (latticeInclusion (W := W) hcov hL).i₁) →ₗ[Γ(S.left, W.1)]
      ClassModule c F F' V M W where
  toFun p := classMk c F F' V M W (exists_isClassOf hcov hL p).choose
  map_add' p q := by
    rw [← map_add]
    exact (exists_isClassOf hcov hL (p + q)).choose_spec.classMk_eq hcov
      ((exists_isClassOf hcov hL p).choose_spec.add (exists_isClassOf hcov hL q).choose_spec)
  map_smul' r p := (exists_isClassOf hcov hL (r • p)).choose_spec.classMk_eq hcov
    ((exists_isClassOf hcov hL p).choose_spec.smul r)

/-- The class is that of any section agreeing with the pair modulo the lattice. -/
theorem pairClass_eq (hL : F.IsLattice F' V M M')
    (p : Submodule.comap (pairDiff (bundle F' V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hL).i₁))
    {n : Γ(F'.Q.associatedBundle V, (discBase c W).1)} (h : IsClassOf (F := F) (M := M) p.1 n) :
    pairClass hcov hL p = classMk c F F' V M W n :=
  (exists_isClassOf hcov hL p).choose_spec.classMk_eq hcov h

/-- **The classes of the lattice in the two-chart complex.** -/
def latticeClasses (hL : F.IsLattice F' V M M') :
    (latticeInclusion (W := W) hcov hL).Classes (ClassModule c F F' V M W) where
  cls := pairClass hcov hL
  surjective t := by
    obtain ⟨n, rfl⟩ := classMk_surjective t
    obtain ⟨s₀, s₁, h₀, h₁, h⟩ := exists_pair_of_class c.isDiscAlong
      (W₀ := boxOpen U₀ W) (W₁ := boxOpen U₁ W) (W₀₁ := boxOpen (infOpen U₀ U₁) W)
      (box_le_preimage U₀.1 W.1) (box_le_preimage U₁.1 W.1)
      (box_mono inf_le_left le_rfl) (box_mono inf_le_right le_rfl) hL.contains F'.m n
    exact ⟨⟨(s₀, s₁), (comparisonHom_mem_image_iff hL (infOpen U₀ U₁) _).1 h⟩,
      pairClass_eq hcov hL _ ⟨h₀, h₁⟩⟩
  ker p := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_isClassOf hcov hL p
      rw [pairClass_eq hcov hL p hn, classMk_eq_zero] at h
      have h₀ : comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U₀.1 W.1)) p.1.1 ∈
          F.image F' V M (discOpen c.isDiscAlong (boxOpen U₀ W)) := by
        simpa using sub_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₀ W))
          (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) h) hn.1
      have h₁ : comparisonHom F'.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U₁.1 W.1)) p.1.2 ∈
          F.image F' V M (discOpen c.isDiscAlong (boxOpen U₁ W)) := by
        simpa using sub_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₁ W))
          (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) h) hn.2
      obtain ⟨m₀, hm₀⟩ := (comparisonHom_mem_image_iff hL U₀ _).1 h₀
      obtain ⟨m₁, hm₁⟩ := (comparisonHom_mem_image_iff hL U₁ _).1 h₁
      exact ⟨(m₀, m₁), Prod.ext hm₀ hm₁⟩
    · rintro ⟨⟨m₀, m₁⟩, hm⟩
      have hn : IsClassOf (F := F) (M := M) p.1
        (0 : Γ(F'.Q.associatedBundle V, (discBase c W).1)) := by
        have hres : ∀ {A : c.D.left.Opens} (hA : A ≤ (discBase c W).1),
            (F'.Q.associatedBundle V).res hA 0 = 0 := fun _ => map_zero _
        rw [← hm]
        refine ⟨?_, ?_⟩
        · rw [hres, zero_sub, neg_mem_iff]
          exact (comparisonHom_mem_image_iff hL U₀ _).2 ⟨m₀, rfl⟩
        · rw [hres, zero_sub, neg_mem_iff]
          exact (comparisonHom_mem_image_iff hL U₁ _).2 ⟨m₁, rfl⟩
      rw [pairClass_eq hcov hL p hn, map_zero]

end LanglandsSpectral

end
