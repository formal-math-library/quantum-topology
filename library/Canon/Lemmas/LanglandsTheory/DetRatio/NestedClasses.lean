import Canon.Lemmas.LanglandsTheory.DetRatio.ClassLocal
import Canon.Lemmas.LanglandsTheory.DetRatio.InclusionClasses
import Canon.Lemmas.LanglandsTheory.DetRatio.InclusionTransport
import Canon.Lemmas.LanglandsTheory.DetRatio.LatticeShrink
import Canon.Lemmas.LanglandsTheory.DetRatio.SideMaps

/-!
# Nested lattices in two disc squares over one base

For a map of disc squares over one base with maps of two sides, the sections on boxes of the
bundles correspond.  When the map of sections on the discs takes the lattice of a side in the
first square into that of a side in the second, the classes map to the classes, and if partners
come from partners, the first lattice is a subcomplex of the second for both sides, with the
classes of partners identified.

## Main definitions

* `LanglandsTheory.MapsLattice`: the lattice on the disc goes into the lattice.
* `LanglandsTheory.nestClassMap`: the map of classes.
* `LanglandsTheory.boxEquiv`, `LanglandsTheory.chartEquiv`: the sections on boxes and on two charts.

## Main results

* `LanglandsTheory.exists_kerEquiv_nested`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open _root_.DetCohomology _root_.DetCohomology.Inclusion
open HopfAlgebra LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

/-- The identity of an algebra gives the identity of the functions. -/
theorem appLE_testHom_id {W W' : (testScheme R).left.Opens}
    (h : W' ≤ (testHom (𝟙 R)).left ⁻¹ᵁ W) (h' : W' ≤ W) :
    (testHom (𝟙 R)).left.appLE W W' h = (testScheme R).left.presheaf.map (homOfLE h').op := by
  have e : (testHom (𝟙 R)).left = 𝟙 (testScheme R).left := by
    rw [PuncturedDiscData.testHom_id]; rfl
  revert h
  rw [e]
  intro h
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Category.id_comp _

/-- An open is over itself along the identity. -/
theorem le_preimage_testHom_id (W : (testScheme R).left.Opens) :
    W ≤ (testHom (𝟙 R)).left ⁻¹ᵁ W := by
  rw [PuncturedDiscData.testHom_id]
  exact le_rfl

/-- Functions on an open go to themselves along the identity. -/
theorem appLE_testHom_id_apply (W : (testScheme R).left.affineOpens)
    (r : Γ((testScheme R).left, W.1)) :
    (testHom (𝟙 R)).left.appLE W.1 W.1 (le_preimage_testHom_id W.1) r = r := by
  rw [appLE_testHom_id (le_preimage_testHom_id W.1) le_rfl]
  exact ConcreteCategory.congr_hom ((testScheme R).left.presheaf.map_id _) r

/-- The identity changes base along a map of rings that is the identity. -/
theorem isBaseChangeMap_id {A : Type u} [CommRing A] {σ : A →+* A} (hσ : ∀ a, σ a = a) {M : Type u}
    [AddCommGroup M] [Module A M] : σ.IsBaseChangeMap (AddMonoidHom.id M) :=
  ⟨fun a x => by rw [hσ]; rfl, fun P _ _ v hv =>
    ⟨{ v with map_smul' := fun a x => (hv a x).trans (by rw [hσ]; rfl) }, fun _ => rfl,
      fun _ hw => LinearMap.ext hw⟩⟩

variable {c c' : DiscSquare H (X ⊗ testScheme R)} {h : DiscSquare.Hom (testHom (𝟙 R)) c c'}
  {E F G : c.Side} {E' F' G' : c'.Side} (gF : DiscSquare.Side.Hom h F F')
  (gG : DiscSquare.Side.Hom h G G') (V : FDComod.{u, u} k H) (W : (testScheme R).left.affineOpens)

/-- The sections on a box over one base, linearly. -/
def boxLinear (U : X.left.affineOpens) :
    Γ(bundle F V, box X.hom (testScheme R) U.1 W.1) →ₗ[Γ((testScheme R).left, W.1)]
      Γ(bundle F' V, box X.hom (testScheme R) U.1 W.1) where
  toFun := boxHom gF V (le_preimage_testHom_id W.1) U.1
  map_add' := map_add _
  map_smul' r s := (boxHom_smul gF V (le_preimage_testHom_id W.1) U r s).trans
    (by rw [appLE_testHom_id_apply]; rfl)

/-- Sections on a box correspond over one base. -/
theorem bijective_boxLinear (U : X.left.affineOpens) :
    Function.Bijective (boxLinear gF V W U) :=
  (isBaseChangeMap_id (appLE_testHom_id_apply W)).bijective_of_comp
    (isBaseChangeMap_boxHom gF V (le_preimage_testHom_id W.1) U) _ fun _ => rfl

/-- The correspondence of sections on a box. -/
def boxEquiv (U : X.left.affineOpens) :
    Γ(bundle F V, box X.hom (testScheme R) U.1 W.1) ≃ₗ[Γ((testScheme R).left, W.1)]
      Γ(bundle F' V, box X.hom (testScheme R) U.1 W.1) :=
  LinearEquiv.ofBijective (boxLinear gF V W U) (bijective_boxLinear gF V W U)

/-- It is the map of sections on boxes. -/
theorem boxEquiv_apply (U : X.left.affineOpens)
    (s : Γ(bundle F V, box X.hom (testScheme R) U.1 W.1)) :
    boxEquiv gF V W U s = boxHom gF V (le_preimage_testHom_id W.1) U.1 s :=
  rfl

variable [IsSeparated X.hom] {U₀ U₁ : X.left.affineOpens}

/-- The correspondence of sections on two charts. -/
abbrev chartEquiv (U₀ U₁ : X.left.affineOpens) :=
  (boxEquiv gF V W U₀).prodCongr (boxEquiv gF V W U₁)

/-- The differentials correspond. -/
theorem pairDiff_chartEquiv
    (s : Γ(bundle F V, box X.hom (testScheme R) U₀.1 W.1) ×
      Γ(bundle F V, box X.hom (testScheme R) U₁.1 W.1)) :
    pairDiff (bundle F' V) W.1 U₀.1 U₁.1 (chartEquiv gF V W U₀ U₁ s) =
      boxEquiv gF V W (infOpen U₀ U₁) (pairDiff (bundle F V) W.1 U₀.1 U₁.1 s) :=
  pairDiff_boxHom gF V (le_preimage_testHom_id W.1) U₀ U₁ s

variable [IsAffine (testScheme R).left] [(X ⊗ testScheme R).left.IsSeparated]
  {M M₁ M₂ M' M₁' M₂' : ℕ}

variable (E E' M M') in
/-- The lattice of a side on the whole disc goes into that of a side. -/
def MapsLattice : Prop :=
  ∀ x ∈ E.image F V M (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩),
    comparisonHom gF.q V (discBase_le h le_top) x ∈
      E'.image F' V M' (discBase c' ⟨⊤, isAffineOpen_top (testScheme R).left⟩)

variable {gF gG V W}

omit [IsSeparated X.hom] [(X ⊗ testScheme R).left.IsSeparated] in
/-- **Then on every affine open of the disc over one of the space.** -/
theorem MapsLattice.comparisonHom_mem (hm : MapsLattice E E' gF V M M')
    (hF : E.IsLattice F V M M₁) {U : (X ⊗ testScheme R).left.Opens}
    (hU : IsAffineOpen (c.j.left ⁻¹ᵁ U)) {B : c'.D.left.affineOpens}
    (hle : B.1 ≤ h.π.left ⁻¹ᵁ (c.j.left ⁻¹ᵁ U))
    {x : Γ(F.Q.associatedBundle V, c.j.left ⁻¹ᵁ U)} (hx : x ∈ E.image F V M ⟨_, hU⟩) :
    comparisonHom gF.q V hle x ∈ E'.image F' V M' B := by
  rw [image_eq_span_res hF (A := discBase c ⟨⊤, isAffineOpen_top _⟩) hU fun _ _ => trivial] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    have e := res_mem_discImage (A := discBase c' ⟨⊤, isAffineOpen_top (testScheme R).left⟩)
      (B := B) (fun _ _ => trivial) (hm z hz)
    rw [res_comparisonHom_le] at e
    rw [comparisonHom_res]
    exact e
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [comparisonHom_smul]; exact Submodule.smul_mem _ _ ha

variable (W)

/-- The map of classes, additively. -/
def nestClassAddHom (hm : MapsLattice E E' gF V M M') (hF : E.IsLattice F V M M₁) :
    ClassModule c E F V M W →+ ClassModule c' E' F' V M' W :=
  QuotientAddGroup.lift (E.image F V M (discBase c W)).toAddSubgroup
    ((classMk c' E' F' V M' W).comp
      (comparisonHom gF.q V (discBase_le h (le_preimage_testHom_id W.1)))) fun x hx => by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, classMk_eq_zero]
    exact hm.comparisonHom_mem hF (discBase c W).2 _ hx

/-- **The map of classes.** -/
def nestClassMap (hm : MapsLattice E E' gF V M M') (hF : E.IsLattice F V M M₁) :
    ClassModule c E F V M W →ₗ[Γ((testScheme R).left, W.1)] ClassModule c' E' F' V M' W where
  toFun := nestClassAddHom W hm hF
  map_add' := map_add _
  map_smul' r t := by
    obtain ⟨x, rfl⟩ := classMk_surjective t
    show classMk c' E' F' V M' W (comparisonHom gF.q V
      (discBase_le h (le_preimage_testHom_id W.1)) (discBaseHom c W r • x)) = _
    rw [classHom_smul (hW := le_preimage_testHom_id W.1), appLE_testHom_id_apply]
    rfl

omit [IsSeparated X.hom] [(X ⊗ testScheme R).left.IsSeparated] in
/-- It follows the sections on the discs. -/
theorem nestClassMap_classMk (hm : MapsLattice E E' gF V M M') (hF : E.IsLattice F V M M₁)
    (x : Γ(F.Q.associatedBundle V, (discBase c W).1)) :
    nestClassMap W hm hF (classMk c E F V M W x) =
      classMk c' E' F' V M' W
        (comparisonHom gF.q V (discBase_le h (le_preimage_testHom_id W.1)) x) :=
  rfl

variable {W}

omit [IsSeparated X.hom] [(X ⊗ testScheme R).left.IsSeparated] in
/-- The lattice on a box lands in the lattice. -/
theorem MapsLattice.boxHom_mem_range (hm : MapsLattice E E' gF V M M')
    (hF : E.IsLattice F V M M₁) (hF' : E'.IsLattice F' V M' M₁') (U : X.left.affineOpens)
    (s : latticeBox c E V M W U) :
    boxHom gF V (le_preimage_testHom_id W.1) U.1 (latticeMap hF U s) ∈
      LinearMap.range (latticeMap (W := W) hF' U) := by
  refine (comparisonHom_mem_image_iff hF' U _).1 ?_
  rw [← discHom_comparisonHom gF V (le_preimage_testHom_id W.1)]
  exact hm.comparisonHom_mem hF (discOpen c.isDiscAlong (boxOpen U W)).2 _
    ((comparisonHom_mem_image_iff hF U _).2 ⟨s, rfl⟩)

variable (W)

/-- Sections on boxes over one base whose images are partners are partners. -/
abbrev ReflectsBox (gF : DiscSquare.Side.Hom h F F') (gG : DiscSquare.Side.Hom h G G')
    (V : FDComod.{u, u} k H) : Prop :=
  ∀ (U : X.left.affineOpens) (s : Γ(bundle F V, box X.hom (testScheme R) U.1 W.1))
    (t : Γ(bundle G V, box X.hom (testScheme R) U.1 W.1)),
    (boxHom gF V (le_preimage_testHom_id W.1) U.1 s,
        boxHom gG V (le_preimage_testHom_id W.1) U.1 t) ∈
        partners F'.e G'.e V (box X.hom (testScheme R) U.1 W.1) →
      (s, t) ∈ partners F.e G.e V (box X.hom (testScheme R) U.1 W.1)

variable {W}

omit [IsSeparated X.hom] [IsAffine (testScheme R).left] [(X ⊗ testScheme R).left.IsSeparated] in
/-- Two partners of one section are partners. -/
theorem mem_partners_trans {Y : Over (Spec (CommRingCat.of k))} {d : DiscSquare H Y}
    {A B C : d.Side} {U : Y.left.Opens} {x : Γ(A.P.associatedBundle V, U)}
    {y : Γ(B.P.associatedBundle V, U)} {z : Γ(C.P.associatedBundle V, U)}
    (hy : (x, y) ∈ partners A.e B.e V U) (hz : (x, z) ∈ partners A.e C.e V U) :
    (y, z) ∈ partners B.e C.e V U := by
  rw [mem_partners] at hy hz ⊢
  exact hy.symm.trans hz

omit [IsSeparated X.hom] [(X ⊗ testScheme R).left.IsSeparated] in
/-- **The lattice on a box is in the lattice, compatibly with both sides.** -/
theorem exists_boxNest (hmF : MapsLattice E E' gF V M M') (hmG : MapsLattice E E' gG V M M')
    (hb : ReflectsBox W gF gG V) (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)
    (hF' : E'.IsLattice F' V M' M₁') (hG' : E'.IsLattice G' V M' M₂') (U : X.left.affineOpens) :
    ∃ j : latticeBox c E V M W U →ₗ[Γ((testScheme R).left, W.1)] latticeBox c' E' V M' W U,
      ∀ s, latticeMap hF' U (j s) = boxEquiv gF V W U (latticeMap hF U s) ∧
        latticeMap hG' U (j s) = boxEquiv gG V W U (latticeMap hG U s) := by
  refine ⟨(LinearEquiv.ofInjective _ (injective_latticeMap hF' U)).symm.toLinearMap ∘ₗ
    ((boxEquiv gF V W U).toLinearMap ∘ₗ latticeMap hF U).codRestrict _
      (hmF.boxHom_mem_range hF hF' U), fun s => ?_⟩
  have key : latticeMap hF' U ((LinearEquiv.ofInjective _ (injective_latticeMap hF' U)).symm
      ⟨_, hmF.boxHom_mem_range hF hF' U s⟩) = boxEquiv gF V W U (latticeMap hF U s) :=
    congrArg Subtype.val (LinearEquiv.apply_symm_apply
      (LinearEquiv.ofInjective _ (injective_latticeMap hF' U)) _)
  refine ⟨key, ?_⟩
  obtain ⟨s', hs'⟩ := hmG.boxHom_mem_range hG hG' U s
  obtain ⟨f, hf⟩ := (boxEquiv gF V W U).surjective (latticeMap hF' U s')
  have h₁ : (f, latticeMap hG U s) ∈ partners F.e G.e V (box X.hom (testScheme R) U.1 W.1) := by
    refine hb U f _ ?_
    rw [← boxEquiv_apply gF, hf, ← hs']
    exact mem_partners_trans (latticeMap_mem hF' U s') (latticeMap_mem hG' U s')
  have h₂ := mem_partners_trans (latticeMap_mem hF U s) (latticeMap_mem hG U s)
  obtain rfl : f = latticeMap hF U s := c.isDiscAlong.eq_of_mem_partners V c.opensRange_ι
    ((mem_partners_comm V).1 h₁) ((mem_partners_comm V).1 h₂)
  rw [← key] at hf
  obtain rfl := injective_latticeMap hF' U hf
  exact hs'

variable (hcov : U₀.1 ⊔ U₁.1 = ⊤)

/-- The lattice in the bundle of a side of the second square. -/
abbrev nestInclusion (gF : DiscSquare.Side.Hom h F F') (hF : E.IsLattice F V M M₁) :=
  transportInclusion (pairDiff_chartEquiv (U₀ := U₀) (U₁ := U₁) (W := W) (gF := gF) (V := V))
    (latticeInclusion hcov hF)

/-- Its classes. -/
abbrev nestClasses (gF : DiscSquare.Side.Hom h F F') (hF : E.IsLattice F V M M₁) :=
  transportClasses (pairDiff_chartEquiv (U₀ := U₀) (U₁ := U₁) (W := W) (gF := gF) (V := V))
    (latticeClasses hcov hF)

omit [IsSeparated X.hom] [(X ⊗ testScheme R).left.IsSeparated] in
/-- On a box, a section near one goes to a section near its image. -/
theorem sub_mem_image_nest (hm : MapsLattice E E' gF V M M') (hF : E.IsLattice F V M M₁)
    (U : X.left.affineOpens) {n : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    {s : Γ(bundle F V, box X.hom (testScheme R) U.1 W.1)}
    (hs : (F.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) n -
        comparisonHom F.m V (le_refl (c.j.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1)) s ∈
      E.image F V M (discOpen c.isDiscAlong (boxOpen U W))) :
    (F'.Q.associatedBundle V).res (c'.j.left.preimage_mono (box_le_preimage U.1 W.1))
          (comparisonHom gF.q V (discBase_le h (le_preimage_testHom_id W.1)) n) -
        comparisonHom F'.m V (le_refl (c'.j.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1))
          (boxHom gF V (le_preimage_testHom_id W.1) U.1 s) ∈
      E'.image F' V M' (discOpen c'.isDiscAlong (boxOpen U W)) := by
  have := hm.comparisonHom_mem hF (U := box X.hom (testScheme R) U.1 W.1)
    (discOpen c.isDiscAlong (boxOpen U W)).2 (B := discOpen c'.isDiscAlong (boxOpen U W))
    (discBox_le h (le_preimage_testHom_id W.1) U) hs
  rw [map_sub, comparisonHom_res, discHom_comparisonHom gF V (le_preimage_testHom_id W.1)] at this
  rw [res_comparisonHom_le]
  exact this

/-- The classes of pairs follow the map of classes. -/
theorem pairClass_nest (hm : MapsLattice E E' gF V M M') (hF : E.IsLattice F V M M₁)
    (hF' : E'.IsLattice F' V M' M₁')
    (x : Submodule.comap (pairDiff (bundle F' V) W.1 U₀.1 U₁.1)
      (LinearMap.range (nestInclusion (W := W) hcov gF hF).i₁))
    (hx : x.1 ∈ Submodule.comap (pairDiff (bundle F' V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hF').i₁)) :
    (latticeClasses hcov hF').cls ⟨x.1, hx⟩ =
      nestClassMap W hm hF ((nestClasses hcov gF hF).cls x) := by
  obtain ⟨p, hp⟩ := (chartEquiv gF V W U₀ U₁).surjective x.1
  obtain ⟨n, hn⟩ := exists_isClassOf hcov hF ⟨_, symm_mem_comap _ _ x.2⟩
  have hcls : (nestClasses hcov gF hF).cls x = classMk c E F V M W n :=
    pairClass_eq hcov hF _ hn
  rw [hcls, nestClassMap_classMk]
  have hn' : IsClassOf (F := E) (M := M) p n := by
    have e : (chartEquiv gF V W U₀ U₁).symm x.1 = p := by
      rw [← hp, LinearEquiv.symm_apply_apply]
    rw [← e]
    exact hn
  refine pairClass_eq hcov hF' ⟨x.1, hx⟩ ?_
  rw [← hp]
  exact ⟨sub_mem_image_nest hm hF U₀ hn'.1, sub_mem_image_nest hm hF U₁ hn'.2⟩

omit [IsSeparated X.hom] [(X ⊗ testScheme R).left.IsSeparated] in
/-- On a box, a section near one goes with it to partners. -/
theorem sub_mem_image_partners (U : X.left.affineOpens)
    {n : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    {n' : Γ(G.Q.associatedBundle V, (discBase c W).1)}
    (hn : (n, n') ∈ partners F.d G.d V (discBase c W).1)
    {s : Γ(bundle F V, box X.hom (testScheme R) U.1 W.1)}
    {t : Γ(bundle G V, box X.hom (testScheme R) U.1 W.1)}
    (hst : (s, t) ∈ partners F.e G.e V (box X.hom (testScheme R) U.1 W.1))
    (hs : (F.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) n -
        comparisonHom F.m V (le_refl (c.j.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1)) s ∈
      E.image F V M (discOpen c.isDiscAlong (boxOpen U W))) :
    (G.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) n' -
        comparisonHom G.m V (le_refl (c.j.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1)) t ∈
      E.image G V M (discOpen c.isDiscAlong (boxOpen U W)) := by
  obtain ⟨u, hu, hup⟩ := mem_discImage.1 hs
  refine mem_discImage.2 ⟨u, hu, ?_⟩
  have h₁ := partners_res V (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) hn
  have h₂ := partners_comparisonHom (m := F.m) (m' := G.m) (d := F.d) (d' := G.d) V c.comm F.comm
    G.comm hst
  rw [mem_partners] at h₁ h₂ hup ⊢
  rw [hup, map_sub, map_sub]
  exact congrArg₂ (· - ·) h₁ h₂

/-- Pairs of partners with the class of a section have the class of its partner. -/
theorem pairClass_partners (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)
    (x : Submodule.comap (pairDiff (bundle F V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hF).i₁))
    (x' : Submodule.comap (pairDiff (bundle G V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hG).i₁))
    (h₀ : (x.1.1, x'.1.1) ∈ partners F.e G.e V (box X.hom (testScheme R) U₀.1 W.1))
    (h₁ : (x.1.2, x'.1.2) ∈ partners F.e G.e V (box X.hom (testScheme R) U₁.1 W.1))
    {n : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    {n' : Γ(G.Q.associatedBundle V, (discBase c W).1)}
    (hn : (n, n') ∈ partners F.d G.d V (discBase c W).1)
    (hx : pairClass hcov hF x = classMk c E F V M W n) :
    pairClass hcov hG x' = classMk c E G V M W n' := by
  obtain ⟨l, hl⟩ := exists_isClassOf hcov hF x
  rw [pairClass_eq hcov hF x hl, eq_comm, ← sub_eq_zero, ← map_sub, classMk_eq_zero] at hx
  refine pairClass_eq hcov hG x' ⟨sub_mem_image_partners U₀ hn h₀ ?_,
    sub_mem_image_partners U₁ hn h₁ ?_⟩
  · have h := add_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₀ W))
      (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) hx) hl.1
    rwa [res_sub, sub_add_sub_cancel] at h
  · have h := add_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₁ W))
      (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) hx) hl.2
    rwa [res_sub, sub_add_sub_cancel] at h

include hcov in
/-- **The lattice is a subcomplex of that of the second square**, compatibly with both sides. -/
theorem exists_nest (hmF : MapsLattice E E' gF V M M') (hmG : MapsLattice E E' gG V M M')
    (hb : ReflectsBox W gF gG V) (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)
    (hF' : E'.IsLattice F' V M' M₁') (hG' : E'.IsLattice G' V M' M₂')
    (hsF : Function.Surjective (nestClassMap W hmF hF)) :
    ∃ J : Inclusion (latticeDiff c E V M W U₀ U₁) (latticeDiff c' E' V M' W U₀ U₁),
      (∀ x, (nestInclusion (W := W) hcov gF hF).i₀ x =
          (latticeInclusion hcov hF').i₀ (J.i₀ x)) ∧
        (∀ x, (nestInclusion (W := W) hcov gF hF).i₁ x =
          (latticeInclusion hcov hF').i₁ (J.i₁ x)) ∧
        (∀ x, (nestInclusion (W := W) hcov gG hG).i₀ x =
          (latticeInclusion hcov hG').i₀ (J.i₀ x)) ∧
        ∀ x, (nestInclusion (W := W) hcov gG hG).i₁ x =
          (latticeInclusion hcov hG').i₁ (J.i₁ x) := by
  choose j hj using exists_boxNest (W := W) hmF hmG hb hF hG hF' hG'
  have h₀ : ∀ x, (nestInclusion (W := W) hcov gF hF).i₀ x =
      (latticeInclusion hcov hF').i₀ ((j U₀).prodMap (j U₁) x) :=
    fun x => (Prod.ext (hj U₀ x.1).1 (hj U₁ x.2).1).symm
  have h₁ : ∀ x, (nestInclusion (W := W) hcov gF hF).i₁ x =
      (latticeInclusion hcov hF').i₁ (j (infOpen U₀ U₁) x) := fun x => (hj _ x).1.symm
  have hcomm : ∀ x, latticeDiff c' E' V M' W U₀ U₁ ((j U₀).prodMap (j U₁) x) =
      j (infOpen U₀ U₁) (latticeDiff c E V M W U₀ U₁ x) := fun x =>
    (latticeInclusion hcov hF').injective₁ (by
      rw [← (latticeInclusion hcov hF').comm, ← h₀, ← h₁]
      exact (nestInclusion hcov gF hF).comm x)
  obtain ⟨J, hJ₀, hJ₁⟩ := exists_inclusion_of_classes (latticeClasses (W := W) hcov hF')
    (nestClasses hcov gF hF) (q := nestClassMap W hmF hF) ((j U₀).prodMap (j U₁))
    (j (infOpen U₀ U₁)) hcomm h₀ h₁ hsF (pairClass_nest hcov hmF hF hF')
  exact ⟨J, fun x => by rw [hJ₀]; exact h₀ x, fun x => by rw [hJ₁]; exact h₁ x,
    fun x => by rw [hJ₀]; exact (Prod.ext (hj U₀ x.1).2 (hj U₁ x.2).2).symm,
    fun x => by rw [hJ₁]; exact (hj _ x).2.symm⟩

omit [IsSeparated X.hom] [IsAffine (testScheme R).left] [(X ⊗ testScheme R).left.IsSeparated] in
/-- Partners on boxes of the second square of one section come from partners. -/
theorem partners_symm (hb : ReflectsBox W gF gG V) (U : X.left.affineOpens)
    {x : Γ(E'.P.associatedBundle V, box X.hom (testScheme R) U.1 W.1)}
    {y : Γ(bundle F' V, box X.hom (testScheme R) U.1 W.1)}
    {z : Γ(bundle G' V, box X.hom (testScheme R) U.1 W.1)}
    (hy : (x, y) ∈ partners E'.e F'.e V (box X.hom (testScheme R) U.1 W.1))
    (hz : (x, z) ∈ partners E'.e G'.e V (box X.hom (testScheme R) U.1 W.1)) :
    ((boxEquiv gF V W U).symm y, (boxEquiv gG V W U).symm z) ∈
      partners F.e G.e V (box X.hom (testScheme R) U.1 W.1) := by
  refine hb U _ _ ?_
  rw [← boxEquiv_apply gF, ← boxEquiv_apply gG, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact mem_partners_trans hy hz

include hcov in
/-- A pair of sections of the larger lattice gives classes of partners. -/
theorem nestClasses_partners (hb : ReflectsBox W gF gG V) (hF : E.IsLattice F V M M₁)
    (hG : E.IsLattice G V M M₂) (hF' : E'.IsLattice F' V M' M₁')
    (hG' : E'.IsLattice G' V M' M₂')
    (m : latticeBox c' E' V M' W U₀ × latticeBox c' E' V M' W U₁)
    (x : Submodule.comap (pairDiff (bundle F' V) W.1 U₀.1 U₁.1)
      (LinearMap.range (nestInclusion (W := W) hcov gF hF).i₁))
    (x' : Submodule.comap (pairDiff (bundle G' V) W.1 U₀.1 U₁.1)
      (LinearMap.range (nestInclusion (W := W) hcov gG hG).i₁))
    (hx : x.1 = (latticeInclusion (W := W) hcov hF').i₀ m)
    (hx' : x'.1 = (latticeInclusion (W := W) hcov hG').i₀ m)
    {n : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    {n' : Γ(G.Q.associatedBundle V, (discBase c W).1)}
    (hp : (n, n') ∈ partners F.d G.d V (discBase c W).1)
    (ha : (nestClasses hcov gF hF).cls x = classMk c E F V M W n) :
    (nestClasses hcov gG hG).cls x' = classMk c E G V M W n' := by
  refine pairClass_partners hcov hF hG ⟨_, symm_mem_comap _ _ x.2⟩ ⟨_, symm_mem_comap _ _ x'.2⟩
    ?_ ?_ hp ha
  · show ((boxEquiv gF V W U₀).symm x.1.1, (boxEquiv gG V W U₀).symm x'.1.1) ∈ _
    rw [hx, hx']
    exact partners_symm hb U₀ (latticeMap_mem hF' U₀ m.1) (latticeMap_mem hG' U₀ m.1)
  · show ((boxEquiv gF V W U₁).symm x.1.2, (boxEquiv gG V W U₁).symm x'.1.2) ∈ _
    rw [hx, hx']
    exact partners_symm hb U₁ (latticeMap_mem hF' U₁ m.2) (latticeMap_mem hG' U₁ m.2)

include hcov in
/-- **The ratios of nested lattices are carried into each other** along an identification of the
classes between them under which classes of partners correspond. -/
theorem exists_kerEquiv_nested (hmF : MapsLattice E E' gF V M M')
    (hmG : MapsLattice E E' gG V M M') (hb : ReflectsBox W gF gG V)
    (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)
    (hF' : E'.IsLattice F' V M' M₁') (hG' : E'.IsLattice G' V M' M₂')
    (hsF : Function.Surjective (nestClassMap W hmF hF))
    (hsG : Function.Surjective (nestClassMap W hmG hG)) :
    ∃ ε : LinearMap.ker (nestClassMap W hmF hF) ≃ₗ[Γ((testScheme R).left, W.1)]
        LinearMap.ker (nestClassMap W hmG hG),
      (∀ (n : Γ(F.Q.associatedBundle V, (discBase c W).1))
        (n' : Γ(G.Q.associatedBundle V, (discBase c W).1))
        (a : LinearMap.ker (nestClassMap W hmF hF)),
        (n, n') ∈ partners F.d G.d V (discBase c W).1 →
          (a : ClassModule c E F V M W) = classMk c E F V M W n →
            (ε a : ClassModule c E G V M W) = classMk c E G V M W n') ∧
      ∀ {n m : ℕ}
        (_ : Module.Basis (Fin m) Γ((testScheme R).left, W.1)
          (LinearMap.ker (nestClassMap W hmF hF)))
        (a : Res (latticeDiff c' E' V M' W U₀ U₁)) (a'' : Res (latticeDiff c E V M W U₀ U₁))
        (b : Res (pairDiff (bundle F' V) W.1 U₀.1 U₁.1))
        (b' : Res (pairDiff (bundle G' V) W.1 U₀.1 U₁.1))
        (β : Module.Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c' E' F' V M' W))
        (β' : Module.Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c' E' G' V M' W))
        (γ : Module.Basis (Fin (n + m)) Γ((testScheme R).left, W.1) (ClassModule c E F V M W))
        (γ' : Module.Basis (Fin (n + m)) Γ((testScheme R).left, W.1) (ClassModule c E G V M W)),
        CarriesWedge (nestClassMap W hmF hF) (nestClassMap W hmG hG) ε
          (ratioMap (latticeClasses hcov hF') (latticeClasses hcov hG') a b b' β β')
          (ratioMap (nestClasses hcov gF hF) (nestClasses hcov gG hG) a'' b b' γ γ') := by
  obtain ⟨J, h₀F, h₁F, h₀G, h₁G⟩ := exists_nest (W := W) hcov hmF hmG hb hF hG hF' hG' hsF
  have hq := pairClass_nest (W := W) hcov hmF hF hF'
  have hq' := pairClass_nest (W := W) hcov hmG hG hG'
  obtain ⟨ε, hε⟩ := exists_classesEquiv
    (kerClasses (latticeClasses hcov hF') (nestClasses hcov gF hF) h₀F h₁F hq)
    (kerClasses (latticeClasses hcov hG') (nestClasses hcov gG hG) h₀G h₁G hq')
  refine ⟨ε, fun n n' a hp ha => ?_, fun ξ a a'' b b' β β' γ γ' =>
    carriesWedge_ratioMap_of_basis _ _ _ _ h₀F h₁F h₀G h₁G hq hq' hsF hsG ε hε ξ a a'' b b'
      β β' γ γ'⟩
  refine ((kerClasses (latticeClasses hcov hF') (nestClasses hcov gF hF) h₀F h₁F hq).surjective
    a).elim fun m hm => ?_
  subst hm
  rw [← hε m]
  exact nestClasses_partners hcov hb hF hG hF' hG' m.1
    ⟨_, map_mem_comap (I := latticeInclusion (W := W) hcov hF') (J := J) h₁F m⟩
    ⟨_, map_mem_comap (I := latticeInclusion (W := W) hcov hG') (J := J) h₁G m⟩ rfl rfl hp ha

end LanglandsTheory

end
