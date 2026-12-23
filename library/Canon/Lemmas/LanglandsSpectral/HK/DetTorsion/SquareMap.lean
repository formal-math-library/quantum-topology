import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.PairComplex
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box

/-!
# Maps of modifications along discs

Over a map of bases, a map of two discs in the product with the curve, and maps of the bundles on
the curve and on the discs, give maps of sections on boxes, change of base over affine opens, which
take the multiples of one ideal to those of the other and, where they respect partners, lattices to
lattices and classes to classes.

## Main definitions

* `LanglandsSpectral.DiscSquare.Hom`, `LanglandsSpectral.DiscSquare.Side.Hom`
* `LanglandsSpectral.IsLatticeHom`, `LanglandsSpectral.classMap`

## Main results

* `LanglandsSpectral.isBaseChangeMap_boxHom`
* `LanglandsSpectral.latticeInclusion₀_boxHom`, `latticeInclusion₁_boxHom`,
  `LanglandsSpectral.pairClass_boxHom`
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

section Multiples

variable {Y Y' : Over (Spec (CommRingCat.of k))} {g : Y' ⟶ Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
  (p : MapOver g P' P) (V : FDComod.{u, u} k H)

/-- Inverse image takes multiples by an ideal sheaf to multiples by one containing its inverse
image. -/
theorem comparisonHom_mem_smul_of_le {J : Y.left.IdealSheafData} {J' : Y'.left.IdealSheafData}
    (hJ : J.comap g.left ≤ J') {A : Y.left.affineOpens} {B : Y'.left.affineOpens}
    (h : B.1 ≤ g.left ⁻¹ᵁ A.1) {s : Γ(P.associatedBundle V, A.1)}
    (hs : s ∈ J.ideal A • (⊤ : Submodule Γ(Y.left, A.1) Γ(P.associatedBundle V, A.1))) :
    comparisonHom p V h s ∈
      J'.ideal B • (⊤ : Submodule Γ(Y'.left, B.1) Γ(P'.associatedBundle V, B.1)) := by
  refine Submodule.smul_induction_on hs (fun r hr x _ => ?_) fun x y hx hy => ?_
  · rw [comparisonHom_smul]
    refine Submodule.smul_mem_smul (hJ B ?_) Submodule.mem_top
    rw [Scheme.IdealSheafData.ideal_comap_eq_map _ _ A B h]
    exact Ideal.mem_map_of_mem _ hr
  · rw [map_add]
    exact add_mem hx hy

omit [HopfAlgebra k H] in
/-- Inverse images of powers are in the powers. -/
theorem comap_pow_le {Z Z' : Scheme.{u}} {f : Z' ⟶ Z} {I : Z.IdealSheafData}
    {I' : Z'.IdealSheafData} (hI : I.comap f ≤ I') (n : ℕ) : (I ^ n).comap f ≤ I' ^ n := by
  intro U
  rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  exact Ideal.pow_right_mono (hI U) n

omit [HopfAlgebra k H] in
/-- Higher powers are smaller. -/
theorem ideal_pow_le {Z : Scheme.{u}} (I : Z.IdealSheafData) {n m : ℕ} (h : n ≤ m)
    (U : Z.affineOpens) : (I ^ m).ideal U ≤ (I ^ n).ideal U := by
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  exact Ideal.pow_le_pow_right h

end Multiples

variable {C S S' : Over (Spec (CommRingCat.of k))} {σ : S' ⟶ S}

/-- A box goes into the box over an open containing the image of its base. -/
theorem box_le_preimage_whisker (σ : S' ⟶ S) (U : C.left.Opens) {W : S.left.Opens}
    {W' : S'.left.Opens} (h : W' ≤ σ.left ⁻¹ᵁ W) :
    box C.hom S' U W' ≤ (C ◁ σ).left ⁻¹ᵁ box C.hom S U W := by
  rw [Bun.whiskerLeft_left_eq_totalMap]
  exact box_le_preimage_totalMap σ U h

/-- A map of discs over a map of bases, with the inverse image of the first ideal in the second. -/
structure DiscSquare.Hom (σ : S' ⟶ S) (c : DiscSquare H (C ⊗ S)) (c' : DiscSquare H (C ⊗ S'))
    where
  /-- The map of the discs. -/
  π : c'.D ⟶ c.D
  comm : π ≫ c.j = c'.j ≫ C ◁ σ
  ideal_le : c.I.comap (C ◁ σ).left ≤ c'.I

variable {c : DiscSquare H (C ⊗ S)} {c' : DiscSquare H (C ⊗ S')}

/-- Maps of a side over a map of discs. -/
structure DiscSquare.Side.Hom (h : DiscSquare.Hom σ c c') (F : c.Side) (F' : c'.Side) where
  /-- The map on the curve. -/
  p : MapOver (C ◁ σ) F'.P F.P
  /-- The map on the discs. -/
  q : MapOver h.π F'.Q F.Q
  comm : q.hom ≫ F.m.hom = F'.m.hom ≫ p.hom

variable {h : DiscSquare.Hom σ c c'} {F G : c.Side} {F' G' : c'.Side}
  (g : DiscSquare.Side.Hom h F F') (g' : DiscSquare.Side.Hom h G G') (V : FDComod.{u, u} k H)
  {W : S.left.affineOpens} {W' : S'.left.affineOpens} (hW : W'.1 ≤ σ.left ⁻¹ᵁ W.1)

/-- The map of sections on boxes. -/
def boxHom (U : C.left.Opens) :
    Γ(bundle F V, box C.hom S U W.1) →+ Γ(bundle F' V, box C.hom S' U W'.1) :=
  comparisonHom g.p V (box_le_preimage_whisker σ U hW)

/-- Maps of sections on boxes commute with restriction along the curve. -/
theorem boxHom_res {U U' : C.left.Opens} (hU : U' ≤ U) (s : Γ(bundle F V, box C.hom S U W.1)) :
    boxHom g V hW U' ((bundle F V).res (box_mono hU le_rfl) s) =
      (bundle F' V).res (box_mono hU le_rfl) (boxHom g V hW U s) :=
  (comparisonHom_res g.p V _ _ s).trans
    (res_comparisonHom_le g.p V (box_le_preimage_whisker σ U hW) (box_mono hU le_rfl) s).symm

/-- **Sections on boxes change base along the bases.** -/
theorem isBaseChangeMap_boxHom (U : C.left.affineOpens) :
    (σ.left.appLE W.1 W'.1 hW).hom.IsBaseChangeMap (boxHom g V hW U.1) := by
  refine CommRingCat.isBaseChangeMap_comp_of_isPushout
    (isPushout_box σ U.2 W.2 W'.2 hW).flip ?_
  have hh := isBaseChangeMap_comparisonHom g.p V (boxOpen U W).2 (boxOpen U W').2
    (box_le_preimage_whisker σ U.1 hW)
  have e : (C ◁ σ).left.appLE (box C.hom S U.1 W.1) (box C.hom S' U.1 W'.1)
        (box_le_preimage_whisker σ U.1 hW) =
      (totalMap C.hom σ).appLE (box C.hom S U.1 W.1) (box C.hom S' U.1 W'.1)
        (box_le_preimage_totalMap σ U.1 hW) := by
    simp only [Bun.whiskerLeft_left_eq_totalMap]
  rw [e] at hh
  exact hh

/-- Maps of sections on boxes are semilinear. -/
theorem boxHom_smul (U : C.left.affineOpens) (r : Γ(S.left, W.1))
    (s : Γ(bundle F V, box C.hom S U.1 W.1)) :
    boxHom g V hW U.1 (r • s) = σ.left.appLE W.1 W'.1 hW r • boxHom g V hW U.1 s :=
  (isBaseChangeMap_boxHom g V hW U).map_smul r s

/-- The differentials commute with the maps. -/
theorem pairDiff_boxHom (U₀ U₁ : C.left.affineOpens)
    (s : Γ(bundle F V, box C.hom S U₀.1 W.1) × Γ(bundle F V, box C.hom S U₁.1 W.1)) :
    pairDiff (bundle F' V) W'.1 U₀.1 U₁.1
        (boxHom g V hW U₀.1 s.1, boxHom g V hW U₁.1 s.2) =
      boxHom g V hW (U₀.1 ⊓ U₁.1) (pairDiff (bundle F V) W.1 U₀.1 U₁.1 s) := by
  rw [pairDiff_apply, pairDiff_apply, map_sub, boxHom_res g V hW inf_le_right,
    boxHom_res g V hW inf_le_left]

variable {M N : ℕ}

/-- Multiples go to multiples. -/
theorem boxHom_mem_latticeBox (hM : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N)
    (U : C.left.affineOpens) (s : latticeBox c F V M W U) :
    boxHom g V hW U.1 s ∈ latticeBox c' F' V N W' U :=
  comparisonHom_mem_smul_of_le g.p V hM (A := boxOpen U W) (B := boxOpen U W')
    (box_le_preimage_whisker σ U.1 hW) s.2

/-- The maps of two sides respect the lattices: multiples go to multiples and their inclusions to
the inclusions. -/
structure IsLatticeHom {M' N' : ℕ} (hL : F.IsLattice G V M M') (hL' : F'.IsLattice G' V N N') :
    Prop where
  le : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N
  map_partner : ∀ (W : S.left.affineOpens) (W' : S'.left.affineOpens)
    (hW : W'.1 ≤ σ.left ⁻¹ᵁ W.1) (U : C.left.affineOpens) (s : latticeBox c F V M W U),
    boxHom g' V hW U.1 (latticeMap hL U s) =
      latticeMap hL' U ⟨_, boxHom_mem_latticeBox g V hW le U s⟩

/-- The open of the disc over an open of the base goes into that over a larger one. -/
theorem discBase_le [IsAffine S.left] [IsAffine S'.left] (h : DiscSquare.Hom σ c c')
    (hW : W'.1 ≤ σ.left ⁻¹ᵁ W.1) :
    (discBase c' W').1 ≤ h.π.left ⁻¹ᵁ (discBase c W).1 := by
  intro x hx
  show (pullback.snd C.hom S.hom) (c.j.left (h.π.left x)) ∈ W.1
  have e : c.j.left (h.π.left x) = (C ◁ σ).left (c'.j.left x) :=
    congrArg (fun t : c'.D ⟶ C ⊗ S => t.left x) h.comm
  rw [e, Bun.whiskerLeft_left_eq_totalMap]
  show (totalMap C.hom σ ≫ pullback.snd C.hom S.hom) (c'.j.left x) ∈ W.1
  rw [totalMap, pullback.lift_snd]
  exact hW hx

variable {M' N' : ℕ} {hL : F.IsLattice G V M M'} {hL' : F'.IsLattice G' V N N'}
  (hg : IsLatticeHom g g' V hL hL')

/-- The open of the disc over a box goes into that over the larger one. -/
theorem discBox_le (h : DiscSquare.Hom σ c c') (hW : W'.1 ≤ σ.left ⁻¹ᵁ W.1)
    (U : C.left.affineOpens) :
    (discOpen c'.isDiscAlong (boxOpen U W')).1 ≤
      h.π.left ⁻¹ᵁ (discOpen c.isDiscAlong (boxOpen U W)).1 := by
  intro x hx
  show c.j.left (h.π.left x) ∈ box C.hom S U.1 W.1
  have e : c.j.left (h.π.left x) = (C ◁ σ).left (c'.j.left x) :=
    congrArg (fun t : c'.D ⟶ C ⊗ S => t.left x) h.comm
  rw [e]
  exact box_le_preimage_whisker σ U.1 hW hx

/-- The maps on boxes and on the discs commute. -/
theorem discHom_comparisonHom (U : C.left.affineOpens)
    (s : Γ(bundle F V, box C.hom S U.1 W.1)) :
    comparisonHom g.q V (discBox_le h hW U)
        (comparisonHom F.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U.1 W.1)) s) =
      comparisonHom F'.m V (le_refl (c'.j.left ⁻¹ᵁ box C.hom S' U.1 W'.1))
        (boxHom g V hW U.1 s) :=
  comparisonHom_square V F.m g.q g.p F'.m g.comm le_rfl (discBox_le h hW U)
    (box_le_preimage_whisker σ U.1 hW) le_rfl s

include hg in
/-- **The map of discs takes the lattice on a box into the lattice.** -/
theorem discHom_mem_image [(C ⊗ S).left.IsSeparated] (U : C.left.affineOpens)
    {x : Γ(G.Q.associatedBundle V, (discOpen c.isDiscAlong (boxOpen U W)).1)}
    (hx : x ∈ F.image G V M (discOpen c.isDiscAlong (boxOpen U W))) :
    comparisonHom g'.q V (discBox_le h hW U) x ∈
      F'.image G' V N (discOpen c'.isDiscAlong (boxOpen U W')) := by
  obtain ⟨t, ht⟩ := c.isDiscAlong.exists_comparisonHom_sub_mem G.m V (boxOpen U W).2
    (discOpen c.isDiscAlong (boxOpen U W)).2 (max M' N') x
  have hbig : comparisonHom G.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U.1 W.1)) t - x ∈
      F.image G V M (discOpen c.isDiscAlong (boxOpen U W)) := by
    refine mem_discImage_of_mem_smul hL.contains (A := discOpen c.isDiscAlong (boxOpen U W)) ?_
    refine Submodule.smul_mono_left ?_ ht
    rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow]
    exact ideal_pow_le _ (le_max_left _ _) _
  obtain ⟨s, hs⟩ := (comparisonHom_mem_image_iff hL U t).1
    (by simpa using add_mem hbig hx)
  have h₁ : comparisonHom g'.q V (discBox_le h hW U)
      (comparisonHom G.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U.1 W.1)) t) ∈
        F'.image G' V N (discOpen c'.isDiscAlong (boxOpen U W')) := by
    rw [discHom_comparisonHom g' V hW U t, ← hs, hg.map_partner W W' hW U s]
    exact (comparisonHom_mem_image_iff hL' U _).2 ⟨_, rfl⟩
  have h₂ : comparisonHom g'.q V (discBox_le h hW U)
      (comparisonHom G.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U.1 W.1)) t - x) ∈
        F'.image G' V N (discOpen c'.isDiscAlong (boxOpen U W')) := by
    refine mem_discImage_of_mem_smul hL'.contains
      (A := discOpen c'.isDiscAlong (boxOpen U W')) ?_
    refine Submodule.smul_mono_left ?_ (comparisonHom_mem_smul_of_le g'.q V
      (J' := (c'.I ^ max M' N').comap c'.j.left) ?_ (discBox_le h hW U) ht)
    · rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow]
      exact ideal_pow_le _ (le_max_right _ _) _
    · rw [← Scheme.IdealSheafData.comap_comp, show h.π.left ≫ c.j.left = c'.j.left ≫
        (C ◁ σ).left from congrArg (fun t : c'.D ⟶ C ⊗ S => t.left) h.comm,
        Scheme.IdealSheafData.comap_comp]
      exact Scheme.IdealSheafData.comap_mono _ (comap_pow_le h.ideal_le _)
  simpa [map_sub] using sub_mem h₁ h₂

/-- The maps of the discs and of the curves commute. -/
theorem discBase_comm (h : DiscSquare.Hom σ c c') :
    h.π.left ≫ c.j.left = c'.j.left ≫ (C ◁ σ).left :=
  congrArg (fun t : c'.D ⟶ C ⊗ S => t.left) h.comm

variable [(C ⊗ S).left.IsSeparated]

section Classes

variable [IsAffine S.left] [IsAffine S'.left] {U₀ U₁ : C.left.affineOpens}
  (hcov : U₀.1 ⊔ U₁.1 = ⊤)

include hg hcov in
/-- The map of discs takes the lattice over an open of the base into the lattice. -/
theorem discBaseHom_mem_image {x : Γ(G.Q.associatedBundle V, (discBase c W).1)}
    (hx : x ∈ F.image G V M (discBase c W)) :
    comparisonHom g'.q V (discBase_le h hW) x ∈ F'.image G' V N (discBase c' W') := by
  have key : ∀ (U : C.left.affineOpens),
      (G'.Q.associatedBundle V).res (c'.j.left.preimage_mono (box_le_preimage U.1 W'.1))
          (comparisonHom g'.q V (discBase_le h hW) x) ∈
        F'.image G' V N (discOpen c'.isDiscAlong (boxOpen U W')) := fun U => by
    rw [res_comparisonHom_le]
    have := discHom_mem_image g g' V hW hg U (res_mem_discImage
      (B := discOpen c.isDiscAlong (boxOpen U W))
      (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) hx)
    rw [comparisonHom_res] at this
    exact this
  exact class_unique c'.isDiscAlong c'.opensRange_κ (discBase c' W').2
    (W₀ := boxOpen U₀ W') (W₁ := boxOpen U₁ W') (box_le_preimage U₀.1 W'.1)
    (box_le_preimage U₁.1 W'.1) (preimage_le_box_sup hcov) (key U₀) (key U₁)

include hW in
omit [(C ⊗ S).left.IsSeparated] in
/-- Functions on the base go to functions on the discs compatibly. -/
theorem appLE_discBaseHom (r : Γ(S.left, W.1)) :
    h.π.left.appLE (discBase c W).1 (discBase c' W').1 (discBase_le h hW) (discBaseHom c W r) =
      discBaseHom c' W' (σ.left.appLE W.1 W'.1 hW r) := by
  simp only [discBaseHom, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
  have e : h.π.left ≫ c.j.left ≫ pullback.snd C.hom S.hom =
      (c'.j.left ≫ pullback.snd C.hom S'.hom) ≫ σ.left := by
    rw [← Category.assoc, discBase_comm h, Category.assoc, Category.assoc,
      Bun.whiskerLeft_left_eq_totalMap]
    exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
  simp only [e]

omit [(C ⊗ S).left.IsSeparated] [IsAffine S'.left] in
/-- Functions on the base act on classes through those on the disc. -/
theorem smul_classMk (r : Γ(S.left, W.1)) (x : Γ(G.Q.associatedBundle V, (discBase c W).1)) :
    r • classMk c F G V M W x = classMk c F G V M W (discBaseHom c W r • x) :=
  rfl

omit [(C ⊗ S).left.IsSeparated] in
/-- The comparison on the discs is semilinear over the bases. -/
theorem classHom_smul (r : Γ(S.left, W.1)) (x : Γ(G.Q.associatedBundle V, (discBase c W).1)) :
    comparisonHom g'.q V (discBase_le h hW) (discBaseHom c W r • x) =
      discBaseHom c' W' (σ.left.appLE W.1 W'.1 hW r) •
        comparisonHom g'.q V (discBase_le h hW) x := by
  rw [comparisonHom_smul, appLE_discBaseHom hW]

/-- The map of classes, additively. -/
def classAddHom : ClassModule c F G V M W →+ ClassModule c' F' G' V N W' :=
  QuotientAddGroup.lift (F.image G V M (discBase c W)).toAddSubgroup
    ((classMk c' F' G' V N W').comp (comparisonHom g'.q V (discBase_le h hW))) fun x hx => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, classMk_eq_zero]
      exact discBaseHom_mem_image g g' V hW hg hcov (x := x) hx

/-- It is that of sections on the discs. -/
theorem classAddHom_classMk (x : Γ(G.Q.associatedBundle V, (discBase c W).1)) :
    classAddHom g g' V hW hg hcov (classMk c F G V M W x) =
      classMk c' F' G' V N W' (comparisonHom g'.q V (discBase_le h hW) x) :=
  rfl

/-- It is semilinear over the bases. -/
theorem classAddHom_smul (r : Γ(S.left, W.1)) (t : ClassModule c F G V M W) :
    classAddHom g g' V hW hg hcov (r • t) =
      σ.left.appLE W.1 W'.1 hW r • classAddHom g g' V hW hg hcov t := by
  obtain ⟨x, rfl⟩ := classMk_surjective t
  rw [smul_classMk, classAddHom_classMk, classAddHom_classMk, classHom_smul, smul_classMk]

/-- **The map of classes.** -/
def classMap : ClassModule c F G V M W →ₛₗ[(σ.left.appLE W.1 W'.1 hW).hom]
    ClassModule c' F' G' V N W' where
  toFun := classAddHom g g' V hW hg hcov
  map_add' := map_add _
  map_smul' := classAddHom_smul g g' V hW hg hcov

/-- The map of classes is that of sections on the discs. -/
theorem classMap_classMk (x : Γ(G.Q.associatedBundle V, (discBase c W).1)) :
    classMap g g' V hW hg hcov (classMk c F G V M W x) =
      classMk c' F' G' V N W' (comparisonHom g'.q V (discBase_le h hW) x) :=
  classAddHom_classMk g g' V hW hg hcov x

/-- The map of the lattices on boxes. -/
def latticeHom (hM : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N) (U : C.left.affineOpens) :
    latticeBox c F V M W U →+ latticeBox c' F' V N W' U where
  toFun s := ⟨_, boxHom_mem_latticeBox g V hW hM U s⟩
  map_zero' := Subtype.ext (map_zero (boxHom g V hW U.1))
  map_add' s t := Subtype.ext (map_add (boxHom g V hW U.1) (s : Γ(bundle F V, _)) t)

variable [IsSeparated C.hom]

omit [(C ⊗ S).left.IsSeparated] [IsAffine S.left] [IsAffine S'.left] [IsSeparated C.hom] in
/-- The maps of lattices are semilinear. -/
theorem latticeHom_smul (hM : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N) (U : C.left.affineOpens)
    (r : Γ(S.left, W.1)) (s : latticeBox c F V M W U) :
    latticeHom g V hW hM U (r • s) = σ.left.appLE W.1 W'.1 hW r • latticeHom g V hW hM U s :=
  Subtype.ext (boxHom_smul g V hW U r s)

variable (U₀ U₁)

/-- The maps of the lattices on the two charts. -/
abbrev latticePairHom (hM : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N) :=
  (latticeHom g V hW hM U₀).prodMap (latticeHom g V hW hM U₁)

/-- The maps of the sections on the two charts. -/
abbrev chartPairHom :=
  (boxHom g' V hW U₀.1).prodMap (boxHom g' V hW U₁.1)

omit [(C ⊗ S).left.IsSeparated] [IsAffine S.left] [IsAffine S'.left] in
/-- The differentials of the lattices commute with the maps. -/
theorem latticeDiff_latticePairHom (hM : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N)
    (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    latticeDiff c' F' V N W' U₀ U₁ (latticePairHom g V hW U₀ U₁ hM s) =
      latticeHom g V hW hM (infOpen U₀ U₁) (latticeDiff c F V M W U₀ U₁ s) :=
  Subtype.ext (pairDiff_boxHom g V hW U₀ U₁ (s.1.1, s.2.1))

variable {U₀ U₁} [(C ⊗ S').left.IsSeparated]

include hg in
/-- The inclusions commute with the maps, in degree `0`. -/
theorem latticeInclusion₀_boxHom
    (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    (latticeInclusion (W := W') hcov hL').i₀ (latticePairHom g V hW U₀ U₁ hg.le s) =
      chartPairHom g' V hW U₀ U₁ ((latticeInclusion (W := W) hcov hL).i₀ s) :=
  Prod.ext (hg.map_partner W W' hW U₀ s.1).symm (hg.map_partner W W' hW U₁ s.2).symm

include hg in
/-- The inclusions commute with the maps, in degree `1`. -/
theorem latticeInclusion₁_boxHom (s : latticeBox c F V M W (infOpen U₀ U₁)) :
    (latticeInclusion (W := W') hcov hL').i₁ (latticeHom g V hW hg.le (infOpen U₀ U₁) s) =
      boxHom g' V hW (U₀.1 ⊓ U₁.1) ((latticeInclusion (W := W) hcov hL).i₁ s) :=
  (hg.map_partner W W' hW (infOpen U₀ U₁) s).symm

/-- **The map of classes is compatible with the classes of pairs.** -/
theorem pairClass_boxHom
    (p : Submodule.comap (pairDiff (bundle G V) W.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W) hcov hL).i₁))
    (h' : chartPairHom g' V hW U₀ U₁ p.1 ∈ Submodule.comap (pairDiff (bundle G' V) W'.1 U₀.1 U₁.1)
      (LinearMap.range (latticeInclusion (W := W') hcov hL').i₁)) :
    (latticeClasses hcov hL').cls ⟨_, h'⟩ =
      classMap g g' V hW hg hcov ((latticeClasses hcov hL).cls p) := by
  obtain ⟨n, hn⟩ := exists_isClassOf hcov hL p
  show pairClass hcov hL' ⟨_, h'⟩ = classMap g g' V hW hg hcov (pairClass hcov hL p)
  rw [pairClass_eq hcov hL p hn, classMap_classMk]
  refine pairClass_eq hcov hL' ⟨_, h'⟩ ⟨?_, ?_⟩
  · have := discHom_mem_image g g' V hW hg U₀ hn.1
    rw [map_sub, comparisonHom_res, discHom_comparisonHom g' V hW] at this
    rw [res_comparisonHom_le]
    exact this
  · have := discHom_mem_image g g' V hW hg U₁ hn.2
    rw [map_sub, comparisonHom_res, discHom_comparisonHom g' V hW] at this
    rw [res_comparisonHom_le]
    exact this

end Classes

end LanglandsSpectral

end
