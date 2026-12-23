import Canon.Lemmas.OpenCochains.Shift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.OpenCochains.SectionClass

/-!
# The product with the fibre `ℂ × ℂ`

The class of the origin of `ℂ × ℂ` is the cross square of that of `ℂ`.  Pulled back to
`(X × ℂ) × ℂ` it gives the Thom isomorphism `H^n(X) ≅ H^(n + 4)` of the pair of the space and the
complement of the zero section, as the composite of two Thom isomorphisms of line bundles.

## Main definitions

* `FurtherProofs.DInvariant.OpenCochains.quadClass`: the class of the origin of `ℂ × ℂ`.
* `FurtherProofs.DInvariant.OpenCochains.doubleClass`: its pull-back.

## Main results

* `FurtherProofs.DInvariant.OpenCochains.isExactAt_cone_double`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology Set

namespace FurtherProofs.DInvariant.OpenCochains

open _root_.OpenCochains

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

/-- The two parts of the complement of the origin of `ℂ × ℂ`. -/
def offQuad : Set (ℂ × ℂ) := Prod.fst ⁻¹' ({0}ᶜ : Set ℂ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)

/-- The complement of the origin, as a union. -/
theorem offQuad_eq : offQuad = ({0}ᶜ : Set (ℂ × ℂ)) := by
  ext p
  simp only [offQuad, mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero]
  tauto

/-- The class of the origin of `ℂ × ℂ`. -/
noncomputable def quadClass : relativeCohomology R (ℂ × ℂ) R offQuad (2 + 2) :=
  relativeCohomology.crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
    (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton) (complexClass R) (complexClass R)

variable {R} in
/-- The pull-back of the class of the origin is the product of the pull-backs of the two
factors. -/
theorem map_quadClass {Y : Type} [TopologicalSpace Y] {S T : Set Y}
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) (f : C(Y, ℂ × ℂ))
    (hfS : MapsTo ((⟨Prod.fst, continuous_fst⟩ : C(ℂ × ℂ, ℂ)).comp f) S ({0}ᶜ : Set ℂ))
    (hfT : MapsTo ((⟨Prod.snd, continuous_snd⟩ : C(ℂ × ℂ, ℂ)).comp f) T ({0}ᶜ : Set ℂ))
    (h : MapsTo f (S ∪ T) offQuad) :
    relativeCohomology.map R R (2 + 2) f h (quadClass R) =
      triadCupProduct (LinearMap.mul R R) hS hT
        (relativeCohomology.map R R 2 _ hfS (complexClass R))
        (relativeCohomology.map R R 2 _ hfT (complexClass R)) := by
  rw [quadClass, relativeCohomology.crossProduct_apply]
  refine (map_triadCupProduct (LinearMap.mul R R)
    (isOpen_preimage_fst_of_isOpen (Y := ℂ) (isOpen_compl_singleton (x := (0 : ℂ))) _)
    (isOpen_preimage_snd_of_isOpen (X := ℂ) _ (isOpen_compl_singleton (x := (0 : ℂ))))
    hS hT f (fun _ hp => hfS hp) (fun _ hp => hfT hp) _ _).trans ?_
  exact congrArg₂ (fun a b => triadCupProduct (LinearMap.mul R R) hS hT a b)
    (relativeCohomology.map_map R R 2 _ f _ _ _ hfS)
    (relativeCohomology.map_map R R 2 _ f _ _ _ hfT)

/-- The points of `(X × ℂ) × ℂ` with first complex coordinate non-zero. -/
def offDoubleFirst : Set ((X × ℂ) × ℂ) := Prod.fst ⁻¹' offSection X

/-- The points of `(X × ℂ) × ℂ` off the zero section. -/
def offDouble : Set ((X × ℂ) × ℂ) := offDoubleFirst X ∪ offSection (X × ℂ)

/-- The two complex coordinates. -/
def doubleCoords : C((X × ℂ) × ℂ, ℂ × ℂ) := ⟨fun p => (p.1.2, p.2), by fun_prop⟩

/-- The projection to `X`. -/
def doubleProj : C((X × ℂ) × ℂ, X) := ⟨fun p => p.1.1, by fun_prop⟩

variable {X}

omit [TopologicalSpace X] in
/-- The coordinates respect the complements of the zero section and of the origin. -/
theorem mem_offDouble_iff (p : (X × ℂ) × ℂ) : p ∈ offDouble X ↔ (p.1.2, p.2) ∈ offQuad :=
  Iff.rfl

/-- The coordinates as a map of pairs. -/
theorem mapsTo_doubleCoords : MapsTo (doubleCoords X) (offDouble X) offQuad := fun _ hp => hp

variable (X)

/-- The pull-back of the class of the origin to `(X × ℂ) × ℂ`. -/
noncomputable def doubleClass : relativeCohomology R ((X × ℂ) × ℂ) R (offDouble X) 4 :=
  relativeCohomology.map R R 4 (doubleCoords X) mapsTo_doubleCoords (quadClass R)

variable {R X}

/-- The class of the zero section is pulled back from the plane. -/
theorem map_snd_complexClass :
    relativeCohomology.map R R 2 (⟨Prod.snd, continuous_snd⟩ : C(X × ℂ, ℂ)) mapsTo_snd_offSection
      (complexClass R) = sectionClass R X := by
  refine eq_of_forall_fibre _ _ fun x => ?_
  have h : MapsTo ((⟨Prod.snd, continuous_snd⟩ : C(X × ℂ, ℂ)).comp (fibreInclusion x))
      ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := fun _ hz => hz
  rw [relativeCohomology.map_map R R 2 _ _ _ _ _ h, map_fibreInclusion_sectionClass]
  exact LinearMap.congr_fun (relativeCohomology.map_id R R ({0}ᶜ : Set ℂ) 2 h) _

/-- The points off the zero section form an open set. -/
theorem isOpen_offSection : IsOpen (offSection X) :=
  isOpen_compl_singleton.preimage (continuous_snd : Continuous fun p : X × ℂ => p.2)

/-- The first part is open in the complement of the zero section. -/
theorem isOpen_preimage_offDoubleFirst :
    IsOpen (Subtype.val ⁻¹' offDoubleFirst X :
      Set ↥(offDoubleFirst X ∪ offSection (X × ℂ))) :=
  isOpen_preimage_val_of_isOpen (isOpen_offSection.preimage continuous_fst) _

/-- The second part is open in the complement of the zero section. -/
theorem isOpen_preimage_offSection :
    IsOpen (Subtype.val ⁻¹' offSection (X × ℂ) :
      Set ↥(offDoubleFirst X ∪ offSection (X × ℂ))) :=
  isOpen_preimage_val_of_isOpen isOpen_offSection _

/-- The projection of `(X × ℂ) × ℂ` to `X × ℂ`. -/
def doubleFst (X : Type) [TopologicalSpace X] : C((X × ℂ) × ℂ, X × ℂ) := ⟨Prod.fst, continuous_fst⟩

/-- The projection of `X × ℂ` to `X`. -/
def sectionFst (X : Type) [TopologicalSpace X] : C(X × ℂ, X) := ⟨Prod.fst, continuous_fst⟩

/-- The projection respects the first part. -/
theorem mapsTo_doubleFst : MapsTo (doubleFst X) (offDoubleFirst X) (offSection X) := fun _ h => h

/-- The first complex coordinate. -/
def doubleFstCoord (X : Type) [TopologicalSpace X] : C((X × ℂ) × ℂ, ℂ) :=
  ⟨fun p => p.1.2, by fun_prop⟩

/-- The first coordinate respects the first part. -/
theorem mapsTo_doubleFstCoord : MapsTo (doubleFstCoord X) (offDoubleFirst X) ({0}ᶜ : Set ℂ) :=
  fun _ h => h

/-- A representative of the double class differs from the product of representatives of the two
classes by the coboundary of a cochain vanishing on both parts. -/
theorem exists_sub_doubleProduct (η : relativeCocycles R ((X × ℂ) × ℂ) R (offDouble X) 4)
    (h : (Submodule.Quotient.mk η : relativeCohomology R ((X × ℂ) × ℂ) R (offDouble X) 4) =
      doubleClass R X) :
    ∃ (η₁ : relativeCocycles R (X × ℂ) R (offSection X) 2)
      (η₂ : relativeCocycles R ((X × ℂ) × ℂ) R (offSection (X × ℂ)) 2),
      (Submodule.Quotient.mk η₁ : relativeCohomology R (X × ℂ) R (offSection X) 2) =
          sectionClass R X ∧
        (Submodule.Quotient.mk η₂ :
          relativeCohomology R ((X × ℂ) × ℂ) R (offSection (X × ℂ)) 2) =
            sectionClass R (X × ℂ) ∧
        ∃ ζ ∈ relativeCochains R _ R (offDoubleFirst X) 3 ⊓
            relativeCochains R _ R (offSection (X × ℂ)) 3,
          η.1 - cochainCupAux (LinearMap.mul R R) 2 2 4
              (singularCochainMap R R 2 (doubleFst X) η₁.1) η₂.1 =
            singularCoboundary R ((X × ℂ) × ℂ) R 3 ζ := by
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (complexClass R)
  let η₁ := relativeCocycleMap R R 2 (⟨Prod.snd, continuous_snd⟩ : C(X × ℂ, ℂ))
    mapsTo_snd_offSection φ
  let η₂ := relativeCocycleMap R R 2 (⟨Prod.snd, continuous_snd⟩ : C((X × ℂ) × ℂ, ℂ))
    mapsTo_snd_offSection φ
  let φ₁ := relativeCocycleMap R R 2 (doubleFst X) mapsTo_doubleFst η₁
  refine ⟨η₁, η₂, ?_, ?_, ?_⟩
  · rw [← map_snd_complexClass (X := X), ← hφ]
    rfl
  · rw [← map_snd_complexClass (X := X × ℂ), ← hφ]
    rfl
  obtain ⟨χ, hχ, θ, hθ, hd⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo
    (isOpen_preimage_offDoubleFirst (X := X)) isOpen_preimage_offSection
    (cochainCup_mem_relativeCochains_inf (LinearMap.mul R R) φ₁.2.1 η₂.2.1)
    (cochainCup_mem_singularCocycles_of_mem_relativeCocycles (LinearMap.mul R R) φ₁.2 η₂.2)
  have e₁ : relativeCohomology.map R R 2 (doubleFstCoord X) mapsTo_doubleFstCoord
      (complexClass R) = Submodule.Quotient.mk φ₁ := by
    have h : (Submodule.Quotient.mk φ₁ :
        relativeCohomology R ((X × ℂ) × ℂ) R (offDoubleFirst X) 2) =
      relativeCohomology.map R R 2 (doubleFst X) mapsTo_doubleFst
        (relativeCohomology.map R R 2 (⟨Prod.snd, continuous_snd⟩ : C(X × ℂ, ℂ))
          mapsTo_snd_offSection (Submodule.Quotient.mk φ)) := rfl
    rw [h, ← hφ]
    rfl
  have e₂ : relativeCohomology.map R R 2 (⟨Prod.snd, continuous_snd⟩ : C((X × ℂ) × ℂ, ℂ))
      mapsTo_snd_offSection (complexClass R) = Submodule.Quotient.mk η₂ := by
    rw [← hφ]
    rfl
  have hcls : doubleClass R X = Submodule.Quotient.mk ⟨χ, hχ⟩ :=
    ((map_quadClass (isOpen_preimage_offDoubleFirst (X := X)) isOpen_preimage_offSection
      (doubleCoords X) mapsTo_doubleFstCoord (mapsTo_snd_offSection (X := X × ℂ))
      mapsTo_doubleCoords).trans (congrArg₂ (fun a b => triadCupProduct (LinearMap.mul R R)
        (isOpen_preimage_offDoubleFirst (X := X)) isOpen_preimage_offSection a b) e₁ e₂)).trans
      (triadCupProduct_mk (LinearMap.mul R R) _ _ φ₁ η₂ hχ hθ hd)
  rw [hcls] at h
  obtain ⟨e, he, hed⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff _ _).1 h)
  refine ⟨e + θ, add_mem ⟨relativeCochains_le_of_subset subset_union_left _ he,
    relativeCochains_le_of_subset subset_union_right _ he⟩ hθ, ?_⟩
  have hd' : singularCoboundary R ((X × ℂ) × ℂ) R 3 θ =
      χ - cochainCupAux (LinearMap.mul R R) 2 2 4
        (singularCochainMap R R 2 (doubleFst X) η₁.1) η₂.1 := hd
  rw [map_add, hd', hed]
  exact (sub_add_sub_cancel η.1 χ _).symm

/-- The part of `(X × ℂ) × ℂ` over the points off the zero section is a product. -/
def overOffSection : ↥(offSection X) × ℂ ≃ₜ ↥(doubleFst X ⁻¹' offSection X) where
  toFun p := ⟨(p.1.1, p.2), p.1.2⟩
  invFun p := (⟨p.1.1, p.2⟩, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The inclusion of the part over the points off the zero section, as a product map. -/
theorem subsetInclusion_comp_overOffSection :
    (subsetInclusion (doubleFst X ⁻¹' offSection X)).comp
        (overOffSection (X := X) : C(↥(offSection X) × ℂ, ↥(doubleFst X ⁻¹' offSection X))) =
      (subsetInclusion (offSection X)).prodMap (ContinuousMap.id ℂ) :=
  rfl

/-- The cone of the Thom isomorphism of `(X × ℂ) × ℂ` over `X × ℂ` is exact over the points off
the zero section. -/
theorem isExactAt_cone_offSection (η₂ : relativeCocycles R ((X × ℂ) × ℂ) R (offSection (X × ℂ)) 2)
    (h₂ : (Submodule.Quotient.mk η₂ :
      relativeCohomology R ((X × ℂ) × ℂ) R (offSection (X × ℂ)) 2) = sectionClass R (X × ℂ))
    (n : ℕ) :
    (CochainSystem.cone (thomHom (doubleFst X) η₂)).IsExactAt (offSection X) n := by
  refine isExactAt_thomHom_of_restrict _ ?_
  have hm : MapsTo ((subsetInclusion (offSection X)).prodMap (ContinuousMap.id ℂ))
      (offSection ↥(offSection X)) (offSection (X × ℂ)) := fun _ hp => hp
  refine isExactAt_thomHom_of_homeomorph (h := overOffSection)
    (η' := relativeCocycleMap R R 2 _ hm η₂) ?_ ?_ ?_ (isExactAt_cone_section _ ?_ n)
  · exact fun _ => rfl
  · rfl
  · exact LinearMap.congr_fun
      ((congrArg (singularCochainMap R R 2) subsetInclusion_comp_overOffSection.symm).trans
        (singularCochainMap_comp R R 2 _ _)) η₂.1
  · rw [← map_sectionClass (R := R) (subsetInclusion (offSection X)), ← h₂]
    exact (relativeCohomology.map_mk R R 2 _ _ _).symm

variable (η : relativeCocycles R ((X × ℂ) × ℂ) R (offDouble X) 4)
  {η₁ : relativeCocycles R (X × ℂ) R (offSection X) 2}
  {η₂ : relativeCocycles R ((X × ℂ) × ℂ) R (offSection (X × ℂ)) 2}
  (h₁ : (Submodule.Quotient.mk η₁ : relativeCohomology R (X × ℂ) R (offSection X) 2) =
    sectionClass R X)
  (h₂ : (Submodule.Quotient.mk η₂ : relativeCohomology R ((X × ℂ) × ℂ) R (offSection (X × ℂ)) 2) =
    sectionClass R (X × ℂ))
  {ζ : singularCochain ((X × ℂ) × ℂ) R 3}
  (hζ : ζ ∈ relativeCochains R _ R (offDoubleFirst X) 3 ⊓
    relativeCochains R _ R (offSection (X × ℂ)) 3)
  (hη : η.1 - cochainCupAux (LinearMap.mul R R) 2 2 4
      (singularCochainMap R R 2 (doubleFst X) η₁.1) η₂.1 =
    singularCoboundary R ((X × ℂ) × ℂ) R 3 ζ)

omit h₁ h₂ hζ hη in
/-- The product with a cochain vanishing on both parts vanishes on both parts. -/
theorem cochainCupAux_doubleProj_mem {n q N : ℕ} (a : singularCochain X R n)
    {z : singularCochain ((X × ℂ) × ℂ) R q}
    (hz : z ∈ relativeCochains R _ R (offDoubleFirst X) q ⊓
      relativeCochains R _ R (offSection (X × ℂ)) q) :
    cochainCupAux (LinearMap.mul R R) n q N (singularCochainMap R R n (doubleProj X) a) z ∈
      relativeCochains R _ R (offDoubleFirst X) N ⊓
        relativeCochains R _ R (offSection (X × ℂ)) N :=
  ⟨mem_relativeCochains_iff_isVanishingOn.2 <| by
      exact (mem_relativeCochains_iff_isVanishingOn.1 hz.1).cochainCupAux_right
        (LinearMap.mul R R) n N _,
    mem_relativeCochains_iff_isVanishingOn.2 <| by
      exact (mem_relativeCochains_iff_isVanishingOn.1 hz.2).cochainCupAux_right
        (LinearMap.mul R R) n N _⟩

omit h₁ h₂ hζ hη in
/-- The iterated product is the product with the product. -/
theorem cochainCupAux_double (n : ℕ) (a : singularCochain X R n) :
    cochainCupAux (LinearMap.mul R R) (n + 2) 2 (n + 4)
        (singularCochainMap R R (n + 2) (doubleFst X)
          (cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
            (singularCochainMap R R n (sectionFst X) a) η₁.1)) η₂.1 =
      cochainCupAux (LinearMap.mul R R) n 4 (n + 4) (singularCochainMap R R n (doubleProj X) a)
        (cochainCupAux (LinearMap.mul R R) 2 2 4
          (singularCochainMap R R 2 (doubleFst X) η₁.1) η₂.1) := by
  rw [singularCochainMap_cochainCupAux,
    show doubleProj X = (sectionFst X).comp (doubleFst X) from rfl, singularCochainMap_comp,
    LinearMap.comp_apply]
  exact funext fun s => cochainCup_assoc (LinearMap.mul R R) (LinearMap.mul R R)
    (LinearMap.mul R R) (LinearMap.mul R R) mul_assoc n 2 2 _ _ _ s

omit h₁ h₂ hζ hη in
/-- The coboundary of the product of a pulled back cocycle with a cochain. -/
theorem singularCoboundary_cochainCupAux_doubleProj {n : ℕ} {a : singularCochain X R n}
    (ha : singularCoboundary R X R n a = 0) (z : singularCochain ((X × ℂ) × ℂ) R 3) :
    singularCoboundary R ((X × ℂ) × ℂ) R (n + 3)
        ((-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n 3 (n + 3)
          (singularCochainMap R R n (doubleProj X) a) z) =
      cochainCupAux (LinearMap.mul R R) n 4 (n + 4) (singularCochainMap R R n (doubleProj X) a)
        (singularCoboundary R ((X × ℂ) × ℂ) R 3 z) := by
  rw [map_zsmul, singularCoboundary_cochainCupAux, ← singularCochainMap_singularCoboundary, ha,
    map_zero, map_zero, LinearMap.zero_apply, zero_add, neg_one_pow_smul_smul]

include h₁ h₂ hζ hη

/-- Injectivity of the double Thom isomorphism on cochains. -/
theorem exists_primitive_of_double {n : ℕ} {a : singularCochain X R n}
    (ha : singularCoboundary R X R n a = 0) {b : singularCochain ((X × ℂ) × ℂ) R (n + 3)}
    (hb : b ∈ relativeCochains R _ R (offDouble X) (n + 3))
    (h : cochainCupAux (LinearMap.mul R R) n 4 (n + 4)
      (singularCochainMap R R n (doubleProj X) a) η.1 =
        singularCoboundary R ((X × ℂ) × ℂ) R (n + 3) b) :
    ∃ y : (base R X).shift.M n,
      (show (base R X).shift.M (n + 1) from ⟨a, mem_relativeCochains_empty a⟩) -
          (base R X).shift.d n y ∈
        (base R X).shift.vanish univ (n + 1) := by
  set b' := b - (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n 3 (n + 3)
    (singularCochainMap R R n (doubleProj X) a) ζ with hb'
  set x := cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
    (singularCochainMap R R n (sectionFst X) a) η₁.1 with hx
  have hb'' : b' ∈ relativeCochains R _ R (offDoubleFirst X) (n + 3) ⊓
      relativeCochains R _ R (offSection (X × ℂ)) (n + 3) :=
    sub_mem ⟨relativeCochains_le_of_subset subset_union_left _ hb,
      relativeCochains_le_of_subset subset_union_right _ hb⟩
      (zsmul_mem (cochainCupAux_doubleProj_mem (N := n + 3) a hζ) _)
  have hdb : singularCoboundary R ((X × ℂ) × ℂ) R (n + 3) b' =
      cochainCupAux (LinearMap.mul R R) (n + 2) 2 (n + 4)
        (singularCochainMap R R (n + 2) (doubleFst X) x) η₂.1 := by
    rw [hb', hx, map_sub, singularCoboundary_cochainCupAux_doubleProj ha, ← h,
      cochainCupAux_double, ← map_sub, ← hη, sub_sub_cancel]
  have hxS : IsVanishingOn x (offSection X) :=
    (mem_relativeCochains_iff_isVanishingOn.1 η₁.2.1).cochainCupAux_right
      (LinearMap.mul R R) n (n + 2) _
  have hxd : singularCoboundary R (X × ℂ) R (n + 2) x = 0 := by
    rw [hx, singularCoboundary_cochainCupAux_of_cocycle _ η₁.2.2,
      ← singularCochainMap_singularCoboundary, ha, map_zero, map_zero, LinearMap.zero_apply]
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (thomHom (doubleFst X) η₂)).exists_primitive_vanish
    (n := n + 2) (isExactAt_cone_section η₂ h₂ (n + 3))
    (isExactAt_cone_offSection η₂ h₂ (n + 2))
    (x := (⟨x, mem_relativeCochains_empty x⟩, ⟨b', hb''.2⟩))
    ⟨mem_pairVanish_iff.2 hxS,
      mem_pairVanish_iff.2 (mem_relativeCochains_iff_isVanishingOn.1 hb''.1)⟩
    ⟨mem_pairVanish_univ_iff.2 hxd, mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hdb.symm)⟩
  exact CochainSystem.injective_of_isExactAt_cone (thomHom (sectionFst X) η₁)
    (isExactAt_cone_section η₁ h₁ (n + 1)) (U := univ)
    (a := (show (base R X).shift.M (n + 1) from ⟨a, mem_relativeCochains_empty a⟩))
    (b := ⟨y.1.1, mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.1)⟩)
    (mem_pairVanish_univ_iff.2 ha) (mem_pairVanish_univ_iff.2 (mem_pairVanish_univ_iff.1 hyd.1))

/-- Surjectivity of the double Thom isomorphism on cochains. -/
theorem exists_double_add {n : ℕ}
    (c : relativeCochains R ((X × ℂ) × ℂ) R (offDouble X) (n + 4))
    (hd : singularCoboundary R ((X × ℂ) × ℂ) R (n + 4) c.1 = 0) :
    ∃ a : singularCochain X R n, singularCoboundary R X R n a = 0 ∧
      ∃ e ∈ relativeCochains R ((X × ℂ) × ℂ) R (offDouble X) (n + 3),
        c.1 = cochainCupAux (LinearMap.mul R R) n 4 (n + 4)
          (singularCochainMap R R n (doubleProj X) a) η.1 +
          singularCoboundary R ((X × ℂ) × ℂ) R (n + 3) e := by
  have hc₁ : c.1 ∈ relativeCochains R _ R (offSection (X × ℂ)) (n + 4) :=
    relativeCochains_le_of_subset subset_union_right _ c.2
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (thomHom (doubleFst X) η₂)).exists_primitive_vanish
    (n := n + 3) (isExactAt_cone_section η₂ h₂ (n + 4))
    (isExactAt_cone_offSection η₂ h₂ (n + 3))
    (x := (0, ⟨c.1, hc₁⟩)) ⟨Submodule.zero_mem _, mem_pairVanish_iff.2
      (mem_relativeCochains_iff_isVanishingOn.1
        (relativeCochains_le_of_subset subset_union_left _ c.2))⟩
    ⟨mem_pairVanish_univ_iff.2
      (show singularCoboundary R (X × ℂ) R (n + 3) 0 = 0 from map_zero _),
      mem_pairVanish_univ_iff.2 (by
        change cochainCupAux (LinearMap.mul R R) (n + 3) 2 (n + 5)
            (singularCochainMap R R (n + 3) (doubleFst X) 0) η₂.1 -
          singularCoboundary R ((X × ℂ) × ℂ) R (n + 4) c.1 = 0
        rw [hd, map_zero, map_zero, LinearMap.zero_apply, sub_zero])⟩
  have hy₁ : singularCoboundary R (X × ℂ) R (n + 2) y.1.1 = 0 := by
    have h : (0 : singularCochain (X × ℂ) R (n + 3)) -
        singularCoboundary R (X × ℂ) R (n + 2) y.1.1 = 0 := mem_pairVanish_univ_iff.1 hyd.1
    rwa [zero_sub, neg_eq_zero] at h
  have hy₂ : c.1 = cochainCupAux (LinearMap.mul R R) (n + 2) 2 (n + 4)
      (singularCochainMap R R (n + 2) (doubleFst X) y.1.1) η₂.1 -
      singularCoboundary R ((X × ℂ) × ℂ) R (n + 3) y.2.1 :=
    sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hyd.2)
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone (thomHom (sectionFst X) η₁)
    (n := n + 1) (isExactAt_cone_section η₁ h₁ (n + 2)) (U := univ)
    (c := ⟨y.1.1, mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.1)⟩)
    (mem_pairVanish_univ_iff.2 hy₁)
  have ha' : singularCoboundary R X R n a.1 = 0 := mem_pairVanish_univ_iff.1 ha
  refine ⟨a.1, ha', ?_⟩
  have h' : y.1.1 = cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
      (singularCochainMap R R n (sectionFst X) a.1) η₁.1 +
      singularCoboundary R (X × ℂ) R (n + 1) e.1 := by
    have h0 : (show singularCochain (X × ℂ) R (n + 2) from y.1.1) -
        cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
          (singularCochainMap R R n (sectionFst X) a.1) η₁.1 -
        singularCoboundary R (X × ℂ) R (n + 1) e.1 = 0 := mem_pairVanish_univ_iff.1 he
    rwa [sub_sub, sub_eq_zero] at h0
  set θ := cochainCupAux (LinearMap.mul R R) (n + 1) 2 (n + 3)
      (singularCochainMap R R (n + 1) (doubleFst X) e.1) η₂.1 - y.2.1 -
    (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n 3 (n + 3)
      (singularCochainMap R R n (doubleProj X) a.1) ζ with hθdef
  have hθ : θ ∈ relativeCochains R _ R (offDoubleFirst X) (n + 3) ⊓
      relativeCochains R _ R (offSection (X × ℂ)) (n + 3) := by
    refine sub_mem (sub_mem ⟨?_, ?_⟩ ⟨?_, y.2.2⟩)
      (zsmul_mem (cochainCupAux_doubleProj_mem a.1 hζ) _)
    · exact mem_relativeCochains_iff_isVanishingOn.2
        (((mem_relativeCochains_iff_isVanishingOn.1 e.2).singularCochainMap R
          (doubleFst X)).cochainCupAux_left (LinearMap.mul R R) 2 (n + 3) _)
    · exact mem_relativeCochains_iff_isVanishingOn.2
        ((mem_relativeCochains_iff_isVanishingOn.1 η₂.2.1).cochainCupAux_right
          (LinearMap.mul R R) (n + 1) (n + 3) _)
    · exact mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.2)
  have hcd : c.1 - cochainCupAux (LinearMap.mul R R) n 4 (n + 4)
      (singularCochainMap R R n (doubleProj X) a.1) η.1 =
        singularCoboundary R ((X × ℂ) × ℂ) R (n + 3) θ := by
    rw [hθdef, map_sub, map_sub, singularCoboundary_cochainCupAux_doubleProj ha',
      singularCoboundary_cochainCupAux_of_cocycle _ η₂.2.2,
      ← singularCochainMap_singularCoboundary, ← hη, map_sub, ← cochainCupAux_double,
      hy₂, h', map_add, map_add, LinearMap.add_apply]
    abel
  obtain ⟨e', he', h₃⟩ := mem_relativeCoboundaries_succ_iff.1
    (mem_relativeCoboundaries_union_of_coboundaryTo isOpen_preimage_offDoubleFirst
      isOpen_preimage_offSection
      (sub_mem c.2 (mem_relativeCochains_iff_isVanishingOn.2
        ((mem_relativeCochains_iff_isVanishingOn.1 η.2.1).cochainCupAux_right
          (LinearMap.mul R R) n (n + 4) _))) hθ hcd.symm)
  exact ⟨e', he', (add_comm _ _).trans (eq_sub_iff_add_eq.1 h₃) |>.symm⟩

omit h₁ hζ hη in
/-- A cocycle of the pair is, up to a coboundary, a product with a cocycle of the first part. -/
theorem exists_cone_double {m : ℕ}
    (c : relativeCochains R ((X × ℂ) × ℂ) R (offDouble X) (m + 1))
    (hd : singularCoboundary R ((X × ℂ) × ℂ) R (m + 1) c.1 = 0) :
    ∃ (y₁ : (base R (X × ℂ)).shift.M m) (y₂ : relativeCochains R _ R (offSection (X × ℂ)) m),
      y₁ ∈ (base R (X × ℂ)).shift.vanish (offSection X) m ∧
        -y₂.1 ∈ relativeCochains R _ R (offDoubleFirst X) m ⊓
          relativeCochains R _ R (offSection (X × ℂ)) m ∧
        (base R (X × ℂ)).shift.d m y₁ ∈ (base R (X × ℂ)).shift.vanish univ (m + 1) ∧
        c.1 = ((thomHom (doubleFst X) η₂).app m y₁).1 -
          singularCoboundary R ((X × ℂ) × ℂ) R m y₂.1 := by
  have hc₁ : c.1 ∈ relativeCochains R _ R (offSection (X × ℂ)) (m + 1) :=
    relativeCochains_le_of_subset subset_union_right _ c.2
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (thomHom (doubleFst X) η₂)).exists_primitive_vanish
    (n := m) (isExactAt_cone_section η₂ h₂ (m + 1)) (isExactAt_cone_offSection η₂ h₂ m)
    (x := (0, ⟨c.1, hc₁⟩)) ⟨Submodule.zero_mem _, mem_pairVanish_iff.2
      (mem_relativeCochains_iff_isVanishingOn.1
        (relativeCochains_le_of_subset subset_union_left _ c.2))⟩
    ⟨by
      change (base R (X × ℂ)).shift.d (m + 1) 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _, mem_pairVanish_univ_iff.2 (by
        change cochainCupAux (LinearMap.mul R R) m 2 (m + 2)
            (singularCochainMap R R m (doubleFst X) 0) η₂.1 -
          singularCoboundary R ((X × ℂ) × ℂ) R (m + 1) c.1 = 0
        rw [hd, map_zero, map_zero, LinearMap.zero_apply, sub_zero])⟩
  refine ⟨y.1, y.2, hy.1,
    neg_mem ⟨mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.2), y.2.2⟩, ?_,
    sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hyd.2)⟩
  have h : (0 : (base R (X × ℂ)).shift.M (m + 1)) - (base R (X × ℂ)).shift.d m y.1 ∈
      (base R (X × ℂ)).shift.vanish univ (m + 1) := hyd.1
  rwa [zero_sub, Submodule.neg_mem_iff] at h

omit h₁ h₂ hζ hη in
/-- A cocycle of degree at most three of the pair is a coboundary. -/
theorem exists_primitive_double : ∀ {m : ℕ}, m ≤ 2 →
    ∀ c : relativeCochains R ((X × ℂ) × ℂ) R (offDouble X) (m + 1),
    singularCoboundary R ((X × ℂ) × ℂ) R (m + 1) c.1 = 0 →
      c.1 ∈ relativeCoboundaries R ((X × ℂ) × ℂ) R (offDouble X) (m + 1) := by
  obtain ⟨η₁, h₁⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R X)
  obtain ⟨η₂, h₂⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R (X × ℂ))
  intro m hm c hd
  obtain ⟨y₁, y₂, hv, hy2, hyd, hc⟩ := exists_cone_double h₂ c hd
  suffices h : ∃ θ ∈ relativeCochains R _ R (offDoubleFirst X) m ⊓
      relativeCochains R _ R (offSection (X × ℂ)) m,
      singularCoboundary R ((X × ℂ) × ℂ) R m θ = c.1 by
    obtain ⟨θ, hθ, hθd⟩ := h
    exact mem_relativeCoboundaries_union_of_coboundaryTo isOpen_preimage_offDoubleFirst
      isOpen_preimage_offSection c.2 hθ hθd
  rcases m with _ | _ | _ | m
  · exact ⟨_, hy2, by rw [hc, map_neg]; exact (zero_sub _).symm⟩
  · have h0 := mem_pairVanish_univ_iff.1 (CochainSystem.isExactAt_zero_of_isExactAt_cone
      (thomHom (sectionFst X) η₁) (isExactAt_cone_section η₁ h₁ 0) (U := univ)
      ⟨y₁.1, mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hv)⟩
      (mem_pairVanish_univ_iff.2 (mem_pairVanish_univ_iff.1 hyd)))
    refine ⟨_, hy2, ?_⟩
    rw [hc, map_neg]
    change _ = cochainCupAux (LinearMap.mul R R) 0 2 2
      (singularCochainMap R R 0 (doubleFst X) y₁.1) η₂.1 - _
    rw [h0, map_zero, map_zero, LinearMap.zero_apply, zero_sub]
  · obtain ⟨a, e, -, he⟩ := CochainSystem.surjective_of_isExactAt_cone
      (thomHom (sectionFst X) η₁) (n := 0) (isExactAt_cone_section η₁ h₁ 1) (U := univ)
      (c := ⟨y₁.1, mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hv)⟩)
      (mem_pairVanish_univ_iff.2 (mem_pairVanish_univ_iff.1 hyd))
    have h' : (y₁.1 : singularCochain (X × ℂ) R 1) = singularCoboundary R (X × ℂ) R 0 e.1 := by
      have h0 : (y₁.1 : singularCochain (X × ℂ) R 1) - 0 -
          singularCoboundary R (X × ℂ) R 0 e.1 = 0 := mem_pairVanish_univ_iff.1 he
      rwa [sub_zero, sub_eq_zero] at h0
    refine ⟨cochainCupAux (LinearMap.mul R R) 0 2 2
      (singularCochainMap R R 0 (doubleFst X) e.1) η₂.1 + -y₂.1, add_mem ⟨?_, ?_⟩ hy2, ?_⟩
    · exact mem_relativeCochains_iff_isVanishingOn.2
        (((mem_relativeCochains_iff_isVanishingOn.1 e.2).singularCochainMap R
          (doubleFst X)).cochainCupAux_left (LinearMap.mul R R) 2 2 _)
    · exact mem_relativeCochains_iff_isVanishingOn.2
        ((mem_relativeCochains_iff_isVanishingOn.1 η₂.2.1).cochainCupAux_right
          (LinearMap.mul R R) 0 2 _)
    · rw [map_add, map_neg, singularCoboundary_cochainCupAux_of_cocycle _ η₂.2.2,
        ← singularCochainMap_singularCoboundary, ← h', hc, sub_eq_add_neg]
      rfl
  · omega

omit h₁ h₂ hζ hη in
/-- **The Thom isomorphism of the trivial bundle with fibre `ℂ × ℂ`.** -/
theorem isExactAt_cone_double
    (hcl : (Submodule.Quotient.mk η : relativeCohomology R ((X × ℂ) × ℂ) R (offDouble X) 4) =
      doubleClass R X) (n : ℕ) :
    (CochainSystem.cone (quadHom (doubleProj X) η)).IsExactAt univ n := by
  obtain ⟨η₁, η₂, h₁, h₂, ζ, hζ, hη⟩ := exists_sub_doubleProduct η hcl
  refine CochainSystem.isExactAt_cone _ univ ?_ ?_ ?_ ?_ n
  · intro b hb
    obtain ⟨θ, hθ⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R (X × ℂ))
    exact mem_pairVanish_univ_iff.2 (mem_pairVanish_univ_iff.1
      (CochainSystem.isExactAt_zero_of_isExactAt_cone (thomHom (doubleFst X) θ)
        (isExactAt_cone_section θ hθ 0) (U := univ)
        ⟨b.1, relativeCochains_le_of_subset subset_union_right _ b.2⟩
        (mem_pairVanish_univ_iff.2 (mem_pairVanish_univ_iff.1 hb))))
  · intro a b _ _
    exact trivial
  · intro m a b ha hb
    match m with
    | 0 => exact ⟨0, trivial⟩
    | 1 => exact ⟨0, trivial⟩
    | k + 2 =>
      exact exists_primitive_of_double η h₁ h₂ hζ hη (mem_pairVanish_univ_iff.1 ha) b.2
        (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hb))
  · intro m c hc
    have low : m ≤ 2 → ∃ e ∈ relativeCochains R _ R (offDouble X) m,
        singularCoboundary R ((X × ℂ) × ℂ) R m e = c.1 := fun hm =>
      mem_relativeCoboundaries_succ_iff.1
        (exists_primitive_double hm c (mem_pairVanish_univ_iff.1 hc))
    match m with
    | 0 =>
      obtain ⟨e, he, hed⟩ := low (by omega)
      exact ⟨0, ⟨e, he⟩, Submodule.zero_mem _, mem_pairVanish_univ_iff.2
        (show c.1 - 0 - _ = 0 by rw [sub_zero]; exact sub_eq_zero.2 hed.symm)⟩
    | 1 =>
      obtain ⟨e, he, hed⟩ := low (by omega)
      exact ⟨0, ⟨e, he⟩, Submodule.zero_mem _, mem_pairVanish_univ_iff.2
        (show c.1 - 0 - _ = 0 by rw [sub_zero]; exact sub_eq_zero.2 hed.symm)⟩
    | 2 =>
      obtain ⟨e, he, hed⟩ := low (by omega)
      exact ⟨0, ⟨e, he⟩, Submodule.zero_mem _, mem_pairVanish_univ_iff.2
        (show c.1 - 0 - _ = 0 by rw [sub_zero]; exact sub_eq_zero.2 hed.symm)⟩
    | k + 3 =>
      obtain ⟨a, ha, e, he, h⟩ :=
        exists_double_add η h₁ h₂ hζ hη c (mem_pairVanish_univ_iff.1 hc)
      exact ⟨⟨a, mem_relativeCochains_empty a⟩, ⟨e, he⟩, mem_pairVanish_univ_iff.2 ha,
        mem_pairVanish_univ_iff.2 (show c.1 - _ - _ = 0 by
          rw [sub_sub]; exact sub_eq_zero.2 h)⟩

end FurtherProofs.DInvariant.OpenCochains
