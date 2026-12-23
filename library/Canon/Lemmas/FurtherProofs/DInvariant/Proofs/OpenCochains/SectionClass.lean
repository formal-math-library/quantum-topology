import Canon.Lemmas.OpenCochains.Plane
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.BundleHomeomorph
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.EuclideanGenerator

/-!
# The class of the zero section of a trivial complex line bundle

On `X × ℂ` the class of the zero section is the cross product of the step classes of the real and
of the imaginary part.  Product with a representative is the Thom isomorphism
`H^n(X) ≅ H^(n + 2)(X × ℂ, X × ℂ^×)`, the class restricts to the same class `complexClass` on
every fibre, and it is the only class that does.  The class `complexClass` does not change under
multiplication by a non-zero scalar, and it is the opposite of the canonical generator `e_2` of
`H^2(ℝ^2, ℝ^2 ∖ 0)`.

## Main results

* `FurtherProofs.DInvariant.OpenCochains.isExactAt_cone_section`,
  `FurtherProofs.DInvariant.OpenCochains.eq_of_forall_fibre`.
* `FurtherProofs.DInvariant.OpenCochains.map_mul_complexClass`,
  `FurtherProofs.DInvariant.OpenCochains.complexClass_eq_neg_euclideanGenerator`. -/

open CategoryTheory Simplicial Opposite AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology Set

namespace FurtherProofs.DInvariant.OpenCochains

open _root_.OpenCochains

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

/-- The points of `X × ℂ` off the zero section. -/
def offSection : Set (X × ℂ) := {p | p.2 ≠ 0}

/-- The coordinates of `X × ℂ`, real and imaginary part. -/
def planeHomeo : X × ℂ ≃ₜ (X × ℝ) × ℝ where
  toFun p := ((p.1, p.2.re), p.2.im)
  invFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_fst.fst.prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd))

variable {X} in
/-- The coordinates send the points off the zero section to the points off the zero section. -/
theorem preimage_planeHomeo : planeHomeo X ⁻¹' offPlane X = offSection X := by
  ext p
  change ¬p.2.re = 0 ∨ ¬p.2.im = 0 ↔ ¬p.2 = 0
  rw [← not_and_or, Complex.ext_iff]
  simp

variable {X} in
/-- The coordinates as a map of pairs. -/
theorem mapsTo_planeHomeo :
    MapsTo (planeHomeo X : C(X × ℂ, (X × ℝ) × ℝ)) (offSection X) (offPlane X) := fun p hp => by
  rw [← preimage_planeHomeo] at hp
  exact hp

omit [TopologicalSpace X] in
/-- The second coordinate has no zero off its zero level. -/
theorem snd_ne_zero_of_mem_offZero : ∀ p ∈ offZero X, p.2 ≠ 0 := fun _ hp => hp

/-- The cross product of the step classes of the two real coordinates. -/
noncomputable def planeClass : relativeCohomology R ((X × ℝ) × ℝ) R (offPlane X) (1 + 1) :=
  relativeCohomology.crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_offZero _)
    (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
    (relativeCohomology.stepClass R continuous_snd (snd_ne_zero_of_mem_offZero X))
    (relativeCohomology.stepClass R continuous_id id_ne_zero_of_mem_compl_zero)

/-- The class of the zero section of `X × ℂ`. -/
noncomputable def sectionClass : relativeCohomology R (X × ℂ) R (offSection X) 2 :=
  relativeCohomology.map R R 2 (planeHomeo X : C(X × ℂ, (X × ℝ) × ℝ)) mapsTo_planeHomeo
    (planeClass R X)

variable {X}

/-- The inclusion of a fibre of `X × ℂ`. -/
def fibreInclusion (x : X) : C(ℂ, X × ℂ) := ⟨fun z => (x, z), by fun_prop⟩

/-- The inclusion of a fibre respects the points off the zero section. -/
theorem mapsTo_fibreInclusion (x : X) :
    MapsTo (fibreInclusion x) ({0}ᶜ : Set ℂ) (offSection X) := fun _ hz => hz

/-- The class of the origin in `ℂ`. -/
noncomputable def complexClass : relativeCohomology R ℂ R ({0}ᶜ : Set ℂ) 2 :=
  relativeCohomology.map R R 2 (fibreInclusion ()) (mapsTo_fibreInclusion ())
    (sectionClass R Unit)

variable {R}

/-- A representative of the plane class differs from the product of the step cocycles by the
coboundary of a cochain vanishing on both parts. -/
theorem exists_sub_planeProduct (η : relativeCocycles R ((X × ℝ) × ℝ) R (offPlane X) 2)
    (h : (Submodule.Quotient.mk η : relativeCohomology R ((X × ℝ) × ℝ) R (offPlane X) 2) =
      planeClass R X) :
    ∃ ζ ∈ relativeCochains R _ R (offFirst X) 1 ⊓ relativeCochains R _ R (offZero (X × ℝ)) 1,
      η.1 - planeProduct R X = singularCoboundary R ((X × ℝ) × ℝ) R 1 ζ := by
  have hc₁ : Continuous ((Prod.snd : X × ℝ → ℝ) ∘ (Prod.fst : (X × ℝ) × ℝ → X × ℝ)) :=
    continuous_snd.comp continuous_fst
  have hS : ∀ p ∈ (Prod.fst ⁻¹' offZero X : Set ((X × ℝ) × ℝ)), (Prod.snd ∘ Prod.fst) p ≠ 0 :=
    fun _ hp => hp
  have hc₂ : Continuous (id ∘ (Prod.snd : (X × ℝ) × ℝ → ℝ)) := continuous_id.comp continuous_snd
  have hT : ∀ p ∈ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set ((X × ℝ) × ℝ)), (id ∘ Prod.snd) p ≠ 0 :=
    fun _ hp => hp
  let φ : relativeCocycles R ((X × ℝ) × ℝ) R (Prod.fst ⁻¹' offZero X) 1 :=
    ⟨_, singularCoboundary_stepCochain_mem R hc₁ hS⟩
  let ψ : relativeCocycles R ((X × ℝ) × ℝ) R (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) 1 :=
    ⟨_, singularCoboundary_stepCochain_mem R hc₂ hT⟩
  have hprod : planeProduct R X = cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1 := by
    change cochainCupAux _ 1 1 2 (singularCochainMap R R 1 (lineProj (X × ℝ))
      (singularCoboundary R _ R 0 (lineStep R X))) _ = _
    rw [singularCochainMap_singularCoboundary, lineStep, singularCochainMap_stepCochain]
    rfl
  obtain ⟨χ, hχ, θ, hθ, hd⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo
    (isOpen_preimage_offFirst (X := X)) isOpen_preimage_offZero_prod
    (cochainCup_mem_relativeCochains_inf (LinearMap.mul R R) φ.2.1 ψ.2.1)
    (cochainCup_mem_singularCocycles_of_mem_relativeCocycles (LinearMap.mul R R) φ.2 ψ.2)
  have hcls : planeClass R X = Submodule.Quotient.mk ⟨χ, hχ⟩ := by
    rw [planeClass, relativeCohomology.crossProduct_stepClass R _ _ _ _ _ _ hc₁ hS hc₂ hT]
    exact triadCupProduct_mk (LinearMap.mul R R) _ _ φ ψ hχ hθ hd
  rw [hcls] at h
  obtain ⟨e, he, hed⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff _ _).1 h)
  refine ⟨e + θ, add_mem ⟨relativeCochains_le_of_subset subset_union_left _ he,
    relativeCochains_le_of_subset subset_union_right _ he⟩ hθ, ?_⟩
  have hd' : singularCoboundary R ((X × ℝ) × ℝ) R 1 θ =
      χ - cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1 := hd
  rw [map_add, hd', hed, hprod]
  exact (sub_add_sub_cancel η.1 χ _).symm

variable {X' : Type} [TopologicalSpace X']

/-- A map of the base respects the points off the zero section. -/
theorem mapsTo_prodMap_offSection (g : C(X', X)) :
    MapsTo (ContinuousMap.prodMap g (ContinuousMap.id ℂ)) (offSection X') (offSection X) :=
  fun _ hp => hp

/-- A map of the base respects the complement of the zero level. -/
theorem mapsTo_prodMap_offZero (g : C(X', X)) :
    MapsTo (ContinuousMap.prodMap g (ContinuousMap.id ℝ)) (offZero X') (offZero X) :=
  fun _ hp => hp

/-- A map of the base respects the complement of the zero section. -/
theorem mapsTo_prodMap_offPlane (g : C(X', X)) :
    MapsTo (ContinuousMap.prodMap (ContinuousMap.prodMap g (ContinuousMap.id ℝ))
      (ContinuousMap.id ℝ)) (offPlane X') (offPlane X) :=
  fun _ hp => hp

/-- The plane class is natural in the base. -/
theorem map_planeClass (g : C(X', X)) :
    relativeCohomology.map R R 2
        (ContinuousMap.prodMap (ContinuousMap.prodMap g (ContinuousMap.id ℝ))
          (ContinuousMap.id ℝ)) (mapsTo_prodMap_offPlane g) (planeClass R X) = planeClass R X' := by
  refine (relativeCohomology.map_crossProduct R _ _
    (isOpen_preimage_fst_of_isOpen isOpen_offZero _)
    (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
    (ContinuousMap.prodMap g (ContinuousMap.id ℝ)) (ContinuousMap.id ℝ) (mapsTo_prodMap_offZero g)
    (mapsTo_id _) _ _).trans ?_
  rw [relativeCohomology.map_stepClass R (ContinuousMap.prodMap g (ContinuousMap.id ℝ))
      (mapsTo_prodMap_offZero g) continuous_snd (snd_ne_zero_of_mem_offZero X)
      (continuous_snd.comp (ContinuousMap.prodMap g (ContinuousMap.id ℝ)).continuous)
      (fun p hp => snd_ne_zero_of_mem_offZero X' p hp),
    relativeCohomology.map_stepClass R (ContinuousMap.id ℝ) (mapsTo_id _) continuous_id
      id_ne_zero_of_mem_compl_zero (continuous_id.comp (ContinuousMap.id ℝ).continuous)
      (fun p hp => id_ne_zero_of_mem_compl_zero p hp)]
  rfl

/-- The class of the zero section is natural in the base. -/
theorem map_sectionClass (g : C(X', X)) :
    relativeCohomology.map R R 2 (ContinuousMap.prodMap g (ContinuousMap.id ℂ))
        (mapsTo_prodMap_offSection g) (sectionClass R X) = sectionClass R X' := by
  have h : MapsTo ((planeHomeo X : C(X × ℂ, (X × ℝ) × ℝ)).comp
      (ContinuousMap.prodMap g (ContinuousMap.id ℂ))) (offSection X') (offPlane X) :=
    mapsTo_planeHomeo.comp (mapsTo_prodMap_offSection g)
  have h' : MapsTo ((ContinuousMap.prodMap (ContinuousMap.prodMap g (ContinuousMap.id ℝ))
      (ContinuousMap.id ℝ)).comp (planeHomeo X' : C(X' × ℂ, (X' × ℝ) × ℝ)))
      (offSection X') (offPlane X) :=
    (mapsTo_prodMap_offPlane g).comp mapsTo_planeHomeo
  rw [sectionClass, relativeCohomology.map_map R R 2 _ _ _ _ _ h, sectionClass, ← map_planeClass g,
    relativeCohomology.map_map R R 2 _ _ _ _ _ h']
  rfl

/-- The class of the zero section restricts to the class of the origin on each fibre. -/
theorem map_fibreInclusion_sectionClass (x : X) :
    relativeCohomology.map R R 2 (fibreInclusion x) (mapsTo_fibreInclusion x) (sectionClass R X) =
      complexClass R := by
  rw [complexClass, ← map_sectionClass (R := R) (ContinuousMap.const Unit x),
    relativeCohomology.map_map R R 2 (ContinuousMap.prodMap (ContinuousMap.const Unit x)
      (ContinuousMap.id ℂ)) (fibreInclusion ()) (mapsTo_prodMap_offSection _)
      (mapsTo_fibreInclusion ()) _ (fun _ hz => hz)]
  rfl

/-- The product with a constant cochain of degree `0` is a multiple. -/
theorem cochainCupAux_one_const {Y : Type} [TopologicalSpace Y] {q : ℕ} (r : R)
    (ψ : singularCochain Y R q) (s) :
    cochainCupAux (LinearMap.mul R R) 0 q q
      (fun _ => r : singularCochain Y R 0) ψ s = r * ψ s := by
  rw [cochainCupAux_apply, map_backFace_self _ q q rfl s]
  rfl

/-- **The Thom isomorphism of the trivial line bundle.** -/
theorem isExactAt_cone_section (η : relativeCocycles R (X × ℂ) R (offSection X) 2)
    (h : (Submodule.Quotient.mk η : relativeCohomology R (X × ℂ) R (offSection X) 2) =
      sectionClass R X) (n : ℕ) :
    (CochainSystem.cone (thomHom (⟨Prod.fst, continuous_fst⟩ : C(X × ℂ, X)) η)).IsExactAt univ
      n := by
  have hm : MapsTo ((planeHomeo X).symm : C((X × ℝ) × ℝ, X × ℂ)) (offPlane X) (offSection X) :=
    fun p hp => by
      rw [← preimage_planeHomeo, mem_preimage]
      change planeHomeo X ((planeHomeo X).symm p) ∈ _
      rwa [Homeomorph.apply_symm_apply]
  let η' := relativeCocycleMap R R 2 _ hm η
  have h' : (Submodule.Quotient.mk η' : relativeCohomology R ((X × ℝ) × ℝ) R (offPlane X) 2) =
      planeClass R X := by
    rw [← relativeCohomology.map_mk, h, sectionClass,
      relativeCohomology.map_map_of_comp_eq_id R R 2 _ _ _ _
        (ContinuousMap.ext (planeHomeo X).apply_symm_apply)]
  obtain ⟨ζ, hζ, hd⟩ := exists_sub_planeProduct η' h'
  exact isExactAt_thomHom_of_homeomorph (h := (planeHomeo X).symm) (f' := planeProj X)
    (η' := η') (fun _ => rfl) (Set.ext fun p => by
      rw [mem_preimage, ← preimage_planeHomeo, mem_preimage, Homeomorph.apply_symm_apply]) rfl
    (isExactAt_cone_plane η' hζ hd n)

omit [CommRing R] in
/-- The second projection respects the points off the zero section. -/
theorem mapsTo_snd_offSection :
    MapsTo (⟨Prod.snd, continuous_snd⟩ : C(X × ℂ, ℂ)) (offSection X) ({0}ᶜ : Set ℂ) :=
  fun _ hp => hp

/-- A multiple of the class of the origin is zero only for the zero scalar. -/
theorem eq_zero_of_smul_complexClass {r : R} (h : r • complexClass R = 0) : r = 0 := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R Unit)
  have hu : r • sectionClass R Unit = 0 := by
    have e : (fibreInclusion ()).comp
        (⟨Prod.snd, continuous_snd⟩ : C(Unit × ℂ, ℂ)) = ContinuousMap.id (Unit × ℂ) :=
      ContinuousMap.ext fun p => rfl
    rw [← relativeCohomology.map_map_of_comp_eq_id R R 2 (fibreInclusion ())
      (⟨Prod.snd, continuous_snd⟩ : C(Unit × ℂ, ℂ)) (mapsTo_fibreInclusion ())
      mapsTo_snd_offSection e
      (sectionClass R Unit), ← map_smul, ← complexClass, h, map_zero]
  rw [← hη, ← Submodule.Quotient.mk_smul, relativeCohomology.mk_eq_zero_iff] at hu
  obtain ⟨b, hb, hbd⟩ := mem_relativeCoboundaries_succ_iff.1 hu
  have hconst : singularCoboundary R Unit R 0 (fun _ => r) = 0 := by
    funext σ
    rw [singularCoboundary_zero_apply]
    exact sub_self r
  obtain ⟨y, hy⟩ := CochainSystem.injective_of_isExactAt_cone
    (thomHom (⟨Prod.fst, continuous_fst⟩ : C(Unit × ℂ, Unit)) η)
    (isExactAt_cone_section η hη 1) (n := 0)
    (a := (⟨fun _ => r, mem_relativeCochains_empty _⟩ :
      relativeCochains R Unit R (∅ : Set Unit) 0)) (b := ⟨b, hb⟩)
    (U := univ)
    (mem_pairVanish_univ_iff.2 hconst) (mem_pairVanish_univ_iff.2 (sub_eq_zero.2 (by
      change cochainCupAux (LinearMap.mul R R) 0 2 2
          (singularCochainMap R R 0 (⟨Prod.fst, continuous_fst⟩ : C(Unit × ℂ, Unit)) fun _ => r)
          η.1 = singularCoboundary R (Unit × ℂ) R 1 b
      rw [hbd]
      exact funext fun s => cochainCupAux_one_const r _ s)))
  have h0 : (fun _ => r : singularCochain Unit R 0) - 0 = 0 := mem_pairVanish_univ_iff.1 hy
  rw [sub_zero] at h0
  exact congrFun h0 (SingularSimplex.vertexAt ())

/-- A class of `(X × ℂ, X × ℂ^×)` of degree `2` is zero when it is zero on every fibre. -/
theorem eq_zero_of_forall_fibre (c : relativeCohomology R (X × ℂ) R (offSection X) 2)
    (h : ∀ x, relativeCohomology.map R R 2 (fibreInclusion x) (mapsTo_fibreInclusion x) c = 0) :
    c = 0 := by
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R X)
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone
    (thomHom (⟨Prod.fst, continuous_fst⟩ : C(X × ℂ, X)) η) (n := 1)
    (isExactAt_cone_section η hη 2) (c := ⟨χ.1, χ.2.1⟩) (mem_pairVanish_univ_iff.2 χ.2.2)
  have hχ : χ.1 = cochainCupAux (LinearMap.mul R R) 0 2 2
      (singularCochainMap R R 0 (⟨Prod.fst, continuous_fst⟩ : C(X × ℂ, X)) a.1) η.1 +
        singularCoboundary R (X × ℂ) R 1 e.1 := by
    have h := mem_pairVanish_univ_iff.1 he
    change χ.1 - _ - _ = 0 at h
    rwa [sub_sub, sub_eq_zero] at h
  have ha0 : a.1 = 0 := by
    funext v
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
    refine eq_zero_of_smul_complexClass (R := R) ?_
    rw [← map_fibreInclusion_sectionClass x, ← hη, ← map_smul, ← h x, ← Submodule.Quotient.mk_smul,
      relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff]
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨-singularCochainMap R R 1 (fibreInclusion x) e.1, neg_mem
        (singularCochainMap_mem_relativeCochains_of_mapsTo R R 1 _ (mapsTo_fibreInclusion x) e.2),
        ?_⟩
    change _ = singularCochainMap R R 2 (fibreInclusion x)
        ((a.1 (SingularSimplex.vertexAt x) : R) • η.1) -
      singularCochainMap R R 2 (fibreInclusion x) χ.1
    have hc : singularCochainMap R R 0 (fibreInclusion x)
        (singularCochainMap R R 0 (⟨Prod.fst, continuous_fst⟩ : C(X × ℂ, X)) a.1) =
          fun _ => a.1 (SingularSimplex.vertexAt x) :=
      by
        rw [show a.1 = functionCochain R fun y => a.1 (SingularSimplex.vertexAt y) from
          funext fun v => by
            obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt v
            rw [functionCochain_vertexAt], singularCochainMap_functionCochain,
          singularCochainMap_functionCochain, functionCochain_vertexAt]
        rfl
    rw [hχ, map_add, map_smul, singularCochainMap_cochainCupAux, hc,
      singularCochainMap_singularCoboundary, map_neg,
      show cochainCupAux (LinearMap.mul R R) 0 2 2 (fun _ => a.1 (SingularSimplex.vertexAt x))
        (singularCochainMap R R 2 (fibreInclusion x) η.1) =
          a.1 (SingularSimplex.vertexAt x) • singularCochainMap R R 2 (fibreInclusion x) η.1 from
        funext fun s => cochainCupAux_one_const _ _ s]
    abel
  rw [relativeCohomology.mk_eq_zero_iff]
  refine mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, ?_⟩
  rw [hχ, ha0, map_zero, map_zero, LinearMap.zero_apply, zero_add]

/-- A class is determined by its restrictions to the fibres. -/
theorem eq_of_forall_fibre (c d : relativeCohomology R (X × ℂ) R (offSection X) 2)
    (h : ∀ x, relativeCohomology.map R R 2 (fibreInclusion x) (mapsTo_fibreInclusion x) c =
      relativeCohomology.map R R 2 (fibreInclusion x) (mapsTo_fibreInclusion x) d) : c = d :=
  sub_eq_zero.1 (eq_zero_of_forall_fibre _ fun x => by rw [map_sub, h x, sub_self])

variable (R)

/-- Multiplication by a scalar. -/
def scalarMap (g : ℂ) : C(ℂ, ℂ) := ⟨fun z => g * z, by fun_prop⟩

/-- Multiplication by a non-zero scalar respects the punctured plane. -/
theorem mapsTo_scalarMap {g : ℂ} (hg : g ≠ 0) :
    MapsTo (scalarMap g) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := fun _ hz => mul_ne_zero hg hz

/-- The class of the origin is invariant under non-zero scalars. -/
theorem map_mul_complexClass {g : ℂ} (hg : g ≠ 0) :
    relativeCohomology.map R R 2 (scalarMap g) (mapsTo_scalarMap hg) (complexClass R) =
      complexClass R := by
  refine (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R R 2
    (g := ContinuousMap.id ℂ) (mapsTo_scalarMap hg) (Set.mapsTo_id _)
    ⟨fun q => Complex.exp ((1 - ((q.1 : ℝ) : ℂ)) * Complex.log g) * q.2, by fun_prop⟩
    (fun z => by simp [scalarMap, Complex.exp_log hg]) (fun z => by simp)
    (fun _ _ hz => mul_ne_zero (Complex.exp_ne_zero _) hz)) _).trans ?_
  exact LinearMap.congr_fun
    (relativeCohomology.map_id R R ({0}ᶜ : Set ℂ) 2 (Set.mapsTo_id _)) _

/-- The real and imaginary parts of a complex number. -/
noncomputable def complexCoords : C(ℂ, Fin 2 → ℝ) := ⟨fun z => ![z.re, z.im], by fun_prop⟩

/-- The real and imaginary parts respect the punctured planes. -/
theorem mapsTo_complexCoords :
    MapsTo complexCoords ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 2 → ℝ)) := fun _ hz h =>
  hz (Complex.ext (congrFun h 0) (congrFun h 1))

/-- The class of the origin is the opposite of the canonical generator `e_2` of the plane. -/
theorem complexClass_eq_neg_euclideanGenerator :
    complexClass R = relativeCohomology.map R R 2 complexCoords mapsTo_complexCoords
      (-relativeCohomology.euclideanGenerator R 2) := by
  have hA : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  have hs : MapsTo ((euclideanSplitLast 1).comp complexCoords) ({0}ᶜ : Set ℂ)
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin 1 → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    (mapsTo_euclideanSplitLast 1).comp mapsTo_complexCoords
  have hp : MapsTo ((planeHomeo Unit : C(Unit × ℂ, (Unit × ℝ) × ℝ)).comp (fibreInclusion ()))
      ({0}ᶜ : Set ℂ) (offPlane Unit) :=
    mapsTo_planeHomeo.comp (mapsTo_fibreInclusion ())
  rw [relativeCohomology.euclideanGenerator_succ, pow_one, neg_one_smul, neg_neg,
    relativeCohomology.euclideanGenerator_one_eq_neg_stepClass,
    relativeCohomology.lineGenerator_eq_neg_stepClass, map_neg, LinearMap.map_neg₂,
    neg_neg, relativeCohomology.map_map R R 2 _ _ _ _ _ hs]
  rw [complexClass, sectionClass,
    relativeCohomology.map_map R R 2 _ _ _ _ _ hp, planeClass]
  let f : C(Fin 1 → ℝ, Unit × ℝ) := ⟨fun x => ((), x 0), by fun_prop⟩
  have hf : MapsTo f ({0}ᶜ : Set (Fin 1 → ℝ)) (offZero Unit) := fun x hx h =>
    hx (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
  have e := relativeCohomology.map_crossProduct R
    (isOpen_preimage_fst_of_isOpen (isOpen_offZero (X := Unit)) _)
    (isOpen_preimage_snd_of_isOpen _ hA)
    (isOpen_preimage_fst_of_isOpen (isOpen_compl_singleton (x := (0 : Fin 1 → ℝ))) _)
    (isOpen_preimage_snd_of_isOpen _ hA) f (ContinuousMap.id ℝ) hf (Set.mapsTo_id _)
    (relativeCohomology.stepClass R continuous_snd (snd_ne_zero_of_mem_offZero Unit))
    (relativeCohomology.stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
  rw [relativeCohomology.map_stepClass R f hf continuous_snd (snd_ne_zero_of_mem_offZero Unit)
      (continuous_apply 0) apply_zero_ne_zero_of_mem_compl,
    relativeCohomology.map_stepClass R (ContinuousMap.id ℝ) (Set.mapsTo_id _) continuous_id
      id_ne_zero_of_mem_compl_zero continuous_id id_ne_zero_of_mem_compl_zero] at e
  have hc : MapsTo ((ContinuousMap.prodMap f (ContinuousMap.id ℝ)).comp
      ((euclideanSplitLast 1).comp complexCoords)) ({0}ᶜ : Set ℂ) (offPlane Unit) :=
    ((mapsTo_prodMap_preimage_fst f (ContinuousMap.id ℝ) hf).union_union
      (mapsTo_prodMap_preimage_snd f (ContinuousMap.id ℝ) (Set.mapsTo_id _))).comp hs
  refine Eq.trans ?_ (congrArg (relativeCohomology.map R R 2 _ hs) e)
  exact (relativeCohomology.map_map R R 2 (ContinuousMap.prodMap f (ContinuousMap.id ℝ)) _
    _ hs _ hc).symm

end FurtherProofs.DInvariant.OpenCochains
