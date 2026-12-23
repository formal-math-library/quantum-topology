/-
Resolutions of standardized modules.
-/
import Canon.Lemmas.FloerLinks.Homology.ResolvableGlue
import Canon.Lemmas.FloerLinks.Webster.FiniteModules
import Canon.Lemmas.FloerLinks.Webster.InducedOuter
import Canon.Lemmas.GradedModule.InduceAdjunction
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Resolvable standardized modules

Let `φ : A₁ ⊗ A₂ → A ⧸ J` be a graded map with a right splitting. If the modules of projective
dimension below that of `A ⧸ J` are resolvable over `A`, then so are the standardized modules of
resolvable modules, the bound being lower by a constant: first on a projective first factor, then
on any one. A simple module over `A ⧸ J` on which `φ 1` is not zero is a quotient of a
standardized module, with kernel killed by the idempotent of the stratum.

## Main results

* `FloerLinks.Webster.isResolvable_standardized`
* `FloerLinks.Webster.exists_standardized_cover`
-/

universe u v

open CategoryTheory Limits GradedModuleCatB

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

/-- The finite-dimensional graded modules that vanish in all degrees up to `m`. -/
abbrev VanishesUpTo {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (m : ℤ) :
    ObjectProperty (isFiniteDimensional k 𝒜).FullSubcategory :=
  fun M => ∀ j ≤ m, M.obj.deg j = ⊥

variable {k : Type v} [Field k] {A A₁ A₂ : Type u} [Ring A] [Ring A₁] [Ring A₂]
  [Algebra k A] [Algebra k A₁] [Algebra k A₂] [Module.Finite k A]
  {𝒜 : ℤ → Submodule k A} {𝒜₁ : ℤ → Submodule k A₁} {𝒜₂ : ℤ → Submodule k A₂}
  [GradedAlgebra 𝒜] [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂] {J : Ideal A} [J.IsTwoSided]
  [GradedAlgebra (quotientGrading 𝒜 J)] {φ : A₁ ⊗[k] A₂ →ₙₐ[k] A ⧸ J}
  (hφ : ∀ n, ∀ a ∈ Submodule.tensorGrading 𝒜₁ 𝒜₂ n, φ a ∈ quotientGrading 𝒜 J n)

/-- The standardized module of two finite-dimensional ones. -/
abbrev standardizedMod (X : (isFiniteDimensional k 𝒜₁).FullSubcategory)
    (Y : (isFiniteDimensional k 𝒜₂).FullSubcategory) :
    (isFiniteDimensional k 𝒜).FullSubcategory :=
  ⟨standardized (φ : A₁ ⊗[k] A₂ →ₙ+* A ⧸ J) hφ quotientProjection
      (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha) X.obj Y.obj,
    haveI : Module.Finite k (A ⧸ J) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k J).toLinearMap Ideal.Quotient.mk_surjective
    haveI : Module.Finite k (Base X.obj) := X.property
    haveI : Module.Finite k (Base Y.obj) := Y.property
    isFiniteDimensional_standardized _ hφ _ (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha)
      (fun r a => map_smul φ r a) (fun r a => map_smul (Ideal.Quotient.mkₐ k J) r a)⟩

/-- The map of standardized modules given by maps of the factors. -/
abbrev standardizedModMap {X X' : (isFiniteDimensional k 𝒜₁).FullSubcategory}
    {Y Y' : (isFiniteDimensional k 𝒜₂).FullSubcategory} (f : X ⟶ X') (g : Y ⟶ Y') :
    standardizedMod hφ X Y ⟶ standardizedMod hφ X' Y' :=
  ObjectProperty.homMk (standardizedMap _ hφ quotientProjection
    (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha) f.hom g.hom)

variable {ι : Type u} {w : ι → A ⧸ J} {co : A ⧸ J →+ ι →₀ A₁ ⊗[k] A₂}
  (hsplit : IsRightSplit (φ : A₁ ⊗[k] A₂ →ₙ+* A ⧸ J) w co) {D : ℤ} {b c₀ N : ℕ}

include hsplit in
/-- **Standardization keeps resolvability.** For a bound `b` of the negative degrees, when the
modules of projective dimension below `N` that vanish up to `m` are resolvable at `m - c₀`. -/
theorem isResolvable_standardized (hb : ∀ i, i < -(b : ℤ) → 𝒜 i = ⊥)
    (hdim : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ J)) N)
    (hres : ∀ m (M : (isFiniteDimensional k 𝒜).FullSubcategory), VanishesUpTo 𝒜 m M →
      HasProjectiveDimensionLT (ModuleCat.of A M.obj) N →
        FloerLinks.IsResolvable (VanishesUpTo 𝒜) D (m - c₀) M)
    (hproj₁ : ∀ P : (isFiniteDimensional k 𝒜₁).FullSubcategory, Projective P →
      isFGProjective 𝒜₁ P.obj)
    (hproj₂ : ∀ P : (isFiniteDimensional k 𝒜₂).FullSubcategory, Projective P →
      isFGProjective 𝒜₂ P.obj)
    (hsum : ∀ n (X Y : (isFiniteDimensional k 𝒜).FullSubcategory), VanishesUpTo 𝒜 n X →
      VanishesUpTo 𝒜 n Y → VanishesUpTo 𝒜 n (X ⊞ Y))
    (hzero : ∀ n (X : (isFiniteDimensional k 𝒜).FullSubcategory), IsZero X → VanishesUpTo 𝒜 n X)
    {m₁ m₂ : ℤ} {X : (isFiniteDimensional k 𝒜₁).FullSubcategory}
    {Y : (isFiniteDimensional k 𝒜₂).FullSubcategory}
    (hX : FloerLinks.IsResolvable (VanishesUpTo 𝒜₁) D m₁ X)
    (hY : FloerLinks.IsResolvable (VanishesUpTo 𝒜₂) D m₂ Y) :
    FloerLinks.IsResolvable (VanishesUpTo 𝒜) D (m₁ + m₂ - b - c₀) (standardizedMod hφ X Y) := by
  have hπ1 : (quotientProjection : A →ₙ+* A ⧸ J) 1 = 1 := map_one (Ideal.Quotient.mk J)
  -- first a projective first factor
  have key : ∀ (P : (isFiniteDimensional k 𝒜₁).FullSubcategory) (n₁ : ℤ), Projective P →
      VanishesUpTo 𝒜₁ n₁ P → ∀ (n₂ : ℤ) (Z : (isFiniteDimensional k 𝒜₂).FullSubcategory),
        FloerLinks.IsResolvable (VanishesUpTo 𝒜₂) D n₂ Z →
          FloerLinks.IsResolvable (VanishesUpTo 𝒜) D (n₁ + n₂ - b - c₀)
            (standardizedMod hφ P Z) := by
    intro P n₁ hP hlow n₂ Z hZ
    refine isResolvable_of_covers hsum hzero (fun n W => ∃ Z n₂, n = n₁ + n₂ - b - c₀ ∧
      FloerLinks.IsResolvable (VanishesUpTo 𝒜₂) D n₂ Z ∧
        Nonempty (W ≅ standardizedMod hφ P Z)) ?_ ⟨Z, n₂, rfl, hZ, ⟨Iso.refl _⟩⟩
    rintro n W ⟨Z, n₂, rfl, hZ, ⟨e⟩⟩
    obtain ⟨R, π, hR, hRlow, hπ, hK⟩ := hZ.exists_cover
    obtain ⟨hexact, hinj⟩ := exact_kernel_ι π
    obtain ⟨h1, h2, h3⟩ := shortExact_standardized_right _ hφ quotientProjection
      (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha) hsplit hπ1 P.obj (kernel.ι π).hom π.hom hinj
      hexact (surjective_of_epi_finite π)
    have : Epi (standardizedModMap hφ (𝟙 P) π) := GradedModuleCatB.epi_of_surjective _ h3
    refine ⟨standardizedMod hφ P R, standardizedModMap hφ (𝟙 P) π ≫ e.inv,
      hres _ _ (fun j hj => deg_standardized_eq_bot _ hφ quotientProjection
        (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha) (b := (b : ℤ))
        (fun i hi => by rw [quotientGrading, hb i hi, Submodule.map_bot]) hlow hRlow hj)
        (hasProjectiveDimensionLT_standardized _ hφ (hproj₁ P hP) (hproj₂ R hR) hdim),
      inferInstance, kernel π, n₂ + D, by ring, hK, ?_⟩
    obtain ⟨e', -⟩ := exists_iso_kernel (standardizedModMap hφ (𝟙 P) (kernel.ι π))
      (standardizedModMap hφ (𝟙 P) π) h1 h2
    exact ⟨kernelCompMono _ _ ≪≫ e'.symm⟩
  refine isResolvable_of_covers hsum hzero (fun n W => ∃ X n₁, n = n₁ + m₂ - b - c₀ ∧
    FloerLinks.IsResolvable (VanishesUpTo 𝒜₁) D n₁ X ∧
      Nonempty (W ≅ standardizedMod hφ X Y)) ?_ ⟨X, m₁, rfl, hX, ⟨Iso.refl _⟩⟩
  rintro n W ⟨X, n₁, rfl, hX, ⟨e⟩⟩
  obtain ⟨P, π, hP, hlow, hπ, hK⟩ := hX.exists_cover
  obtain ⟨hexact, hinj⟩ := exact_kernel_ι π
  obtain ⟨h1, h2, h3⟩ := shortExact_standardized_left _ hφ quotientProjection
    (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha) hsplit hπ1 (kernel.ι π).hom π.hom hinj
    hexact (surjective_of_epi_finite π) Y.obj
  have : Epi (standardizedModMap hφ π (𝟙 Y)) := GradedModuleCatB.epi_of_surjective _ h3
  refine ⟨standardizedMod hφ P Y, standardizedModMap hφ π (𝟙 Y) ≫ e.inv,
    key P n₁ hP hlow m₂ Y hY, inferInstance, kernel π, n₁ + D, by ring, hK, ?_⟩
  obtain ⟨e', -⟩ := exists_iso_kernel (standardizedModMap hφ (kernel.ι π) (𝟙 Y))
    (standardizedModMap hφ π (𝟙 Y)) h1 h2
  exact ⟨kernelCompMono _ _ ≪≫ e'.symm⟩

/-- **Simple modules as quotients of standardized ones.** A simple module over `A ⧸ J` that is
not killed by `φ 1` is a quotient of a standardized module whose kernel is killed by `e`, when
`e (A ⧸ J) φ 1` is the image of `φ`. The bounds of the factors add up to that of the module less
the positive degrees `b₂` of the second algebra. -/
theorem exists_standardized_cover (hsplit₂ : GradedModuleCatB.IsSplit k 𝒜₂) {b₂ : ℕ}
    (hb₂ : ∀ i, i < -(b₂ : ℤ) → 𝒜₂ i = ⊥) {e : A}
    (he : ∀ x : A ⧸ J, ∃ a, Ideal.Quotient.mk J e * x * φ 1 = φ a)
    (L : (isFiniteDimensional k 𝒜).FullSubcategory) (hL : L.obj.IsSimple) {m : ℤ}
    (hlow : ∀ j ≤ m, L.obj.deg j = ⊥) (hJ : ∀ a ∈ J, ∀ v : L.obj, a • v = 0)
    (hv : ∃ a, Ideal.Quotient.mk J a = φ 1 ∧ ∃ v : L.obj, a • v ≠ 0) :
    ∃ (X : (isFiniteDimensional k 𝒜₁).FullSubcategory)
      (Y : (isFiniteDimensional k 𝒜₂).FullSubcategory) (d : ℤ),
      VanishesUpTo 𝒜₁ (m - d) X ∧ VanishesUpTo 𝒜₂ (d - b₂ - 1) Y ∧
        ∃ g : standardizedMod hφ X Y ⟶ L, Function.Surjective g.hom.1 ∧
          ∀ z, g.hom.1 z = 0 → e • z = 0 := by
  have hT : Module.IsTorsionBySet A L.obj (J : Set A) := fun v a => hJ a.1 a.2 v
  let _ : Module (A ⧸ J) L.obj := hT.module
  let L' : GradedModuleCatB (quotientGrading 𝒜 J) :=
    { carrier := L.obj
      deg := L.obj.deg
      isInternal := L.obj.isInternal
      smul_mem := by
        rintro i j _ x ⟨a, ha, rfl⟩ hx
        exact L.obj.smul_mem ha hx }
  let toL : L' → L.obj := id
  have hsmul : ∀ (a : A) (x : L'), toL (Ideal.Quotient.mk J a • x) = a • toL x := fun _ _ => rfl
  let ψ' : A₁ ⊗[k] A₂ →ₙ+* A ⧸ J := φ
  let V := (restrict ψ' hφ).obj L'
  have hfinV : Module.Finite k (Base V) := by
    refine isFiniteDimensional_restrict ψ' hφ (fun r a => map_smul φ r a) L' ?_
    have : Module.Finite k (Base L.obj) := L.property
    let inL : Base L.obj →ₗ[k] RestrictScalars k (A ⧸ J) L' :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_surjective inL fun x => ⟨x, rfl⟩
  obtain ⟨a₀, ha₀, v, hv⟩ := hv
  have hV : ∃ x : V, x ≠ 0 := ⟨⟨(φ 1 • (show L' from v) : L'), by
    show ψ' 1 • ψ' 1 • (show L' from v) = ψ' 1 • (show L' from v)
    rw [← mul_smul, ← map_mul, one_mul]⟩, fun h => hv ((hsmul a₀ v).symm.trans
      ((congrArg (fun b => toL (b • (show L' from v))) ha₀).trans (congrArg Subtype.val h)))⟩
  obtain ⟨X, Y, d, y, ψ, hXfin, hYfin, ⟨hy, -, htop⟩, -, hXlow, -, hψ, z₀, hz₀⟩ :=
    exists_outer_injective hsplit₂ V hV
  refine ⟨⟨X, hXfin⟩, ⟨Y, hYfin⟩, d, fun n hn => hXlow n ?_, fun n hn => ?_, ?_⟩
  · exact (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext
      (AddSubgroup.mem_bot.1 (hlow (n + d) (by omega) ▸ (show toL x.1 ∈ L.obj.deg (n + d) from hx)))
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := exists_mem_smul_eq_of_span_eq_top hy htop hx
    rw [hb₂ (n - d) (by omega), Submodule.mem_bot] at ha
    rw [ha, zero_smul]
  let G := induceLiftHom ψ' hφ ψ
  let toTarget : (restrict (quotientProjection (J := J))
      (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha)).obj L' ⟶ L.obj :=
    ofLinearMap { toFun := fun x => toL x.1, map_add' := fun _ _ => rfl,
                  map_smul' := fun a x => hsmul a x.1 } fun _ _ hx => hx
  let g : standardizedMod hφ ⟨X, hXfin⟩ ⟨Y, hYfin⟩ ⟶ L :=
    ObjectProperty.homMk ((restrict _ _).map G ≫ toTarget)
  have hmem : ∀ x : (induce ψ' hφ).obj (outer X Y),
      x ∈ restrictCarrier (quotientProjection (J := J)) ((induce ψ' hφ).obj (outer X Y)) :=
    fun x => by
      show Ideal.Quotient.mk J 1 • x = x
      rw [map_one, one_smul]
  let top : outer X Y → (standardizedMod hφ ⟨X, hXfin⟩ ⟨Y, hYfin⟩).obj := fun t =>
    (⟨induceMk ψ' (outer X Y) (ψ' 1) t, hmem _⟩ :
      restrictCarrier (quotientProjection (J := J)) ((induce ψ' hφ).obj (outer X Y)))
  have hg : ∀ t, g.hom.1 (top t) = toL (ψ.1 t).1 := fun t =>
    congrArg toL ((induceLiftHom_mk ψ' hφ ψ (ψ' 1) t).trans (ψ.1 t).2)
  refine ⟨g, hL.surjective_of_ne_zero g.hom fun h0 => hz₀ (Subtype.ext ?_), fun z hz => ?_⟩
  · exact (hg z₀).symm.trans (congrArg (fun m : _ ⟶ L.obj =>
      m.1 (top z₀)) h0)
  -- the idempotent sends the kernel into the part where the map is `ψ`
  have hpart : ∀ x : ((A ⧸ J) ⊗[ℤ] (outer X Y)) ⧸ induceRel ψ' (outer X Y),
      ∃ t, Ideal.Quotient.mk J e • x = induceMk ψ' (outer X Y) (ψ' 1) t := fun x => by
    induction x using induce_induction ψ' (outer X Y) with
    | zero => exact ⟨0, by rw [smul_zero, induceMk_zero_right]⟩
    | add x x' hx hx' =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨t', ht'⟩ := hx'
      exact ⟨t + t', by rw [smul_add, ht, ht', induceMk_add_right]⟩
    | mk r t =>
      obtain ⟨a, ha⟩ := he r
      refine ⟨a • t, ?_⟩
      rw [smul_induceMk, ← induceMk_mul_map, ← map_mul, one_mul]
      show induceMk ψ' (outer X Y) _ t = induceMk ψ' (outer X Y) (φ a) t
      rw [← ha, show φ 1 = ψ' 1 from rfl, induceMk_mul_map, one_smul]
  obtain ⟨t, ht⟩ := hpart z.1
  have hez : e • z = top t := Subtype.ext ht
  have h0 : ψ.1 t = 0 := Subtype.ext (by
    show toL (ψ.1 t).1 = 0
    rw [← hg t, ← hez, map_smul, hz, smul_zero])
  rw [hez]
  refine Subtype.ext ?_
  show induceMk ψ' (outer X Y) (ψ' 1) t = 0
  rw [hψ (h0.trans (map_zero ψ.1).symm), induceMk_zero_right]

end FloerLinks.Webster

end
