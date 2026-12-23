import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# Classes on the zero section of a sum of line bundles

If the products with the Chern classes of some characters are injective, then the classes on the
zero section of the sum of their line bundles are multiples of the Thom class, in the degree of this
class.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.exists_mk₀_comp_eq`
-/

universe w w'

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasExt.{w} A]
  [HasExt.{w'} B] (R : Type*) [CommRing R] [Linear R A] [Linear R B] (V : A ⥤ B) [V.Additive]
  [V.Linear R] [PreservesFiniteLimits V] [PreservesFiniteColimits V] {n : ℕ}

/-- The product of an extension with two maps is the product with their composite. -/
theorem mk₀_comp_mk₀_comp_eq {X Y Z W : A} {t : X ⟶ Y} {e : Y ⟶ Z} {r : X ⟶ Z} (h : t ≫ e = r)
    {z : Ext Z W n} {x : Ext X W n} (hx : x = (Ext.mk₀ r).comp z (zero_add n)) :
    (Ext.mk₀ t).comp ((Ext.mk₀ e).comp z (zero_add n)) (zero_add n) = x := by
  rw [hx, Ext.mk₀_comp_mk₀_assoc, h]

/-- An exact functor on an extension, if the image is the product of another extension with a
map. -/
theorem eq_mk₀_comp_of_extMap_eq {X Y : A} {X' Y' Z : B} {e : V.obj X ≅ X'} {f : V.obj Y ≅ Y'}
    {r : X' ⟶ Z} {x : Ext X Y n} {z : Ext Z Y' n}
    (hx : extMap R V (.refl _) f n x = (Ext.mk₀ (e.hom ≫ r)).comp z (zero_add n))
    {g : Ext X Y n →ₗ[R] Ext X' Y' n} (hg : g = extMap R V e f n) :
    g x = (Ext.mk₀ r).comp z (zero_add n) := by
  have h : extMap R V e f n x =
      (Ext.mk₀ e.inv).comp (extMap R V (.refl _) f n x) (zero_add n) := by
    simp [extMap_apply]
  rw [hg, h, hx, Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id_assoc]

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (C : ChernClasses.{w} k F ℓ) {n : ℕ} {χ : Fin n → Character S}

/-- The multiples of the product of the Chern classes, in the degree of the product. -/
theorem ChernClasses.exists_comp_euler_eq {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {b b' : ℤ} (h : b + n = b') {d m : ℕ} (hm : d + 2 * n = m)
    {x : Ext X (constantSheaf F ℓ ∅ b') m} (hx : x ∈ C.multiples X χ b' m) :
    ∃ v : Ext X (constantSheaf F ℓ ∅ b) d, v.comp (C.euler χ h) hm = x := by
  induction n generalizing b' m with
  | zero =>
    obtain rfl : b = b' := by simpa using h
    obtain rfl : d = m := by simpa using hm
    exact ⟨x, Ext.comp_mk₀_id x⟩
  | succ n ih =>
    obtain rfl | ⟨b₁, m₁, h₁, h₂, y, hy, rfl⟩ := hx
    · exact ⟨0, Ext.zero_comp ..⟩
    · obtain ⟨v, rfl⟩ := ih (b' := b₁) (m := m₁) (by push_cast at h; lia) (by lia) hy
      refine ⟨v, ?_⟩
      rw [C.euler_succ χ h (by push_cast at h; lia) h₁]
      exact (Ext.comp_assoc _ _ _ (by lia) rfl (by lia)).symm

variable [IsAlgClosed F]

namespace lineSum

variable {b : ℤ} (hχ : ∀ (i : Fin n) {a a' : ℤ} (ha : a + 1 = a') {m : ℕ}
    (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ a) m), y.comp (C.chern (χ i) ha) rfl = 0 → y = 0)

include hχ

/-- If the products with the Chern classes are injective, then the restriction of a class on the
zero section is the inverse image of a multiple of the Euler class. -/
theorem exists_mem_multiples {b' : ℤ} {m : ℕ}
    (z : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantSheaf F ℓ (Set.range (coordinate χ)) b) (constantSheaf F ℓ ∅ b') m) :
    ∃ x ∈ C.multiples (constantSheaf F ℓ ∅ b) χ b' m,
      twistMap (isAffineBundle_projection χ).isSmooth b b' m x =
        (Ext.mk₀ (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
          (constantRestriction F ℓ (Set.empty_subset _) b)).comp z (zero_add m) := by
  obtain ⟨Z, t, ht, h⟩ := exists_thomQuotient C (constantSheaf F ℓ ∅ b) χ hχ
    @(isAffineBundle_projection χ).isSmooth rfl
  let r := constantRestriction F ℓ (Set.empty_subset (Set.range (coordinate χ))) b
  let ι := constantIso F (isAffineBundle_projection χ).isSmooth ℓ b
  obtain ⟨e, he⟩ := ht.exists_iso (.iso_comp ι.hom (isOpenQuotient_constantRestriction χ b))
  have he : t ≫ e.hom = ι.hom ≫ r := he
  obtain ⟨x, hx⟩ := (bijective_extMap (isAffineBundle_projection χ).isSmooth (.refl _)
    (bijective_mapExtAddHom_constantSheaf (isAffineBundle_projection χ) (constantSheaf F ℓ ∅ b) ∅)
      b' m).2 ((Ext.mk₀ (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
        (ι.hom ≫ r)).comp z (zero_add m))
  exact ⟨x, ((h b' m).2 x).1 ⟨(Ext.mk₀ (C := Sheaf (etaleTopology (lineSum χ) F)
    (ModuleCat.{0} ℤ_[ℓ])) e.hom).comp z (zero_add m), mk₀_comp_mk₀_comp_eq he hx⟩,
      eq_mk₀_comp_of_extMap_eq ℤ_[ℓ]
        (inverseImage (isAffineBundle_projection χ).isSmooth ℤ_[ℓ]) hx rfl⟩

/-- If the products with the Chern classes are injective, then every class on the zero section of
the degree of the Thom class is a multiple of the Thom class. -/
theorem exists_mk₀_comp_eq {b' : ℤ} (h : b + n = b')
    {τ : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantSheaf F ℓ (Set.range (coordinate χ)) b) (constantSheaf F ℓ ∅ b') (2 * n)}
    (hτ : (Ext.mk₀ (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantRestriction F ℓ (Set.empty_subset _) b)).comp τ (zero_add _) =
      C.euler (fun i ↦ (χ i).pullback (projection χ)) h)
    (z : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantSheaf F ℓ (Set.range (coordinate χ)) b) (constantSheaf F ℓ ∅ b') (2 * n)) :
    ∃ v : constantSheaf F ℓ (Set.range (coordinate χ)) b ⟶ constantSheaf F ℓ _ b,
      (Ext.mk₀ (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ])) v).comp τ
        (zero_add _) = z := by
  obtain ⟨x, hx, hxz⟩ := exists_mem_multiples C hχ z
  obtain ⟨v, rfl⟩ := C.exists_comp_euler_eq h (zero_add _) hx
  let r := constantRestriction F ℓ (Set.empty_subset (Set.range (coordinate χ))) b
  obtain ⟨v', hv'⟩ := (bijective_comp_constantRestriction (F := F) (Set.range (coordinate χ))
    b b 0).2 ((twistMap (isAffineBundle_projection χ).isSmooth b b 0 v).comp
      (Ext.mk₀ (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ])) r) (zero_add 0))
  obtain ⟨v', rfl⟩ := (Ext.mk₀_bijective _ _).2 v'
  refine ⟨v', (injective_comp_and C hχ).1 (Eq.trans ?_ hxz)⟩
  refine Eq.trans ?_ (twistMap_comp (isAffineBundle_projection χ).isSmooth _ _ _).symm
  rw [C.twistMap_euler, ← hτ]
  refine (Ext.comp_assoc _ _ _ (zero_add 0) (zero_add _) (zero_add _)).symm.trans
    ((congrArg (Ext.comp · τ (zero_add _)) hv').trans ?_)
  exact Ext.comp_assoc _ _ _ (zero_add 0) (zero_add _) (zero_add _)

end lineSum

end WebsterWilliamson.QuotientStack
