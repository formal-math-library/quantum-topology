/-
The dimension of the bundles with fixed torus bundle, from an atlas.
-/
import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint

/-!
# The dimension of the bundles with fixed torus bundle

The dimension of a smooth stack is read off from any scheme that maps to it with smooth fibres. A
point of the bundles with fixed torus bundle whose coproducts with all points are affine spaces is
such a scheme, as bundles over affine schemes are the same as points.

## Main results

* `CategoryTheory.Functor.IsSmoothOfDimension.eq_sub`: the dimension of a smooth stack.
* `LanglandsStatement.BunUnipotentPoint.bundleMap_bijective`,
  `LanglandsStatement.BunUnipotentPoint.exists_fixedBundle`: bundles over affine schemes.
* `LanglandsStatement.BunUnipotentPoint.eq_sub_of_isSmoothOfDimension`: the dimension.
-/

noncomputable section

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands BunUnipotent BunUnipotent.Cospan HopfAlgebra.BorelTorus

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ Over B}
  [p.IsFiberedInGroupoids]

/-- **The dimension of a smooth stack** is the dimension of any scheme that maps to it with smooth
fibres, minus the dimension of the fibres. -/
theorem IsSmoothOfDimension.eq_sub {d : ℤ} (h : p.IsSmoothOfDimension d) {t : 𝒳}
    [Nonempty (p.obj t).left] {m N : ℕ} (hm : SmoothOfRelativeDimension m (p.obj t).hom)
    (ht : p.IsSchematicAt (@SmoothOfRelativeDimension N) t) : d = m - N := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨c, φ, ψ, -, hψ⟩ := hx t
  obtain ⟨w, -⟩ := hψ.2.surj (Classical.arbitrary (p.obj t).left)
  obtain ⟨x', j, r, n, hj, hw, hr, hn, hd⟩ := h ((p.map φ).left w)
  -- a point of the fibre product with the piece
  let i := (p.obj c).left.fromSpecResidueField w
  obtain ⟨b, γ, hb, hγ⟩ :=
    exists_restrict p c (Over.homMk i : Over.mk (i ≫ (p.obj c).hom) ⟶ p.obj c)
  have hi : Set.range (i ≫ (p.map φ).left) ⊆ Set.range (p.map j).left := by
    rintro _ ⟨z, rfl⟩
    rwa [Scheme.Hom.comp_apply,
      show i z = w from ((p.obj c).left.range_fromSpecResidueField w).subset ⟨z, rfl⟩]
  let l := IsOpenImmersion.lift (p.map j).left (i ≫ (p.map φ).left) hi
  have hl : l ≫ (p.map j).left = i ≫ (p.map φ).left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨χ, -⟩ := existsUnique_lift (p := p) j (γ ≫ φ) (eqToHom hb ≫ Over.homMk l (by
    rw [← Over.w (p.map j), reassoc_of% hl, Over.w]; rfl)) (by
      rw [p.map_comp, hγ, Category.assoc, Category.assoc]
      exact congrArg _ (Over.OverMorphism.ext hl))
  obtain ⟨c₁, φ₁, ψ₁, ⟨h₁⟩, hψ₁⟩ := hr t
  obtain ⟨c₂, φ₂, ψ₂, ⟨h₂⟩, hψ₂⟩ := ht x'
  let e := h₁.conePointUniqueUpToIso (BinaryFan.isLimitFlip h₂)
  have he : e.hom ≫ ψ₂ = φ₁ :=
    h₁.conePointUniqueUpToIso_hom_comp (BinaryFan.isLimitFlip h₂) ⟨WalkingPair.left⟩
  have hφ₁ : SmoothOfRelativeDimension (0 + N) (p.map φ₁).left := by
    have : IsIso (p.map e.hom).left := inferInstanceAs (IsIso ((p ⋙ Over.forget B).map e.hom))
    rw [← he, p.map_comp, Over.comp_left]
    exact smoothOfRelativeDimension_comp 0 N _ _ (hg := hψ₂)
  have : Nonempty (p.obj b).left := by
    rw [hb]
    exact inferInstanceAs (Nonempty (Spec ((p.obj c).left.residueField w)))
  have : Nonempty (p.obj c₁).left :=
    this.map (p.map (h₁.lift (BinaryFan.mk χ (γ ≫ ψ)))).left
  have d₁ : SmoothOfRelativeDimension (0 + N + n) (p.obj c₁).hom := by
    rw [← Over.w (p.map φ₁)]
    infer_instance
  have d₂ : SmoothOfRelativeDimension (r + m) (p.obj c₁).hom := by
    rw [← Over.w (p.map ψ₁)]
    infer_instance
  have := SmoothOfRelativeDimension.unique _ d₁ d₂
  omega

end CategoryTheory.Functor

namespace LanglandsStatement.BunUnipotentPoint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}

/-- A map of `B`-bundles compatible with the maps to `F` comes from one morphism of points. -/
theorem existsUnique_borel_eq {a a' : BunUnipotentPoint P X F} (b : a.borel ⟶ a'.borel)
    (hb : b.torsor.hom ≫ a.toFixed = a'.toFixed) : ∃! m : a ⟶ a', m.borel = b := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := SchemeTorsor.existsUnique_induced_desc P.borelInclusion
    a'.toGroup (a'.inducesGroup.comp_proj.trans (Category.comp_id _)) a'.inducesGroup.equivariant
    (q := X ◁ (algSpec (CommRingCat.of k)).map b.map.op) (b.torsor.hom ≫ a.toGroup)
    (by rw [Category.assoc, a.inducesGroup.comp_proj, Category.comp_id, b.torsor.isPullback.w])
    (by rw [reassoc_of% b.torsor.act_hom, a.inducesGroup.equivariant, comp_lift_assoc,
      lift_fst_assoc, lift_snd_assoc, Category.assoc])
  refine ⟨{ borel := b
            group := ⟨b.map, ⟨θ, SchemeTorsor.isPullback_of_equivariant θ h₂ h₃, h₃⟩⟩
            group_map := rfl
            hom_toFixed := hb
            hom_toGroup := h₁.symm }, rfl, fun m hm => ?_⟩
  subst hm
  exact Hom.ext rfl (BunPoint.Hom.ext m.group_map (hu _ ⟨m.hom_toGroup.symm,
    by rw [m.group.torsor.isPullback.w, m.group_map], m.group.torsor.act_hom⟩))

/-- A map of bundles with fixed torus bundle is one of points, in exactly one way. -/
theorem bundleMap_bijective (a a' : BunUnipotentPoint P X F) :
    Function.Bijective (bundleMap : (a ⟶ a') → (fixedBundle a' ⟶ fixedBundle a)) := by
  refine ⟨fun m n h => ?_, ?_⟩
  · have hb : m.borel = n.borel := BunPoint.Hom.ext
      (affineMap_injective (congrArg (fun φ => φ.bundle.base) h))
      (congrArg (fun φ => φ.bundle.map.hom) h)
    exact (existsUnique_borel_eq m.borel m.hom_toFixed).unique rfl hb.symm
  · rintro ⟨⟨base, mo⟩, h⟩
    obtain ⟨f, rfl⟩ := exists_affineMap_eq base
    obtain ⟨m, hm, -⟩ := existsUnique_borel_eq (a := a) (a' := a') ⟨f, mo⟩ h
    refine ⟨m, ?_⟩
    obtain ⟨mb, _, _, _, _⟩ := m
    subst hm
    rfl

variable [Algebra.FiniteType k H]

/-- Every bundle with fixed torus bundle over an affine scheme is that of a point. -/
theorem exists_fixedBundle (t : BunFixedTorus P X F) [IsAffine t.bundle.base.left] :
    ∃ (a : BunUnipotentPoint P X F) (θ : fixedBundle a ⟶ t), IsIso θ := by
  have : IsAffineHom P.ambientGroup.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have := locallyOfFinitePresentation_ambientGroup_hom (P := P)
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_affineBase t.bundle.base
  obtain ⟨E, w, hw, hw'⟩ :=
    SchemeTorsor.exists_induced_of_monHom P.borelInclusion (t.pullback e.hom).bundle.torsor
  refine ⟨⟨⟨A, (t.pullback e.hom).bundle.torsor⟩, (t.pullback e.hom).toFixed,
    (t.pullback e.hom).induces, E, w, ⟨hw.trans (Category.comp_id _).symm, hw'⟩⟩,
    t.pullbackHom e.hom, ?_⟩
  have : IsIso (BunFixedTorus.toBase.map (t.pullbackHom e.hom)) := inferInstanceAs (IsIso e.hom)
  exact Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := BunFixedTorus.toBase)
    (t.pullbackHom e.hom)

/-- A point whose coproducts with all points are affine spaces maps to the stack with smooth
fibres. -/
theorem isSchematicAt_fixedBundle {a₀ : BunUnipotentPoint P X F} {N : ℕ}
    (ha₀ : ∀ a : BunUnipotentPoint P X F, ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
      (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
        ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
          ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) :
    (BunFixedTorus.toBase (P := P) (C := X) (F := F)).IsSchematicAt (@SmoothOfRelativeDimension N)
      (fixedBundle a₀) := by
  have hp := BunFixedTorus.isStackInGroupoids_etale (P := P) (C := X) (F := F)
  have hJ := Functor.StackCriterion.zariskiTopology_over_le_etaleTopology_over
    (Spec (CommRingCat.of k))
  have hN : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension N : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  have := hN.toRespects
  refine Functor.isSchematicAt_of_isAffine hp hJ fun t ht => ?_
  have : IsAffine t.bundle.base.left := ht
  obtain ⟨a, θ, hθ⟩ := exists_fixedBundle t
  obtain ⟨b, m₁, m₀, x, hx, hu⟩ := ha₀ a
  refine Functor.StackCriterion.exists_product_of_universalPair hp hJ (bundleMap m₀)
    (bundleMap m₁ ≫ θ) ?_ fun c φ ψ hc => ?_
  · have : IsIso (BunFixedTorus.toBase.map θ).left :=
      inferInstanceAs (IsIso ((BunFixedTorus.toBase ⋙ Over.forget _).map θ))
    rw [Functor.map_comp, Over.comp_left]
    exact (MorphismProperty.cancel_right_of_respectsIso (@SmoothOfRelativeDimension N) _ _).2
      hx.smoothOfRelativeDimension
  · have : IsAffine c.bundle.base.left := hc
    obtain ⟨y, κ, hκ⟩ := exists_fixedBundle c
    obtain ⟨f₀, hf₀⟩ := (bundleMap_bijective a₀ y).2 (κ ≫ φ)
    obtain ⟨f₁, hf₁⟩ := (bundleMap_bijective a y).2 (κ ≫ ψ ≫ CategoryTheory.inv θ)
    obtain ⟨s, ⟨h₁, h₀⟩, hs⟩ := hu f₁ f₀
    refine ⟨CategoryTheory.inv κ ≫ bundleMap s, ⟨?_, ?_⟩, fun χ ⟨h, h'⟩ => ?_⟩
    · rw [Category.assoc, IsIso.inv_comp_eq, ← hf₀, ← h₀, bundleMap_comp]
    · rw [Category.assoc, IsIso.inv_comp_eq, ← Category.assoc, ← bundleMap_comp, h₁, hf₁]
      simp
    · obtain ⟨s', hs'⟩ := (bundleMap_bijective b y).2 (κ ≫ χ)
      rw [IsIso.eq_inv_comp, ← hs', hs s' ⟨(bundleMap_bijective a y).1 ?_,
        (bundleMap_bijective a₀ y).1 ?_⟩]
      · rw [bundleMap_comp, hs', hf₁, ← h', Category.assoc, Category.assoc, Category.assoc]
        simp
      · rw [bundleMap_comp, hs', hf₀, ← h, Category.assoc]

/-- **The dimension of the bundles with fixed torus bundle**, from an atlas by an affine space whose
fibres are affine spaces. -/
theorem eq_sub_of_isSmoothOfDimension {a₀ : BunUnipotentPoint P X F} {ι : Type*} [Fintype ι] {N : ℕ}
    {y : ι → (bunUnipotentStack P X F).p.obj a₀}
    (hy : Function.Bijective (MvPolynomial.aeval (R := k) y))
    (ha₀ : ∀ a : BunUnipotentPoint P X F, ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
      (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
        ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
          ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) {d : ℤ}
    (hd : (BunFixedTorus.toBase (P := P) (C := X) (F := F)).IsSmoothOfDimension d) :
    d = Fintype.card ι - N := by
  let e : MvPolynomial ι k ≃ₐ[k] a₀.borel.algebra := .ofBijective _ hy
  have h₀ : SmoothOfRelativeDimension (Nat.card ι)
      (BunFixedTorus.toBase.obj (fixedBundle a₀)).hom := by
    have := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k ι
    have := Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (Nat.card ι) e
    change SmoothOfRelativeDimension _
      (Spec.map (CommRingCat.ofHom (algebraMap k a₀.borel.algebra)))
    exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card ι))).2
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 this))
  have := e.injective.nontrivial
  have : Nonempty (BunFixedTorus.toBase.obj (fixedBundle a₀)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum a₀.borel.algebra))
  rw [← Nat.card_eq_fintype_card]
  exact hd.eq_sub h₀ (isSchematicAt_fixedBundle ha₀)

end LanglandsStatement.BunUnipotentPoint

end
