import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonMember
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.AffineSchematic
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Unramified
import Canon.Lemmas.RingTheory.DifferentialRank

/-!
# The dimension of coproducts with charts of the stack of bundles

The stack of bundles, if it is smooth of dimension `δ`, has charts of dimension `n` that map to it
with fibres of dimension `r = n - δ`.  The coproduct of such a chart with a bundle, or with a square
root of a line at a bundle, has dimension at most `r` over the latter.

## Main definition

* `ClassicalLanglands.BunPoint.HasDimension`: charts with their dimensions.

## Main results

* `ClassicalLanglands.BunPoint.exists_hasDimension`: the charts.
* `ClassicalLanglands.BunPoint.HasDimension.rankAtStalk_le`: coproducts.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open CategoryTheory.Functor LanglandsStatement

namespace ClassicalLanglands.BunPoint

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **Coproducts with charts.**  If the stack of families of bundles has affine diagonal, a bundle
over an algebra that maps to the stack with the property `P` has a coproduct with every other one,
and its algebra has the property `P` over that of the latter. -/
theorem exists_coproduct_of_isSchematicAt {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    (hΔ : (Bun.toBase (C := X) (G := G)).HasSchematicDiagonal @IsAffineHom) {t : BunPoint X G}
    (ht : (Bun.toBase (C := X) (G := G)).IsSchematicAt P t.family) (z : BunPoint X G) :
    ∃ (c : BunPoint X G) (m : z ⟶ c) (n : t ⟶ c),
      (∀ {y : BunPoint X G} (f : z ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g) ∧
        P (Spec.map (CommRingCat.ofHom m.map.hom.toRingHom)) := by
  have : IsAffineHom (Bun.toBase.obj t.family).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k t.algebra))))
  obtain ⟨d, φ, ψ, ⟨hd⟩, haff, hP⟩ := ht.inf_isAffineHom hΔ z.family
  have : IsAffineHom ψ.base.left := haff
  have : IsAffine z.family.base.left := isAffine_Spec _
  have : IsAffine d.base.left := isAffine_of_isAffineHom ψ.base.left
  obtain ⟨W, _, _, ⟨e⟩⟩ := Bun.exists_specIso d.base
  let c : BunPoint X G := ⟨CommAlgCat.of k W, d.torsor.pullback (X ◁ e.hom)⟩
  let γ : family c ⟶ d := ⟨e.hom, .ofPullback _ _⟩
  have : IsIso γ :=
    have : IsIso (Bun.toBase.map γ) := inferInstanceAs (IsIso e.hom)
    IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) γ
  obtain ⟨m, hm⟩ := exists_familyMap_eq (A := z) (D := c) (γ ≫ ψ)
  obtain ⟨n, hn⟩ := exists_familyMap_eq (A := t) (D := c) (γ ≫ φ)
  refine ⟨c, m, n, fun {y} f g ↦ ?_, ?_⟩
  · obtain ⟨l, hlφ, hlψ⟩ := BinaryFan.IsLimit.lift' hd (familyMap g) (familyMap f)
    replace hlφ : l ≫ φ = familyMap g := hlφ
    replace hlψ : l ≫ ψ = familyMap f := hlψ
    obtain ⟨s, hs⟩ := exists_familyMap_eq (A := c) (D := y) (l ≫ CategoryTheory.inv γ)
    refine ⟨s, ⟨familyMap_injective ?_, familyMap_injective ?_⟩, fun s' ⟨h₁, h₂⟩ ↦
      familyMap_injective ?_⟩
    · rw [familyMap_comp, hs, hm, Category.assoc, IsIso.inv_hom_id_assoc, hlψ]
    · rw [familyMap_comp, hs, hn, Category.assoc, IsIso.inv_hom_id_assoc, hlφ]
    · rw [hs, IsIso.eq_comp_inv]
      refine BinaryFan.IsLimit.hom_ext hd ?_ ?_
      · change (familyMap s' ≫ γ) ≫ φ = l ≫ φ
        rw [Category.assoc, ← hn, ← familyMap_comp, h₂, hlφ]
      · change (familyMap s' ≫ γ) ≫ ψ = l ≫ ψ
        rw [Category.assoc, ← hm, ← familyMap_comp, h₁, hlψ]
  · have hb : (algSpec (CommRingCat.of k)).map m.map.op = γ.base ≫ ψ.base :=
      congrArg Bun.Hom.base hm
    have : IsIso γ.base.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    change P ((algSpec (CommRingCat.of k)).map m.map.op).left
    rw [hb, Over.comp_left]
    exact (P.cancel_left_of_respectsIso _ _).2 hP

/-- A bundle over an algebra of dimension `n` that maps to the stack of bundles with fibres of
dimension `r`. -/
structure HasDimension (a : BunPoint X G) (r n : ℕ) : Prop where
  isSchematicAt :
    (Bun.toBase (C := X) (G := G)).IsSchematicAt (@SmoothOfRelativeDimension r) a.family
  smoothOfRelativeDimension : SmoothOfRelativeDimension n a.family.base.hom

/-- Open parts have the same dimensions. -/
theorem HasDimension.of_isOpenImmersion {a : BunPoint X G} {x : Bun X G} {r n : ℕ}
    (hr : (Bun.toBase (C := X) (G := G)).IsSchematicAt (@SmoothOfRelativeDimension r) x)
    (hn : SmoothOfRelativeDimension n x.base.hom) (m : a.family ⟶ x)
    (hm : IsOpenImmersion m.base.left) : a.HasDimension r n := by
  have (d : ℕ) : IsZariskiLocalAtSource (@SmoothOfRelativeDimension d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  have : IsOpenImmersion (Bun.toBase.map m).left := hm
  refine ⟨isSchematicAt_of_isOpenImmersion hr m, ?_⟩
  rw [← Over.w m.base]
  exact IsZariskiLocalAtSource.comp hn m.base.left

/-- Localisations at one element have the same dimensions. -/
theorem HasDimension.away {a a' : BunPoint X G} {r n : ℕ} (h : a.HasDimension r n) (m : a ⟶ a')
    (g : a.algebra) (e : CommAlgCat.of k (Localization.Away g) ≅ a'.algebra)
    (hm : m.map = CommAlgCat.ofHom (IsScalarTower.toAlgHom k a.algebra (Localization.Away g)) ≫
      e.hom) : a'.HasDimension r n := by
  refine .of_isOpenImmersion h.1 h.2 (familyMap m) ?_
  change IsOpenImmersion ((algSpec (CommRingCat.of k)).map m.map.op).left
  rw [hm, op_comp, Functor.map_comp, Over.comp_left]
  have : IsIso ((algSpec (CommRingCat.of k)).map e.hom.op).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map e.hom.op)))
  have : IsOpenImmersion ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k a.algebra (Localization.Away g))).op).left :=
    IsOpenImmersion.of_isLocalization g
  infer_instance

/-- The algebra of a chart of dimension `n` is locally standard smooth of relative dimension `n`. -/
theorem HasDimension.locally {a : BunPoint X G} {r n : ℕ} (h : a.HasDimension r n) :
    (algebraMap k a.algebra).Locally (RingHom.IsStandardSmoothOfRelativeDimension n) :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).1 h.2

/-- **Charts of the stack of bundles with their dimensions** reach every bundle. -/
theorem exists_hasDimension (hΔ : (Bun.toBase (C := X) (G := G)).HasSchematicDiagonal @IsAffineHom)
    {δ : ℤ} (hδ : (Bun.toBase (C := X) (G := G)).IsSmoothOfDimension δ) :
    ∃ (ι : Type u) (a : ι → BunPoint X G),
      (∀ b, (bunStack X G).IsLocallyReached RingHom.Smooth a b) ∧
        ∀ i, (bunStack X G).HasInfinitesimalLifting (a i) ∧
          ∃ r n : ℕ, (a i).HasDimension r n ∧ (n : ℤ) - r = δ := by
  obtain ⟨x, hx, hloc⟩ := hδ
  choose x' j r n hj hu hr hn hd using hloc
  choose w hw using hu
  choose A i hi hmem using fun u ↦ exists_algSpec_openImmersion (x' u).base (w u)
  let l (u : x.base.left) : (algSpec (CommRingCat.of k)).obj (op (A u)) ⟶ x.base :=
    i u ≫ (j u).base
  have hl (u) : IsOpenImmersion (l u).left := by
    have : IsOpenImmersion (i u).left := hi u
    have : IsOpenImmersion (j u).base.left := hj u
    exact inferInstanceAs (IsOpenImmersion ((i u).left ≫ (j u).base.left))
  have hlu (u) : u ∈ Set.range (l u).left := by
    obtain ⟨v, hv⟩ := hmem u
    exact ⟨v, (congrArg (j u).base.left hv).trans (hw u)⟩
  let a (u : x.base.left) : BunPoint X G := ⟨A u, x.torsor.pullback (X ◁ l u)⟩
  let toX (u : x.base.left) : (a u).family ⟶ x := ⟨l u, .ofPullback _ _⟩
  refine ⟨x.base.left, a, fun b q ↦ ?_, fun u ↦ ⟨?_, r u, n u, ?_, hd u⟩⟩
  · obtain ⟨c, φ, ψ, -, hψ⟩ := hx b.family
    obtain ⟨s, hs⟩ := hψ.2.surj q
    let u := φ.base.left s
    have : IsOpenImmersion (Bun.toBase.map (toX u)).left := hl u
    -- an affine open part of the fibre product that maps to the chart
    let O : c.base.left.Opens := φ.base.left ⁻¹ᵁ (l u).left.opensRange
    obtain ⟨S, f, hf, v, hv⟩ :=
      exists_algSpec_openImmersion (Over.mk (O.ι ≫ c.base.hom)) (⟨s, hlu u⟩ : O)
    let g : (algSpec (CommRingCat.of k)).obj (op S) ⟶ c.base :=
      f ≫ Over.homMk (U := Over.mk (O.ι ≫ c.base.hom)) (V := c.base) O.ι rfl
    let c' : BunPoint X G := ⟨S, c.torsor.pullback (X ◁ g)⟩
    let toC : c'.family ⟶ c := ⟨g, .ofPullback _ _⟩
    obtain ⟨m, hm⟩ := exists_familyMap_eq (A := b) (D := c') (toC ≫ ψ)
    replace hm : (algSpec (CommRingCat.of k)).map m.map.op = g ≫ ψ.base := congrArg Bun.Hom.base hm
    obtain ⟨e, -⟩ := exists_lift_of_range_subset (p := Bun.toBase) (toX u) (toC ≫ φ) (by
      rintro _ ⟨z, rfl⟩
      exact (f.left z).2)
    refine ⟨c', m, ?_, ⟨v, ?_⟩, u, ⟨(exists_familyMap_eq (A := a u) (D := c') e).choose⟩⟩
    · have h : Smooth ((algSpec (CommRingCat.of k)).map m.map.op).left := by
        rw [hm]
        have : Smooth ψ.base.left := hψ.1
        have : IsOpenImmersion g.left := inferInstanceAs (IsOpenImmersion (f.left ≫ O.ι))
        exact inferInstanceAs (Smooth (g.left ≫ ψ.base.left))
      exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h
    · change ((algSpec (CommRingCat.of k)).map m.map.op).left v = q
      rw [hm]
      change ψ.base.left (O.ι (f.left v)) = q
      rw [hv]
      exact hs
  · have := hl u
    exact hasInfinitesimalLifting_chart hΔ hx (l u)
  · have : IsOpenImmersion (Bun.toBase.map (j u)).left := hj u
    obtain ⟨m, hm⟩ := exists_lift_of_range_subset (p := Bun.toBase) (j u) (toX u) (by
      rintro _ ⟨v, rfl⟩
      exact ⟨(i u).left v, rfl⟩)
    refine .of_isOpenImmersion (hr u) (hn u) m ?_
    have h : m.base.left ≫ (j u).base.left = (l u).left := congrArg (fun f ↦ f.base.left) hm
    have : IsOpenImmersion (j u).base.left := hj u
    have : IsOpenImmersion (m.base.left ≫ (j u).base.left) := h ▸ hl u
    exact IsOpenImmersion.of_comp _ (j u).base.left

/-- **The dimension of coproducts in the gerbe** of square roots of a line with a chart. -/
theorem HasDimension.rankAtStalk_le (h2 : IsUnit (2 : k))
    (hΔ : (Bun.toBase (C := X) (G := G)).HasSchematicDiagonal @IsAffineHom)
    {L : StackLine (bunStack X G)} {t z c : SquareRootPoint L} {r n : ℕ}
    (ht : t.point.HasDimension r n) {m : z ⟶ c} {m' : t ⟶ c}
    (hc : ∀ {y : SquareRootPoint L} (f : z ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ m' ≫ s = g)
    [Algebra.Smooth k z.point.algebra] [Algebra.Smooth k c.point.algebra]
    (p : PrimeSpectrum c.point.algebra) :
    Module.rankAtStalk Ω[c.point.algebra⁄k] p ≤
      Module.rankAtStalk Ω[z.point.algebra⁄k] (p.comap m.point.map.hom.toRingHom) + r := by
  have hN : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  have := hN.toRespects
  obtain ⟨c₀, m₀, n₀, hc₀, hr⟩ := exists_coproduct_of_isSchematicAt hΔ ht.1 z.point
  obtain ⟨π, ⟨hm, hn⟩, -⟩ := hc₀ m.point m'.point
  rw [← hm]
  exact Algebra.rankAtStalk_kaehlerDifferential_le_add (k := k) (f := m₀.map.hom) (g := π.map.hom)
    ((HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)).1 hr)
    (SquareRootPoint.formallyUnramified_of_coproduct h2 hc hm hn) p

end ClassicalLanglands.BunPoint
