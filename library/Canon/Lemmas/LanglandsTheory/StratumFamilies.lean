import Canon.Lemmas.LanglandsTheory.StratumPoints
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Strata from a property on open parts of families

Let a property of field points of a scheme, indexed by a natural number `r`, hold on an open part
of every family over a domain of finite type, and let the subfamilies of rational points of such a
part in one fibre of a map have dimension at most `r`.  Then every irreducible closed set has a
non-empty open part with the property, and with fibres over closed points of dimension at most
`r`: the strata asked by bounds on pushes.

## Main result

* `LanglandsTheory.exists_stratum_of_families`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry TopologicalSpace Topology

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Strata from families**: a property of field points spread from families over domains, with
the dimension of its rational points in the fibres, stratifies. -/
theorem exists_stratum_of_families {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {P : ℕ → ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements → Prop}
    (hP : ∀ a : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements, IsDomain a.1 →
      Algebra.FiniteType k a.1 → ∃ (g : a.1) (r : ℕ), g ≠ 0 ∧
        (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements, IsField z.1 →
          ∀ φ : a ⟶ z, φ.val g ≠ 0 → P r z) ∧
        ∀ b : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
          Algebra.FiniteType k b.1 → IsReduced b.1 → IsImmersion b.2.left →
          (∀ s : b.1 ⟶ CommAlgCat.of k k, ∃ φ : a ⟶ (⟨CommAlgCat.of k k,
            ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s b.2⟩ :
              ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements), φ.val g ≠ 0) →
          (∀ s s' : b.1 ⟶ CommAlgCat.of k k,
            ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s b.2 ≫ f =
              ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s' b.2 ≫ f) →
          ringKrullDim b.1 ≤ r)
    {Z : Set X.left} (hZ : IsClosed Z) (hZi : IsIrreducible Z) :
    ∃ (V : Set X.left) (r : ℕ), IsOpen V ∧ (Z ∩ V).Nonempty ∧
      (∀ y, IsClosed {y} → topologicalKrullDim ↥(Z ∩ V ∩ f.left ⁻¹' {y}) ≤ r) ∧
      ∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements, IsField z.1 →
        ClosedSupport.pointRange z ⊆ Z ∩ V → P r z := by
  obtain ⟨a, hdom, hft, -, hshrink⟩ := exists_domainPoint_of_isIrreducible hZ hZi isOpen_univ
    (hZi.nonempty.mono fun x hx => ⟨hx, trivial⟩)
  obtain ⟨g, r, hg, hval, hfib⟩ := hP a hdom hft
  obtain ⟨V, hV, -, hne, hpts⟩ := hshrink g hg
  refine ⟨V, r, hV, hne, fun y hy => ?_, fun z hz hzV => ?_⟩
  · let T := Z ∩ V ∩ f.left ⁻¹' {y}
    let I := {c : Σ C : CommAlgCat.{u} k, (algSpec (CommRingCat.of k)).obj (op C) ⟶ X //
      IsOpenImmersion c.2.left ∧ Set.range c.2.left ⊆ V}
    refine topologicalKrullDim_le_of_subset_iUnion_range (fun i : I => i.1.2.left)
      (fun i => have := i.2.1; i.1.2.left.isOpenEmbedding) (fun x hx => ?_) fun i => ?_
    · obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V, hV⟩) (x := x)
        hx.1.2
      obtain ⟨C, c, hc, hrange⟩ := Scheme.exists_algSpec_range_eq (k := k) hU
      exact Set.mem_iUnion.2 ⟨⟨⟨C, c⟩, hc, fun z hz => hUV (hrange.le hz)⟩, hrange.ge hxU⟩
    obtain ⟨⟨C, c⟩, hc, hcV⟩ := i
    have : Algebra.FiniteType k C := by
      have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k C))) := by
        rw [show Spec.map (CommRingCat.ofHom (algebraMap k C)) = c.left ≫ X.hom from
          (Over.w c).symm]
        exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _
          (inferInstance : LocallyOfFiniteType c.left)
          (inferInstance : LocallyOfFiniteType X.hom)
      exact RingHom.finiteType_algebraMap.1
        ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h)
    let S : Set (PrimeSpectrum C) := c.left ⁻¹' (Z ∩ f.left ⁻¹' {y})
    have hS : IsClosed S :=
      (hZ.inter (hy.preimage f.left.continuous)).preimage c.left.continuous
    have hST : c.left ⁻¹' T = S := Set.ext fun p =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hcV ⟨p, rfl⟩⟩, h.2⟩⟩
    let J := PrimeSpectrum.vanishingIdeal S
    have hJ : PrimeSpectrum.zeroLocus (J : Set C) = S :=
      (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure S).trans hS.closure_eq
    have : IsReduced (C ⧸ J) :=
      (Ideal.isRadical_iff_quotient_reduced J).1 (PrimeSpectrum.isRadical_vanishingIdeal S)
    let π : C ⟶ CommAlgCat.of k (C ⧸ J) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)
    let b : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
      ⟨CommAlgCat.of k (C ⧸ J), ((algSpec (CommRingCat.of k)).map π.op ≫ c :)⟩
    have hb : ∀ p : PrimeSpectrum (C ⧸ J), PrimeSpectrum.comap π.hom.toRingHom p ∈ S := fun p =>
      hJ ▸ fun x hx => by
        change Ideal.Quotient.mk J x ∈ p.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
        exact zero_mem _
    change topologicalKrullDim ↥(c.left ⁻¹' T) ≤ _
    rw [hST, ← hJ]
    refine (PrimeSpectrum.topologicalKrullDim_zeroLocus J).trans_le ?_
    have himm : IsImmersion b.2.left := by
      have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
        IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
      let c' : Spec (CommRingCat.of C) ⟶ X.left := c.left
      have : IsOpenImmersion c' := hc
      exact IsImmersion.comp (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) c'
    refine hfib b (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J)
      Ideal.Quotient.mk_surjective) this himm (fun s => ?_) fun s s' => ?_
    · refine hpts _ (Field.toIsField k) ?_
      rintro x ⟨p, rfl⟩
      exact ⟨(hb (PrimeSpectrum.comap s.hom.toRingHom p)).1, hcV ⟨_, rfl⟩⟩
    · have hpt : ∀ s : b.1 ⟶ CommAlgCat.of k k, ∀ p,
          (((Scheme.schemePoints (CommRingCat.of k)).obj X).map s b.2 ≫ f).left p = y :=
        fun s p => (hb (PrimeSpectrum.comap s.hom.toRingHom p)).2
      have hw : ∀ s : b.1 ⟶ CommAlgCat.of k k,
          (((Scheme.schemePoints (CommRingCat.of k)).obj X).map s b.2 ≫ f).left ≫ Y.hom = 𝟙 _ :=
        fun s => (Over.w _).trans (Spec.map_id _)
      refine Over.OverMorphism.ext (Subtype.ext_iff.1 ((pointEquivClosedPoint Y.hom).injective
        (a₁ := ⟨_, hw s⟩) (a₂ := ⟨_, hw s'⟩) (Subtype.ext ?_)))
      exact (hpt s _).trans (hpt s' _).symm
  · obtain ⟨φ, hφ⟩ := hpts z hz hzV
    exact hval z hz φ hφ

end LanglandsTheory

end
