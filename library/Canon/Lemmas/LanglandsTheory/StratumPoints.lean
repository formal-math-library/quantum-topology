import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The field points of a stratum under one point over a domain

An irreducible closed set of a scheme locally of finite type over a field has a point over a
domain of finite type, in a given open meeting it, under all field points on a non-empty open part.
For any non-zero function of the domain the part may be shrunk to the field points where it does
not vanish.  So what spreads from a point over a domain to an open of it holds on an open part of
every irreducible closed set.

## Main result

* `LanglandsTheory.exists_domainPoint_of_isIrreducible`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry TopologicalSpace Topology

noncomputable section

namespace LanglandsTheory

/-- **A point over a domain under the field points of an open part** of an irreducible closed
set. -/
theorem exists_domainPoint_of_isIrreducible {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType X.hom] {Z V₀ : Set X.left}
    (hZ : IsClosed Z) (hZi : IsIrreducible Z) (hV₀ : IsOpen V₀) (hne : (Z ∩ V₀).Nonempty) :
    ∃ a : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements, IsDomain a.1 ∧
      Algebra.FiniteType k a.1 ∧ ClosedSupport.pointRange a ⊆ Z ∩ V₀ ∧
      ∀ g : a.1, g ≠ 0 → ∃ V : Set X.left, IsOpen V ∧ V ⊆ V₀ ∧ (Z ∩ V).Nonempty ∧
        ∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements, IsField z.1 →
          ClosedSupport.pointRange z ⊆ Z ∩ V → ∃ φ : a ⟶ z, φ.val g ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hZi hZ
  obtain ⟨U, hU, hζU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V₀, hV₀⟩) (x := ζ)
    ((hζ.mem_open_set_iff hV₀).2 hne)
  obtain ⟨C, j, hj, hrange⟩ := Scheme.exists_algSpec_range_eq (k := k) hU
  have : Algebra.FiniteType k C := by
    have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k C))) := by
      rw [show Spec.map (CommRingCat.ofHom (algebraMap k C)) = j.left ≫ X.hom from (Over.w j).symm]
      exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _
        (inferInstance : LocallyOfFiniteType j.left) (inferInstance : LocallyOfFiniteType X.hom)
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h)
  let S : Set (PrimeSpectrum C) := j.left ⁻¹' Z
  have hS : IsClosed S := hZ.preimage j.left.continuous
  have hSi : IsIrreducible S := by
    obtain ⟨c, hc⟩ := hrange.ge hζU
    exact ⟨⟨c, show j.left c ∈ Z from hc ▸ hζ.mem⟩, hZi.2.preimage j.left.isOpenEmbedding⟩
  obtain ⟨q, hq⟩ := QuasiSober.sober hSi hS
  have hqZ : ∀ c : PrimeSpectrum C, q.asIdeal ≤ c.asIdeal ↔ j.left c ∈ Z := fun c =>
    ((PrimeSpectrum.le_iff_specializes q c).trans specializes_iff_mem_closure).trans
      (iff_of_eq (congrArg (c ∈ ·) hq.def))
  let B : CommAlgCat.{u} k := CommAlgCat.of k (C ⧸ q.asIdeal)
  let π : C ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k q.asIdeal)
  let a : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
    ⟨B, ((algSpec (CommRingCat.of k)).map π.op ≫ j :)⟩
  refine ⟨a, inferInstanceAs (IsDomain (C ⧸ q.asIdeal)),
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k q.asIdeal)
      Ideal.Quotient.mk_surjective, ?_, fun g hg => ?_⟩
  · rintro x ⟨b, rfl⟩
    refine ⟨(hqZ _).1 fun c hc => ?_, hUV (hrange.le ⟨_, rfl⟩)⟩
    change Ideal.Quotient.mk q.asIdeal c ∈ PrimeSpectrum.asIdeal b
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hc]
    exact zero_mem _
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hgq : g ∉ q.asIdeal := fun h => hg (Ideal.Quotient.eq_zero_iff_mem.2 h)
  let O : Set (PrimeSpectrum C) := PrimeSpectrum.basicOpen g
  refine ⟨j.left '' O, j.left.isOpenEmbedding.isOpenMap _ PrimeSpectrum.isOpen_basicOpen,
    fun x hx => hUV (hrange.le (Set.image_subset_range _ _ hx)),
    ⟨j.left q, (hqZ q).1 le_rfl, q, hgq, rfl⟩, fun z hz hzV => ?_⟩
  let := hz.toField
  obtain ⟨h, hh, -⟩ := Scheme.existsUnique_algSpec_lift j z.2
    fun x hx => Set.image_subset_range _ _ (hzV hx).2
  have hpt : ∀ p : PrimeSpectrum z.1,
      q.asIdeal ≤ p.asIdeal.comap h.hom ∧ g ∉ p.asIdeal.comap h.hom := fun p => by
    let p' : PrimeSpectrum C := PrimeSpectrum.comap h.hom.toRingHom p
    have hp : j.left p' = z.2.left p := congr(($hh).left p)
    obtain ⟨hpZ, c, hcO, hc⟩ := hzV ⟨p, hp.symm.trans hp⟩
    obtain rfl : c = p' :=
      j.left.isOpenEmbedding.injective (hc.trans hp.symm)
    exact ⟨(hqZ _).2 (hp ▸ hpZ), hcO⟩
  obtain ⟨h₁, h₂⟩ := hpt ⟨⊥, Ideal.isPrime_bot⟩
  let φ : B ⟶ z.1 := CommAlgCat.ofHom (Ideal.Quotient.liftₐ q.asIdeal h.hom fun c hc => h₁ hc)
  have hφ : π ≫ φ = h := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  refine ⟨CategoryOfElements.homMk a z φ ?_, fun h0 => h₂ h0⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j)
    (((algSpec (CommRingCat.of k)).map_comp φ.op π.op).symm.trans
      (congrArg (fun m : C ⟶ z.1 => (algSpec (CommRingCat.of k)).map m.op) hφ))).trans hh)

end LanglandsTheory

end
