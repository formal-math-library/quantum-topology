import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.AffineGroup.Torsor.Order
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.LanglandsTheory.PointsDescend.RangeDescend

/-!
# Extending an isomorphism of torsors has finitely many coordinates

Let torsors over `S` and over `C` map to one torsor over `K`.  After any change of the bases along
which `S → K` stays injective and `C` maps into `S`, the second maps through the first exactly when the images of finitely
many elements of `K` lie in the changed `S`: the coordinates of the generating sections of a
faithful associated bundle of the second in those of the first, read by contragredient sections.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.2.6.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.exists_finset_range_subset_iff`: the coordinates.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H S C K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing S] [Algebra k S] [CommRing C] [Algebra k C] [CommRing K] [Algebra k K]

/-- **Finitely many coordinates decide whether one modification maps through another.** -/
theorem exists_finset_range_subset_iff {w : S →ₐ[k] K} {χ : C →ₐ[k] K}
    {T : AffineTorsor k H S} {U : AffineTorsor k H C}
    {TK : AffineTorsor k H K} (f : Hom w T TK) (fU : Hom χ U TK) :
    ∃ t : Finset K, ∀ {S' C' K' : Type u} [CommRing S'] [Algebra k S'] [CommRing C']
      [Algebra k C'] [CommRing K'] [Algebra k K'] {φC : C →ₐ[k] C'} {χ' : C' →ₐ[k] K'}
      {φ : S →ₐ[k] S'} {φK : K →ₐ[k] K'} {w' : S' →ₐ[k] K'} (_ : Function.Injective w')
      (_ : ∀ c, χ' c ∈ w'.range) {T' : AffineTorsor k H S'} {U' : AffineTorsor k H C'}
      {TK' : AffineTorsor k H K'} (g : Hom φ T T')
      (gU : Hom φC U U') (gK : Hom φK TK TK') (f' : Hom w' T' TK') (fU' : Hom χ' U' TK')
      (_ : ∀ a, gK.toAlgHom (f.toAlgHom a) = f'.toAlgHom (g.toAlgHom a))
      (_ : ∀ a, gK.toAlgHom (fU.toAlgHom a) = fU'.toAlgHom (gU.toAlgHom a)),
      (∀ a, fU'.toAlgHom a ∈ f'.toAlgHom.range) ↔ ∀ x ∈ t, φK x ∈ w'.range := by
  classical
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top (k := k) (H := H)
  have := T.isTorsor.projective_equivariantRows hc
  have := T.isTorsor.finite_equivariantRows hc
  have := U.isTorsor.finite_equivariantRows hc
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' S
    (T.isAlgebraCoaction.equivariantRows c T.isTorsor.isInvariantOver)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  obtain ⟨ψ, hψ, -, hres⟩ := T.isTorsor.exists_resolution hc
    (e := fun a => p (Pi.single a 1)) (fun a => LinearMap.proj a ∘ₗ s) fun v => by
      refine Eq.trans ?_ (LinearMap.congr_fun hs v)
      rw [LinearMap.comp_apply, pi_eq_sum_univ' (s v), map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  obtain ⟨l, q, hq⟩ := Module.Finite.exists_fin' C
    (U.isAlgebraCoaction.equivariantRows c U.isTorsor.isInvariantOver)
  let u : Fin l → Fin n → U.A := fun b => q (Pi.single b 1)
  let z : Fin l → Fin m → TK.A := fun b a =>
    ∑ i, f.toAlgHom (ψ a i) * fU.toAlgHom (u b i)
  have hz : ∀ b a, ∃ x, algebraMap K TK.A x = z b a := fun b a =>
    TK.isTorsor.mem_range_algebraMap (TK.isTorsor.pairing_mem_invariants hc
      (f.comp_mem_rows (c := fun i l => HopfAlgebra.antipode k (c l i)) (hψ a))
      (fU.comp_mem_rows (c := c) (q (Pi.single b 1)).2))
  choose x hx using hz
  refine ⟨Finset.univ.image fun ba : Fin l × Fin m => x ba.1 ba.2, ?_⟩
  intro S' C' K' _ _ _ _ _ _ φC χ' φ φK w' hw' hχ T' U' TK' g gU gK f' fU' hf hU
  have hinjK : Function.Injective (algebraMap K' TK'.A) := by
    have := TK'.isTorsor.faithfullyFlat
    exact FaithfulSMul.algebraMap_injective K' TK'.A
  have hzK : ∀ b a, algebraMap K' TK'.A (φK (x b a)) =
      ∑ i, f'.toAlgHom (g.toAlgHom (ψ a i)) * fU'.toAlgHom (gU.toAlgHom (u b i)) := fun b a => by
    rw [← gK.map_algebraMap, hx]
    simp only [z, map_sum, map_mul, hf, hU]
  constructor
  · intro h y hy
    obtain ⟨⟨b, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨t, ht⟩ : algebraMap K' TK'.A (φK (x b a)) ∈ f'.toAlgHom.range := by
      rw [hzK]
      exact sum_mem fun i _ => mul_mem ⟨_, rfl⟩ (h _)
    replace ht : f'.toAlgHom t = algebraMap K' TK'.A (φK (x b a)) := ht
    have hinj := f'.injective_of_injective hw'
    have htinv : t ∈ T'.coaction.invariants := by
      refine mem_invariants.2 (Module.Flat.rTensor_preserves_injective_linearMap
        (M := H) f'.toAlgHom.toLinearMap hinj ?_)
      rw [f'.isEquivariant.apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ht]
      exact mem_invariants.1 (TK'.isTorsor.isInvariantOver (φK (x b a)))
    obtain ⟨s', rfl⟩ := T'.isTorsor.mem_range_algebraMap htinv
    exact ⟨s', hinjK ((f'.map_algebraMap s').symm.trans ht)⟩
  · intro h a'
    have hbase : ∀ c, fU'.toAlgHom (algebraMap C' U'.A c) ∈ f'.toAlgHom.range := fun c => by
      obtain ⟨s', hs'⟩ := hχ c
      exact ⟨algebraMap S' T'.A s', (f'.map_algebraMap s').trans
        ((congrArg _ hs').trans (fU'.map_algebraMap c).symm)⟩
    -- the generators of the second torsor
    obtain ⟨L, hL, hLe⟩ := gU.exists_tensor_bijective
    let _ := φC.toRingHom.toAlgebra
    obtain ⟨r, rfl⟩ := hL.2 a'
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add r r' hr hr' =>
      rw [map_add, map_add]
      exact add_mem hr hr'
    | tmul c' a₀ =>
      rw [hLe, map_mul]
      refine mul_mem (hbase c') ?_
      have ha₀ : a₀ ∈ (⊤ : Subalgebra C U.A) := Algebra.mem_top
      rw [← U.isTorsor.adjoin_entries_eq_top hc htop] at ha₀
      induction ha₀ using Algebra.adjoin_induction with
      | algebraMap s₀ =>
        rw [gU.map_algebraMap]
        exact hbase _
      | add y y' _ _ hy hy' =>
        rw [map_add, map_add]
        exact add_mem hy hy'
      | mul y y' _ _ hy hy' =>
        rw [map_mul, map_mul]
        exact mul_mem hy hy'
      | mem y hy =>
        obtain ⟨e, he, j, rfl⟩ := hy
        obtain ⟨d, hd⟩ := hq ⟨e, he⟩
        have hej : e j = ∑ b, algebraMap C U.A (d b) * u b j := by
          have := congrFun (congrArg Subtype.val hd) j
          rw [pi_eq_sum_univ' d, map_sum, Submodule.coe_sum, Finset.sum_apply] at this
          refine this.symm.trans (Finset.sum_congr rfl fun b _ => ?_)
          rw [map_smul]
          exact Algebra.smul_def (d b) (u b j)
        rw [hej, map_sum, map_sum]
        refine sum_mem fun b _ => ?_
        rw [map_mul, map_mul, gU.map_algebraMap]
        refine mul_mem (hbase _) ?_
        -- the sections of the first torsor generate all sections off the divisor
        have hone : fU'.toAlgHom (gU.toAlgHom (u b j)) = ∑ a,
            algebraMap K' TK'.A (φK (x b a)) *
              f'.toAlgHom (g.toAlgHom ((p (Pi.single a 1) : Fin n → T.A) j)) := by
          simp only [hzK, Finset.sum_mul]
          rw [Finset.sum_comm]
          have : ∀ i, ∑ a, f'.toAlgHom (g.toAlgHom (ψ a i)) *
              fU'.toAlgHom (gU.toAlgHom (u b i)) *
                f'.toAlgHom (g.toAlgHom ((p (Pi.single a 1) : Fin n → T.A) j)) =
              if i = j then fU'.toAlgHom (gU.toAlgHom (u b i)) else 0 := fun i => by
            simp only [mul_right_comm _ (fU'.toAlgHom _), ← map_mul, ← map_sum, hres i j,
              ← Finset.sum_mul]
            split_ifs <;> simp
          simp [this]
        rw [hone]
        refine sum_mem fun a _ => mul_mem ?_ ⟨_, rfl⟩
        obtain ⟨s', hs'⟩ := h _ (Finset.mem_image.2 ⟨(b, a), Finset.mem_univ _, rfl⟩)
        exact ⟨algebraMap S' T'.A s', (f'.map_algebraMap s').trans (congrArg _ hs')⟩

end HopfAlgebra.AffineTorsor.Hom

end
