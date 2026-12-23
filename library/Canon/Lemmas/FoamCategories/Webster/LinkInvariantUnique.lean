/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerLinks.Webster.ColouringUnique
import Canon.Lemmas.FloerLinks.Webster.RibbonElement
import Canon.Lemmas.FoamCategories.Webster.ColourChange
import Canon.Lemmas.FoamCategories.Webster.LongestWords

/-!
# The quantum invariant of a link depends on no choice

The invariant of a coloured link is read off modules of the colours, the data of the ribbon element
and a reduced word of the longest element of the Weyl group. Other modules, data and words give the
same series, and so do other diagrams of the link.

## Main results

* `FoamCat.Webster.linkInvariant_eq`
* `FoamCat.Webster.linkInvariant_eq_of_isotopic`
-/

universe u

open CategoryTheory MonoidalCategory KLR.CupCap QuantumGroup

open scoped LaurentPolynomial

noncomputable section

namespace FoamCat.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w w' : List I}

omit [DecidableEq I] in
/-- The modules of a colour in two colourings are isomorphic. -/
theorem Colouring.nonempty_iso {q : ℤ[T;T⁻¹]ˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (col : Colouring C hC hN q w) (col' : Colouring C hC hN q w') (μ : I → ℕ) :
    Nonempty (col.obj μ ≅ col'.obj μ) := by
  let φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹] :=
    ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]))
  obtain ⟨f, -, hf, hw⟩ := FloerLinks.Webster.exists_linearEquiv_of_highestWeight
    (qL := Units.map φ q) rfl (fun n hn h => hq n hn (Units.map_injective (f := φ)
      (IsFractionRing.injective _ _) (by rw [map_pow, map_one, h])))
    (n := μ) (fun _ => rfl) (col.vec_mem μ) (col'.vec_mem μ) (col.vec_ne_zero μ)
    (col'.vec_ne_zero μ) (fun i => col.E_vec μ i 1 one_ne_zero)
    (fun i => col'.E_vec μ i 1 one_ne_zero) (col.generated μ) (col'.generated μ)
  exact ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv f (fun a => LinearMap.ext (hf a))
    (fun x v => (hw x v).1) fun x v hv => (hw x _).2 (by rwa [LinearEquiv.apply_symm_apply]))⟩

/-- The data of the ribbon element are the same for all reduced words of the longest element. -/
theorem STData.datum_heq (S : STData C hC hN w) (S' : STData C hC hN w') :
    S.q = S'.q ∧ S.datum ≍ S'.datum := by
  obtain ⟨q, D, h₁, h₂, h₃, h₄, hw⟩ := S
  obtain ⟨q', D', h₁', h₂', h₃', h₄', hw'⟩ := S'
  have hroot : D.qRoot = D'.qRoot := Units.ext (h₃.trans h₃'.symm)
  obtain rfl : q = q' := by
    rw [← D.qRoot_zpow, ← D'.qRoot_zpow, hroot, h₁, h₁']
  refine ⟨rfl, heq_of_eq (FloerLinks.Webster.ribbonDatum_ext (h₁.trans h₁'.symm)
    (AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => (h₂ x y).trans (h₂' x y).symm) hroot
      (AddMonoidHom.ext fun x => ?_))⟩
  have h (μ : I → ℕ) : D.parity (fun i => μ i) = D'.parity fun i => μ i := by
    rw [h₄, h₄', twoRhoCheck_eq_card_content, twoRhoCheck_eq_card_content,
      content_eq_of_isLongestWord C hw hw']
  have hx : x = (fun i => ((x i).toNat : ℤ)) - fun i => ((-x i).toNat : ℤ) := by
    funext i
    simp only [Pi.sub_apply]
    omega
  rw [hx, map_sub, map_sub, h, h]

variable {S : STData C hC hN w} {S' : STData C hC hN w'}

/-- **The invariant of a diagram of a link is the same for all colourings**, all data of the ribbon
element and all reduced words of the longest element. -/
theorem linkInvariant_eq (col : Colouring C hC hN S.q w) (col' : Colouring C hC hN S'.q w')
    {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) :
    linkInvariant col L = linkInvariant col' L := by
  have hpow (n : ℕ) (hn : n ≠ 0) : S.q ^ n ≠ 1 := fun h =>
    S.datum.pow_ne_one_of_qRoot_eq_T S.qRoot_eq n hn h
  obtain ⟨hq, hD⟩ := S.datum_heq S'
  obtain ⟨q, D, h₁, h₂, h₃, h₄, hw⟩ := S
  obtain ⟨q', D', h₁', h₂', h₃', h₄', hw'⟩ := S'
  obtain rfl : q = q' := hq
  obtain rfl : D = D' := eq_of_heq hD
  let R := D.laurentRibbon h₃
  let _ : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q) :=
    R.braided
  exact congrArg (fun f : 𝟙_ (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q) ⟶
    𝟙_ _ => algebraMap ℤ[T;T⁻¹] QSeries (f.hom.1 (1 : ℤ[T;T⁻¹])))
      (L.map_tangleClass_eq (TensorCat.RibbonStructure.mk R.twist R.isRibbon)
        (Colouring.nonempty_iso hpow col col'))

/-- **The invariant of a coloured link depends on the link alone**: diagrams of isotopic links have
the same invariant for all colourings, all data of the ribbon element and all reduced words of the
longest element. -/
theorem linkInvariant_eq_of_isotopic (col : Colouring C hC hN S.q w)
    (col' : Colouring C hC hN S'.q w') {r s : Fin 0 → (I → ℕ) × Bool} {L L' : Diagram r s}
    (h : L.Isotopic col.obj L') : linkInvariant col L = linkInvariant col' L' := by
  rw [← linkInvariant_eq col col' L']
  rw [Diagram.Isotopic] at h
  simp only [linkInvariant, rtHom, h]

end FoamCat.Webster
