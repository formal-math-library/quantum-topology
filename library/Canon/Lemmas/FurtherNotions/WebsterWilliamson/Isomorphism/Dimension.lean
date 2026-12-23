import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ComplementDimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TrivialQuotients
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# The dimensions of closed substacks of equivalent quotient stacks

Let two quotients of affine varieties by affine algebraic groups be equivalent. Then the product of
the first variety with the second group is the product of the second variety with the first group.
So the dimensions of corresponding closed substacks differ by those of the groups.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_hasRelativeDim`: the difference of the dimensions.
-/

open CategoryTheory TensorProduct WebsterWilliamson QuotientStack
open Algebra.TensorProduct (includeLeft includeRight productMap)

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S T : QuotientStack k}

/-- The closed substacks of the source have dimensions in the space that are larger by `c` than
those of the corresponding closed substacks of the target. -/
def HasRelativeDim (φ : Map S T) (c : ℤ) : Prop :=
  ∀ (U : OpenPart T) (d : ℕ), Adic.IsComplementDim (openPreimage φ U) d →
    ∃ d' : ℕ, d' + c = d ∧ Adic.IsComplementDim U d'

/-- An isomorphism of quotient stacks keeps the dimensions of closed substacks. -/
theorem IsIsomorphism.hasRelativeDim {φ : Map S T} (hφ : IsIsomorphism φ) : HasRelativeDim φ 0 :=
  fun U d ⟨X, e, h⟩ ↦ by
    let i : S.space ≅ T.space := NatIso.ofComponents (fun A ↦ (Equiv.ofBijective _ (hφ A).2).toIso)
      fun f ↦ by
        ext x
        exact φ.onPoints_mapPoint f.hom x
    have h' : Adic.complement U (i.symm ≪≫ e) = Adic.complement (openPreimage φ U) e :=
      Set.ext fun x ↦ forall_congr' fun A ↦ (Equiv.ofBijective _ (hφ A).2).symm.forall_congr fun y ↦
        imp_congr_left (iff_of_eq (congrArg (· ∈ U.1 A)
          ((Equiv.ofBijective _ (hφ A).2).apply_symm_apply y).symm))
    exact ⟨d, add_zero _, X, i.symm ≪≫ e, by rw [h', h]⟩

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- The dimension of a closed substack of an affine space that comes from the first factor of a
product. -/
theorem isComplementDim_tensorProduct_iff [Nontrivial B] {z : S.Points (A ⊗[k] B)}
    (hz : ∀ (C : Type) [CommRing C] [Algebra k C] (y : S.Points C),
      ∃! f : A ⊗[k] B →ₐ[k] C, mapPoint f z = y) {U : OpenPart S} {I : Ideal A}
    (hI : ∀ (C : Type) [CommRing C] [Algebra k C] (f : A ⊗[k] B →ₐ[k] C),
      mapPoint f z ∈ U.1 C ↔ I.map (f.comp includeLeft) = ⊤) {d : ℕ} :
    Adic.IsComplementDim U d ↔ ringKrullDim (A ⧸ I) + ringKrullDim B = d := by
  rw [isComplementDim_iff hz (I := I.map (algebraMap A (A ⊗[k] B))) fun C _ _ f ↦
      (hI C f).trans (.of_eq (congrArg (· = ⊤) (I.map_mapₐ includeLeft f).symm)),
    PrimeSpectrum.topologicalKrullDim_zeroLocus, ← ringKrullDim_eq_of_ringEquiv
      (Algebra.TensorProduct.quotientTensorEquiv (R := k) k B A I).toRingEquiv]
  cases subsingleton_or_nontrivial (A ⧸ I)
  · have : Subsingleton ((A ⧸ I) ⊗[k] B) := inferInstance
    simp [ringKrullDim_eq_bot_of_subsingleton]
  · rw [LanglandsSatake.ringKrullDim_tensorProduct]

omit [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
/-- The maps from a tensor product are the pairs of maps from the factors. -/
theorem existsUnique_tensorProduct {C : Type} [CommRing C] [Algebra k C]
    {P : (A →ₐ[k] C) → (B →ₐ[k] C) → Prop} (h : ∃! p : (A →ₐ[k] C) × (B →ₐ[k] C), P p.1 p.2) :
    ∃! f : A ⊗[k] B →ₐ[k] C, P (f.comp includeLeft) (f.comp includeRight) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨productMap p.1 p.2, by simpa using hp, fun f hf ↦ ?_⟩
  obtain rfl := hp' (f.comp includeLeft, f.comp includeRight) hf
  exact Algebra.TensorProduct.ext (Algebra.TensorProduct.productMap_left ..).symm
    (Algebra.TensorProduct.productMap_right ..).symm

variable {φ : Map S T} (hφ : φ.IsEquivalence) {G H : Type} [CommRing G] [CommRing H] [Algebra k G]
  [Algebra k H] [Algebra.FiniteType k G] [Algebra.FiniteType k H]

include hφ in
/-- If the quotients of two affine varieties by affine algebraic groups are equivalent, then the
dimensions of corresponding closed substacks differ by the dimensions of the groups. -/
theorem exists_hasRelativeDim {x : S.Points A} (hx : ∀ (C : Type) [CommRing C] [Algebra k C]
      (z : S.Points C), ∃! f : A →ₐ[k] C, mapPoint f x = z)
    {y : T.Points B} (hy : ∀ (C : Type) [CommRing C] [Algebra k C] (z : T.Points C),
      ∃! f : B →ₐ[k] C, mapPoint f y = z)
    {g : S.Group G} (hg : ∀ (C : Type) [CommRing C] [Algebra k C] (z : S.Group C),
      ∃! f : G →ₐ[k] C, mapGroup f g = z)
    {h : T.Group H} (hh : ∀ (C : Type) [CommRing C] [Algebra k C] (z : T.Group C),
      ∃! f : H →ₐ[k] C, mapGroup f h = z) :
    ∃ m n : ℕ, ringKrullDim G = m ∧ ringKrullDim H = n ∧ HasRelativeDim φ (m - n) := by
  have : Nontrivial G := (hg k 1).choose.toRingHom.domain_nontrivial
  have : Nontrivial H := (hh k 1).choose.toRingHom.domain_nontrivial
  obtain ⟨m, hm⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := G)
  obtain ⟨n, hn⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := H)
  refine ⟨m, n, hm, hn, ?_⟩
  let R : QuotientStack k := spaceStack (FunctorToTypes.prod S.space (T.group ⋙ forget GrpCat))
  let ψ : Map R T :=
    { onGroup _ := 1
      onPoints z := φ.onPoints z.1
      onGroup_mapGroup _ _ := (map_one _).symm
      onPoints_mapPoint f z := φ.onPoints_mapPoint f z.1
      onPoints_smul _ _ := (one_smul _ _).symm }
  obtain ⟨x₀, h₀, h₁⟩ := (hφ B).2 y
  intro U d hd
  obtain ⟨I, hI⟩ := U.2 B y
  obtain ⟨J, hJ⟩ := U.2 A (φ.onPoints x)
  let i : A →ₐ[k] A ⊗[k] H := includeLeft
  let i' : B →ₐ[k] B ⊗[k] G := includeLeft
  let j : H →ₐ[k] A ⊗[k] H := includeRight
  let j' : G →ₐ[k] B ⊗[k] G := includeRight
  let z : R.Points (A ⊗[k] H) := (mapPoint i x, mapGroup j h)
  let z' : R.Points (B ⊗[k] G) := ((mapGroup j' g)⁻¹ • mapPoint i' x₀,
    mapGroup i' h₀ * φ.onGroup _ (mapGroup j' g))
  have hz (C : Type) [CommRing C] [Algebra k C] (w : R.Points C) :
      ∃! f : A ⊗[k] H →ₐ[k] C, mapPoint f z = w := by
    have key (f : A ⊗[k] H →ₐ[k] C) :
        mapPoint f z = (mapPoint (f.comp i) x, mapGroup (f.comp j) h) :=
      Prod.ext (mapPoint_comp ..).symm (mapGroup_comp ..).symm
    simp_rw [key]
    obtain ⟨a, ha, ha'⟩ := hx C w.1
    obtain ⟨b, hb, hb'⟩ := hh C w.2
    exact existsUnique_tensorProduct (P := fun a b ↦ (mapPoint a x, mapGroup b h) = w) ⟨(a, b),
      Prod.ext ha hb, fun p hp ↦ Prod.ext (ha' p.1 congr(($hp).1)) (hb' p.2 congr(($hp).2))⟩
  have hz' (C : Type) [CommRing C] [Algebra k C] (w : R.Points C) :
      ∃! f : B ⊗[k] G →ₐ[k] C, mapPoint f z' = w := by
    have key (f : B ⊗[k] G →ₐ[k] C) : mapPoint f z' = ((mapGroup (f.comp j') g)⁻¹ •
        mapPoint (f.comp i') x₀, mapGroup (f.comp i') h₀ * φ.onGroup _ (mapGroup (f.comp j') g)) :=
      Prod.ext ((mapPoint_smul f _ _).trans (by
        rw [map_inv, ← mapGroup_comp, ← mapPoint_comp])) ((map_mul (mapGroup f) _ _).trans (by
          rw [← φ.onGroup_mapGroup, ← mapGroup_comp, ← mapGroup_comp]))
    simp_rw [key]
    let x' : S.Points C := w.1
    let h' : T.Group C := w.2
    obtain ⟨a, ha, ha'⟩ := hy C (h' • φ.onPoints x')
    obtain ⟨σ, ⟨e₁, e₂, e₃⟩, hσ⟩ := (hφ.isUniversal h₁).existsUnique a x' h' ha.symm
    obtain rfl : σ.1 = a := e₁
    obtain ⟨b, hb, hb'⟩ := hg C σ.2
    refine existsUnique_tensorProduct (P := fun a b ↦ ((mapGroup b g)⁻¹ • mapPoint a x₀,
      mapGroup a h₀ * φ.onGroup _ (mapGroup b g)) = w) ⟨(σ.1, b), Prod.ext ?_ ?_, fun p hp ↦ ?_⟩
    · rw [hb]
      exact inv_smul_eq_iff.2 e₂.symm
    · rw [hb]
      exact e₃
    · have e₄ : (mapGroup p.2 g)⁻¹ • mapPoint p.1 x₀ = x' := congr(($hp).1)
      have e₅ : mapGroup p.1 h₀ * φ.onGroup _ (mapGroup p.2 g) = h' := congr(($hp).2)
      have e₆ : p.1 = σ.1 := ha' p.1 (by
        change mapPoint p.1 y = _
        rw [← e₄, ← e₅, φ.onPoints_smul, map_inv, mul_smul, smul_inv_smul, φ.onPoints_mapPoint,
          ← mapPoint_smul, h₁])
      have e₇ := hσ (p.1, mapGroup p.2 g) ⟨e₆, (inv_smul_eq_iff.1 e₄).symm, e₅⟩
      exact Prod.ext e₆ (hb' p.2 congr(($e₇).2))
  have h₂ := isComplementDim_tensorProduct_iff hz (U := openPreimage ψ U) (I := J)
    (d := d + n) fun C _ _ f ↦ by
      rw [← hJ]
      change φ.onPoints (mapPoint f (mapPoint i x)) ∈ U.1 C ↔ _
      rw [← mapPoint_comp, φ.onPoints_mapPoint]
  have h₃ := isComplementDim_tensorProduct_iff hz' (U := openPreimage ψ U) (I := I)
    (d := d + n) fun C _ _ f ↦ by
      rw [← hI, ← h₁, mapPoint_smul, (U.1 C).smul_mem_iff']
      change φ.onPoints (mapPoint f ((mapGroup j' g)⁻¹ • mapPoint i' x₀)) ∈ U.1 C ↔ _
      rw [mapPoint_smul, φ.onPoints_smul, (U.1 C).smul_mem_iff', ← mapPoint_comp,
        φ.onPoints_mapPoint]
  have h₄ := (isComplementDim_iff hx fun C _ _ f ↦ by
    rw [← hJ, ← φ.onPoints_mapPoint]
    rfl).1 hd
  rw [PrimeSpectrum.topologicalKrullDim_zeroLocus] at h₄
  rw [h₂, h₄, hn] at h₃
  replace h₃ := h₃.1 (Nat.cast_add d n).symm
  have : Nontrivial (B ⧸ I) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    rw [ringKrullDim_eq_bot_of_subsingleton, WithBot.bot_add] at h₃
    exact WithBot.natCast_ne_bot _ h₃.symm
  obtain ⟨d', hd'⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := B ⧸ I)
  refine ⟨d', ?_, (isComplementDim_iff hy hI).2
    ((PrimeSpectrum.topologicalKrullDim_zeroLocus I).trans hd')⟩
  rw [hd', hm] at h₃
  have : d' + m = d + n := by exact_mod_cast h₃
  lia

end FurtherNotions.WebsterWilliamson
