import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LisseParts
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.Flat

/-!
# Smooth schemes over a variety are flat

The smooth schemes over a variety `X` are flat over it, also those over an algebraic extension of
the base field. So every generisation of the image of a point in `X` is the image of a
generisation.

## Main results

* `FurtherNotions.WebsterWilliamson.flat_of_mapPoint`: flatness over an affine open part of `X`.
* `FurtherNotions.WebsterWilliamson.generalizingMap_schemePoint`: the generisations.
-/

open AlgebraicGeometry CategoryTheory Opposite TensorProduct WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k}
  [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)] {X : Over (Spec (.of k))}
  (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X) {A : CommAlgCat.{0} k}
  {j : (algSpec (.of k)).obj (op A) ⟶ X} [IsOpenImmersion j.left]

/-- A smooth algebra over an affine open part of a variety is formally smooth. -/
theorem formallySmooth_of_mapPoint {C : Type} [CommRing C] [Algebra k C] {g : A →ₐ[k] C}
    (hC : IsSmooth (mapPoint g (Supplements.WebsterWilliamson.schemePoint e j))) :
    g.toRingHom.FormallySmooth := by
  let : Algebra A C := g.toRingHom.toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f ↦ ?_
  let : Algebra k B := Algebra.compHom B (algebraMap k A)
  have : IsScalarTower k A B := .of_algebraMap_eq fun c ↦ rfl
  obtain ⟨f', g', h₁, -, h₂⟩ := hC B I hI (mapPoint (IsScalarTower.toAlgHom k A B)
    (Supplements.WebsterWilliamson.schemePoint e j)) (f.restrictScalars k) 1 (by
      rw [one_smul, ← mapPoint_comp, ← mapPoint_comp]
      exact congrArg (mapPoint · _) (AlgHom.ext fun a ↦ f.commutes a))
  rw [Subsingleton.elim g' 1, one_smul, ← mapPoint_comp,
    Supplements.WebsterWilliamson.mapPoint_schemePoint,
    Supplements.WebsterWilliamson.mapPoint_schemePoint] at h₂
  have h₃ := Supplements.WebsterWilliamson.eq_of_map_comp_eq
    ((Supplements.WebsterWilliamson.schemePoint e).injective h₂)
  exact ⟨{ f' with commutes' := fun a ↦ congr(($h₃).hom a) }, AlgHom.ext fun c ↦ congr($h₁ c)⟩

/-- A smooth scheme over an affine open part of a variety is flat, also if it is of finite type over
an algebraic extension `F` of the base field. -/
theorem flat_of_mapPoint [Algebra.FiniteType k A] {F C : Type} [Field F] [Algebra k F] [CommRing C]
    [Algebra k C] {g : A →ₐ[k] C}
    (hC : IsSmooth (mapPoint g (Supplements.WebsterWilliamson.schemePoint e j))) {s : F →ₐ[k] C}
    (hs : s.toRingHom.FiniteType) : g.toRingHom.Flat := by
  have h := formallySmooth_of_mapPoint e hC
  let : Algebra A C := g.toRingHom.toAlgebra
  let : Algebra F C := s.toRingHom.toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : IsScalarTower k F C := .of_algebraMap_eq fun c ↦ (s.commutes c).symm
  have : Algebra.FormallySmooth A C := h
  have : Algebra.FiniteType F C := hs
  obtain ⟨n, t, ht⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType F C›
  let P := MvPolynomial (Fin n) F
  let f : A ⊗[k] P →ₐ[A] C :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A C) (t.restrictScalars k)
  have : IsNoetherianRing (P ⊗[k] A) := Algebra.FiniteType.isNoetherianRing P (P ⊗[k] A)
  have : IsNoetherianRing (A ⊗[k] P) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k P A).toRingEquiv
  exact Algebra.FormallySmooth.flat_of_algHom_of_isNoetherianRing f fun c ↦ by
    obtain ⟨x, rfl⟩ := ht c
    exact ⟨1 ⊗ₜ x, by simp [f]⟩

variable [Fintype k] [S.IsAlgebraic] [LocallyOfFiniteType X.hom] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {p : LisseEtale S F}

/-- **Generisations of a point of a variety lift to every smooth scheme over it.** -/
theorem generalizingMap_schemePoint : GeneralizingMap (schemePoint e p.point) := by
  intro P x hx
  obtain ⟨A, j, a, hj, hja⟩ := exists_algSpec_isOpenImmersion (schemePoint e p.point P)
  have hA : LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom := by
    rw [← Over.w j]
    infer_instance
  have : Algebra.FiniteType k A :=
    RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 hA)
  obtain ⟨q, f, -, ⟨T, rfl⟩, ⟨h⟩⟩ := exists_hom_scheme (F := F) e
    (Supplements.WebsterWilliamson.isSmooth_schemePoint e j) ⟨a, hja⟩
  let g : A →ₐ[k] q.ring := h.algHom.comp Algebra.TensorProduct.includeRight
  have hg : mapPoint g (Supplements.WebsterWilliamson.schemePoint e j) = q.point := by
    have h' := h.translation_smul
    rw [Subsingleton.elim h.translation 1, one_smul] at h'
    exact (mapPoint_comp ..).trans h'.symm
  have hf (T : PrimeSpectrum q.ring) : j.left (PrimeSpectrum.comap g.toRingHom T) =
      schemePoint e p.point (Weil.spectrumMap f T) := by
    rw [schemePoint_spectrumMap, ← hg, schemePoint_mapPoint]
    exact congr(($(e.inv_hom_id_app A) j).left (PrimeSpectrum.comap g.toRingHom T)).symm
  obtain ⟨z, hz, rfl⟩ := j.left.isOpenEmbedding.generalizingMap ((hf T).symm ▸ hx)
  obtain ⟨T', hT', rfl⟩ :=
    (flat_of_mapPoint e (hg ▸ q.isSmooth) q.finiteType).generalizingMap_comap hz
  exact ⟨_, hT'.map (Weil.spectrumMap f).continuous, (hf T').symm⟩

/-- Over an irreducible part `s` of a variety, every point of a smooth scheme has a generisation
over a given nonempty open part of `s`. -/
theorem exists_specializes_of_isIrreducible {s W : Set X.left} (hs : IsIrreducible s)
    (hs' : IsLocallyClosed s) (hW : IsOpen W) (h : (s ∩ W).Nonempty) {P : PrimeSpectrum p.ring}
    (hP : schemePoint e p.point P ∈ s) : ∃ P', P' ⤳ P ∧ schemePoint e p.point P' ∈ s ∩ W := by
  have hη := hs.isGenericPoint_genericPoint_closure
  obtain ⟨P', hP', h'⟩ := generalizingMap_schemePoint e (hη.specializes (subset_closure hP))
  refine ⟨P', hP', h' ▸ ⟨?_, (hη.mem_open_set_iff hW).2 (h.mono (by gcongr; exact subset_closure))⟩⟩
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hs'
  exact ⟨(hη.mem_open_set_iff hU).2 (hs.1.mono fun x hx ↦ ⟨subset_closure hx, hx.1⟩),
    closure_minimal Set.inter_subset_right hZ hη.mem⟩

end FurtherNotions.WebsterWilliamson
