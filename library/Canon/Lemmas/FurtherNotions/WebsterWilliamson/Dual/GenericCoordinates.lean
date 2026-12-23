import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.FreeValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.ClosedCoordinates

/-!
# Smooth coordinates near a general point of a closed subscheme

Let `U` and `V` be open parts of a smooth affine scheme over a finite field. If `V` is not contained
in `U`, it has an open part with a point outside `U`, where the points outside `U` are the zeros of
smooth coordinates.

## Main results

* `RefinedNotions.exists_smoothCoordinates`
-/

open WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology

namespace RefinedNotions

variable {k : Type} [Field k] {S : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)]
  {B : Type} [CommRing B] [Algebra k B] {y : S.Points B}
  (hy : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Bijective fun f : B →ₐ[k] A ↦ mapPoint f y)

include hy

/-- The functions on an affine scheme. -/
theorem exists_semiInvariant (b : B) : ∃ c : SemiInvariant S,
    ∀ (A : Type) [CommRing A] [Algebra k A] (f : B →ₐ[k] A), c.value (mapPoint f y) = f b := by
  let e (A : Type) [CommRing A] [Algebra k A] := Equiv.ofBijective _ (hy A)
  refine ⟨.ofSubsingleton (fun A _ _ z ↦ (e A).symm z b) fun A A' _ _ _ _ g z ↦ ?_,
    fun A _ _ f ↦ congr($((e A).symm_apply_apply f) b)⟩
  obtain ⟨f, rfl⟩ := (e A).surjective z
  have h : mapPoint g (e A f) = e A' (g.comp f) := (mapPoint_comp ..).symm
  rw [h, (e A).symm_apply_apply, (e A').symm_apply_apply]
  rfl

/-- The smooth maps to an affine scheme are given by smooth algebras. -/
theorem formallySmooth_of_isSmooth {R : Type} [CommRing R] [Algebra k R] [Algebra B R]
    [IsScalarTower k B R] (h : IsSmooth (mapPoint (IsScalarTower.toAlgHom k B R) y)) :
    Algebra.FormallySmooth B R := by
  refine .of_comp_surjective fun Q _ _ I hI f ↦ ?_
  let : Algebra k Q := Algebra.compHom Q (algebraMap k B)
  have : IsScalarTower k B Q := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨f', g, h₁, -, h₂⟩ := h Q I hI (mapPoint (IsScalarTower.toAlgHom k B Q) y)
    (f.restrictScalars k) 1 (by
      rw [one_smul, ← mapPoint_comp, ← mapPoint_comp]
      exact congrArg (mapPoint · y) (AlgHom.ext f.commutes))
  rw [Subsingleton.elim g 1, one_smul, ← mapPoint_comp] at h₂
  exact ⟨⟨f'.toRingHom, fun b ↦ congr($((hy Q).1 h₂) b)⟩, AlgHom.ext fun r ↦ congr($h₁ r)⟩

/-- **A closed subscheme of a smooth affine scheme has smooth coordinates near a general point.** -/
theorem exists_smoothCoordinates [Fintype k] [Algebra.Smooth k B] (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {U V : OpenPart S} (hVU : ¬ V.1 ≤ U.1) :
    ∃ (W : OpenPart S) (r : ℕ) (c : Fin r → SemiInvariant S), W.1 ≤ V.1 ∧ ¬ W.1 ≤ U.1 ∧
      (∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ W.1 A →
        (x ∈ U.1 A ↔ Ideal.span (Set.range fun i ↦ (c i).value x) = ⊤)) ∧
      ∀ p : Chart S F, p.point ∈ W.1 p.ring → ∀ i, IsSmoothCoordinate F
        (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)) := by
  obtain ⟨I, hI⟩ := U.2 B y
  obtain ⟨J, hJ⟩ := V.2 B y
  obtain ⟨P, hP, b, hb, hbP⟩ : ∃ P ∈ I.minimalPrimes, ∃ b ∈ J, b ∉ P := by
    by_contra! h
    refine hVU fun A _ _ x hx ↦ ?_
    obtain ⟨f, rfl⟩ := (hy A).2 x
    refine (hI A f).2 (Ideal.radical_eq_top.1 (top_le_iff.1 (((hJ A f).1 hx).ge.trans
      ((Ideal.map_mono ?_).trans (Ideal.map_radical_le f)))))
    rw [← Ideal.sInf_minimalPrimes]
    exact le_sInf fun P hP b hb ↦ h P hP b hb
  have := hP.isPrime
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨r, c, D, g, hg, hc, hdet, hgI⟩ := exists_derivation_det_dvd_of_mem_minimalPrimes (k := k)
    I.radical_isRadical (I.radical_minimalPrimes.ge hP)
  choose s hs using exists_semiInvariant hy
  have hW {A : Type} [CommRing A] [Algebra k A] {f : B →ₐ[k] A}
      (hf : mapPoint f y ∈ (s (b * g)).openPart.1 A) : IsUnit (f b) ∧ IsUnit (f g) := by
    rw [← IsUnit.mul_iff, ← map_mul, ← hs]
    exact hf
  refine ⟨(s (b * g)).openPart, r, fun i ↦ s (c i), fun A _ _ x hx ↦ ?_, fun h ↦ ?_,
    fun A _ _ x hx ↦ ?_, fun p hp i ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := (hy A).2 x
    exact (hJ A f).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hb) (hW hx).1)
  · let f := IsScalarTower.toAlgHom k B P.ResidueField
    have hf {a : B} : f a = 0 ↔ a ∈ P := Ideal.algebraMap_residueField_eq_zero
    have h₁ : mapPoint f y ∈ (s (b * g)).openPart.1 P.ResidueField := by
      refine IsUnit.mk0 _ ?_
      rw [hs, ne_eq, hf]
      exact fun h ↦ (hP.isPrime.mem_or_mem h).elim hbP hg
    exact bot_ne_top (α := Ideal P.ResidueField) (top_le_iff.1 (((hI _ f).1 (h _ _ _ h₁)).ge.trans
      (Ideal.map_le_iff_le_comap.2 fun a ha ↦ hf.2 (hP.le ha))))
  · obtain ⟨f, rfl⟩ := (hy A).2 x
    simp only [hs]
    rw [hI]
    refine ⟨fun h ↦ top_le_iff.1 (h.ge.trans (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)),
      fun h ↦ Ideal.radical_eq_top.1 (top_le_iff.1 (h.ge.trans ((Ideal.span_le.2 ?_).trans
        (Ideal.map_radical_le f))))⟩
    · rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (hW hx).2, ← map_mul, Set.range_comp' f c,
        ← Ideal.map_span]
      exact Ideal.mem_map_of_mem f (hgI a (Ideal.le_radical ha))
    · rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (hc i)
  · obtain ⟨f, hf : mapPoint f y = p.point⟩ := (hy p.ring).2 p.point
    let : Algebra B p.ring := f.toAlgebra
    have : IsScalarTower k B p.ring := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
    have := formallySmooth_of_isSmooth hy (R := p.ring) (hf ▸ p.isSmooth)
    refine p.isSmoothCoordinate_of_isUnit_det (c := c) (fun i ↦ ?_) (D := D) ?_ i
    · rw [← hf, hs]
      rfl
    · exact isUnit_of_dvd_unit (map_dvd f hdet) (hW (hf ▸ hp)).2

end RefinedNotions
