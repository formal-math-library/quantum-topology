/-
Framed representations are given by matrices near every prime.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.FramedMatrices
import Canon.Lemmas.FockGoncharov.ModuliStack.Generators

/-!
# Matrices of framed representations near a prime

## Main results

* `FockGoncharov.FramedMatrices.exists_representation_away`
-/

open Matrix CategoryTheory
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

variable {m g n : ℕ} {R : Type*} [CommRing R]

theorem MatrixAut.map_map {S T : Type*} [CommRing S] [CommRing T] (f : R →+* S) (h : S →+* T)
    (e : MatrixAut m R) : map h (map f e) = map (h.comp f) e :=
  ext_map (h.comp f) fun a => by
    rw [map_apply_map]
    exact (congrArg (map h (map f e)) (Matrix.map_map (M := a) (f := f) (g := h)).symm).trans
      ((map_apply_map _ _ _).trans (congrArg (fun b => Matrix.map b h) (map_apply_map _ _ _)))

/-- Near every prime finitely many automorphisms of the algebra of matrices are conjugations. -/
theorem MatrixAut.exists_forall_map_away_eq_conj {ι : Type*} [Finite ι] (e : ι → MatrixAut m R)
    (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal, ∃ u : ι → GL (Fin m) (Localization.Away f),
      ∀ i, map (algebraMap R (Localization.Away f)) (e i) = conj (u i) := by
  have := Fintype.ofFinite ι
  choose f hf u hu using fun i => exists_map_away_eq_conj (e i) p
  refine ⟨∏ i, f i, fun h => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := (p.2.prod_mem_iff).1 h
    exact hf i hi
  · have h (i) : IsUnit (algebraMap R (Localization.Away (∏ i, f i)) (f i)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))
        (IsLocalization.Away.algebraMap_isUnit (∏ i, f i))
    refine ⟨fun i => GeneralLinearGroup.map (IsLocalization.Away.lift (f i) (h i)) (u i),
      fun i => ?_⟩
    rw [← map_conj, ← hu, map_map, IsLocalization.Away.lift_comp]

namespace FramedMatrices

/-- Invertible matrices that give the values and flags of a framed representation are matrices of
this framed representation. -/
theorem exists_representation_eq_of_conj
    (r : FramedRepresentation (MatrixAut m R) (MatrixAut.borel m R) g n
      (some : Fin n → Option (Fin n)))
    {a b : Fin g → GL (Fin m) R} {c h : Fin n → GL (Fin m) R}
    (ha : ∀ i, r.α i = MatrixAut.conj (a i)) (hb : ∀ i, r.β i = MatrixAut.conj (b i))
    (hc : ∀ k, r.γ k = MatrixAut.conj (c k))
    (hh : ∀ k, r.flag k = (MatrixAut.conj (h k) : MatrixAut m R)) :
    ∃ y : FramedMatrices m g n R, y.representation = r ∧ y.a = a ∧ y.b = b ∧ y.h = h ∧
      ∀ k, y.h k * y.t k * (y.h k)⁻¹ = c k := by
  have ht (k : Fin n) : ((h k)⁻¹ * c k * h k).1.BlockTriangular id := by
    rw [← Matrix.IsUpperTriangular, ← MatrixAut.conj_mem_borel_iff]
    have h1 := r.mem_stabilizer k k rfl
    rw [hh, hc, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq] at h1
    simpa [mul_assoc] using h1
  have hγ (k : Fin n) : h k * ((h k)⁻¹ * c k * h k) * (h k)⁻¹ = c k := by group
  obtain ⟨u, hu⟩ : surfaceWord a b c ∈ (GeneralLinearGroup.scalar (Fin m)).range := by
    rw [← GeneralLinearGroup.center_eq_range_scalar, ← ProjGenLinGroup.mk_eq_one,
      ← map_one ProjGenLinGroup.mk, ← MatrixAut.conj_eq_conj_iff, map_one, map_surfaceWord]
    simp only [← ha, ← hb, ← hc]
    exact r.relation
  refine ⟨⟨a, b, h, fun k => (h k)⁻¹ * c k * h k, u, ht, ?_⟩, ?_, rfl, rfl, rfl, hγ⟩
  · simp only [hγ, hu]
  · refine FramedRepresentation.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)
      (funext fun k => ?_) (funext fun k => (hh k).symm)
    exact (congrArg MatrixAut.conj (hγ k)).trans (hc k).symm

/-- Over a local ring every framed representation has matrices. -/
theorem exists_representation_eq [IsLocalRing R]
    (r : FramedRepresentation (MatrixAut m R) (MatrixAut.borel m R) g n
      (some : Fin n → Option (Fin n))) :
    ∃ y : FramedMatrices m g n R, y.representation = r := by
  choose a ha using fun i => MatrixAut.conj_surjective (r.α i)
  choose b hb using fun i => MatrixAut.conj_surjective (r.β i)
  choose c hc using fun k => MatrixAut.conj_surjective (r.γ k)
  choose e he using fun k => QuotientGroup.mk_surjective (r.flag k)
  choose h hh using fun k => MatrixAut.conj_surjective (e k)
  obtain ⟨y, hy, -⟩ := exists_representation_eq_of_conj r (fun i => (ha i).symm)
    (fun i => (hb i).symm) (fun k => (hc k).symm) fun k => (he k).symm.trans
      (congrArg _ (hh k).symm)
  exact ⟨y, hy⟩

/-- **Near every prime a framed representation has matrices.** -/
theorem exists_representation_away {R : CommAlgCat.{0} ℚ}
    (r : FramedRepresentation (MatrixAut m R) (MatrixAut.borel m R) g n
      (some : Fin n → Option (Fin n)))
    (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal, ∃ y : FramedMatrices m g n (Localization.Away f),
      y.representation = FramedRepresentation.mapPoints (𝒢 := projectiveLinear m)
        (ComplementaryLemmas.toAway f) (projectiveBorel_le_comap _) r := by
  choose e he using fun k => QuotientGroup.mk_surjective (r.flag k)
  obtain ⟨f, hf, u, hu⟩ := MatrixAut.exists_forall_map_away_eq_conj
    (Sum.elim r.α (Sum.elim r.β (Sum.elim r.γ e))) p
  obtain ⟨y, hy, -⟩ := exists_representation_eq_of_conj
    (FramedRepresentation.mapPoints (𝒢 := projectiveLinear m) (ComplementaryLemmas.toAway f)
      (projectiveBorel_le_comap _) r)
    (fun i => hu (.inl i)) (fun i => hu (.inr (.inl i))) (fun k => hu (.inr (.inr (.inl k))))
    (h := fun k => u (.inr (.inr (.inr k)))) fun k => by
      refine Eq.trans (b := FramedRepresentation.flagMap (𝒢 := projectiveLinear m)
        (ℬ := projectiveBorel m) (ComplementaryLemmas.toAway f) (projectiveBorel_le_comap _)
          (r.flag k)) rfl ?_
      rw [← he]
      exact congrArg QuotientGroup.mk (hu (.inr (.inr (.inr k))))
  exact ⟨f, hf, y, hy⟩

end FramedMatrices

end FockGoncharov
