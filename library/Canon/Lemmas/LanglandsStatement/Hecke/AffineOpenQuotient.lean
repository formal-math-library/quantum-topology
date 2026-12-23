import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Quotients of affine opens of a spectrum

Let `V` be an affine open of `Spec S` and `J` an ideal of `S`.  If `V` contains the points of
`V(J)` at which `γ` does not vanish, then modulo `J` the functions on `V` are those of `S` up to
powers of `γ`.  If `V` is the complement of `V(J)` for a finitely generated `J`, poles along `J`
are bounded and `J` generates the unit ideal on `V`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.exists_pow_mul_sub_mem`
* `AlgebraicGeometry.IsAffineOpen.exists_pow_mul_mem`
* `AlgebraicGeometry.IsAffineOpen.exists_pow_forall_mul_mem_range`
* `AlgebraicGeometry.IsAffineOpen.map_eq_top_of_compl_zeroLocus`
* `AlgebraicGeometry.IsAffineOpen.flat_algebraMap`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.IsAffineOpen

variable {S : CommRingCat.{u}} {V : (Spec S).Opens}

/-- Restriction between opens of a spectrum commutes with the maps from the ring. -/
theorem map_algebraMap_Spec {W : (Spec S).Opens} (h : W ≤ V) (s : S) :
    (Spec S).presheaf.map (homOfLE h).op (algebraMap S Γ(Spec S, V) s) =
      algebraMap S Γ(Spec S, W) s := by
  rw [algebraMap_Spec_obj, algebraMap_Spec_obj, ← CategoryTheory.comp_apply, Category.assoc,
    ← Functor.map_comp]
  rfl

/-- A function of the ring lying in `J` on an affine open lies in it after multiplication by a
power of `γ`, when the open contains the zero locus off that of `γ`. -/
theorem exists_pow_mul_mem {J : Ideal S} {γ : S}
    (hJ : ∀ p : Spec S, J ≤ p.asIdeal → γ ∉ p.asIdeal → p ∈ V) {s : S}
    (hs : algebraMap S Γ(Spec S, V) s ∈ J.map (algebraMap S Γ(Spec S, V))) :
    ∃ N : ℕ, γ ^ N * s ∈ J := by
  let 𝔞 : Ideal S := Submodule.comap (LinearMap.toSpanSingleton S S s) J
  suffices γ ∈ 𝔞.radical from this
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  by_contra hγ
  have hpJ : J ≤ p.asIdeal := fun j hj =>
    hp (show j • s ∈ J by rw [smul_eq_mul]; exact J.mul_mem_right _ hj)
  obtain ⟨_, ⟨b, rfl⟩, hpb, hbV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (hJ p hpJ hγ) V.isOpen
  obtain ⟨D, hD⟩ : ∃ D : (Spec S).Opens, D = (PrimeSpectrum.basicOpen b : (Spec S).Opens) :=
    ⟨_, rfl⟩
  have : IsLocalization.Away b Γ(Spec S, D) := by
    subst hD
    infer_instance
  have hle : D ≤ V := hD.le.trans hbV
  have hb : algebraMap S Γ(Spec S, D) s ∈ J.map (algebraMap S Γ(Spec S, D)) := by
    have e : ((Spec S).presheaf.map (homOfLE hle).op).hom.comp (algebraMap S Γ(Spec S, V)) =
        algebraMap S _ := RingHom.ext (map_algebraMap_Spec hle)
    rw [← e, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hs
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers b) _ J s).1 hb
  exact hpb (p.isPrime.mem_of_pow_mem m (hp (show b ^ m • s ∈ J by rw [smul_eq_mul]; exact hm)))

variable (hV : IsAffineOpen V)
include hV

/-- An affine open of a spectrum is that of its functions, mapped by restriction. -/
theorem fromSpec_eq_SpecMap_algebraMap :
    hV.fromSpec = Spec.map (CommRingCat.ofHom (algebraMap S Γ(Spec S, V))) := by
  refine ((isAffineOpen_top (Spec S)).map_fromSpec hV (homOfLE le_top).op).symm.trans ?_
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  exact (Spec.map_comp _ _).symm

/-- The functions on an affine open are flat. -/
theorem flat_algebraMap : Module.Flat S Γ(Spec S, V) := by
  have h : Flat (Spec.map (CommRingCat.ofHom (algebraMap S Γ(Spec S, V)))) := by
    rw [← hV.fromSpec_eq_SpecMap_algebraMap]
    have := hV.isOpenImmersion_fromSpec
    infer_instance
  exact RingHom.flat_algebraMap_iff.1 (Flat.SpecMap_iff.1 h)

/-- A function on an affine open becomes one of the ring after multiplication by a power of `b`,
when the basic open of `b` lies in it. -/
theorem exists_pow_mul_eq {b : S} {D : (Spec S).Opens}
    (hD : D = (PrimeSpectrum.basicOpen b : (Spec S).Opens)) (hb : D ≤ V) (t : Γ(Spec S, V)) :
    ∃ (p : ℕ) (a : S), algebraMap S Γ(Spec S, V) b ^ p * t = algebraMap S _ a := by
  have e : D = (Spec S).basicOpen (algebraMap S Γ(Spec S, V) b) := by
    rw [algebraMap_Spec_obj]
    show D = (Spec S).basicOpen ((Spec S).presheaf.map _ ((Scheme.ΓSpecIso S).inv b))
    rw [Scheme.basicOpen_res, basicOpen_eq_of_affine, ← hD]
    exact (inf_eq_right.2 hb).symm
  have hl := hV.isLocalization_of_eq_basicOpen (algebraMap S Γ(Spec S, V) b) (homOfLE hb) e
  have hs : IsLocalization.Away b Γ(Spec S, D) := by
    subst hD
    infer_instance
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers b)
    ((Spec S).presheaf.map (homOfLE hb).op t)
  let _ := ((Spec S).presheaf.map (homOfLE hb).op).hom.toAlgebra
  have h0 : algebraMap Γ(Spec S, V) Γ(Spec S, D)
      (algebraMap S Γ(Spec S, V) b ^ m * t - algebraMap S Γ(Spec S, V) a) = 0 := by
    show (Spec S).presheaf.map (homOfLE hb).op _ = 0
    rw [map_sub, map_mul, map_pow, map_algebraMap_Spec hb, map_algebraMap_Spec hb, sub_eq_zero,
      ← map_pow, mul_comm]
    exact ha
  obtain ⟨⟨_, q, rfl⟩, hq⟩ := (@IsLocalization.map_eq_zero_iff _ _
    (Submonoid.powers (algebraMap S Γ(Spec S, V) b)) _ _ _ hl _).1 h0
  refine ⟨q + m, b ^ q * a, sub_eq_zero.1 (Eq.trans ?_ hq)⟩
  rw [map_mul, map_pow]
  ring

/-- Modulo an ideal, functions on an affine open are those of the ring up to powers of `γ`, when
the open contains its zero locus off that of `γ`. -/
theorem exists_pow_mul_sub_mem {J : Ideal S} {γ : S}
    (hJ : ∀ p : Spec S, J ≤ p.asIdeal → γ ∉ p.asIdeal → p ∈ V) (t : Γ(Spec S, V)) :
    ∃ (N : ℕ) (s : S), algebraMap S Γ(Spec S, V) γ ^ N * t - algebraMap S _ s ∈
      J.map (algebraMap S Γ(Spec S, V)) := by
  obtain ⟨M, b, hbV, hbγ⟩ : ∃ (M : ℕ) (b : S),
      (PrimeSpectrum.basicOpen b : (Spec S).Opens) ≤ V ∧ γ ^ M - b ∈ J := by
    let C : Set (PrimeSpectrum S) := {p | (p : Spec S) ∉ V}
    have hC : IsClosed C := V.isOpen.isClosed_compl
    have hrad : γ ∈ (PrimeSpectrum.vanishingIdeal C ⊔ J).radical := by
      rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      rw [PrimeSpectrum.zeroLocus_sup, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        hC.closure_eq] at hp
      by_contra hγ
      exact hp.1 (hJ p hp.2 hγ)
    obtain ⟨M, hM⟩ := hrad
    obtain ⟨b, hb, j, hj, hbj⟩ := Submodule.mem_sup.1 hM
    refine ⟨M, b, fun p hp => ?_, by rw [← hbj, add_sub_cancel_left]; exact hj⟩
    by_contra hpV
    exact hp ((PrimeSpectrum.mem_vanishingIdeal _ _).1 hb p hpV)
  obtain ⟨p, a, ha⟩ := hV.exists_pow_mul_eq rfl hbV t
  refine ⟨M * p, a, ?_⟩
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (γ ^ M) b p
  rw [← ha, ← sub_mul, pow_mul, ← map_pow, ← map_pow, ← map_pow, ← map_sub, hc, map_mul,
    mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hbγ)

/-- Off the zero locus of a finitely generated ideal poles are bounded by its powers. -/
theorem exists_pow_forall_mul_mem_range {J : Ideal S} (hJ : J.FG)
    (hVJ : ∀ p : Spec S, p ∈ V ↔ ¬J ≤ p.asIdeal) (x : Γ(Spec S, V)) :
    ∃ N, ∀ t ∈ J ^ N, algebraMap S Γ(Spec S, V) t * x ∈
      (algebraMap S Γ(Spec S, V)).range := by
  let 𝔞 : Ideal S := Submodule.comap
    ((LinearMap.mulRight S x).comp (Algebra.linearMap S Γ(Spec S, V)))
    (LinearMap.range (Algebra.linearMap S Γ(Spec S, V)))
  have hrad : J ≤ 𝔞.radical := fun b hb => by
    have hle : (PrimeSpectrum.basicOpen b : (Spec S).Opens) ≤ V :=
      fun p hp => (hVJ p).2 fun h => hp (h hb)
    obtain ⟨p, a, ha⟩ := hV.exists_pow_mul_eq rfl hle x
    exact ⟨p, a, by simpa using ha.symm⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hJ
  exact ⟨N, fun t ht => hN ht⟩

/-- The ideal of the complement of an affine open generates the unit ideal on it. -/
theorem map_eq_top_of_compl_zeroLocus {J : Ideal S}
    (hVJ : ∀ p : Spec S, p ∈ V ↔ ¬J ≤ p.asIdeal) :
    J.map (algebraMap S Γ(Spec S, V)) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have h : hV.fromSpec ⟨m, hm.isPrime⟩ ∈ V := hV.range_fromSpec.subset ⟨_, rfl⟩
  rw [hV.fromSpec_eq_SpecMap_algebraMap] at h
  exact (hVJ _).1 h fun j hj => hle (Ideal.mem_map_of_mem (algebraMap S Γ(Spec S, V)) hj)

end AlgebraicGeometry.IsAffineOpen
