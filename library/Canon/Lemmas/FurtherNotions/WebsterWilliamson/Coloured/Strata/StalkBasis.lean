import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Represents
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.IteratedExtension

/-!
# Sheaves whose stalks have a basis of global classes

Let some global sections of the `ℓ`-adic sheaf on the charts of a quotient stack be given, up to
twists. Let those that belong to a point be a basis of the sections near this point, over the ring
modulo the power of `ℓ` of the level. Then the sheaf is constructible and has no torsion. A complex
whose cohomology sheaves are of this kind is constructible.

The cohomology sheaves of the direct image of a constant sheaf under a fibration in flag varieties
over each stratum are of this kind: their stalks have a basis of characteristic classes.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsStalkBasis ℓ G u s N`: near each point `T`, the sections `s i` for
  `i` in `N T` are a basis of the sections of `G`.

## Main results

* `FurtherNotions.WebsterWilliamson.IsStalkBasis.isConstructible`
* `FurtherNotions.WebsterWilliamson.constructibleComplex_of_isStalkBasis`
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A section that vanishes near all points is zero. -/
theorem eq_zero_of_vanishesAt {G : Charts.WeilSheaf S F R} {p : Chart S F} {t : G.obj.obj (op p)}
    (h : ∀ T, VanishesAt G t T) : t = 0 := by
  refine section_ext G (T := Sieve.generate fun q f ↦ G.obj.map f.op t = 0) (fun T ↦ ?_) ?_
  · obtain ⟨q, f, hf, hT, h⟩ := h T
    exact ⟨q, f, Sieve.le_generate _ _ _ h, hf, hT⟩
  · rintro q _ ⟨r, f, g, hg, rfl⟩
    rw [op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, hg, map_zero, map_zero]

/-- Sections of a sheaf on all charts are compatible with the maps of charts, up to powers of the
units `u i`. Near every point `T` of a chart, those with an index in the finite set `N T` are a
basis of the sections over the quotient of the ring `R` by the power of `ℓ` that belongs to the
level. -/
structure IsStalkBasis (ℓ : ℕ) (G : Charts.WeilSheaf S F R) {ι : Type*} (u : ι → Rˣ)
    (s : ι → ∀ p : Chart S F, G.obj.obj (op p))
    (N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι) : Prop where
  map_eq {p q : Chart S F} (f : p ⟶ q) (i : ι) :
    G.obj.map f.op (s i q) = ((u i ^ f.power : Rˣ) : R) • s i p
  comap_eq {p q : Chart S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring) :
    N (T.comap f.algHom.toRingHom) = N T
  exists_isOpen {p : Chart S F} {Z : Set (PrimeSpectrum p.ring)} : IsClosed Z → IsIrreducible Z →
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ ∀ P ∈ Z ∩ U, ∀ Q ∈ Z ∩ U, N P = N Q
  exists_vanishesAt {p : Chart S F} (t : G.obj.obj (op p)) (T : PrimeSpectrum p.ring) :
    ∃ a : ι → R, VanishesAt G (t - ∑ i ∈ N T, a i • s i p) T
  vanishesAt_iff {p : Chart S F} (a : ι → R) (T : PrimeSpectrum p.ring) :
    VanishesAt G (∑ i ∈ N T, a i • s i p) T ↔ ∀ i ∈ N T, (ℓ : R) ^ p.level ∣ a i

namespace IsStalkBasis

variable {ℓ : ℕ} {G : Charts.WeilSheaf S F R} {ι : Type*} {u : ι → Rˣ}
  {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
  {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} (h : IsStalkBasis ℓ G u s N)

include h

theorem vanishesAt_smul {p : Chart S F} (t : G.obj.obj (op p)) (T : PrimeSpectrum p.ring) :
    VanishesAt G ((ℓ : R) ^ p.level • t) T := by
  obtain ⟨a, ha⟩ := h.exists_vanishesAt t T
  have h₁ := (vanishing G T).smul_mem ((ℓ : R) ^ p.level) ha
  have h₂ : ∑ i ∈ N T, ((ℓ : R) ^ p.level * a i) • s i p ∈ vanishing G T :=
    (h.vanishesAt_iff _ T).2 fun i _ ↦ dvd_mul_right _ _
  have h₃ := (vanishing G T).add_mem h₁ h₂
  rwa [smul_sub, Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _,
    sub_add_cancel] at h₃

theorem smul_eq_zero {p : Chart S F} (t : G.obj.obj (op p)) : (ℓ : R) ^ p.level • t = 0 :=
  eq_zero_of_vanishesAt (h.vanishesAt_smul t)

theorem finite_of_fg (hR : ∀ n, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ n)) {p : Chart S F}
    {V : Submodule R (G.obj.obj (op p))} (hV : V.FG) : Finite V := by
  let I := Ideal.span {(ℓ : R)} ^ p.level
  have hI : Module.IsTorsionBySet R V I := fun v a ↦ Subtype.ext (by
    have ha : a.1 ∈ Ideal.span {(ℓ : R)} ^ p.level := a.2
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    exact (congrArg (· • v.1) (hc.trans (mul_comm _ _))).trans ((mul_smul _ _ _).trans
      ((congrArg (c • ·) (h.smul_eq_zero v.1)).trans (smul_zero c))))
  let := hI.module
  have := hI.isScalarTower (S := R)
  have : Module.Finite R V := Module.Finite.iff_fg.2 hV
  have : Module.Finite (R ⧸ I) V := .of_restrictScalars_finite R _ _
  have := hR p.level
  exact Module.finite_of_finite (R ⧸ I)

theorem map_sum {p q : Chart S F} (f : p ⟶ q) (a : ι → R) (J : Finset ι) :
    G.obj.map f.op (∑ i ∈ J, a i • s i q) =
      ∑ i ∈ J, (a i * ((u i ^ f.power : Rˣ) : R)) • s i p := by
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, h.map_eq, smul_smul]

/-- Combinations of the sections are equal, if they are equal near a point. -/
theorem sum_eq_sum {p r : Chart S F} (hr : p.level = r.level) {T : PrimeSpectrum r.ring}
    {J : Finset ι} (hJ : N T = J) {a b : ι → R} {t : G.obj.obj (op r)}
    (hT : t - ∑ i ∈ J, a i • s i r - (t - ∑ i ∈ J, b i • s i r) ∈ vanishing G T) :
    ∑ i ∈ J, b i • s i p = ∑ i ∈ J, a i • s i p := by
  subst hJ
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib] at hT
  simp only [← sub_smul] at hT
  refine Finset.sum_congr rfl fun i hi ↦ sub_eq_zero.1 ?_
  obtain ⟨c, hc⟩ := (h.vanishesAt_iff (fun i ↦ b i - a i) T).1 hT i hi
  rw [← sub_smul, hc, ← hr, mul_comm, mul_smul, h.smul_eq_zero, smul_zero]

/-- A sheaf with such sections is locally constant where their indices are the same. -/
theorem isLocallyConstantOn (hR : ∀ n, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ n)) {p : Chart S F}
    {Z : Set (PrimeSpectrum p.ring)} (hZ : ∀ P ∈ Z, ∀ Q ∈ Z, N P = N Q) :
    IsLocallyConstantOn G Z := fun P hP ↦ by
  let V := Submodule.span R ((s · p) '' (N P : Set ι))
  refine ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, V, h.finite_of_fg hR (Submodule.fg_span
    ((N P).finite_toSet.image _)), fun r g hg t T hT ↦ ?_⟩
  have hN : N T = N P := by
    rw [← h.comap_eq g, hZ P hP _ hT]
    exact congrArg (fun g : r ⟶ p ↦ N (T.comap g.algHom.toRingHom)) (Category.comp_id g).symm
  have hs (a : ι → R) : G.obj.map g.op (∑ i ∈ N P, a i • s i p) = ∑ i ∈ N P, a i • s i r := by
    rw [h.map_sum, hg.power_eq]
    simp only [zpow_zero, Units.val_one, mul_one]
  obtain ⟨a, ha⟩ := h.exists_vanishesAt t T
  refine ⟨⟨∑ i ∈ N P, a i • s i p, Submodule.sum_mem _ fun i hi ↦ V.smul_mem _
    (Submodule.subset_span ⟨i, hi, rfl⟩)⟩, ?_, ?_⟩
  · change VanishesAt G (t - G.obj.map g.op _) T
    rwa [hs, ← hN]
  · rintro ⟨v, hv⟩ hv'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun R).1 hv
    let b : ι → R := Function.extend Subtype.val c 0
    have hc : ∑ i, c i • s i p = ∑ i ∈ N P, b i • s i p := by
      rw [← Finset.sum_coe_sort (N P)]
      exact Finset.sum_congr rfl fun i _ ↦
        congrArg (· • s i p) (Subtype.val_injective.extend_apply c 0 i).symm
    have hb : VanishesAt G (t - G.obj.map g.op (∑ i ∈ N P, b i • s i p)) T := hc ▸ hv'
    rw [hs] at hb
    rw [hN] at ha
    exact Subtype.ext <| hc.trans (h.sum_eq_sum hg.level_eq.symm hN ((vanishing G T).sub_mem ha hb))

/-- Such a sheaf is compatible with inverse images and with the levels. -/
theorem isReduction {p q : Chart S F} (f : p ⟶ q) : IsReduction ℓ G f := fun T ↦ by
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨fun ht ↦ ?_, fun ⟨q', b, v, hb, ⟨Q, hQ⟩, hv⟩ ↦ ?_⟩⟩
  · obtain ⟨a, p', g, hg, hT, ha⟩ := h.exists_vanishesAt t T
    refine ⟨p', q, g, 𝟙 q, g ≫ f, ∑ i ∈ N T, (a i * ((u i ^ f.power)⁻¹ : Rˣ)) • s i q, hg, .id, hT,
      (Category.comp_id _).symm, ?_⟩
    rw [map_sub, sub_eq_zero] at ha
    rw [op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, h.map_sum, ha]
    simp only [mul_assoc, Units.inv_mul, mul_one]
  · obtain ⟨a, ha⟩ := h.exists_vanishesAt t (T.comap f.algHom.toRingHom)
    have h₁ := ha.map f
    rw [map_sub, h.map_sum, h.comap_eq] at h₁
    have h₂ := (vanishing G T).sub_mem ht h₁
    rw [sub_sub_cancel] at h₂
    have h₃ (i) (hi : i ∈ N T) : (ℓ : R) ^ p.level ∣ a i :=
      (Units.dvd_mul_right).1 ((h.vanishesAt_iff _ T).1 h₂ i hi)
    rw [h.comap_eq] at ha
    obtain ⟨q', b, hb, hT, ha⟩ := ha
    choose! c hc using h₃
    refine ⟨q', b, ∑ i ∈ N T, c i • s i q', hb, hT, ?_⟩
    rw [map_sub, sub_eq_zero, h.map_sum, hb.power_eq] at ha
    rw [ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hc i hi, zpow_zero, Units.val_one, mul_one, mul_smul]
  · obtain ⟨r, g, f', T', hg, e, hT, -⟩ := hb.exists_pullback (f := f) T Q hQ.symm
    refine ⟨r, g, hg, ⟨T', hT⟩, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e, op_comp, Functor.map_comp,
      ConcreteCategory.comp_apply, hv, map_smul, ← hg.level_eq, h.smul_eq_zero]

/-- A sheaf with such sections is constructible. -/
theorem isConstructible (hR : ∀ n, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ n)) :
    Charts.IsConstructible ℓ G :=
  isConstructible_levelSystem ⟨fun _ _ hZ hZ' ↦ (h.exists_isOpen hZ hZ').imp fun _ hU ↦
    ⟨hU.1, hU.2.1, h.isLocallyConstantOn hR hU.2.2⟩, h.isReduction⟩

/-- If `ℓ` kills a section, then its image in the sheaf of the next smaller level is zero. -/
theorem map_eq_zero (hℓ : IsLeftRegular (ℓ : R)) {p q : Chart S F} (f : p ⟶ q)
    (hq : q.level = p.level + 1) {t : G.obj.obj (op q)} (ht : (ℓ : R) • t = 0) :
    G.obj.map f.op t = 0 := eq_zero_of_vanishesAt fun T ↦ by
  obtain ⟨a, ha⟩ := h.exists_vanishesAt t (T.comap f.algHom.toRingHom)
  have h₁ := (vanishing G _).smul_mem (ℓ : R) ha
  rw [smul_sub, ht, zero_sub, neg_mem_iff, Finset.smul_sum] at h₁
  simp only [smul_smul] at h₁
  have h₂ := (h.vanishesAt_iff (fun i ↦ (ℓ : R) * a i) _).1 h₁
  have h₃ := ha.map f
  rw [map_sub, h.map_sum, h.comap_eq] at h₃
  refine ((vanishing G T).sub_mem_iff_left ((h.vanishesAt_iff _ T).2 fun i hi ↦ ?_)).1 h₃
  obtain ⟨c, hc⟩ := h₂ i (h.comap_eq f T ▸ hi)
  rw [hq, pow_succ', mul_assoc] at hc
  exact Dvd.dvd.mul_right ⟨c, hℓ hc⟩ _

end IsStalkBasis

section Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- An `ℓ`-adic sheaf with such sections is constructible and has no torsion. -/
theorem IsStalkBasis.isConstructible_and_isTorsionFree {G : Charts.WeilSheaf S F (IntegerRing E)}
    {ι : Type*} {u : ι → (IntegerRing E)ˣ} {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} (h : IsStalkBasis ℓ G u s N)
    {V : Adic.ModuleSystem S F E} (e : (toSystem S F _).obj G ≅ (adicι S F E).obj V) :
    Weil.IsConstructible ℓ V.obj.obj.a ∧ Adic.IsTorsionFree V := by
  let e' : levelSystem G ≅ V.obj.obj.a := ⟨e.hom.hom.f, e.inv.hom.f,
    congr(($(e.hom_inv_id)).hom.f), congr(($(e.inv_hom_id)).hom.f)⟩
  refine ⟨(Weil.IsConstructible ℓ).prop_of_iso e'
    (h.isConstructible (finite_quotient_span_pow ℓ (IntegerRing E))), fun m p t ht ↦ ?_⟩
  have hℓ : IsLeftRegular (ℓ : IntegerRing E) :=
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)).left
  have h₀ : (ℓ : IntegerRing E) • (e'.inv.app _).hom.app p t = 0 := by
    rw [← map_smul, Nat.cast_smul_eq_nsmul, ht, map_zero]
  have h₁ := congr(($(e'.inv.naturality (homOfLE m.le_succ).op)).hom.app p t)
  rw [← Weil.inv_hom_app (e'.app (op m)) ((V.obj.obj.a.map (homOfLE m.le_succ).op).hom.app p t)]
  exact (congrArg ((e'.hom.app (op m)).hom.app p) (h₁.trans
    (h.map_eq_zero hℓ (LisseEtale.chartMap (𝟙 p.unop) m.le_succ) rfl h₀))).trans (map_zero _)

/-- A complex of `ℓ`-adic systems is constructible, if the cohomology sheaves of the complex on the
charts have such sections and vanish in large degrees. -/
theorem constructibleComplex_of_isStalkBasis [S.IsAlgebraic] [NeZero (ℓ : k)]
    {K : Plus (Charts.WeilSheaf S F (IntegerRing E))} {L : Plus (Adic.ModuleSystem S F E)}
    (e : (toSystem S F _).mapDerivedPlus.obj K ≅ (adicι S F E).mapDerivedPlus.obj L) {b : ℤ}
    (hb : ∀ n > b, IsZero ((Plus.homologyFunctor _ n).obj K))
    (hK : ∀ n, ∃ (ι : Type) (u : ι → (IntegerRing E)ˣ) (s : _)
      (N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι),
        IsStalkBasis ℓ ((Plus.homologyFunctor _ n).obj K) u s N) :
    Adic.constructibleComplex S F E L := by
  have hT : (Adic.constructibleComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  have i (n : ℤ) : (toSystem S F _).obj ((Plus.homologyFunctor _ n).obj K) ≅
      (adicι S F E).obj ((Plus.homologyFunctor _ n).obj L) :=
    ((toSystem S F _).mapDerivedPlusHomologyIso n).symm.app K ≪≫
      (Plus.homologyFunctor _ n).mapIso e ≪≫ ((adicι S F E).mapDerivedPlusHomologyIso n).app L
  refine prop_of_homology (P := IsZero) (n := b) (fun M hM ↦ ?_) (fun n hn ↦ ?_) fun n ↦ ?_
  · exact ObjectProperty.prop_of_isZero _ ((WebsterWilliamson.isZero_iff_homology M).2 hM)
  · exact IsZero.of_full_of_faithful_of_isZero (adicι S F E) _
      (((toSystem S F _).map_isZero (hb n hn)).of_iso (i n).symm)
  · obtain ⟨_, _, _, _, h⟩ := hK n
    exact ObjectProperty.le_triangEnvelope _ _
      (ObjectProperty.prop_map_obj _ _ (h.isConstructible_and_isTorsionFree (i n)))

end Adic

end FurtherNotions.WebsterWilliamson
