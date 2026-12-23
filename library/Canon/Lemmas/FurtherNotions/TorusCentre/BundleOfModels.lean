/-
Vector bundles from free models at the closed points.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.ChartProjective
import Canon.Lemmas.FurtherNotions.TorusCentre.Intertwiner
import Canon.Lemmas.FurtherNotions.TorusCentre.LocalModel
import Canon.Lemmas.FurtherNotions.TorusCentre.OrderDiscriminant
import Canon.Lemmas.FurtherNotions.TorusCentre.TwistedExtensions
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-!
# Vector bundles from free models at the closed points

Let `E` be a symmetric order over the local ring `R` in the endomorphisms of a vector space `V` over
the function field `K` of a projective scheme over `R` with small fibres.  Each functional on `V`
defines lattices over the charts that `E` keeps.  They are the sections of a vector bundle, if at
each closed point of the scheme the order has a representation by matrices over a factorial flat
local algebra, of the same rank and with the same integral scalars.

## Main result

* `FurtherNotions.TorusCentre.isVectorBundle_dualLattice`
-/

universe u

open Matrix Module IsLocalRing
open StatementNotions.GenusOne (chartRing)

namespace FurtherNotions.TorusCentre

/-- A prime element of a flat factorial algebra defines a prime of height at most one. -/
theorem height_comap_span_le_one {O S : Type*} [CommRing O] [IsDomain O] [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] [Algebra O S] [Flat O S] [FaithfulSMul O S] {q : S}
    (hq : Prime q) : ((Ideal.span {q}).comap (algebraMap O S)).height ≤ 1 := by
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : (Ideal.span {q}).LiesOver ((Ideal.span {q}).comap (algebraMap O S)) := ⟨rfl⟩
  refine Ideal.height_le_iff.2 fun Q hQ hQq => ?_
  obtain ⟨P, hPq, hP, hPQ⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (Ideal.span {q}) hQq
  have hP0 : P = ⊥ := by
    by_contra h
    obtain ⟨p, hpP, hp⟩ := hP.exists_mem_prime_of_ne_bot h
    have h1 : Associated q p := hq.associated_of_dvd hp (Ideal.mem_span_singleton.1 (hPq.le hpP))
    refine hPq.not_ge ((Ideal.span_singleton_le_iff_mem P).2 ?_)
    exact Ideal.mem_of_dvd P h1.symm.dvd hpP
  have hQ0 : Q = ⊥ := by
    rw [hPQ.over, hP0]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective O S)
  rw [hQ0, Ideal.height_bot]
  exact one_pos

/-- A representation of the algebra of endomorphisms over a larger field, of the same dimension,
preserves the traces. -/
theorem trace_algHom {K V L κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Field L] [Algebra K L] [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = finrank K V) (hn : (finrank K V : L) ≠ 0)
    (T : End K V →ₐ[K] Matrix κ κ L) (g : End K V) :
    (T g).trace = algebraMap K L (LinearMap.trace K V g) := by
  have h1 (z) (hz : z ∈ AddSubgroup.closure {z | ∃ x y : End K V, z = x * y - y * x}) :
      (T z).trace = 0 := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨x, y, rfl⟩ := hz
      rw [map_sub, map_mul, map_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, Matrix.trace_add, hx, hy, add_zero]
    | neg x _ hx => rw [map_neg, Matrix.trace_neg, hx, neg_zero]
  have h2 := h1 _ (StatementNotions.GenusOne.finrank_smul_sub_trace_smul_one_mem g)
  rw [map_sub, map_smul, map_smul, map_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, hκ, sub_eq_zero, Algebra.smul_def, Algebra.smul_def, map_natCast,
    mul_comm] at h2
  exact mul_right_cancel₀ hn h2

/-- **Vector bundles from free models**: the dual lattices of a symmetric order are the sections of
a vector bundle, if the order has a representation of the right rank at each closed point. -/
theorem isVectorBundle_dualLattice {R K E V : Type u} {κ : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
    [Algebra.IsAlgebraic R K] [Ring E] [Algebra R E] [Module.Finite R E] [AddCommGroup V]
    [Module R V] [Module K V] [IsScalarTower R K V] [FiniteDimensional K V] [Fintype κ]
    [DecidableEq κ] (hκ : Fintype.card κ = finrank K V) (hn : IsUnit (finrank K V : R))
    (τ : E →ₗ[R] R) (hsymm : ∀ a b, τ (a * b) = τ (b * a))
    (hτ : ∀ f : E →ₗ[R] R, ∃! c : E, ∀ b, f b = τ (b * c)) {ρ : E →+* End K V}
    (hρ : Function.Injective ρ) (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e)
    (hspan : ∀ g : End K V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R K r • g)
    (hint : ∀ u : K, IsIntegral R u → ∃ e, ρ e = u • 1) {φ : Dual K V} (hφ : φ ≠ 0) {ι : Type}
    [Finite ι] {x : ι → K} (hx : ∀ i, x i ≠ 0) (hO : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K)
    (hfib : HasSmallFibres R x)
    (hmodel : ∀ i (z : Ideal (chartRing R x i)), z.IsMaximal →
      z.comap (algebraMap R (chartRing R x i)) = maximalIdeal R →
      ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : UniqueFactorizationMonoid S)
        (_ : IsLocalRing S) (_ : Algebra (chartRing R x i) S) (_ : Flat (chartRing R x i) S)
        (T : E →+* Matrix κ κ S), (∀ a ∈ z, ¬ IsUnit (algebraMap (chartRing R x i) S a)) ∧
        ∀ (a : chartRing R x i) e, IsIntegral R (a : K) → ρ e = (a : K) • 1 →
          T e = algebraMap (chartRing R x i) S a • 1) :
    IsVectorBundle x fun i => dualLattice (chartRing R x i) ρ φ := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  have hle (i : ι) : integralClosure R K ≤ chartRing R x i := fun u hu => by
    obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (hu.tower_top (A := chartRing R x i))
    exact y.2
  have hnoeth (i : ι) : IsNoetherianRing (chartRing R x i) := by
    have : Algebra.FiniteType R (chartRing R x i) :=
      (chartRing R x i).fg_iff_finiteType.1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    exact Algebra.FiniteType.isNoetherianRing R _
  have hC := isChartFamily_dualLattice (φ := φ) hx hsmul
  have hfg (i : ι) : (dualLattice (chartRing R x i) ρ φ).FG := fg_dualLattice hφ hspan
  refine ⟨hC, hfg, projective_of_special_fibre hC hfg fun i z hz hzR => ?_, fun i =>
    span_dualLattice hsmul (hle i)⟩
  obtain ⟨S, _, _, _, _, _, _, T, hSz, hT⟩ := hmodel i z hz hzR
  let O := chartRing R x i
  let L := FractionRing S
  have hOS : Function.Injective (algebraMap O S) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    by_contra h0
    have h1 : IsSMulRegular S (algebraMap O S a) := .of_flat (mul_right_injective₀ h0)
    rw [ha] at h1
    exact one_ne_zero (h1 ((zero_smul S (1 : S)).trans (zero_smul S 0).symm))
  have := (faithfulSMul_iff_algebraMap_injective O S).2 hOS
  have hinjL : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have : Algebra.IsAlgebraic O K := .extendScalars (R := R) fun a b h =>
    hinj (congrArg Subtype.val h)
  have : IsFractionRing O K := IsIntegralClosure.isFractionRing_of_algebraic O O fun a ha =>
    Subtype.ext ha
  let _ : Algebra K L := (IsFractionRing.lift (A := O) (K := K)
    (g := (algebraMap S L).comp (algebraMap O S)) (hinjL.comp hOS)).toAlgebra
  have hKL (a : O) : algebraMap K L a = algebraMap S L (algebraMap O S a) :=
    IsFractionRing.lift_algebraMap _ a
  -- the model over the fractions
  obtain ⟨T', hT'⟩ := exists_algHom_of_order hρ hsmul hspan hint
    ((algebraMap S L).mapMatrix.comp T) fun u e hu he => by
      rw [RingHom.comp_apply, hT ⟨u, hle i hu⟩ e hu he]
      ext j k
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, map_mul, ← hKL, Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap S L),
        map_one, map_zero]
  obtain ⟨J, hJ, hJT⟩ := exists_intertwiner hκ T'
  obtain ⟨b, u, hu, hb, hbu⟩ := exists_basis_of_localModel (hle i) hφ hsmul hspan hKL hκ J hJ T
    (fun e v => by rw [hJT, hT']; rfl) fun q hq => by
      have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
      let Q : Ideal O := (Ideal.span {q}).comap (algebraMap O S)
      let P : Ideal (integralClosure R K) := Q.comap (Subalgebra.inclusion (hle i)).toRingHom
      have hP : (P.comap (algebraMap R (integralClosure R K))).height ≤ 1 := by
        have h1 : Q.height ≤ 1 := height_comap_span_le_one hq
        obtain ⟨e, he, h2⟩ := hfib (Q.comap (algebraMap R O))
        have h3 := (h2 i Q rfl).trans (add_le_add_left h1 _)
        change (Q.comap (algebraMap R O)).height ≤ 1
        obtain rfl | he := he
        · simpa using h3
        · have h4 : 2 * e + 1 ≤ 1 + e := by exact_mod_cast he.trans h3
          obtain rfl : e = 0 := by omega
          simpa using h3
      obtain ⟨e, d, hd, hde⟩ :=
        exists_discriminant_notMem hκ hn τ hsymm hτ hρ hsmul hspan hint P hP
      refine ⟨e, fun h => hd ?_⟩
      have h1 : algebraMap O S (Subalgebra.inclusion (hle i) d) =
          (of fun i j => (T (e i) * T (e j)).trace).det := by
        have hn' : (finrank K V : L) ≠ 0 := by
          have h2 := (hn.map (algebraMap R K)).map (algebraMap K L)
          rw [map_natCast, map_natCast] at h2
          exact h2.ne_zero
        refine hinjL ?_
        rw [← hKL, RingHom.map_det]
        refine (congrArg (algebraMap K L) hde.symm).trans ?_
        rw [RingHom.map_det]
        congr 1
        ext i j
        rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
          of_apply, of_apply, ← trace_algHom hκ hn' T', map_mul, hT', hT', RingHom.comp_apply,
          RingHom.comp_apply, ← map_mul]
        exact (AddMonoidHom.map_trace (algebraMap S L).toAddMonoidHom _).symm
      change algebraMap O S (Subalgebra.inclusion (hle i) d) ∈ Ideal.span {q}
      rw [h1]
      exact Ideal.mem_span_singleton.2 h
  let e := Fintype.equivFin κ
  exact ⟨_, b.reindex e, u, fun h => hSz u h hu, fun k => by
    rw [Basis.reindex_apply]
    exact hb _, fun v hv k => by
    rw [Basis.repr_reindex_apply]
    exact hbu v hv _⟩

end FurtherNotions.TorusCentre
