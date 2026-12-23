/-
The discriminants of a symmetric order in codimension one.
-/
import Canon.Lemmas.StatementNotions.GenusOne.GlobalTraces
import Canon.Lemmas.StatementNotions.GenusOne.SymmetricOrder
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Submodule

/-!
# Discriminants of a symmetric order in codimension one

A symmetric order in the endomorphisms of a vector space that contains the integral scalars is its
own dual for the trace.  Hence it is the ring of all endomorphisms of a lattice at the primes of the
integral scalars above the primes of height one: some discriminant is a unit there.

## Main results

* `FurtherNotions.TorusCentre.exists_isUnit_gram`: the discriminant of a lattice that is its own dual.
* `FurtherNotions.TorusCentre.exists_discriminant_notMem`: the discriminants of the order.
-/

open Module

namespace FurtherNotions.TorusCentre

/-- A lattice over a principal ideal domain that is its own dual has an invertible discriminant. -/
theorem exists_isUnit_gram {A K W κ : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup W] [Module K W] [Module A W]
    [IsScalarTower A K W] [FiniteDimensional K W] [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = finrank K W) {B : LinearMap.BilinForm K W} (hB : B.Nondegenerate)
    {Λ : Submodule A W} (hfg : Λ.FG) (hspan : Submodule.span K (Λ : Set W) = ⊤)
    (hdual : ∀ w, (∀ v ∈ Λ, B w v ∈ (algebraMap A K).range) ↔ w ∈ Λ) :
    ∃ b : κ → W, (∀ i, b i ∈ Λ) ∧ ∃ u : A, IsUnit u ∧
      (Matrix.of fun i j => B (b i) (b j)).det = algebraMap A K u := by
  have hinj := IsFractionRing.injective A K
  have : Module.Finite A Λ := Module.Finite.iff_fg.2 hfg
  have := (faithfulSMul_iff_algebraMap_injective A K).2 hinj
  have : IsTorsionFree A W := .trans_faithfulSMul A K W
  let b₀ := Module.Free.chooseBasis A Λ
  have hli : LinearIndependent K fun i => (b₀ i : W) :=
    (LinearIndependent.iff_fractionRing A K).1 (b₀.linearIndependent.map' Λ.subtype Λ.ker_subtype)
  have hsum (v : W) (hv : v ∈ Λ) : ∃ a : Module.Free.ChooseBasisIndex A Λ → A,
      v = ∑ i, algebraMap A K (a i) • (b₀ i : W) := by
    refine ⟨b₀.repr ⟨v, hv⟩, (congrArg Subtype.val (b₀.sum_repr ⟨v, hv⟩)).symm.trans ?_⟩
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul K _ _).symm
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i => (b₀ i : W)) := by
    rw [← hspan, Submodule.span_le]
    intro v hv
    obtain ⟨a, rfl⟩ := hsum v hv
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₁ := Basis.mk hli hsp
  have hb₁ (i) : b₁ i = b₀ i := Basis.mk_apply hli hsp i
  let e : Module.Free.ChooseBasisIndex A Λ ≃ κ :=
    Fintype.equivOfCardEq (by rw [hκ, Module.finrank_eq_card_basis b₁])
  let b := b₁.reindex e
  have hb (i) : b i ∈ Λ := by
    rw [Basis.reindex_apply, hb₁]
    exact (b₀ _).2
  have hbA (v) (hv : v ∈ Λ) (i) : b.repr v i ∈ (algebraMap A K).range := by
    obtain ⟨a, rfl⟩ := hsum v hv
    refine ⟨a (e.symm i), ?_⟩
    simp only [← hb₁]
    rw [Basis.repr_reindex_apply, b₁.repr_sum_self]
  have hd (i) : B.dualBasis hB b i ∈ Λ := (hdual _).1 fun v hv => by
    rw [← b.sum_repr v, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul]
    split_ifs
    · rw [mul_one]
      exact hbA v hv j
    · rw [mul_zero]
      exact zero_mem _
  refine ⟨b, hb, ?_⟩
  choose g hg using fun i j => (hdual _).2 (hb i) _ (hb j)
  choose c hc using fun i j => hbA _ (hd i) j
  have h1 : Matrix.of c * Matrix.of g = 1 := by
    ext i j
    refine hinj ?_
    have h1 := LinearMap.BilinForm.apply_dualBasis_left hB b i j
    nth_rw 1 [← b.sum_repr (B.dualBasis hB b i)] at h1
    rw [map_sum, LinearMap.sum_apply] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hc, ← hg] at h1
    rw [Matrix.mul_apply, map_sum, Matrix.one_apply]
    simp only [map_mul, Matrix.of_apply, h1, eq_comm (a := i)]
    split_ifs <;> simp
  refine ⟨(Matrix.of g).det, (Matrix.isUnit_iff_isUnit_det _).1 (.of_mul_eq_one_right _ h1), ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact (hg i j).symm

/-- The integral closure of a ring is a principal ideal domain at the primes above those of
height one. -/
theorem isPrincipalIdealRing_atPrime {R K A : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K]
    [Module.Finite R (integralClosure R K)] (P : Ideal (integralClosure R K)) [P.IsPrime]
    (hP : (P.comap (algebraMap R (integralClosure R K))).height ≤ 1) [CommRing A]
    [Algebra (integralClosure R K) A] [IsLocalization.AtPrime A P] : IsPrincipalIdealRing A := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  let B := integralClosure R K
  have hPB := P.primeCompl_le_nonZeroDivisors
  have : IsFractionRing B K := integralClosure.isFractionRing_of_algebraic fun x hx =>
    hinj (hx.trans (map_zero _).symm)
  have : IsNoetherianRing B := .of_finite R B
  have : IsIntegrallyClosed B := (isIntegrallyClosed_iff K).2 fun {x} hx =>
    ⟨⟨x, isIntegral_trans (R := R) x hx⟩, rfl⟩
  have := IsLocalization.isDomain_of_le_nonZeroDivisors A hPB
  have := IsLocalization.AtPrime.isLocalRing A P
  have := IsLocalization.isNoetherianRing P.primeCompl A inferInstance
  have htfae := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 3 0
  refine htfae.1 ⟨isIntegrallyClosed_of_isLocalization A P.primeCompl hPB, fun Q hQ hQp => ?_⟩
  have hmap := IsLocalization.map_under P.primeCompl A Q
  have hQP : Q.under (integralClosure R K) ≤ P := fun x hx => by
    by_contra hxP
    exact hQp.ne_top (Q.eq_top_of_isUnit_mem hx
      (IsLocalization.map_units A (⟨x, hxP⟩ : P.primeCompl)))
  have h1 : Q.under (integralClosure R K) = P := by
    by_contra hne
    have h2 := Ideal.height_le_iff.1 hP _ inferInstance
      (Ideal.IsIntegral.comap_lt_comap (lt_of_le_of_ne hQP hne))
    refine hQ ?_
    rw [← hmap, Ideal.IsIntegral.eq_bot_of_comap_eq_bot R
      (Ideal.height_eq_zero_iff_eq_bot.1 (Order.lt_one_iff.1 h2)), Ideal.map_bot]
  rw [← hmap, h1]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal P A

section Order

variable {R K E V : Type*} [CommRing R] [Field K] [Algebra R K] [Ring E] [Algebra R E]
  [Module.Finite R E] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ρ : E →+* End K V}

/-- The members of an order have integral traces. -/
theorem isIntegral_trace_apply (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e)
    (e : E) : IsIntegral R (LinearMap.trace K V (ρ e)) := by
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := E)
  let b := finBasis K V
  let O := StatementNotions.GenusOne.chartRing R (fun _ : Unit => (1 : K)) ()
  let C : Submodule O V :=
    Submodule.span O (Set.range fun p : t × Fin (finrank K V) => ρ p.1 (b p.2))
  have hC (e k) : ρ e (b k) ∈ C := by
    have he : e ∈ Submodule.span R (t : Set E) := ht ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem e he => exact Submodule.subset_span ⟨(⟨e, he⟩, k), rfl⟩
    | zero => rw [map_zero]; exact zero_mem C
    | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
    | smul r e _ he => rw [hsmul]; exact C.smul_mem (algebraMap R O r) he
  refine StatementNotions.GenusOne.isIntegral_trace_of_forall_chart (R := R)
    (x := fun _ : Unit => (1 : K)) (fun h => one_ne_zero (congrFun h ())) (fun _ => C) (fun _ _ => ?_) (fun _ _ => ?_)
    (fun _ _ v hv => ?_)
  · exact Submodule.fg_span (Set.finite_range _)
  · refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    simpa using hC 1 k
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, rfl⟩ := hv
      rw [← Module.End.mul_apply, ← map_mul]
      exact hC _ _
    | zero => rw [map_zero]; exact zero_mem C
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul a v _ hv => rw [LinearMap.map_smul_of_tower]; exact C.smul_mem a hv

/-- **The discriminants of a symmetric order have no common divisor**: at each prime of the integral
scalars that lies above a prime of height at most one, some discriminant is a unit. -/
theorem exists_discriminant_notMem {κ : Type*} [Fintype κ] [DecidableEq κ] [IsDomain R]
    [IsNoetherianRing R] [FaithfulSMul R K] [Algebra.IsAlgebraic R K]
    (hκ : Fintype.card κ = finrank K V) (hn : IsUnit (finrank K V : R)) (τ : E →ₗ[R] R)
    (hsymm : ∀ a b, τ (a * b) = τ (b * a)) (hτ : ∀ f : E →ₗ[R] R, ∃! c : E, ∀ b, f b = τ (b * c))
    (hρ : Function.Injective ρ) (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e)
    (hspan : ∀ g : End K V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R K r • g)
    (hint : ∀ u : K, IsIntegral R u → ∃ e, ρ e = u • 1) (P : Ideal (integralClosure R K))
    [P.IsPrime] (hP : (P.comap (algebraMap R (integralClosure R K))).height ≤ 1) :
    ∃ (e : κ × κ → E) (d : integralClosure R K), d ∉ P ∧
      (Matrix.of fun i j => LinearMap.trace K V (ρ (e i) * ρ (e j))).det = d := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective R K
  let B := integralClosure R K
  have : IsFractionRing B K := integralClosure.isFractionRing_of_algebraic fun x hx =>
    hinj (hx.trans (map_zero _).symm)
  -- the integral scalars are finite over the base
  have : Module.Finite R B := by
    choose c hc using fun u : B => hint u u.2
    let f : B →ₗ[R] E :=
      { toFun := c
        map_add' u v := hρ (by rw [map_add, hc, hc, hc, ← add_smul]; rfl)
        map_smul' r u := hρ (by
          rw [RingHom.id_apply, hsmul, hc, hc, smul_smul, ← Algebra.smul_def]; rfl) }
    have : Nontrivial V := by
      refine nontrivial_of_finrank_pos (R := K) (Nat.pos_of_ne_zero fun h => ?_)
      rw [h, Nat.cast_zero] at hn
      exact not_isUnit_zero hn
    have hf : Function.Injective f := fun u v h => Subtype.ext (by
      refine smul_left_injective K (one_ne_zero (α := End K V)) ?_
      change (u : K) • (1 : End K V) = (v : K) • 1
      rw [← hc u, ← hc v]
      exact congrArg ρ h)
    exact Module.Finite.of_injective f hf
  let A := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : IsPrincipalIdealRing A := isPrincipalIdealRing_atPrime P hP
  let F : LinearMap.BilinForm K (End K V) :=
    (LinearMap.mul K (End K V)).compr₂ (LinearMap.trace K V)
  have hF (g h) : F g h = LinearMap.trace K V (g * h) := rfl
  have hF0 : F.Nondegenerate := by
    have h1 (g : End K V) (hg : ∀ h, F g h = 0) : g = 0 := LinearMap.ext fun v =>
      (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => by
        have h2 := hg (l.smulRight v)
        have h3 : g * l.smulRight v = l.smulRight (g v) := by ext; simp
        rwa [hF, h3, LinearMap.trace_smulRight] at h2
    exact ⟨h1, fun g hg => h1 g fun h => by rw [hF, LinearMap.trace_mul_comm]; exact hg h⟩
  -- the lattice that the order spans over the local ring
  let Λ : Submodule A (End K V) := Submodule.span A (Set.range ρ)
  have hΛ (g) (hg : g ∈ Λ) : ∃ s ∈ P.primeCompl, ∃ c, ρ c = (s : K) • g := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, rfl⟩ := hg
      exact ⟨1, one_mem _, c, (one_smul K _).symm⟩
    | zero => exact ⟨1, one_mem _, 0, by simp⟩
    | add g g' _ _ hg hg' =>
      obtain ⟨s, hs, c, hc⟩ := hg
      obtain ⟨s', hs', c', hc'⟩ := hg'
      obtain ⟨t, ht⟩ := hint s s.2
      obtain ⟨t', ht'⟩ := hint s' s'.2
      refine ⟨s * s', mul_mem hs hs', t' * c + t * c', ?_⟩
      rw [map_add, map_mul, map_mul, ht, ht', hc, hc', smul_one_mul, smul_one_mul, smul_smul,
        smul_smul, smul_add, MulMemClass.coe_mul, mul_comm (s' : K)]
    | smul a g _ hg =>
      obtain ⟨s, hs, c, hc⟩ := hg
      obtain ⟨b, s', hs', ha⟩ := a.2
      obtain ⟨t, ht⟩ := hint b b.2
      have hs0 : algebraMap B K s' ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (P.primeCompl_le_nonZeroDivisors hs')
      refine ⟨s * s', mul_mem hs hs', t * c, ?_⟩
      change _ = _ • (a : K) • g
      rw [map_mul, ht, hc, smul_one_mul, smul_smul, smul_smul, ha]
      congr 1
      change (b : K) * s = (s : K) * s' * (b * (s' : K)⁻¹)
      field_simp [show (s' : K) ≠ 0 from hs0]
  have hΛ' {g : End K V} {s : B} (hs : s ∈ P.primeCompl) {c : E} (hc : ρ c = (s : K) • g) :
      g ∈ Λ := by
    obtain ⟨u, hu⟩ := IsLocalization.map_units A (⟨s, hs⟩ : P.primeCompl)
    have h1 : ((u : A) : K) • g ∈ Λ := by
      rw [hu]
      exact hc ▸ Submodule.subset_span ⟨c, rfl⟩
    have h2 := Λ.smul_mem (↑u⁻¹ : A) h1
    have h3 : (↑u⁻¹ : A) • (u : A) • g = g := by rw [smul_smul, u.inv_mul, one_smul]
    exact h3 ▸ h2
  have htr (e : E) : LinearMap.trace K V (ρ e) ∈ (algebraMap A K).range :=
    ⟨algebraMap B A ⟨_, isIntegral_trace_apply hsmul e⟩, rfl⟩
  have hdual (g : End K V) : (∀ h ∈ Λ, F g h ∈ (algebraMap A K).range) ↔ g ∈ Λ := by
    refine ⟨fun hg => ?_, fun hg h hh => ?_⟩
    · -- clear the denominators of the traces
      obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := E)
      have h1 (e : E) : ∃ s ∈ P.primeCompl, (s : K) * F g (ρ e) ∈ B := by
        obtain ⟨a, ha⟩ := hg _ (Submodule.subset_span ⟨e, rfl⟩)
        obtain ⟨b, s, hs, h⟩ := a.2
        have hs0 : algebraMap B K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (P.primeCompl_le_nonZeroDivisors hs)
        refine ⟨s, hs, ?_⟩
        have h2 : (s : K) * F g (ρ e) = b := by
          rw [← ha]
          change (s : K) * (a : K) = b
          rw [h]
          change algebraMap B K s * (algebraMap B K b * (algebraMap B K s)⁻¹) = _
          rw [mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
          rfl
        exact h2 ▸ b.2
      choose s hs hsB using h1
      have h2 : ∏ e ∈ t, s e ∈ P.primeCompl := prod_mem fun e _ => hs e
      obtain ⟨c, hc⟩ := StatementNotions.GenusOne.mem_range_of_isIntegral_trace hn τ hsymm hτ ρ hρ
        hsmul hspan hint (g := ((∏ e ∈ t, s e : B) : K) • g) fun e => by
          rw [smul_mul_assoc, map_smul, ← hF, smul_eq_mul]
          have he : e ∈ Submodule.span R (t : Set E) := ht ▸ Submodule.mem_top
          induction he using Submodule.span_induction with
          | mem e he =>
            rw [← Finset.mul_prod_erase t s he, MulMemClass.coe_mul, mul_right_comm]
            exact B.mul_mem (hsB e) (Subtype.prop _)
          | zero => rw [map_zero, map_zero, mul_zero]; exact isIntegral_zero
          | add e e' _ _ he he' => rw [map_add, map_add, mul_add]; exact he.add he'
          | smul r e _ he =>
            rw [hsmul, map_smul, smul_eq_mul, mul_left_comm]
            exact isIntegral_algebraMap.mul he
      exact hΛ' h2 hc
    · obtain ⟨s, hs, c, hc⟩ := hΛ g hg
      obtain ⟨s', hs', c', hc'⟩ := hΛ h hh
      obtain ⟨u, hu⟩ := IsLocalization.map_units A (⟨s * s', mul_mem hs hs'⟩ : P.primeCompl)
      obtain ⟨a, ha⟩ := htr (c * c')
      refine ⟨↑u⁻¹ * a, ?_⟩
      have h1 : algebraMap A K u = s * s' := congrArg (algebraMap A K) hu
      have h2 : algebraMap A K u * F g h = algebraMap A K a := by
        rw [ha, map_mul, hc, hc', smul_mul_smul_comm, map_smul, h1, hF, smul_eq_mul]
      rw [map_mul, ← h2, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]
  obtain ⟨b, hb, u, hu, hbu⟩ := exists_isUnit_gram (A := A) (κ := κ × κ) (Λ := Λ)
    (by rw [Fintype.card_prod, hκ, Module.finrank_linearMap]) hF0 (by
      obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := E)
      suffices h : Λ = Submodule.span A (ρ '' t) from
        h ▸ Submodule.fg_span (t.finite_toSet.image ρ)
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_subset_range _ _))
      rintro _ ⟨e, rfl⟩
      have he : e ∈ Submodule.span R (t : Set E) := ht ▸ Submodule.mem_top
      induction he using Submodule.span_induction with
      | mem e he => exact Submodule.subset_span ⟨e, he, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
      | smul r e _ he =>
        rw [hsmul]
        exact Submodule.smul_mem _ (algebraMap B A (algebraMap R B r)) he) (by
      refine top_unique fun g _ => ?_
      obtain ⟨r, hr, e, he⟩ := hspan g
      rw [← inv_smul_smul₀ ((map_ne_zero_iff _ hinj).2 hr) g, ← he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨e, rfl⟩))) hdual
  choose s hs c hc using fun i => hΛ _ (hb i)
  let G : Matrix (κ × κ) (κ × κ) B :=
    Matrix.of fun i j => ⟨_, isIntegral_trace_apply (V := V) hsmul (c i * c j)⟩
  have hG : (Matrix.of fun i j => LinearMap.trace K V (ρ (c i) * ρ (c j))).det = (G.det : B) := by
    refine Eq.trans ?_ (RingHom.map_det B.val.toRingHom G).symm
    congr 1
    ext i j
    simp [G]
  refine ⟨c, G.det, ?_, hG⟩
  have h1 : (G.det : K) = (∏ i, (s i : K)) * ((∏ i, (s i : K)) * algebraMap A K u) := by
    rw [← hG, ← hbu, ← Matrix.det_mul_column, ← Matrix.det_mul_row]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hc, smul_mul_smul_comm, map_smul, hF, smul_eq_mul]
    ring
  have h2 : algebraMap B A G.det = algebraMap B A (∏ i, s i) * (algebraMap B A (∏ i, s i) * u) := by
    refine IsFractionRing.injective A K ?_
    rw [map_mul, map_mul]
    refine h1.trans ?_
    simp only [map_prod]
    rfl
  have h3 : IsUnit (algebraMap B A (∏ i, s i)) :=
    IsLocalization.map_units A (⟨_, prod_mem fun i _ => hs i⟩ : P.primeCompl)
  exact (IsLocalization.AtPrime.isUnit_to_map_iff A P _).1 (h2 ▸ h3.mul (h3.mul hu))

end Order

end FurtherNotions.TorusCentre
