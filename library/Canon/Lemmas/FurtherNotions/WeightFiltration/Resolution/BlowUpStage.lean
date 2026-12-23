/-
The weighted blow-up of a stage of weak resolution.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpRing
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpTorus
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.SemiInvariant

/-!
# The weighted blow-up of a stage

Let `G` be a finite set of semi-invariant functions `g` on a stage, with weights `m`.  The functions
on the stage, a new function `T` and the quotients `g / Tᵐ` are the functions on another stage,
whose torus has one more factor.  The equations of weight `N` are there divisible by `Tᴺ`.

## Main definitions

* `FurtherNotions.WeightFiltration.Stage.blowUp`: the weighted blow-up of a stage.

## Main results

* `FurtherNotions.WeightFiltration.Stage.image_blowUp`: the zeros of the equations of a stage where not
  all members of `G` vanish come from the blow-up.
-/

open LaurentPolynomial

namespace FurtherNotions.WeightFiltration

section ring

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Constant Laurent polynomials are compatible with multiplication by scalars. -/
theorem C_smul (r : k) (a : A) : (C (r • a) : A[T;T⁻¹]) = r • C a :=
  map_smul (IsScalarTower.toAlgHom k A A[T;T⁻¹]) r a

/-- An endomorphism of the coefficients and a number `c` define an endomorphism of the Laurent
polynomials, which divides `T` by `c`. -/
noncomputable def laurentAct (σ : A →ₐ[k] A) (c : kˣ) : A[T;T⁻¹] →ₐ[k] A[T;T⁻¹] where
  toRingHom := eval₂ (C.comp (σ : A →+* A))
    (Units.map (algebraMap k A[T;T⁻¹] : k →* A[T;T⁻¹]) c⁻¹ * (isUnit_T 1).unit)
  commutes' r := by
    change eval₂ _ _ (algebraMap k A[T;T⁻¹] r) = _
    simp [LaurentPolynomial.algebraMap_apply]

/-- The endomorphism acts on a term of degree `n` by `σ` on the coefficient and by `c⁻ⁿ`. -/
theorem laurentAct_C_mul_T (σ : A →ₐ[k] A) (c : kˣ) (a : A) (n : ℤ) :
    laurentAct σ c (C a * T n) = ((c ^ (-n) : kˣ) : k) • (C (σ a) * T n) := by
  have hT : ((isUnit_T 1).unit ^ n : (A[T;T⁻¹])ˣ).val = T n := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [T_pow]
    · rw [zpow_neg, zpow_natCast]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one, ← T_add, add_neg_cancel,
        T_zero]
  change eval₂ _ _ _ = _
  rw [eval₂_C_mul_T, mul_zpow, Units.val_mul, hT, ← map_zpow, inv_zpow', Units.coe_map,
    Algebra.smul_def]
  simp
  ring

/-- On constant Laurent polynomials the endomorphism is `σ`. -/
theorem laurentAct_C (σ : A →ₐ[k] A) (c : kˣ) (a : A) :
    laurentAct σ c (C a) = C (σ a) := by
  simpa using laurentAct_C_mul_T σ c a 0

/-- The endomorphism multiplies `Tⁿ` by `c⁻ⁿ`. -/
theorem laurentAct_T (σ : A →ₐ[k] A) (c : kˣ) (n : ℤ) :
    laurentAct σ c (T n : A[T;T⁻¹]) = ((c ^ (-n) : kˣ) : k) • T n := by
  simpa using laurentAct_C_mul_T σ c 1 n

/-- The points of `A` are points of the weighted blow-up at which `T` is one. -/
theorem exists_algHom_blowUpRing (G : Set (A × ℕ)) (φ : A →ₐ[k] k) :
    ∃ ψ : blowUpRing G →ₐ[k] k, ∀ (x : blowUpRing G) a (n : ℤ), (x : A[T;T⁻¹]) = C a * T n →
      ψ x = φ a := by
  refine ⟨{ toRingHom := (eval₂ (φ : A →+* k) 1).comp (blowUpRing G).toSubring.subtype
            commutes' := fun r => ?_ }, fun x a n hx => ?_⟩
  · change eval₂ _ _ (C (algebraMap k A r)) = r
    simp
  · change eval₂ _ _ (x : A[T;T⁻¹]) = φ a
    rw [hx]
    simp

end ring

namespace Stage

variable {κ : Type} {d : ℕ} (X : Stage κ d) (G : Finset (X.ring × ℕ))

/-- The coordinates on the weighted blow-up. -/
noncomputable def blowUpCoord : X.ι ⊕ Option G → blowUpRing (G : Set (X.ring × ℕ)) :=
  Sum.elim (fun i => algebraMap _ _ (X.coord i)) fun o =>
    o.elim ⟨T 1, T_mem_blowUpRing _⟩ fun p => ⟨C p.1.1 * T (-p.1.2), C_mul_T_mem_blowUpRing p.2⟩

/-- The coordinates generate the functions on the weighted blow-up. -/
theorem adjoin_blowUpCoord : Algebra.adjoin ℂ (Set.range (X.blowUpCoord G)) = ⊤ := by
  have hcoord : ∀ i, X.blowUpCoord G i ∈ Algebra.adjoin ℂ (Set.range (X.blowUpCoord G)) :=
    fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have key : ∀ x ∈ blowUpRing (G : Set (X.ring × ℕ)),
      ∃ y ∈ Algebra.adjoin ℂ (Set.range (X.blowUpCoord G)), (y : X.ring[T;T⁻¹]) = x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl | ⟨p, hp, rfl⟩ := hx
      · exact ⟨_, hcoord (.inr none), rfl⟩
      · exact ⟨_, hcoord (.inr (some ⟨p, hp⟩)), rfl⟩
    | algebraMap a =>
      have hle : Algebra.adjoin ℂ (Set.range X.coord) ≤
          (Algebra.adjoin ℂ (Set.range (X.blowUpCoord G))).comap
            (IsScalarTower.toAlgHom ℂ X.ring (blowUpRing (G : Set (X.ring × ℕ)))) := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        exact hcoord (.inl i)
      have ha : a ∈ Algebra.adjoin ℂ (Set.range X.coord) := by
        rw [X.adjoin_coord]
        exact Algebra.mem_top
      exact ⟨_, hle ha, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact ⟨_, add_mem hx hy, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact ⟨_, mul_mem hx hy, rfl⟩
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := key x x.2
  rwa [← Subtype.ext hyx]

/-- On the weighted blow-up the members of `G` are divisible by powers of `T`. -/
theorem blowUpCoord_pow_mul (p : G) :
    X.blowUpCoord G (.inr none) ^ p.1.2 * X.blowUpCoord G (.inr (some p)) =
      algebraMap X.ring _ p.1.1 :=
  (T_pow_mul_eq_iff _).2 rfl

variable {X G}

/-- The action of the torus on the functions on the weighted blow-up. -/
theorem laurentAct_mem (hG : ∀ p ∈ G, ∃ χ, p.1 ∈ X.weightSpace χ) (t : Fin X.rank → ℂˣ) (c : ℂˣ)
    {x : X.ring[T;T⁻¹]} (hx : x ∈ blowUpRing (G : Set (X.ring × ℕ))) :
    laurentAct (X.act t) c x ∈ blowUpRing (G : Set (X.ring × ℕ)) := by
  have hsmul : ∀ (r : ℂ) {y : X.ring[T;T⁻¹]}, y ∈ blowUpRing (G : Set (X.ring × ℕ)) →
      r • y ∈ blowUpRing (G : Set (X.ring × ℕ)) := fun r y hy => by
    rw [← algebraMap_smul X.ring r y]
    exact Subalgebra.smul_mem _ hy _
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl | ⟨p, hp, rfl⟩ := hx
    · rw [laurentAct_T]
      exact hsmul _ (T_mem_blowUpRing _)
    · obtain ⟨χ, hχ⟩ := hG p hp
      dsimp only
      rw [laurentAct_C_mul_T, hχ t, C_smul, smul_mul_assoc]
      exact hsmul _ (hsmul _ (C_mul_T_mem_blowUpRing hp))
  | algebraMap a =>
    rw [← C_eq_algebraMap, laurentAct_C]
    exact (blowUpRing _).algebraMap_mem _
  | add x y hx hy hx' hy' => simpa using add_mem hx' hy'
  | mul x y hx hy hx' hy' => simpa using mul_mem hx' hy'

/-- The action of the torus on the functions on the weighted blow-up. -/
noncomputable def blowUpAct (hG : ∀ p ∈ G, ∃ χ, p.1 ∈ X.weightSpace χ) (t : Fin X.rank → ℂˣ)
    (c : ℂˣ) : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] blowUpRing (G : Set (X.ring × ℕ)) where
  toFun x := ⟨laurentAct (X.act t) c x, laurentAct_mem hG t c x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul (laurentAct (X.act t) c) _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add (laurentAct (X.act t) c) _ _)
  commutes' r := Subtype.ext ((laurentAct (X.act t) c).commutes r)

variable (X G)

/-- The **weighted blow-up** of a stage along functions with weights. -/
noncomputable def blowUp (hG : ∀ p ∈ G, 0 < p.2) (χ : G → Fin X.rank → ℤ)
    (hχ : ∀ p : G, p.1.1 ∈ X.weightSpace (χ p)) (N : ℕ)
    (hchart : ∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
      ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points →
      (∃ p : G, ψ (X.blowUpCoord G (.inr (some p))) ≠ 0) →
        ∃ n ≤ X.rank + 1 + d, ∃ x : Fin n → blowUpRing (G : Set (X.ring × ℕ)), IsChart ψ x) :
    Stage κ d where
  toTorusSpace := X.toTorusSpace.blowUp χ (fun p => p.1.2) fun p => hG p p.2
  ring := blowUpRing (G : Set (X.ring × ℕ))
  coord := X.blowUpCoord G
  adjoin_coord := X.adjoin_blowUpCoord G
  act t := blowUpAct (fun p hp => ⟨_, hχ ⟨p, hp⟩⟩) (fun j => t j.castSucc) (t (Fin.last X.rank))
  act_coord t i := by
    rw [TorusSpace.prod_zpow_weight_blowUp]
    refine Subtype.ext ?_
    rcases i with i | _ | p
    · refine (laurentAct_C _ _ _).trans ?_
      rw [X.act_coord, C_smul]
      rfl
    · refine (laurentAct_T _ _ _).trans ?_
      rw [zpow_neg_one]
      rfl
    · refine (laurentAct_C_mul_T _ _ _ _).trans ?_
      rw [hχ p, C_smul, smul_mul_assoc, smul_smul, neg_neg, zpow_natCast, ← Units.val_mul, mul_comm]
      rfl
  exists_isChart ψ hψ := by
    obtain ⟨h, p, hp⟩ := TorusSpace.mem_stable_blowUp.1 hψ
    exact hchart ψ h ⟨p, hp⟩
  isBounded := by
    have hP : ∀ p : G, ∃ P : MvPolynomial X.ι ℂ, MvPolynomial.aeval X.coord P = p.1.1 := fun p => by
      have : p.1.1 ∈ Algebra.adjoin ℂ (Set.range X.coord) := by
        rw [X.adjoin_coord]
        exact Algebra.mem_top
      rwa [Algebra.adjoin_range_eq_range_aeval] at this
    choose P hP using hP
    have heval : ∀ (φ : X.ring →ₐ[ℂ] ℂ) (p : G),
        MvPolynomial.eval (fun i => φ (X.coord i)) (P p) = φ p.1.1 := fun φ p => by
      rw [← hP, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      rfl
    refine X.isBounded.blowUp P (fun p t y hy => ?_) fun y ⟨hy, ψ, hψ⟩ => ?_
    · obtain ⟨-, φ, hφ⟩ := hy
      obtain rfl : y = fun i => φ (X.coord i) := funext hφ
      have hact : torusAct X.weight t (fun i => φ (X.coord i)) =
          fun i => φ.comp (X.act t) (X.coord i) := funext fun i => by
        rw [AlgHom.comp_apply, X.act_coord, map_smul, smul_eq_mul, torusAct]
      rw [hact, heval, heval, AlgHom.comp_apply, hχ p, map_smul, smul_eq_mul]
    · obtain ⟨hy₁, hy₂⟩ := TorusSpace.mem_stable_blowUp.1 hy
      obtain rfl : y = fun i => ψ (X.blowUpCoord G i) := funext hψ
      refine ⟨⟨hy₁, ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _), fun i => rfl⟩, hy₂, fun p => ?_⟩
      have := congr_arg ψ (X.blowUpCoord_pow_mul G p)
      rw [map_mul, map_pow] at this
      exact this.trans (heval (ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _)) p).symm
  eqs := Ideal.span {y | ∃ h ∈ X.eqs, (y : X.ring[T;T⁻¹]) = C h * T (-N)}
  act_mem_eqs t g hg := by
    refine (Ideal.span_le (I := (Ideal.span _).comap (blowUpAct _ _ _))).2 ?_ hg
    rintro y ⟨h, hh, hy⟩
    refine Ideal.subset_span ⟨_, X.eqs.smul_of_tower_mem ((t (Fin.last X.rank) ^ (N : ℤ) : ℂˣ) : ℂ)
      (X.act_mem_eqs (fun j => t j.castSucc) h hh), ?_⟩
    refine (congr_arg _ hy).trans ((laurentAct_C_mul_T _ _ _ _).trans ?_)
    rw [neg_neg, C_smul, smul_mul_assoc]

variable {X G}

variable {hG : ∀ p ∈ G, 0 < p.2} {χ : G → Fin X.rank → ℤ}
  {hχ : ∀ p : G, p.1.1 ∈ X.weightSpace (χ p)} {N : ℕ}
  (hchart : ∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
    ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points →
    (∃ p : G, ψ (X.blowUpCoord G (.inr (some p))) ≠ 0) →
      ∃ n ≤ X.rank + 1 + d, ∃ x : Fin n → blowUpRing (G : Set (X.ring × ℕ)), IsChart ψ x)

/-- The points of the weighted blow-up. -/
theorem mem_points_blowUp {ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ} :
    ψ ∈ (X.blowUp G hG χ hχ N hchart).points ↔
      ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points ∧
      ∃ p : G, ψ (X.blowUpCoord G (.inr (some p))) ≠ 0 :=
  TorusSpace.mem_stable_blowUp (hm := fun p : G => hG p p.2)

/-- The zeros of the equations on the weighted blow-up. -/
theorem mem_zeros_blowUp {ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ} :
    ψ ∈ (X.blowUp G hG χ hχ N hchart).zeros ↔
      ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points ∧
      (∃ p : G, ψ (X.blowUpCoord G (.inr (some p))) ≠ 0) ∧
      ∀ h ∈ X.eqs, ∀ y : blowUpRing (G : Set (X.ring × ℕ)),
        (y : X.ring[T;T⁻¹]) = C h * T (-N) → ψ y = 0 := by
  have h₂ : (∀ g ∈ (X.blowUp G hG χ hχ N hchart).eqs, ψ g = 0) ↔
      ∀ h ∈ X.eqs, ∀ y : blowUpRing (G : Set (X.ring × ℕ)),
        (y : X.ring[T;T⁻¹]) = C h * T (-N) → ψ y = 0 := by
    refine ⟨fun H h hh y hy => H _ (Ideal.subset_span ⟨h, hh, hy⟩), fun H =>
      (Ideal.span_le (I := RingHom.ker ψ)).2 ?_⟩
    rintro y ⟨h, hh, hy⟩
    exact H h hh y hy
  exact (and_congr (mem_points_blowUp hchart) h₂).trans and_assoc

/-- The zeros of the equations of a stage are those where the members of `G` vanish, and those that
come from the blow-up. -/
theorem image_blowUp (heqs : ∀ h ∈ X.eqs, C h * T (-N) ∈ blowUpRing (G : Set (X.ring × ℕ))) :
    X.image = (fun φ k => φ (X.coord (X.base k))) '' {φ ∈ X.zeros | ∀ p ∈ G, φ p.1 = 0} ∪
      (X.blowUp G hG χ hχ N hchart).image := by
  refine subset_antisymm ?_ (Set.union_subset (Set.image_mono fun φ hφ => hφ.1) ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    by_cases h : ∀ p ∈ G, φ p.1 = 0
    · exact .inl ⟨φ, ⟨hφ, h⟩, rfl⟩
    · push Not at h
      obtain ⟨p, hp, hφp⟩ := h
      obtain ⟨ψ, hψ⟩ := exists_algHom_blowUpRing (G : Set (X.ring × ℕ)) φ
      have hψφ : ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) = φ := AlgHom.ext fun a =>
        hψ _ a 0 (by simp)
      refine .inr ⟨ψ, (mem_zeros_blowUp hchart).2 ⟨hψφ ▸ hφ.1, ⟨⟨p, hp⟩, ?_⟩,
        fun h hh y hy => ?_⟩, ?_⟩
      · rwa [hψ _ p.1 _ rfl]
      · rw [hψ y h _ hy, hφ.2 h hh]
      · exact funext fun k => DFunLike.congr_fun hψφ _
  · rintro _ ⟨(ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ), hψ, rfl⟩
    obtain ⟨h₁, -, h₂⟩ := (mem_zeros_blowUp hchart).1 hψ
    refine ⟨_, ⟨h₁, fun h hh => ?_⟩, rfl⟩
    have hT : X.blowUpCoord G (.inr none) ^ N * ⟨_, heqs h hh⟩ = algebraMap X.ring _ h :=
      (T_pow_mul_eq_iff _).2 rfl
    change ψ (algebraMap X.ring _ h) = 0
    rw [← hT, map_mul, h₂ h hh ⟨_, heqs h hh⟩ rfl, mul_zero]

end Stage

end FurtherNotions.WeightFiltration
