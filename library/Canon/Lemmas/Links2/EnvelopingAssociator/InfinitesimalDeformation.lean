import Canon.Lemmas.Lie.TensorCoboundary
import Canon.Lemmas.Links2.EnvelopingAssociator.QuasitriangularPair
import Canon.Published2.EnvelopingAssociator.InfinitesimalDeformation

/-!
# Lemmas on infinitesimal deformations of an associator

* `hexagon_iff_hexagon_right`: the linearised hexagon relations `ψ³¹² - ψ¹³² + ψ = 0` and
  `ψ²³¹ - ψ²¹³ + ψ = 0` are equivalent.
* `hexagon_iff_eq_add`, `reverse_of_hexagon`: they are equivalent to `ψ = ψ¹³² + ψ²¹³`, and they
  give `ψ³²¹ = -ψ`.
* `isInfinitesimalDeformation_iff`: the comparison with `UniversalEnvelopingAlgebra.IsCocycle`.
* `IsInfinitesimalDeformation.counitAt_eq_zero`: the counit applied in any factor sends an
  infinitesimal deformation to `0`.
* `IsQuasitriangularPair.isInfinitesimalDeformation_coeff_sub`: the first difference of two
  associators with the same R-matrix.
* `isInfinitesimalDeformation_coboundary`, `isInfinitesimalDeformation_iff_exists_coboundary`:
  the coboundaries of symmetric invariant elements; over a commutative `ℚ`-algebra there are no
  other infinitesimal deformations.
-/

namespace Published2.EnvelopingAssociator

open scoped TensorProduct

open UniversalEnvelopingAlgebra LieAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- Moving the factors along a permutation and then along another one is moving them along the
composite. -/
private theorem legs_legs_eq {σ τ ρ : Equiv.Perm (Fin 3)} (h : ∀ i, τ (σ i) = ρ i)
    (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    legs k g τ.toEmbedding (legs k g σ.toEmbedding ψ) = legs k g ρ.toEmbedding ψ := by
  have e : (σ.toEmbedding.trans τ.toEmbedding) = ρ.toEmbedding := by
    ext i
    exact congrArg Fin.val (h i)
  rw [← AlgHom.comp_apply, legs_comp_legs, e]

/-- Moving the factors along a permutation and back changes nothing. -/
private theorem legs_legs_eq_self {σ τ : Equiv.Perm (Fin 3)} (h : ∀ i, τ (σ i) = i)
    (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    legs k g τ.toEmbedding (legs k g σ.toEmbedding ψ) = ψ := by
  rw [legs_legs_eq (ρ := 1) h]
  have e : legs k g (1 : Equiv.Perm (Fin 3)).toEmbedding =
      AlgHom.id k (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
    tensorPower_algHom_ext fun i x => by
      rw [legs_apply_legι, AlgHom.id_apply]
      rfl
  rw [e, AlgHom.id_apply]

/-- The linearised first hexagon relation `ψ³¹² - ψ¹³² + ψ = 0` gives `ψ³²¹ = -ψ`. -/
theorem reverse_of_hexagon {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}
    (h : legs k g (finRotate 3).symm.toEmbedding ψ -
      legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding ψ + ψ = 0) :
    legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding ψ = -ψ := by
  have h1 := congrArg (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding) h
  rw [map_add, map_sub, map_zero,
    legs_legs_eq_self (σ := Equiv.swap (1 : Fin 3) 2) (by decide)] at h1
  have h2 : legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding
      (legs k g (finRotate 3).symm.toEmbedding ψ) =
      -legs k g (finRotate 3).symm.toEmbedding ψ := by
    rw [eq_neg_iff_add_eq_zero, ← add_zero (0 : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)]
    nth_rewrite 1 [← h1]
    nth_rewrite 1 [← h]
    abel
  have h3 := congrArg (legs k g (finRotate 3).toEmbedding) h2
  rwa [map_neg, legs_legs_eq_self (σ := (finRotate 3).symm) (τ := finRotate 3) (by decide),
    legs_legs_eq (σ := (finRotate 3).symm) (τ := Equiv.swap (1 : Fin 3) 2)
      (ρ := (finRotate 3).symm.trans (Equiv.swap (1 : Fin 3) 2)) (by decide),
    legs_legs_eq (τ := finRotate 3) (ρ := Equiv.swap (0 : Fin 3) 2) (by decide)] at h3

/-- The linearised first hexagon relation `ψ³¹² - ψ¹³² + ψ = 0` is equivalent to
`ψ = ψ¹³² + ψ²¹³`. -/
theorem hexagon_iff_eq_add (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    legs k g (finRotate 3).symm.toEmbedding ψ -
        legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding ψ + ψ = 0 ↔
      ψ = legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding ψ +
        legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding ψ := by
  -- for `ψ³²¹ = -ψ` the two relations agree term by term
  have key : legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding ψ = -ψ →
      legs k g (finRotate 3).symm.toEmbedding ψ =
        -legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding ψ := fun h => by
    have h1 := congrArg (legs k g (finRotate 3).symm.toEmbedding) h
    rw [legs_legs_eq (ρ := Equiv.swap (0 : Fin 3) 1) (by decide), map_neg] at h1
    rw [h1, neg_neg]
  constructor
  · intro h
    rw [key (reverse_of_hexagon h)] at h
    rw [← sub_eq_zero, ← h]
    abel
  · intro h
    have h1 := congrArg (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding) h
    rw [map_add, legs_legs_eq_self (σ := Equiv.swap (1 : Fin 3) 2) (by decide),
      ← sub_eq_iff_eq_add', ← neg_inj, neg_sub, ← eq_sub_iff_add_eq'.2 h.symm] at h1
    have h2 := congrArg (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding) h1
    rw [legs_legs_eq_self (σ := Equiv.swap (0 : Fin 3) 1) (by decide), map_neg,
      legs_legs_eq (σ := Equiv.swap (0 : Fin 3) 1) (τ := Equiv.swap (1 : Fin 3) 2)
        (ρ := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) (by decide),
      legs_legs_eq (τ := Equiv.swap (0 : Fin 3) 1) (ρ := Equiv.swap (0 : Fin 3) 2)
        (by decide)] at h2
    rw [key (neg_eq_iff_eq_neg.1 h2.symm), ← sub_eq_zero.2 h]
    abel

/-- The linearised hexagon relations `ψ³¹² - ψ¹³² + ψ = 0` and `ψ²³¹ - ψ²¹³ + ψ = 0` are
equivalent. -/
theorem hexagon_iff_hexagon_right (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    legs k g (finRotate 3).symm.toEmbedding ψ -
        legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding ψ + ψ = 0 ↔
      legs k g (finRotate 3).toEmbedding ψ -
        legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding ψ + ψ = 0 := by
  have inj : Function.Injective (legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding) :=
    Function.LeftInverse.injective (g := legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding)
      (legs_legs_eq_self (by decide))
  have hw : ∀ {σ τ : Equiv.Perm (Fin 3)} (_ : ∀ i, τ (Equiv.swap (0 : Fin 3) 2 i) =
      Equiv.swap (0 : Fin 3) 2 (σ i)), legs k g τ.toEmbedding
        (legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding ψ) =
      legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding (legs k g σ.toEmbedding ψ) :=
    fun {σ τ} h => by
      rw [legs_legs_eq (ρ := σ.trans (Equiv.swap (0 : Fin 3) 2)) h,
        legs_legs_eq (ρ := σ.trans (Equiv.swap (0 : Fin 3) 2)) fun _ => rfl]
  -- the second relation for `ψ` is the first one for `ψ³²¹`
  have h := hexagon_iff_eq_add (legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding ψ)
  rw [hw (σ := finRotate 3) (by decide), hw (σ := Equiv.swap (0 : Fin 3) 1) (by decide),
    hw (σ := Equiv.swap (1 : Fin 3) 2) (by decide), ← map_sub, ← map_add, ← map_add,
    map_eq_zero_iff _ inj, inj.eq_iff] at h
  rw [hexagon_iff_eq_add, h, add_comm]

/-- The counit applied in the factor `i` sends `ψ` to `0` exactly when the cabling along the
partial identity that forgets `i` does. -/
private theorem counitAt_eq_zero_iff (i : Fin 3)
    (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    counitAt k g i ψ = 0 ↔ pull k g (fun a : Fin 3 => if a = i then none else some a) ψ = 0 := by
  constructor
  · intro h
    obtain ⟨e, he⟩ : ∃ e : Fin 3 → Option (Fin 2),
        (fun c => (e c).bind fun a : Fin 2 => some (i.succAbove a)) =
          fun a : Fin 3 => if a = i then none else some a := by
      fin_cases i
      · exact ⟨![none, some 0, some 1], funext (by decide)⟩
      · exact ⟨![some 0, none, some 1], funext (by decide)⟩
      · exact ⟨![some 0, some 1, none], funext (by decide)⟩
    rw [← he, ← pull_pull, ← counitAt_eq_pull, h, map_zero]
  · intro h
    have h1 := congrArg (pull k g (fun a : Fin 2 => some (i.succAbove a))) h
    rw [map_zero, pull_pull] at h1
    rw [counitAt_eq_pull, ← h1]
    refine congrArg (fun f => pull k g f ψ) (funext fun a => ?_)
    simp [Fin.succAbove_ne]

/-- The infinitesimal deformations of an associator are the invariant elements that satisfy the
conditions `UniversalEnvelopingAlgebra.IsCocycle`. -/
theorem isInfinitesimalDeformation_iff (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    IsInfinitesimalDeformation k g ψ ↔ IsCocycle k g ψ ∧ ψ ∈ invariants k g 3 := by
  have hex : legs k g (finRotate 3).symm.toEmbedding ψ -
        legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding ψ + ψ = 0 ↔
      pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) ψ + ψ =
        pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ := by
    rw [hexagon_iff_hexagon_right, legs_finRotate, legs_swap_zero_one, ← pull_fin, ← pull_fin,
      ← sub_eq_zero (b := pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ),
      sub_add_eq_add_sub]
  constructor
  · intro h
    have h1 := h.pentagon
    rw [legs_succEmb_three, comulAt_zero_three, comulAt_one_three, comulAt_two_three,
      legs_castSuccEmb_three] at h1
    have hz : ∀ e : Fin 3 → Option (Fin 3),
        (∀ c, (e c).bind (fun a : Fin 3 => if a = 1 then none else some a) = e c) →
        pull k g e ψ = 0 := fun e he => by
      rw [← funext he, ← pull_pull, (counitAt_eq_zero_iff 1 ψ).1 h.counit, map_zero]
    -- the counit in the second and in the third factor of the pentagon relation
    have p0 := pentagon_instance k g h1 (![some 0, some 2, some 3] : Fin 3 → Option (Fin 4))
      (m₁ := ![none, some 1, some 2]) (m₂ := ![some 0, some 1, some 2])
      (m₃ := ![some 0, some 1, some 2]) (m₄ := ![some 0, some 2, some 2])
      (m₅ := ![some 0, some 2, none]) (by decide) (by decide) (by decide) (by decide) (by decide)
    have p2 := pentagon_instance k g h1 (![some 0, some 1, some 3] : Fin 3 → Option (Fin 4))
      (m₁ := ![none, some 0, some 2]) (m₂ := ![some 0, some 0, some 2])
      (m₃ := ![some 0, some 1, some 2]) (m₄ := ![some 0, some 1, some 2])
      (m₅ := ![some 0, some 1, none]) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hz ![some 0, some 2, some 2] (by decide), hz ![some 0, some 2, none] (by decide),
      add_zero, sub_zero, sub_add_cancel] at p0
    rw [hz ![none, some 0, some 2] (by decide), hz ![some 0, some 0, some 2] (by decide),
      sub_zero, zero_add, sub_self, zero_add] at p2
    refine ⟨⟨h1, hex.1 h.hexagon, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩,
      h.invariant⟩
    · rw [← p0]
      exact congrArg (fun f => pull k g f ψ) (funext (by decide))
    · exact (counitAt_eq_zero_iff 1 ψ).1 h.counit
    · rw [← p2]
      exact congrArg (fun f => pull k g f ψ) (funext (by decide))
  · rintro ⟨h, hi⟩
    refine ⟨hi, (counitAt_eq_zero_iff 1 ψ).2 (h.empty 1), ?_, hex.2 h.hexagon⟩
    rw [legs_succEmb_three, comulAt_zero_three, comulAt_one_three, comulAt_two_three,
      legs_castSuccEmb_three]
    exact h.pentagon

/-- The counit applied in any factor sends an infinitesimal deformation to `0`. -/
theorem IsInfinitesimalDeformation.counitAt_eq_zero
    {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g} (h : IsInfinitesimalDeformation k g ψ)
    (i : Fin 3) : counitAt k g i ψ = 0 :=
  (counitAt_eq_zero_iff i ψ).2 (((isInfinitesimalDeformation_iff ψ).1 h).1.empty i)

/-- Two associators with the same R-matrix that agree below degree `n` differ in degree `n` by an
infinitesimal deformation. -/
theorem IsQuasitriangularPair.isInfinitesimalDeformation_coeff_sub
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ Φ' : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}
    (h : IsQuasitriangularPair k g R Φ) (h' : IsQuasitriangularPair k g R Φ') {n : ℕ}
    (hn : ∀ m < n, PowerSeries.coeff m
        (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.coeff m
        (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) :
    IsInfinitesimalDeformation k g
      (PowerSeries.coeff n
          (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) -
        PowerSeries.coeff n
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) := by
  have hE : PowerSeries.EqBelow n
      (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) Φ := hn
  rw [← map_sub]
  have hm : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g),
      PowerSeries.EqBelow n (PowerSeries.map φ.toRingHom
        (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)))
        (PowerSeries.map φ.toRingHom Φ) := fun φ => hE.map _
  have hc : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g),
      PowerSeries.coeff n (PowerSeries.map φ.toRingHom
          (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) -
        PowerSeries.map φ.toRingHom Φ) =
        φ (PowerSeries.coeff n
          ((Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) - Φ)) := by
    intro m φ
    rw [← map_sub (PowerSeries.map φ.toRingHom), PowerSeries.coeff_map]
    rfl
  have hz : ∀ {l m : ℕ} (φ : (⨂[k] (_ : Fin l), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)
      {P : PowerSeries (⨂[k] (_ : Fin l), UniversalEnvelopingAlgebra k g)},
      PowerSeries.coeff 0 P = 1 → PowerSeries.coeff 0 (PowerSeries.map φ.toRingHom P) = 1 := by
    intro l m φ P hP
    rw [PowerSeries.coeff_map, hP]
    exact map_one φ
  refine (isInfinitesimalDeformation_iff _).2 ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have e : PowerSeries.coeff n
        (PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom
            (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comulAt k g 1).toRingHom Φ' *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ' -
        PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ) =
        PowerSeries.coeff n
          (PowerSeries.map (comulAt k g 2).toRingHom Φ' *
            PowerSeries.map (comulAt k g 0).toRingHom Φ' -
          PowerSeries.map (comulAt k g 2).toRingHom Φ *
            PowerSeries.map (comulAt k g 0).toRingHom Φ) := by
      rw [h.pentagon, h'.pentagon]
    rw [PowerSeries.coeff_mul_mul_sub_mul_mul (hm _) (hm _) (hm _) (hz _ h.coeff_zero)
        (hz _ h.coeff_zero) (hz _ h'.coeff_zero) (hz _ h'.coeff_zero),
      PowerSeries.coeff_mul_sub_mul (hm _) (hm _) (hz _ h.coeff_zero) (hz _ h'.coeff_zero),
      hc, hc, hc, hc, hc, legs_succEmb_three, comulAt_one_three, legs_castSuccEmb_three,
      comulAt_two_three, comulAt_zero_three] at e
    rw [← sub_eq_zero] at e
    rw [← e]
    abel
  · have hH := (hexagon_right_iff_mul _ Φ).1 h.hexagon_right
    have hH' := (hexagon_right_iff_mul _ Φ').1 h'.hexagon_right
    have e : PowerSeries.coeff n
        (PowerSeries.map (tensorPowerMap k g
            (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
          PowerSeries.map (comulAt k g 1).toRingHom R *
            (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) -
        PowerSeries.map (tensorPowerMap k g
            (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom R *
            (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) =
        PowerSeries.coeff n
          (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
            PowerSeries.map (tensorPowerMap k g
              (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R -
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
            PowerSeries.map (tensorPowerMap k g
              (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R) := by
      rw [hH, hH']
    rw [PowerSeries.coeff_mul_mul_sub_mul_mul (hm _) (PowerSeries.EqBelow.refl n _) hE
        (hz _ h.coeff_zero) (hz _ h.coeff_zero_rMatrix) (hz _ h.coeff_zero_rMatrix) h'.coeff_zero,
      PowerSeries.coeff_mul_mul_sub_mul_mul (PowerSeries.EqBelow.refl n _) (hm _)
        (PowerSeries.EqBelow.refl n _) (hz _ h.coeff_zero_rMatrix) (hz _ h.coeff_zero)
        (hz _ h'.coeff_zero) (hz _ h.coeff_zero_rMatrix), hc, hc] at e
    simp only [sub_self, map_zero, add_zero, zero_add] at e
    exact e
  · intro i
    have h0 : counitAt k g i (PowerSeries.coeff n
        ((Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) - Φ)) = 0 := by
      rw [← hc, h.map_counitAt_eq_one, h'.map_counitAt_eq_one, sub_self, map_zero]
    exact (counitAt_eq_zero_iff i _).1 h0
  · rw [map_sub]
    exact Subalgebra.sub_mem _ (h'.invariant n) (h.invariant n)

/-- Composition with a function, on a list of values. -/
private theorem comp_vecCons {α β : Type*} {n : ℕ} (φ : α → β) (a : α) (u : Fin n → α) :
    φ ∘ Matrix.vecCons a u = Matrix.vecCons (φ a) (φ ∘ u) :=
  funext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Composition with a function, on the empty list of values. -/
private theorem comp_vecEmpty {α β : Type*} (φ : α → β) : φ ∘ (![] : Fin 0 → α) = ![] :=
  funext fun i => i.elim0

/-- A composite of cabling maps between tensor powers, written so that the composite of the
partial maps of the indices can be computed from their lists of values. -/
private theorem pull_pull_comp {l m n : ℕ} (f : Fin n → Option (Fin m)) (e : Fin l → Option (Fin n))
    (x : ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) :
    pull k g e (pull k g f x) = pull k g ((fun o : Option (Fin n) => o.bind f) ∘ e) x :=
  pull_pull k g f e x

/-- The coboundary of a symmetric element `f` of `U(g)^{⊗ 2}` that the counits kill satisfies the
conditions `UniversalEnvelopingAlgebra.IsCocycle`. -/
private theorem isCocycle_coboundary {f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    (hs : pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) f = f)
    (hε : ∀ i : Fin 2, counitAt k g i f = 0) :
    IsCocycle k g (UniversalEnvelopingAlgebra.coboundary k g f) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coboundary_apply, map_sub, map_add, pull_pull_comp, comp_vecCons,
      comp_vecEmpty, Option.bind_some, Option.bind_none, Matrix.cons_val]
    abel
  · have hs' : ∀ e : Fin 3 → Option (Fin 2), pull k g ((fun o : Option (Fin 2) =>
        o.bind (![some 1, some 0] : Fin 2 → Option (Fin 2))) ∘ e) f = pull k g e f := fun e => by
      rw [← pull_pull_comp, hs]
    have s1 := hs' ![some 0, none, some 1]
    have s2 := hs' ![some 0, some 1, some 1]
    have s3 := hs' ![some 0, some 1, some 0]
    have s4 := hs' ![some 0, some 1, none]
    simp only [comp_vecCons, comp_vecEmpty, Option.bind_some, Option.bind_none,
      Matrix.cons_val] at s1 s2 s3 s4
    simp only [coboundary_apply, map_sub, map_add, pull_pull_comp, comp_vecCons,
      comp_vecEmpty, Option.bind_some, Matrix.cons_val]
    rw [s1, s2, s3, s4]
    abel
  · have h0 : pull k g (![some 1] : Fin 1 → Option (Fin 2)) f = 0 := by
      rw [← hε 0, counitAt_eq_pull]
      exact congrArg (fun e => pull k g e f) (funext (by decide))
    have h1 : pull k g (![some 0] : Fin 1 → Option (Fin 2)) f = 0 := by
      rw [← hε 1, counitAt_eq_pull]
      exact congrArg (fun e => pull k g e f) (funext (by decide))
    have h0' : ∀ e : Fin 3 → Option (Fin 1), pull k g ((fun o : Option (Fin 1) =>
        o.bind (![some 1] : Fin 1 → Option (Fin 2))) ∘ e) f = 0 := fun e => by
      rw [← pull_pull_comp, h0, map_zero]
    have h1' : ∀ e : Fin 3 → Option (Fin 1), pull k g ((fun o : Option (Fin 1) =>
        o.bind (![some 0] : Fin 1 → Option (Fin 2))) ∘ e) f = 0 := fun e => by
      rw [← pull_pull_comp, h1, map_zero]
    have s1 := h0' ![none, some 0, some 0]
    have s2 := h0' ![none, some 0, none]
    have s3 := h0' ![none, none, some 0]
    have s4 := h1' ![some 0, none, none]
    have s5 := h1' ![none, some 0, none]
    have s6 := h1' ![some 0, some 0, none]
    simp only [comp_vecCons, comp_vecEmpty, Option.bind_some, Option.bind_none,
      Matrix.cons_val] at s1 s2 s3 s4 s5 s6
    have e0 : (fun a : Fin 3 => if a = 0 then none else some a) = ![none, some 1, some 2] :=
      funext (by decide)
    have e1 : (fun a : Fin 3 => if a = 1 then none else some a) = ![some 0, none, some 2] :=
      funext (by decide)
    have e2 : (fun a : Fin 3 => if a = 2 then none else some a) = ![some 0, some 1, none] :=
      funext (by decide)
    refine (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    · rw [e0]
      simp only [coboundary_apply, map_sub, map_add, pull_pull_comp, comp_vecCons,
        comp_vecEmpty, Option.bind_some, Option.bind_none, Matrix.cons_val, s1, s2]
      abel
    · change pull k g (fun a : Fin 3 => if a = 1 then none else some a) _ = 0
      rw [e1]
      simp only [coboundary_apply, map_sub, map_add, pull_pull_comp, comp_vecCons,
        comp_vecEmpty, Option.bind_some, Option.bind_none, Matrix.cons_val, s3, s4]
      abel
    · change pull k g (fun a : Fin 3 => if a = 2 then none else some a) _ = 0
      rw [e2]
      simp only [coboundary_apply, map_sub, map_add, pull_pull_comp, comp_vecCons,
        comp_vecEmpty, Option.bind_some, Option.bind_none, Matrix.cons_val, s5, s6]
      abel

/-- The coboundary `1 ⊗ f - (Δ ⊗ id)(f) + (id ⊗ Δ)(f) - f ⊗ 1` of a symmetric invariant element
`f` of `U(g)^{⊗ 2}` that the counits kill is an infinitesimal deformation of an associator. -/
theorem isInfinitesimalDeformation_coboundary {f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    (hf : f ∈ invariants k g 2) (hs : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding f = f)
    (hε : ∀ i : Fin 2, counitAt k g i f = 0) :
    IsInfinitesimalDeformation k g
      (legs k g (Fin.succEmb 2) f - comulAt k g (0 : Fin 2) f + comulAt k g (1 : Fin 2) f -
        legs k g Fin.castSuccEmb f) := by
  have hp : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) := legs_eq_pull k g _ _ (by decide)
  rw [hp] at hs
  rw [legs_succEmb_two, comulAt_zero_two, comulAt_one_two, legs_castSuccEmb_two,
    ← coboundary_apply, isInfinitesimalDeformation_iff]
  refine ⟨isCocycle_coboundary hs hε, ?_⟩
  rw [coboundary_apply]
  exact Subalgebra.sub_mem _ (Subalgebra.add_mem _ (Subalgebra.sub_mem _
    (pull_mem_invariantsOn k g _ hf) (pull_mem_invariantsOn k g _ hf))
    (pull_mem_invariantsOn k g _ hf)) (pull_mem_invariantsOn k g _ hf)

/-- Over a commutative `ℚ`-algebra the infinitesimal deformations of an associator are exactly the
coboundaries of the symmetric invariant elements of `U(g)^{⊗ 2}` that the counits kill. -/
theorem isInfinitesimalDeformation_iff_exists_coboundary [Algebra ℚ k]
    (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    IsInfinitesimalDeformation k g ψ ↔
      ∃ f ∈ invariants k g 2, legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding f = f ∧
        (∀ i : Fin 2, counitAt k g i f = 0) ∧
        legs k g (Fin.succEmb 2) f - comulAt k g (0 : Fin 2) f + comulAt k g (1 : Fin 2) f -
          legs k g Fin.castSuccEmb f = ψ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (isInfinitesimalDeformation_iff ψ).1 h
    have hP := isPrimitiveOperator_symPrimitive k g
    have hp : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
        pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) := legs_eq_pull k g _ _ (by decide)
    refine ⟨symPrimitive k g ψ, hP.invariant ψ h2, ?_, hP.counit ψ h1, ?_⟩
    · rw [hp]
      exact hP.symm ψ h1
    · rw [legs_succEmb_two, comulAt_zero_two, comulAt_one_two, legs_castSuccEmb_two,
        ← coboundary_apply]
      exact hP.coboundary ψ h1
  · rintro ⟨f, hf, hs, hε, rfl⟩
    exact isInfinitesimalDeformation_coboundary hf hs hε

end Published2.EnvelopingAssociator
