/-
The composite of affine Hamiltonian varieties as the quotient of the zero set of the moment map.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive
import Canon.Lemmas.FurtherNotions.Hamiltonian.MiddleGroups

/-!
# The composite as a quotient of the zero set of the moment map

The holomorphic symplectic quotient of `X × Y` by the middle groups is the quotient of the points
`(x, y)` with `μ_X(x) + μ_Y(y) = 0` by these groups.  For affine varieties and reductive groups the
points of the quotient are the orbits up to the relation that their closures meet, and its functions
are the restrictions of the functions on `X × Y` that the groups fix.

## Main definitions

* `FurtherNotions.Hamiltonian.momentZeros X Y`: the pairs `(x, y)` with `μ_X(x) + μ_Y(y) = 0`.
* `FurtherNotions.Hamiltonian.orbitClosure p`: the closure of the orbit of a pair of points.
* `FurtherNotions.Hamiltonian.IsSymplecticQuotient q`: the map `q` from the zero set to the points of
  `Z` makes `Z` the symplectic quotient.

## Main results

* `HamiltonianAlgebra.isReducedComposite_iff_exists_isSymplecticQuotient`: the composite through the
  reduced zero locus is this quotient.
-/

noncomputable section

open TensorProduct RightComodule HamiltonianAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherNotions.Hamiltonian

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {X : HamiltonianAlgebra (Sum.elim a b)}
  {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}

variable (X Y) in
/-- The pairs `(x, y)` of points of `X` and `Y` with `μ_X(x) + μ_Y(y) = 0`, for the moment maps of
the middle groups. -/
def momentZeros : Set ((X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) :=
  {p | ∀ k ξ, p.1 ((X.action (.inr k)).comoment ξ) + p.2 ((Y.action (.inl k)).comoment ξ) = 0}

/-- The value of a function on `X × Y` at a pair of points. -/
def evalPair (p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift p.1 p.2 fun _ _ ↦ Commute.all _ _

/-- The orbit of a pair of points under the middle groups, which act on both factors. -/
def middleOrbit (p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) :
    Set ((X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) :=
  {q | Relation.ReflTransGen (fun r s ↦ ∃ k g, s = (r.1.comp ((X.action (.inr k)).act g),
    r.2.comp ((Y.action (.inl k)).act g))) p q}

/-- The Zariski closure of the orbit of a pair of points under the middle groups. -/
def orbitClosure (p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) :
    Set ((X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) :=
  {s | ∀ f, (∀ q ∈ middleOrbit p, evalPair q f = 0) → evalPair s f = 0}

/-- The map `q` makes the affine Hamiltonian variety `Z` the holomorphic symplectic quotient
`{(x, y) | μ_X(x) + μ_Y(y) = 0} / ∏ b` of `X × Y` by the middle groups: its points are the orbits of
the zero set, two orbits giving one point when their closures meet, its functions are the
restrictions of the invariant functions, and the bracket, the remaining groups and their moment maps
are those of `X × Y`.

See more: moore-tachikawa-2d-tqfts-whose p.5 -/
structure IsSymplecticQuotient (q : momentZeros X Y → (Z.carrier →ₐ[ℂ] ℂ)) : Prop where
  /-- Every point comes from the zero set. -/
  surjective : Function.Surjective q
  /-- Two pairs give one point exactly when the closures of their orbits meet. -/
  eq_iff : ∀ p p', q p = q p' ↔ (orbitClosure p.1 ∩ orbitClosure p'.1).Nonempty
  /-- Every function comes from an invariant function on `X × Y`. -/
  exists_invariant : ∀ F : Z.carrier, ∃ f, (∀ k g, diagonalAct X Y k g f = f) ∧
    ∀ p, q p F = evalPair p.1 f
  /-- Every invariant function on `X × Y` gives exactly one function. -/
  existsUnique : ∀ f, (∀ k g, diagonalAct X Y k g f = f) →
    ∃! F : Z.carrier, ∀ p, q p F = evalPair p.1 f
  /-- The bracket is that of `X × Y`. -/
  bracket : ∀ f f' F F', (∀ k g, diagonalAct X Y k g f = f) →
    (∀ k g, diagonalAct X Y k g f' = f') → (∀ p, q p F = evalPair p.1 f) →
    (∀ p, q p F' = evalPair p.1 f') → ∀ p, q p (Z.poisson.bracket F F') =
      evalPair p.1 ((X.poisson.tensorProduct Y.poisson).bracket f f')
  /-- The groups of `X` that remain act on the first point. -/
  act_left : ∀ i g p p', p'.1 = (p.1.1.comp ((X.action (.inl i)).act g), p.1.2) →
    q p' = (q p).comp ((Z.action (.inl i)).act g)
  /-- The groups of `Y` that remain act on the second point. -/
  act_right : ∀ m g p p', p'.1 = (p.1.1, p.1.2.comp ((Y.action (.inr m)).act g)) →
    q p' = (q p).comp ((Z.action (.inr m)).act g)
  /-- The moment maps of the groups of `X` that remain are those at the first point. -/
  comoment_left : ∀ i ξ p, q p ((Z.action (.inl i)).comoment ξ) =
    p.1.1 ((X.action (.inl i)).comoment ξ)
  /-- The moment maps of the groups of `Y` that remain are those at the second point. -/
  comoment_right : ∀ m ξ p, q p ((Z.action (.inr m)).comoment ξ) =
    p.1.2 ((Y.action (.inr m)).comoment ξ)

/-- The value of a product of functions on the factors. -/
theorem evalPair_tmul (p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) (x : X.carrier)
    (y : Y.carrier) : evalPair p (x ⊗ₜ y) = p.1 x * p.2 y := by
  simp [evalPair]

/-- Every point of the product is a pair of points. -/
theorem exists_evalPair_eq (φ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] ℂ) :
    ∃ p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ), evalPair p = φ :=
  ⟨(φ.comp Algebra.TensorProduct.includeLeft, φ.comp Algebra.TensorProduct.includeRight),
    Algebra.TensorProduct.ext' fun x y ↦ by
      rw [evalPair_tmul]
      exact (map_mul φ _ _).symm.trans (by simp)⟩

/-- The value of a function at a pair moved by maps of the factors. -/
theorem evalPair_comp (p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ))
    (φ : X.carrier →ₐ[ℂ] X.carrier) (ψ : Y.carrier →ₐ[ℂ] Y.carrier) (z : X.carrier ⊗[ℂ] Y.carrier) :
    evalPair (X := X) (Y := Y) (p.1.comp φ, p.2.comp ψ) z =
      evalPair p (Algebra.TensorProduct.map φ ψ z) :=
  DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x y ↦ by simp [evalPair] :
    evalPair (X := X) (Y := Y) (p.1.comp φ, p.2.comp ψ) =
      (evalPair p).comp (Algebra.TensorProduct.map φ ψ)) z

/-- The value of a function at a pair whose first point is moved. -/
theorem evalPair_comp_left (p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ))
    (φ : X.carrier →ₐ[ℂ] X.carrier) (z : X.carrier ⊗[ℂ] Y.carrier) :
    evalPair (X := X) (Y := Y) (p.1.comp φ, p.2) z =
      evalPair p (Algebra.TensorProduct.map φ (AlgHom.id ℂ Y.carrier) z) := by
  rw [← evalPair_comp, AlgHom.comp_id]

/-- The value of a function at a pair whose second point is moved. -/
theorem evalPair_comp_right (p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ))
    (ψ : Y.carrier →ₐ[ℂ] Y.carrier) (z : X.carrier ⊗[ℂ] Y.carrier) :
    evalPair (X := X) (Y := Y) (p.1, p.2.comp ψ) z =
      evalPair p (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ψ z) := by
  rw [← evalPair_comp, AlgHom.comp_id]

/-- The remaining groups of `X` preserve the functions that the middle groups fix. -/
theorem map_left_mem_invariantsModulo (i : ι) (g : (a i).Point) {z : X.carrier ⊗[ℂ] Y.carrier}
    (hz : z ∈ invariantsModulo X Y ⊥) : Algebra.TensorProduct.map ((X.action (.inl i)).act g)
      (AlgHom.id ℂ Y.carrier) z ∈ invariantsModulo X Y ⊥ :=
  mem_invariantsModulo_bot.2 fun k h ↦ (map_map_comm (g := (Y.action (.inl k)).act h)
    (g' := AlgHom.id ℂ Y.carrier) (X.act_comm (.inr k) (.inl i) Sum.inr_ne_inl h g)
      (fun _ ↦ rfl) z).trans (congrArg _ (mem_invariantsModulo_bot.1 hz k h))

/-- The remaining groups of `Y` preserve the functions that the middle groups fix. -/
theorem map_right_mem_invariantsModulo (m : ν) (g : (c m).Point) {z : X.carrier ⊗[ℂ] Y.carrier}
    (hz : z ∈ invariantsModulo X Y ⊥) : Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier)
      ((Y.action (.inr m)).act g) z ∈ invariantsModulo X Y ⊥ :=
  mem_invariantsModulo_bot.2 fun k h ↦ (map_map_comm (f := (X.action (.inr k)).act h)
    (f' := AlgHom.id ℂ X.carrier) (fun _ ↦ rfl)
      (Y.act_comm (.inl k) (.inr m) Sum.inl_ne_inr h g) z).trans
        (congrArg _ (mem_invariantsModulo_bot.1 hz k h))

/-- The zero set consists of the pairs at which the functions of the moment ideal vanish. -/
theorem mem_momentZeros_iff {p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)} :
    p ∈ momentZeros X Y ↔ ∀ z ∈ momentIdeal X Y, evalPair p z = 0 := by
  refine ⟨fun hp ↦ (Ideal.span_le.2 ?_ : momentIdeal X Y ≤ RingHom.ker (evalPair p)),
    fun h k ξ ↦ ?_⟩
  · rintro _ ⟨⟨k, ξ⟩, rfl⟩
    simpa [evalPair_tmul] using hp k ξ
  · simpa [evalPair_tmul] using h _ (Ideal.subset_span ⟨⟨k, ξ⟩, rfl⟩)

/-- A function that vanishes on the zero locus vanishes at its points. -/
theorem evalPair_eq_zero_of_mem_radical {p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)}
    (hp : p ∈ momentZeros X Y) {z : X.carrier ⊗[ℂ] Y.carrier} (hz : z ∈ (momentIdeal X Y).radical) :
    evalPair p z = 0 := by
  obtain ⟨n, hn⟩ := hz
  exact eq_zero_of_pow_eq_zero
    ((map_pow (evalPair p) z n).symm.trans (mem_momentZeros_iff.1 hp _ hn))

/-- A function fixed by the middle groups is constant on the closure of an orbit. -/
theorem evalPair_eq_of_mem_orbitClosure {p s : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)}
    (hs : s ∈ orbitClosure p) {z : X.carrier ⊗[ℂ] Y.carrier}
    (hz : ∀ k g, diagonalAct X Y k g z = z) : evalPair s z = evalPair p z := by
  have h := hs (z - algebraMap ℂ _ (evalPair p z)) fun q hq ↦ by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
    induction hq with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨k, g, rfl⟩ := h
      rw [evalPair_comp, ← ih]
      exact congrArg _ (hz k g)
  rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h

section FiniteType

variable [Algebra.FiniteType ℂ X.carrier] [Algebra.FiniteType ℂ Y.carrier]

/-- A proper ideal of functions on the product has a common zero. -/
theorem exists_evalPair_eq_zero {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)} (hI : I ≠ ⊤) :
    ∃ p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ), ∀ z ∈ I, evalPair p z = 0 := by
  have : Nontrivial ((X.carrier ⊗[ℂ] Y.carrier) ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
    Algebra.FiniteType.trans (S := X.carrier) inferInstance inferInstance
  obtain ⟨f⟩ : Nonempty ((X.carrier ⊗[ℂ] Y.carrier) ⧸ I →ₐ[ℂ] ℂ) := by
    by_contra hf
    exact not_isNilpotent_one (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
      (Z := (X.carrier ⊗[ℂ] Y.carrier) ⧸ I) fun f ↦ (hf ⟨f⟩).elim)
  obtain ⟨p, hp⟩ := exists_evalPair_eq (X := X) (Y := Y) (f.comp (Ideal.Quotient.mkₐ ℂ I))
  exact ⟨p, fun z hz ↦ (DFunLike.congr_fun hp z).trans
    ((congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 hz)).trans (map_zero f))⟩

/-- A function vanishes on the zero locus when it vanishes at all its points. -/
theorem mem_radical_momentIdeal {z : X.carrier ⊗[ℂ] Y.carrier}
    (h : ∀ p ∈ momentZeros X Y, evalPair p z = 0) : z ∈ (momentIdeal X Y).radical := by
  have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
    Algebra.FiniteType.trans (S := X.carrier) inferInstance inferInstance
  obtain ⟨n, hn⟩ := Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    (x := Ideal.Quotient.mk (momentIdeal X Y) z) fun f ↦ by
      obtain ⟨p, hp⟩ := exists_evalPair_eq (f.comp (Ideal.Quotient.mkₐ ℂ (momentIdeal X Y)))
      exact (DFunLike.congr_fun hp z).symm.trans (h p (mem_momentZeros_iff.2 fun w hw ↦
        (DFunLike.congr_fun hp w).trans
          ((congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 hw)).trans (map_zero f))))
  exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow _ z n).trans hn)⟩

variable [Finite κ] [∀ k, Algebra.Smooth ℂ (b k).functions] {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ}

omit [Algebra.FiniteType ℂ X.carrier] [Algebra.FiniteType ℂ Y.carrier] in
/-- A linear projection onto the functions fixed by reductive middle groups, over these functions
and within stable ideals. -/
theorem exists_projection (hμ : ∀ k, IsNormalizedIntegral (μ k)) :
    ∃ R : X.carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] X.carrier ⊗[ℂ] Y.carrier,
      (∀ z, R z ∈ invariantsModulo X Y ⊥) ∧ (∀ z ∈ invariantsModulo X Y ⊥, R z = z) ∧
      (∀ s ∈ invariantsModulo X Y ⊥, ∀ z, R (s * z) = s * R z) ∧
      ∀ I : Ideal (X.carrier ⊗[ℂ] Y.carrier), (∀ k g, ∀ z ∈ I, diagonalAct X Y k g z ∈ I) →
        ∀ z ∈ I, R z ∈ I := by
  have hT : ∀ z, z ∈ invariantsModulo X Y ⊥ ↔ ∀ k g, (middleAction X Y k).act g z = z := fun z ↦ by
    simp only [middleAction_act]
    exact mem_invariantsModulo_bot
  obtain ⟨R, hR, hRmul, hRstab, hRsub⟩ :=
    exists_averaging (d := middleAction X Y) hμ middleAction_comm hT
  refine ⟨R, hR, fun z hz ↦ sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 (hRsub ⊥
    (fun k g x hx ↦ by rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact zero_mem _) z
      fun k g ↦ by rw [(hT z).1 hz k g, sub_self]; exact zero_mem _)), hRmul,
    fun I hI ↦ hRstab (I.restrictScalars ℂ) fun k g z hz ↦ ?_⟩
  rw [middleAction_act]
  exact hI k g z hz

/-- A character of the functions fixed by reductive middle groups that kills those of a stable ideal
is the evaluation at a pair of points where all functions of the ideal vanish. -/
theorem exists_evalPair_eq_character (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)} (hI : ∀ k g, ∀ z ∈ I, diagonalAct X Y k g z ∈ I)
    (σ : invariantsModulo X Y ⊥ →ₐ[ℂ] ℂ) (hσ : ∀ z, z.1 ∈ I → σ z = 0) :
    ∃ p : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ), (∀ z ∈ I, evalPair p z = 0) ∧
      ∀ z : invariantsModulo X Y ⊥, evalPair p z = σ z := by
  obtain ⟨R, hR, hR1, hRmul, hRI⟩ := exists_projection (X := X) (Y := Y) hμ
  let J : Ideal (X.carrier ⊗[ℂ] Y.carrier) := Ideal.span (Subtype.val '' {z | σ z = 0})
  have hJ : ∀ u ∈ J, ∀ r, σ ⟨R (r * u), hR _⟩ = 0 := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      intro r
      rw [show (⟨R (r * x), hR _⟩ : invariantsModulo X Y ⊥) = x * ⟨R r, hR r⟩ from
        Subtype.ext ((congrArg R (mul_comm r x.1)).trans (hRmul x x.2 r)), map_mul, hx, zero_mul]
    | zero => exact fun r ↦ hσ _ (by simp)
    | add x y _ _ hx hy =>
      intro r
      rw [show (⟨R (r * (x + y)), hR _⟩ : invariantsModulo X Y ⊥) =
        ⟨R (r * x), hR _⟩ + ⟨R (r * y), hR _⟩ from Subtype.ext (by simp [mul_add]), map_add, hx, hy,
        add_zero]
    | smul d x _ hx =>
      intro r
      simpa only [smul_eq_mul, mul_assoc] using hx (r * d)
  obtain ⟨p, hp⟩ := exists_evalPair_eq_zero (X := X) (Y := Y) (I := J ⊔ I) fun htop ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
    have h := congrArg σ (show (1 : invariantsModulo X Y ⊥) = ⟨R (1 * u), hR _⟩ + ⟨R v, hR v⟩ from
      Subtype.ext (by
        rw [one_mul]
        exact (hR1 1 (one_mem _)).symm.trans ((congrArg R huv.symm).trans (map_add R u v))))
    rw [map_one, map_add, hJ u hu, hσ ⟨R v, hR v⟩ (hRI I hI v hv), add_zero] at h
    exact one_ne_zero h
  refine ⟨p, fun z hz ↦ hp z (Ideal.mem_sup_right hz), fun z ↦ ?_⟩
  have h : evalPair p (z.1 - algebraMap ℂ _ (σ z)) = 0 :=
    hp _ (Ideal.mem_sup_left (Ideal.subset_span ⟨z - algebraMap ℂ _ (σ z),
      (map_sub σ z _).trans (by rw [AlgHom.commutes]; exact sub_self _), rfl⟩))
  rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h

/-- Over reductive middle groups, two pairs of points at which the invariant functions agree have
orbits whose closures meet. -/
theorem orbitClosure_inter_nonempty (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {p p' : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)}
    (h : ∀ z ∈ invariantsModulo X Y ⊥, evalPair p z = evalPair p' z) :
    (orbitClosure p ∩ orbitClosure p').Nonempty := by
  let I (r : (X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) : Ideal (X.carrier ⊗[ℂ] Y.carrier) :=
    ⨅ q ∈ middleOrbit r, RingHom.ker (evalPair q)
  have hI : ∀ r z, z ∈ I r ↔ ∀ q ∈ middleOrbit r, evalPair q z = 0 := fun r z ↦ by
    simp only [I, Submodule.mem_iInf, RingHom.mem_ker]
  have hstab : ∀ r k g, ∀ z ∈ I r, diagonalAct X Y k g z ∈ I r := fun r k g z hz ↦ by
    refine (hI r _).2 fun q hq ↦ ?_
    rw [← (hI r z).1 hz _ (hq.tail ⟨k, g, rfl⟩)]
    exact (evalPair_comp q _ _ z).symm
  obtain ⟨R, hR, hR1, -, hRI⟩ := exists_projection (X := X) (Y := Y) hμ
  obtain ⟨s, hs, -⟩ := exists_evalPair_eq_character hμ (I := I p ⊔ I p') (fun k g z hz ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    exact add_mem (Ideal.mem_sup_left (hstab p k g u hu)) (Ideal.mem_sup_right (hstab p' k g v hv)))
    ((evalPair p).comp (invariantsModulo X Y ⊥).val) fun z hz ↦ by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hz
      have h1 := (hI p _).1 (hRI _ (hstab p) u hu) p .refl
      have h2 := (hI p' _).1 (hRI _ (hstab p') v hv) p' .refl
      rw [← h _ (hR v)] at h2
      exact (congrArg (evalPair p) ((hR1 z z.2).symm.trans ((congrArg R huv.symm).trans
        (map_add R u v)))).trans ((map_add _ _ _).trans (by rw [h1, h2, add_zero]))
  exact ⟨s, fun f hf ↦ hs f (Ideal.mem_sup_left ((hI p f).2 hf)),
    fun f hf ↦ hs f (Ideal.mem_sup_right ((hI p' f).2 hf))⟩

/-- A quotient of the functions fixed by reductive middle groups by those that vanish on the zero
locus is the symplectic quotient of the zero set. -/
theorem IsSubquotient.exists_isSymplecticQuotient (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {π : invariantsModulo X Y ⊥ →ₐ[ℂ] Z.carrier} (h : IsSubquotient (outer X Y) Z
      (momentIdeal X Y).radical (invariantsModulo X Y ⊥) π) :
    ∃ q : momentZeros X Y → (Z.carrier →ₐ[ℂ] ℂ), IsSymplecticQuotient q := by
  have hS (z : X.carrier ⊗[ℂ] Y.carrier) := mem_invariantsModulo_bot (X := X) (Y := Y) (z := z)
  let q (p : momentZeros X Y) : Z.carrier →ₐ[ℂ] ℂ := AlgHom.liftOfSurjective π h.surjective
    ((evalPair p.1).comp (invariantsModulo X Y ⊥).val) fun z hz ↦
      evalPair_eq_zero_of_mem_radical p.2 ((h.eq_zero_iff z).1 hz)
  have hq : ∀ p z, q p (π z) = evalPair p.1 z.1 := fun p z ↦ AlgHom.liftOfSurjective_apply ..
  have huniq : ∀ F (z : invariantsModulo X Y ⊥), (∀ p, q p F = evalPair p.1 z.1) → F = π z :=
    fun F z hF ↦ by
      obtain ⟨w, rfl⟩ := h.surjective F
      rw [← sub_eq_zero, ← map_sub, h.eq_zero_iff]
      refine mem_radical_momentIdeal fun p hp ↦ ?_
      exact (map_sub (evalPair p) w.1 z.1).trans (sub_eq_zero.2 ((hq ⟨p, hp⟩ w).symm.trans
        (hF ⟨p, hp⟩)))
  obtain ⟨-, -, hbr, hal, har, hml, hmr⟩ := isSubquotient_outer_iff.1 h
  refine ⟨q, ⟨fun χ ↦ ?_, fun p p' ↦ ⟨fun hp ↦ ?_, fun ⟨s, hs, hs'⟩ ↦ ?_⟩, fun F ↦ ?_,
    fun f hf ↦ ?_, fun f f' F F' hf hf' hF hF' p ↦ ?_, fun i g p p' hp ↦ ?_, fun m g p p' hp ↦ ?_,
    fun i ξ p ↦ ?_, fun m ξ p ↦ ?_⟩⟩
  · obtain ⟨p, hp, hp'⟩ := exists_evalPair_eq_character hμ (I := (momentIdeal X Y).radical)
      (fun k g _ ↦ map_mem_radical _ fun _ ↦ diagonalAct_mem_momentIdeal k g) (χ.comp π)
      fun z hz ↦ (congrArg χ ((h.eq_zero_iff z).2 hz)).trans (map_zero χ)
    refine ⟨⟨p, mem_momentZeros_iff.2 fun z hz ↦ hp z (Ideal.le_radical hz)⟩, AlgHom.ext fun F ↦ ?_⟩
    obtain ⟨z, rfl⟩ := h.surjective F
    exact (hq _ z).trans (hp' z)
  · exact orbitClosure_inter_nonempty hμ fun z hz ↦ (hq p ⟨z, hz⟩).symm.trans
      ((DFunLike.congr_fun hp _).trans (hq p' ⟨z, hz⟩))
  · refine AlgHom.ext fun F ↦ ?_
    obtain ⟨z, rfl⟩ := h.surjective F
    rw [hq, hq, ← evalPair_eq_of_mem_orbitClosure hs ((hS _).1 z.2),
      ← evalPair_eq_of_mem_orbitClosure hs' ((hS _).1 z.2)]
  · obtain ⟨z, rfl⟩ := h.surjective F
    exact ⟨z, (hS _).1 z.2, fun p ↦ hq p z⟩
  · exact ⟨π ⟨f, (hS f).2 hf⟩, fun p ↦ hq p _, fun F hF ↦ huniq F _ hF⟩
  · rw [huniq F ⟨f, (hS f).2 hf⟩ hF, huniq F' ⟨f', (hS f').2 hf'⟩ hF']
    obtain ⟨r, hr, hr'⟩ := hbr ⟨f, (hS f).2 hf⟩ ⟨f', (hS f').2 hf'⟩ ((hS f).2 hf) ((hS f').2 hf')
    rw [← hr', hq, hr]
  · refine AlgHom.ext fun F ↦ ?_
    obtain ⟨z, rfl⟩ := h.surjective F
    obtain ⟨r, hr, hr'⟩ := hal i g z
    rw [hq, hp, AlgHom.comp_apply, ← hr', hq, hr, evalPair_comp_left]
  · refine AlgHom.ext fun F ↦ ?_
    obtain ⟨z, rfl⟩ := h.surjective F
    obtain ⟨r, hr, hr'⟩ := har m g z
    rw [hq, hp, AlgHom.comp_apply, ← hr', hq, hr, evalPair_comp_right]
  · obtain ⟨r, hr, hr'⟩ := hml i ξ
    rw [← hr', hq, hr, evalPair_tmul, map_one, mul_one]
  · obtain ⟨r, hr, hr'⟩ := hmr m ξ
    rw [← hr', hq, hr, evalPair_tmul, map_one, one_mul]

omit [Finite κ] [∀ k, Algebra.Smooth ℂ (b k).functions] in
/-- The functions on the symplectic quotient of the zero set are those fixed by the middle groups,
restricted to the zero locus. -/
theorem IsSymplecticQuotient.exists_isSubquotient {q : momentZeros X Y → (Z.carrier →ₐ[ℂ] ℂ)}
    (h : IsSymplecticQuotient q) : ∃ π : invariantsModulo X Y ⊥ →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X Y) Z (momentIdeal X Y).radical (invariantsModulo X Y ⊥) π := by
  have hS (z : X.carrier ⊗[ℂ] Y.carrier) := mem_invariantsModulo_bot (X := X) (Y := Y) (z := z)
  have hinj : ∀ F F', (∀ p, q p F = q p F') → F = F' := fun F F' hF ↦ by
    obtain ⟨f, hf, hfF⟩ := h.exists_invariant F
    exact (h.existsUnique f hf).unique hfF fun p ↦ (hF p).symm.trans (hfF p)
  let Φ : Z.carrier →ₐ[ℂ] momentZeros X Y → ℂ := AlgHom.pi q
  have hΦ : Function.Injective Φ := fun F F' hF ↦ hinj F F' (congrFun hF)
  let π : invariantsModulo X Y ⊥ →ₐ[ℂ] Z.carrier := (AlgEquiv.ofInjective Φ hΦ).symm.toAlgHom.comp
    ((AlgHom.pi fun p : momentZeros X Y ↦ (evalPair p.1).comp
      (invariantsModulo X Y ⊥).val).codRestrict Φ.range fun z ↦
        (h.existsUnique z ((hS _).1 z.2)).exists.imp fun F hF ↦ funext hF)
  have hπ : ∀ p z, q p (π z) = evalPair p.1 z.1 := fun p z ↦
    congrFun (congrArg Subtype.val ((AlgEquiv.ofInjective Φ hΦ).apply_symm_apply _)) p
  refine ⟨π, isSubquotient_outer_iff.2 ⟨fun F ↦ ?_, fun z ↦ ?_, fun z w _ _ ↦ ?_, fun i g z ↦ ?_,
    fun m g z ↦ ?_, fun i ξ ↦ ?_, fun m ξ ↦ ?_⟩⟩
  · obtain ⟨f, hf, hfF⟩ := h.exists_invariant F
    exact ⟨⟨f, (hS f).2 hf⟩, (hS f).2 hf, hinj _ _ fun p ↦ (hπ p _).trans (hfF p).symm⟩
  · refine ⟨fun hz ↦ mem_radical_momentIdeal fun p hp ↦ ?_, fun hz ↦ hinj _ _ fun p ↦ ?_⟩
    · rw [← hπ ⟨p, hp⟩, hz, map_zero]
    · rw [hπ, evalPair_eq_zero_of_mem_radical p.2 hz, map_zero]
  · refine ⟨⟨_, (hS _).2 fun k g ↦ diagonalAct_bracket ((hS _).1 z.2 k g) ((hS _).1 w.2 k g)⟩, rfl,
      hinj _ _ fun p ↦ ?_⟩
    rw [hπ, h.bracket z w _ _ ((hS _).1 z.2) ((hS _).1 w.2) (hπ · z) (hπ · w)]
  · have hp (p : momentZeros X Y) : (p.1.1.comp ((X.action (.inl i)).act g), p.1.2) ∈
        momentZeros X Y := fun k ξ ↦
      (congrArg (p.1.1 · + p.1.2 ((Y.action (.inl k)).comoment ξ))
        (X.act_comoment (.inl i) (.inr k) Sum.inl_ne_inr g ξ)).trans (p.2 k ξ)
    refine ⟨⟨_, map_left_mem_invariantsModulo i g z.2⟩, rfl, hinj _ _ fun p ↦ ?_⟩
    exact (hπ p _).trans ((evalPair_comp_left p.1 _ z.1).symm.trans ((hπ ⟨_, hp p⟩ z).symm.trans
      (DFunLike.congr_fun (h.act_left i g p ⟨_, hp p⟩ rfl) (π z))))
  · have hp (p : momentZeros X Y) : (p.1.1, p.1.2.comp ((Y.action (.inr m)).act g)) ∈
        momentZeros X Y := fun k ξ ↦
      (congrArg (p.1.1 ((X.action (.inr k)).comoment ξ) + p.1.2 ·)
        (Y.act_comoment (.inr m) (.inl k) Sum.inr_ne_inl g ξ)).trans (p.2 k ξ)
    refine ⟨⟨_, map_right_mem_invariantsModulo m g z.2⟩, rfl, hinj _ _ fun p ↦ ?_⟩
    exact (hπ p _).trans ((evalPair_comp_right p.1 _ z.1).symm.trans ((hπ ⟨_, hp p⟩ z).symm.trans
      (DFunLike.congr_fun (h.act_right m g p ⟨_, hp p⟩ rfl) (π z))))
  · refine ⟨⟨(X.action (.inl i)).comoment ξ ⊗ₜ[ℂ] (1 : Y.carrier), (hS _).2 fun k g ↦
      congrArg₂ (· ⊗ₜ[ℂ] ·) (X.act_comoment (.inr k) (.inl i) Sum.inr_ne_inl g ξ)
        (map_one ((Y.action (.inl k)).act g))⟩, rfl, hinj _ _ fun p ↦ ?_⟩
    rw [hπ, evalPair_tmul, map_one, mul_one]
    exact (h.comoment_left i ξ p).symm
  · refine ⟨⟨(1 : X.carrier) ⊗ₜ[ℂ] (Y.action (.inr m)).comoment ξ, (hS _).2 fun k g ↦
      congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one ((X.action (.inr k)).act g))
        (Y.act_comoment (.inl k) (.inr m) Sum.inl_ne_inr g ξ)⟩, rfl, hinj _ _ fun p ↦ ?_⟩
    rw [hπ, evalPair_tmul, map_one, one_mul]
    exact (h.comoment_right m ξ p).symm

end FiniteType

end FurtherNotions.Hamiltonian

namespace HamiltonianAlgebra

open FurtherNotions.Hamiltonian

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {X : HamiltonianAlgebra (Sum.elim a b)}
  {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}

/-- **The composite is the symplectic quotient of the zero set of the moment map.**  For affine
Hamiltonian varieties `X` and `Y` and finitely many reductive middle groups, `Z` is the composite
through the reduced zero locus exactly when it is the quotient of the pairs `(x, y)` with
`μ_X(x) + μ_Y(y) = 0` by these groups. -/
theorem isReducedComposite_iff_exists_isSymplecticQuotient [Finite κ]
    (hb : ∀ k, HopfAlgebra.IsReductive ℂ (b k).functions) [Algebra.FiniteType ℂ X.carrier]
    [Algebra.FiniteType ℂ Y.carrier] : IsReducedComposite X Y Z ↔
      ∃ q : momentZeros X Y → (Z.carrier →ₐ[ℂ] ℂ), IsSymplecticQuotient q := by
  have (k : κ) : Algebra.Smooth ℂ (b k).functions := (hb k).1
  have (k : κ) : Nontrivial (b k).functions :=
    (Bialgebra.counitAlgHom ℂ (b k).functions).toRingHom.domain_nontrivial
  choose μ hμ using fun k ↦ RightComodule.exists_isNormalizedIntegral (hb k).hasStableComplements
  exact (isReducedComposite_iff_fixed hμ fun _ ↦ mem_invariantsModulo_bot).trans
    ⟨fun ⟨_, h⟩ ↦ h.exists_isSymplecticQuotient hμ, fun ⟨_, h⟩ ↦ h.exists_isSubquotient⟩

end HamiltonianAlgebra
