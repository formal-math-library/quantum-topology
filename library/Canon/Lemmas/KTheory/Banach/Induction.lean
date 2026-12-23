/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.IdempotentOps

/-!
# The induction isomorphism of equivariant `K_0`

Let `φ : H → G` be a homomorphism of groups and `f : R → S` an equivariant map of augmented
algebras with the following property of an induced algebra: each intertwiner over `S` of
augmentation zero between restricted representations is the image of exactly one intertwiner
over `R` of augmentation zero between the representations of `G`.  If every representation of
`H` is a summand of a restricted one, then `f` gives an isomorphism of the kernels of the
augmentations, the equivariant `K_0` of the algebras without unit.

For the sections over `G ×_H Y` and their restrictions to `Y` this is the isomorphism
`K_G(G ×_H Y) ≅ K_H(Y)`.

## Main results

* `KTheory.IsInducedMap`: the property of an induced algebra.
* `KTheory.IsInducedMap.k0_bijective`: the homomorphism of the kernels is bijective.
-/

open Matrix

namespace KTheory

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  (σ : G →* (R →ₐ[ℂ] R)) (σ' : H →* (S →ₐ[ℂ] S)) (φ : H →* G) (f : R →ₐ[ℂ] S)
  (εR : R →ₐ[ℂ] ℂ) (εS : S →ₐ[ℂ] ℂ)

/-- An equivariant map of augmented algebras is induced along `φ` when it respects the
augmentations and gives bijections of the intertwiners of augmentation zero, from those between
representations of `G` to those between the restricted representations. -/
structure IsInducedMap : Prop where
  /-- The map is equivariant along `φ`. -/
  equivariant : ∀ h r, f (σ (φ h) r) = σ' h (f r)
  /-- The map respects the augmentations. -/
  augmentation_comp : ∀ r, εS (f r) = εR r
  /-- The augmentation of the source is invariant. -/
  augmentation_source : ∀ g r, εR (σ g r) = εR r
  /-- The augmentation of the target is invariant. -/
  augmentation_target : ∀ h s, εS (σ' h s) = εS s
  /-- An intertwiner of augmentation zero over the target has exactly one preimage. -/
  existsUnique_lift : ∀ (m n : ℕ) (π' : G →* Matrix (Fin m) (Fin m) ℂ)
    (π : G →* Matrix (Fin n) (Fin n) ℂ), Continuous π' → Continuous π →
      ∀ u : Matrix (Fin m) (Fin n) S, u.map εS = 0 →
        Intertwines σ' (fun h => π' (φ h)) (fun h => π (φ h)) u →
          ∃! U : Matrix (Fin m) (Fin n) R, U.map εR = 0 ∧ Intertwines σ π' π U ∧ U.map f = u

variable {σ σ' φ f εR εS}

omit [TopologicalSpace G] in
/-- For the trivial action on `ℂ` the intertwiners are the complex matrices that intertwine. -/
theorem intertwines_trivial_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {π : G → Matrix κ κ ℂ}
    {ρ : G → Matrix ι ι ℂ} {u : Matrix κ ι ℂ} :
    Intertwines (1 : G →* (ℂ →ₐ[ℂ] ℂ)) π ρ u ↔ ∀ g, π g * u = u * ρ g := by
  have h : ∀ g, u.map ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = u := fun g => by ext i j; simp
  simp only [Intertwines, h, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]

omit [TopologicalSpace G] [TopologicalSpace H] in
/-- The scalars map equivariantly into an algebra with an action. -/
theorem ofId_equivariant (h : H) (z : ℂ) :
    Algebra.ofId ℂ S ((1 : H →* (ℂ →ₐ[ℂ] ℂ)) h z) = σ' h (Algebra.ofId ℂ S z) := by
  simp [Algebra.ofId_apply]

omit [TopologicalSpace H] in
/-- The equivariance of an invariant augmentation towards the trivial action. -/
theorem IsInducedMap.augmentation_source_one (hind : IsInducedMap σ σ' φ f εR εS) (g : G)
    (r : R) : εR (σ g r) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (εR r) := by
  simp [hind.augmentation_source]

omit [TopologicalSpace H] in
/-- The equivariance of an invariant augmentation towards the trivial action. -/
theorem IsInducedMap.augmentation_target_one (hind : IsInducedMap σ σ' φ f εR εS) (h : H)
    (s : S) : εS (σ' h s) = (1 : H →* (ℂ →ₐ[ℂ] ℂ)) h (εS s) := by
  simp [hind.augmentation_target]

namespace IsInducedMap

variable (hind : IsInducedMap σ σ' φ f εR εS)
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {π : G →* Matrix κ κ ℂ} {ρ : G →* Matrix ι ι ℂ}

include hind in
omit [TopologicalSpace H] in
/-- An intertwiner over the target with augmentation an intertwiner `C` has exactly one
preimage with augmentation `C`. -/
theorem existsUnique_lift_scalar (hπ : Continuous π) (hρ : Continuous ρ) {C : Matrix κ ι ℂ}
    (hC : ∀ g, π g * C = C * ρ g) {u : Matrix κ ι S} (hu : u.map εS = C)
    (hequ : Intertwines σ' (fun h => π (φ h)) (fun h => ρ (φ h)) u) :
    ∃! U : Matrix κ ι R, U.map εR = C ∧ Intertwines σ π ρ U ∧ U.map f = u := by
  let a := (Fintype.equivFin κ).symm
  let b := (Fintype.equivFin ι).symm
  let π₀ : G →* Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) ℂ :=
    { toFun := fun g => (π g).submatrix a a
      map_one' := by simp [map_one]
      map_mul' := fun g h => by rw [map_mul, submatrix_mul_equiv] }
  let ρ₀ : G →* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    { toFun := fun g => (ρ g).submatrix b b
      map_one' := by simp [map_one]
      map_mul' := fun g h => by rw [map_mul, submatrix_mul_equiv] }
  set C' : Matrix κ ι R := C.map (algebraMap ℂ R) with hC'
  have hCf : C'.map f = C.map (algebraMap ℂ S) := by
    ext i j
    simp [hC']
  have hCε : C'.map εR = C := by
    ext i j
    simp [hC']
  have hCS : (C.map (algebraMap ℂ S)).map εS = C := by
    ext i j
    simp
  have hw : Intertwines σ' (fun h => π (φ h)) (fun h => ρ (φ h))
      (u - C.map (algebraMap ℂ S)) := fun h => by
    have h1 := hequ h
    have h2 : Intertwines σ' (fun h => π (φ h)) (fun h => ρ (φ h)) (C.map (algebraMap ℂ S)) :=
      intertwines_map_algebraMap fun h => hC (φ h)
    rw [Matrix.map_sub _ (map_sub (σ' h)), Matrix.mul_sub, Matrix.sub_mul, h1, h2 h]
  obtain ⟨U₀, ⟨h₁, h₂, h₃⟩, huniq⟩ := hind.existsUnique_lift _ _ π₀ ρ₀
    (continuous_matrix fun i j => hπ.matrix_elem (a i) (a j))
    (continuous_matrix fun i j => hρ.matrix_elem (b i) (b j))
    ((u - C.map (algebraMap ℂ S)).submatrix a b)
    (by rw [← submatrix_map, Matrix.map_sub _ (map_sub εS), hu, hCS, sub_self, submatrix_zero]
        rfl)
    (fun h => by
      show ((π (φ h)).submatrix a a).map _ * _ = _ * ((ρ (φ h)).submatrix b b).map _
      rw [← submatrix_map, ← submatrix_map, ← submatrix_map, submatrix_mul_equiv,
        submatrix_mul_equiv, hw h])
  have hback : ∀ V : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card ι)) R,
      Intertwines σ π₀ ρ₀ V → Intertwines σ π ρ (V.submatrix a.symm b.symm) := by
    intro V hV g
    have h : ((π₀ g).map (algebraMap ℂ R) * V.map (σ g)).submatrix a.symm b.symm =
        (V * (ρ₀ g).map (algebraMap ℂ R)).submatrix a.symm b.symm := by rw [hV g]
    rw [← submatrix_mul_equiv _ _ a.symm a.symm b.symm,
      ← submatrix_mul_equiv _ _ a.symm b.symm b.symm] at h
    simp [π₀, ρ₀, ← submatrix_map, submatrix_submatrix, Function.comp_def] at h
    exact h
  refine ⟨U₀.submatrix a.symm b.symm + C', ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.map_add _ (map_add εR), ← submatrix_map, h₁, hCε, submatrix_zero]
    exact zero_add _
  · exact (hback _ h₂).add (intertwines_map_algebraMap hC)
  · rw [Matrix.map_add _ (map_add f), ← submatrix_map, h₃, hCf]
    simp [submatrix_submatrix]
  · rintro V ⟨hV₁, hV₂, hV₃⟩
    have hmem : Intertwines σ π₀ ρ₀ ((V - C').submatrix a b) := fun g => by
      show ((π g).submatrix a a).map _ * _ = _ * ((ρ g).submatrix b b).map _
      rw [← submatrix_map, ← submatrix_map, ← submatrix_map, submatrix_mul_equiv,
        submatrix_mul_equiv, Matrix.map_sub _ (map_sub (σ g)), Matrix.mul_sub, Matrix.sub_mul,
        hV₂ g, intertwines_map_algebraMap (σ := σ) hC g]
    have h := huniq ((V - C').submatrix a b) ⟨by
      rw [← submatrix_map, Matrix.map_sub _ (map_sub εR), hV₁, hCε, sub_self, submatrix_zero]
      rfl, hmem, by
      rw [← submatrix_map, Matrix.map_sub _ (map_sub f), hV₃, hCf]⟩
    rw [← h]
    simp [submatrix_submatrix]

include hind in
omit [TopologicalSpace H] in
/-- Intertwiners over the source with the same augmentation and the same image are equal. -/
theorem lift_unique (hπ : Continuous π) (hρ : Continuous ρ) {U V : Matrix κ ι R}
    (hC : ∀ g, π g * U.map εR = U.map εR * ρ g) (hU : Intertwines σ π ρ U)
    (hV : Intertwines σ π ρ V) (hε : U.map εR = V.map εR) (hf : U.map f = V.map f) : U = V := by
  have hu : (U.map f).map εS = U.map εR := by
    ext i j
    simp [hind.augmentation_comp]
  exact (hind.existsUnique_lift_scalar hπ hρ hC hu (hU.map_restrict hind.equivariant)).unique
    ⟨rfl, hU, rfl⟩ ⟨hε.symm, hV, hf.symm⟩

include hind in
omit [TopologicalSpace H] in
/-- An idempotent over the source is equivalent to a free module as soon as its image and its
augmentation are. -/
theorem idemEquiv_one (hπ : Continuous π) (hρ : Continuous ρ) {E : Matrix ι ι R}
    (hEq : Intertwines σ ρ ρ E)
    (hS : IdemEquiv σ' (fun h => ρ (φ h)) (E.map f) (fun h => π (φ h)) 1)
    (hε : IdemEquiv (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ (E.map εR) π (1 : Matrix κ κ ℂ)) :
    IdemEquiv σ ρ E π 1 := by
  obtain ⟨u, v, hvu, huv, hu, hv⟩ := hS
  obtain ⟨a, b, hba, hab, ha, hb⟩ := hε
  have ha' : ∀ g, π g * a = a * ρ g := intertwines_trivial_iff.1 ha
  have hb' : ∀ g, ρ g * b = b * π g := intertwines_trivial_iff.1 hb
  set u₀ := u.map εS with hu₀
  set v₀ := v.map εS with hv₀
  have hvu₀ : v₀ * u₀ = E.map εR := by
    rw [hu₀, hv₀, ← Matrix.map_mul, hvu]
    ext i j
    simp [hind.augmentation_comp]
  have huv₀ : u₀ * v₀ = 1 := by
    rw [hu₀, hv₀, ← Matrix.map_mul, huv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hscal : ∀ {μ ν : Type _} (M : Matrix μ ν ℂ), (M.map (algebraMap ℂ S)).map εS = M := by
    intro μ ν M
    ext i j
    simp
  have hεu : Intertwines (1 : H →* (ℂ →ₐ[ℂ] ℂ)) (fun h => π (φ h)) (fun h => ρ (φ h)) u₀ :=
    hu.map_restrict (φ := MonoidHom.id H) hind.augmentation_target_one
  have hεv : Intertwines (1 : H →* (ℂ →ₐ[ℂ] ℂ)) (fun h => ρ (φ h)) (fun h => π (φ h)) v₀ :=
    hv.map_restrict (φ := MonoidHom.id H) hind.augmentation_target_one
  have hp : ∀ h, π (φ h) * (a * v₀) = a * v₀ * π (φ h) := fun h => by
    have := intertwines_trivial_iff.1 hεv h
    rw [← Matrix.mul_assoc, ha', Matrix.mul_assoc, this, Matrix.mul_assoc]
  have hp' : ∀ h, π (φ h) * (u₀ * b) = u₀ * b * π (φ h) := fun h => by
    have := intertwines_trivial_iff.1 hεu h
    rw [← Matrix.mul_assoc, this, Matrix.mul_assoc, hb', Matrix.mul_assoc]
  set p := (a * v₀).map (algebraMap ℂ S) with hpdef
  set p' := (u₀ * b).map (algebraMap ℂ S) with hp'def
  have hu' : Intertwines σ' (fun h => π (φ h)) (fun h => ρ (φ h)) (p * u) :=
    (intertwines_map_algebraMap hp).mul hu
  have hv' : Intertwines σ' (fun h => ρ (φ h)) (fun h => π (φ h)) (v * p') :=
    hv.mul (intertwines_map_algebraMap hp')
  have hεu' : (p * u).map εS = a := by
    rw [Matrix.map_mul, hpdef, hscal, ← hu₀, Matrix.mul_assoc, hvu₀, ← hba, ← Matrix.mul_assoc,
      hab, Matrix.one_mul]
  have hεv' : (v * p').map εS = b := by
    rw [Matrix.map_mul, hp'def, hscal, ← hv₀, ← Matrix.mul_assoc, hvu₀, ← hba, Matrix.mul_assoc,
      hab, Matrix.mul_one]
  have huv' : p * u * (v * p') = 1 := by
    rw [Matrix.mul_assoc p, ← Matrix.mul_assoc u, huv, Matrix.one_mul, hpdef, hp'def,
      ← Matrix.map_mul, Matrix.mul_assoc a, ← Matrix.mul_assoc v₀, hvu₀, ← hba, Matrix.mul_assoc b,
      hab, Matrix.mul_one, hab, Matrix.map_one _ (map_zero _) (map_one _)]
  have hvu' : v * p' * (p * u) = E.map f := by
    rw [Matrix.mul_assoc v, ← Matrix.mul_assoc p', hpdef, hp'def, ← Matrix.map_mul,
      Matrix.mul_assoc u₀, ← Matrix.mul_assoc b, hba, ← hvu₀, ← Matrix.mul_assoc u₀,
      ← Matrix.mul_assoc u₀, huv₀, Matrix.one_mul, huv₀, Matrix.map_one _ (map_zero _)
      (map_one _), Matrix.one_mul, hvu]
  obtain ⟨U, ⟨hU₁, hU₂, hU₃⟩, -⟩ := hind.existsUnique_lift_scalar hπ hρ ha' hεu' hu'
  obtain ⟨V, ⟨hV₁, hV₂, hV₃⟩, -⟩ := hind.existsUnique_lift_scalar hρ hπ hb' hεv' hv'
  refine ⟨U, V, hind.lift_unique hρ hρ (fun g => ?_) (hV₂.mul hU₂) hEq ?_ ?_,
    hind.lift_unique hπ hπ (fun g => ?_) (hU₂.mul hV₂) intertwines_one ?_ ?_, hU₂, hV₂⟩
  · rw [Matrix.map_mul, hV₁, hU₁, ← Matrix.mul_assoc, hb', Matrix.mul_assoc, ha',
      Matrix.mul_assoc]
  · rw [Matrix.map_mul, hV₁, hU₁, hba]
  · rw [Matrix.map_mul, hV₃, hU₃, hvu']
  · rw [Matrix.map_mul, hV₁, hU₁, hab, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.map_mul, hV₁, hU₁, hab, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, hV₃, hU₃, huv', Matrix.map_one _ (map_zero _) (map_one _)]

end IsInducedMap

/-- The hypothesis that every continuous matrix representation of `H` is a direct summand of
the restriction along `φ` of one of `G`. -/
def HasRestrictedSummands (φ : H →* G) : Prop :=
  ∀ (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ →
    ∃ (m : ℕ) (π : G →* Matrix (Fin m) (Fin m) ℂ) (i : Matrix (Fin m) (Fin n) ℂ)
      (q : Matrix (Fin n) (Fin m) ℂ), Continuous π ∧ q * i = 1 ∧
        (∀ h, π (φ h) * i = i * ρ h) ∧ ∀ h, ρ h * q = q * π (φ h)

/-- Representations are summands of themselves. -/
theorem hasRestrictedSummands_id : HasRestrictedSummands (MonoidHom.id G) := fun n ρ hρ =>
  ⟨n, ρ, 1, 1, hρ, one_mul _, fun h => by simp, fun h => by simp⟩

namespace IsInducedMap

/-- The homomorphism of equivariant `K_0` of an induced map takes the classes of rank zero to
classes of rank zero. -/
theorem restrictMap_mem (hind : IsInducedMap σ σ' φ f εR εS) (hφ : Continuous φ)
    {x : equivariantK0 σ} (hx : x ∈ (equivariantK0.map εR hind.augmentation_source_one).ker) :
    restrictMap hind.equivariant hφ x ∈
      (equivariantK0.map εS hind.augmentation_target_one).ker := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
  have key : ∀ P : EquivariantIdempotent σ,
      equivariantK0.map εS hind.augmentation_target_one
          (restrictMap hind.equivariant hφ (equivariantK0.of P)) =
        restrictMap (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (σ' := (1 : H →* (ℂ →ₐ[ℂ] ℂ)))
          (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) hφ
          (equivariantK0.map εR hind.augmentation_source_one (equivariantK0.of P)) := fun P => by
    simp only [restrictMap_of, equivariantK0.map, equivariantK0.lift_of, mapIdempotent,
      EquivariantIdempotent.map]
    congr 2
    ext i j
    simp [hind.augmentation_comp]
  rw [AddMonoidHom.mem_ker] at hx ⊢
  rw [map_sub, map_sub, key, key, ← map_sub, ← map_sub, hx, map_zero]

/-- An induced map is injective on the classes of rank zero. -/
theorem restrictMap_injective (hind : IsInducedMap σ σ' φ f εR εS) (hφ : Continuous φ)
    (hsum : HasRestrictedSummands φ) {x : equivariantK0 σ}
    (hx : x ∈ (equivariantK0.map εR hind.augmentation_source_one).ker)
    (h0 : restrictMap hind.equivariant hφ x = 0) : x = 0 := by
  obtain ⟨n, m, ρ, hρ, e, he, heq, π, hπ, rfl⟩ := exists_eq_idemClass_sub_free x
  let P : EquivariantIdempotent σ := ⟨n, ρ, hρ, e, he, heq⟩
  let Q : EquivariantIdempotent σ := ⟨m, π, hπ, 1, IsIdempotentElem.one, intertwines_one⟩
  have hP : idemClass σ ρ hρ e he heq = equivariantK0.of P := idemClass_matrix P
  have hQ : idemClass σ π hπ 1 IsIdempotentElem.one intertwines_one = equivariantK0.of Q :=
    idemClass_matrix Q
  rw [AddMonoidHom.mem_ker, hP, hQ, map_sub, sub_eq_zero, equivariantK0.map,
    equivariantK0.lift_of, equivariantK0.lift_of] at hx
  rw [hP, hQ, map_sub, sub_eq_zero, restrictMap_of, restrictMap_of] at h0
  rw [hP, hQ, sub_eq_zero]
  obtain ⟨k, τ, hτ, hS⟩ := exists_free_equivalent hsum h0
  obtain ⟨k', τ', hτ', hε⟩ := exists_free_equivalent hasRestrictedSummands_id hx
  simp only [mapIdempotent, Matrix.map_one _ (map_zero f) (map_one f), P, Q] at hS
  simp only [EquivariantIdempotent.map, Matrix.map_one _ (map_zero εR) (map_one εR), P, Q,
    MonoidHom.comp_id] at hε
  -- the image: add `τ'`
  have hS' : IdemEquiv σ' (fun h => blockRep ρ (blockRep τ τ') (φ h))
      (fromBlocks (e.map f) 0 0 1) (fun h => blockRep π (blockRep τ τ') (φ h)) 1 := by
    have he' : IsIdempotentElem (e.map f) := isIdempotentElem_map_algHom he _
    have heq' : Intertwines σ' (ρ.comp φ) (ρ.comp φ) (e.map f) :=
      heq.map_restrict (φ := φ) hind.equivariant
    have h1 := ((idemEquiv_assoc (σ := σ') (θ := τ'.comp φ) he' IsIdempotentElem.one
        IsIdempotentElem.one heq' intertwines_one intertwines_one).trans
      (isIdempotentElem_fromBlocks he'
        (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.one))
      (isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks IsIdempotentElem.one
        IsIdempotentElem.one) IsIdempotentElem.one)
      (hS.fromBlocks (IdemEquiv.refl (σ := σ') (ρ := τ'.comp φ) IsIdempotentElem.one
        intertwines_one))).trans
      (isIdempotentElem_fromBlocks he'
        (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.one))
      (isIdempotentElem_fromBlocks IsIdempotentElem.one
        (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.one))
      (idemEquiv_assoc IsIdempotentElem.one IsIdempotentElem.one IsIdempotentElem.one
        intertwines_one intertwines_one intertwines_one).symm
    simp only [fromBlocks_one] at h1
    exact h1
  -- the augmentation: add `τ` on the left of `τ'`
  have hε' : IdemEquiv (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (blockRep ρ (blockRep τ τ'))
      (fromBlocks (e.map εR) 0 0 1) (blockRep π (blockRep τ τ')) 1 := by
    have he' : IsIdempotentElem (e.map εR) := isIdempotentElem_map_algHom he _
    have heq' : Intertwines (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ ρ (e.map εR) :=
      heq.map_restrict (φ := MonoidHom.id G) hind.augmentation_source_one
    have h1 := IdemEquiv.add_complement (ψ := τ) (η := blockRep τ τ') (s' := 1) he' heq'
      IsIdempotentElem.one intertwines_one IsIdempotentElem.one intertwines_one
      IsIdempotentElem.one intertwines_one
      (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.one) hε
      (idemEquiv_swap IsIdempotentElem.one intertwines_one IsIdempotentElem.one intertwines_one)
    simp only [fromBlocks_one] at h1
    exact h1
  have hE : IdemEquiv σ (blockRep ρ (blockRep τ τ')) (fromBlocks e 0 0 1)
      (blockRep π (blockRep τ τ')) 1 := by
    refine hind.idemEquiv_one (continuous_blockRep hπ (continuous_blockRep hτ hτ'))
      (continuous_blockRep hρ (continuous_blockRep hτ hτ'))
      (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one) ?_ ?_
    · simpa only [fromBlocks_map, Matrix.map_zero _ (map_zero f),
        Matrix.map_one _ (map_zero f) (map_one f)] using hS'
    · simpa only [fromBlocks_map, Matrix.map_zero _ (map_zero εR),
        Matrix.map_one _ (map_zero εR) (map_one εR)] using hε'
  have hT := continuous_blockRep hτ hτ'
  rw [← fromBlocks_one (l := Fin m) (m := Fin k ⊕ Fin k')] at hE
  have hcl := idemClass_congr (continuous_blockRep hρ hT) (continuous_blockRep hπ hT)
    (isIdempotentElem_fromBlocks he IsIdempotentElem.one)
    (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.one)
    (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
    (intertwines_one.fromBlocks intertwines_zero intertwines_zero intertwines_one) hE
  rw [idemClass_fromBlocks hρ hT he IsIdempotentElem.one heq intertwines_one,
    idemClass_fromBlocks hπ hT IsIdempotentElem.one IsIdempotentElem.one intertwines_one
      intertwines_one] at hcl
  rw [← hP, ← hQ]
  exact add_right_cancel hcl

/-- An induced map is surjective on the classes of rank zero. -/
theorem restrictMap_surjective (hind : IsInducedMap σ σ' φ f εR εS) (hφ : Continuous φ)
    (hsum : HasRestrictedSummands φ) {y : equivariantK0 σ'}
    (hy : y ∈ (equivariantK0.map εS hind.augmentation_target_one).ker) :
    ∃ x ∈ (equivariantK0.map εR hind.augmentation_source_one).ker,
      restrictMap hind.equivariant hφ x = y := by
  obtain ⟨n, m, ρ, hρ, e, he, heq, θ, hθ, rfl⟩ := exists_eq_idemClass_sub_free y
  obtain ⟨k₂, π₂, i₂, q₂, hπ₂, hqi₂, hi₂, hq₂⟩ := hsum n ρ hρ
  obtain ⟨k₁, π₁, i₁, q₁, hπ₁, hqi₁, hi₁, hq₁⟩ := hsum m θ hθ
  obtain ⟨he₂, heq₂, heqv₂⟩ := idemEquiv_summand (σT := σ') (π := ⇑(π₂.comp φ)) hqi₂ hi₂ hq₂
    he heq
  obtain ⟨he₁, heq₁, heqv₁⟩ := idemEquiv_summand (σT := σ') (π := ⇑(π₁.comp φ)) hqi₁ hi₁ hq₁
    IsIdempotentElem.one intertwines_one
  set e₂ := i₂.map (algebraMap ℂ S) * e * q₂.map (algebraMap ℂ S) with he₂def
  set c₁ := i₁.map (algebraMap ℂ S) * (1 : Matrix (Fin m) (Fin m) S) *
    q₁.map (algebraMap ℂ S) with hc₁def
  have hπ : Continuous (blockRep π₂ π₁) := continuous_blockRep hπ₂ hπ₁
  set π := blockRep π₂ π₁ with hπdef
  set E := fromBlocks e₂ 0 0 (1 - c₁) with hEdef
  have hE : IsIdempotentElem E := isIdempotentElem_fromBlocks he₂ he₁.one_sub
  have hEq : Intertwines σ' (fun h => π (φ h)) (fun h => π (φ h)) E :=
    Intertwines.fromBlocks (ρ := π₂.comp φ) (π := π₁.comp φ) (ρ' := π₂.comp φ)
      (π' := π₁.comp φ) heq₂ intertwines_zero intertwines_zero heq₁.one_sub
  -- the class is that of `E` minus the free module of `π₁`
  have hc₁ : idemClass σ' θ hθ 1 IsIdempotentElem.one intertwines_one +
      idemClass σ' (π₁.comp φ) (hπ₁.comp hφ) (1 - c₁) he₁.one_sub heq₁.one_sub =
      idemClass σ' (π₁.comp φ) (hπ₁.comp hφ) 1 IsIdempotentElem.one intertwines_one := by
    rw [idemClass_congr hθ (hπ₁.comp hφ) IsIdempotentElem.one he₁ intertwines_one heq₁ heqv₁,
      ← idemClass_fromBlocks (ρ := π₁.comp φ) (π := π₁.comp φ) (hπ₁.comp hφ) (hπ₁.comp hφ) he₁ he₁.one_sub heq₁ heq₁.one_sub]
    exact idemClass_congr _ _ _ IsIdempotentElem.one _ intertwines_one
      (idemEquiv_add_complement he₁ heq₁)
  have hEcl : idemClass σ' (π.comp φ) (hπ.comp hφ) E hE hEq =
      idemClass σ' ρ hρ e he heq +
        idemClass σ' (π₁.comp φ) (hπ₁.comp hφ) (1 - c₁) he₁.one_sub heq₁.one_sub := by
    rw [idemClass_congr hρ (hπ₂.comp hφ) he he₂ heq heq₂ heqv₂,
      ← idemClass_fromBlocks (ρ := π₂.comp φ) (π := π₁.comp φ) (hπ₂.comp hφ) (hπ₁.comp hφ) he₂ he₁.one_sub heq₂ heq₁.one_sub]
    rfl
  have hy' : idemClass σ' ρ hρ e he heq - idemClass σ' θ hθ 1 IsIdempotentElem.one
      intertwines_one = idemClass σ' (π.comp φ) (hπ.comp hφ) E hE hEq -
        idemClass σ' (π₁.comp φ) (hπ₁.comp hφ) 1 IsIdempotentElem.one intertwines_one := by
    rw [hEcl, ← hc₁]
    abel
  rw [hy'] at hy ⊢
  -- the scalar part of `E`
  set q₀ := E.map εS with hq₀def
  have hq₀ : IsIdempotentElem q₀ := isIdempotentElem_map_algHom hE _
  have hq₀q : Intertwines (1 : H →* (ℂ →ₐ[ℂ] ℂ)) (π.comp φ) (π.comp φ) q₀ :=
    hEq.map_restrict (φ := MonoidHom.id H) hind.augmentation_target_one
  have hq₀c : ∀ h, π (φ h) * q₀ = q₀ * π (φ h) := intertwines_trivial_iff.1 hq₀q
  set q := q₀.map (algebraMap ℂ S) with hqdef
  have hq : IsIdempotentElem q := isIdempotentElem_map_algHom hq₀ (Algebra.ofId ℂ S)
  have hqq : Intertwines σ' (π.comp φ) (π.comp φ) q := intertwines_map_algebraMap hq₀c
  have hqcl : idemClass σ' (π.comp φ) (hπ.comp hφ) q hq hqq =
      idemClass σ' (π₁.comp φ) (hπ₁.comp hφ) 1 IsIdempotentElem.one intertwines_one := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, map_idemClass, map_idemClass] at hy
    have h2 := congrArg (equivariantK0.map (β := σ') (Algebra.ofId ℂ S) ofId_equivariant) hy
    rw [map_idemClass, map_idemClass] at h2
    refine (idemClass_of_eq _ _ _ _ _ ?_).trans (h2.trans (idemClass_of_eq _ _ _ _ _ ?_))
    · rfl
    · simp [Matrix.map_one _ (map_zero εS) (map_one εS), Algebra.ofId_apply]
  -- the conjugate with scalar part `1 ⊕ 0`
  set w₀ := fromBlocks q₀ (1 - q₀) (1 - q₀) q₀ with hw₀
  have hww₀ : w₀ * w₀ = 1 := by
    have h₁ : q₀ * (1 - q₀) = 0 := by rw [mul_sub, mul_one, hq₀.eq, sub_self]
    have h₂ : (1 - q₀) * q₀ = 0 := by rw [sub_mul, one_mul, hq₀.eq, sub_self]
    simp only [hw₀, fromBlocks_multiply, hq₀.eq, hq₀.one_sub.eq, h₁, h₂, add_zero,
      add_sub_cancel, sub_add_cancel, fromBlocks_one]
  have hw₀q : ∀ h, blockRep π π (φ h) * w₀ = w₀ * blockRep π π (φ h) := fun h => by
    simp [hw₀, fromBlocks_multiply, hq₀c h, mul_sub, sub_mul]
  set w := w₀.map (algebraMap ℂ S) with hwdef
  have hww : w * w = 1 := by
    rw [hwdef, ← Matrix.map_mul, hww₀, Matrix.map_one _ (map_zero _) (map_one _)]
  have hwq : Intertwines σ' (fun h => blockRep π π (φ h)) (fun h => blockRep π π (φ h)) w :=
    intertwines_map_algebraMap hw₀q
  set P := fromBlocks E 0 0 (1 - q) with hPdef
  have hP : IsIdempotentElem P := isIdempotentElem_fromBlocks hE hq.one_sub
  have hPq : Intertwines σ' (fun h => blockRep π π (φ h)) (fun h => blockRep π π (φ h)) P :=
    Intertwines.fromBlocks (ρ := π.comp φ) (π := π.comp φ) (ρ' := π.comp φ) (π' := π.comp φ)
      hEq intertwines_zero intertwines_zero hqq.one_sub
  have hP' : IsIdempotentElem (w * P * w) := by
    show w * P * w * (w * P * w) = w * P * w
    rw [show w * P * w * (w * P * w) = w * P * (w * w) * P * w by simp only [Matrix.mul_assoc],
      hww, Matrix.mul_one, Matrix.mul_assoc w P P, hP.eq]
  have hP'q := (hwq.mul hPq).mul hwq
  set C : Matrix _ _ ℂ := fromBlocks (1 : Matrix (Fin k₂ ⊕ Fin k₁) (Fin k₂ ⊕ Fin k₁) ℂ) 0 0 0
    with hCdef
  have hPε : (w * P * w).map εS = C := by
    have hqε : q.map εS = q₀ := by
      ext i j
      simp [hqdef]
    have hwε : w.map εS = w₀ := by
      ext i j
      simp [hwdef]
    simp [Matrix.map_mul, hwε, hPdef, hCdef, fromBlocks_map, Matrix.map_zero _ (map_zero εS),
      Matrix.map_sub _ (map_sub εS), Matrix.map_one _ (map_zero εS) (map_one εS), hqε, ← hq₀def,
      hw₀, fromBlocks_multiply, hq₀.eq, hq₀.one_sub.eq, mul_sub, sub_mul]
  have hC : ∀ g, blockRep π π g * C = C * blockRep π π g := fun g => by
    simp [hCdef, fromBlocks_multiply]
  have hππ := continuous_blockRep hπ hπ
  obtain ⟨X, ⟨hX₁, hX₂, hX₃⟩, -⟩ := hind.existsUnique_lift_scalar hππ hππ hC hPε hP'q
  have hX : IsIdempotentElem X := hind.lift_unique hππ hππ (fun g => by
      simp [Matrix.map_mul, hX₁, hCdef, fromBlocks_multiply]) (hX₂.mul hX₂) hX₂
    (by simp [Matrix.map_mul, hX₁, hCdef, fromBlocks_multiply])
    (by rw [Matrix.map_mul, hX₃, hP'.eq])
  refine ⟨idemClass σ (blockRep π π) hππ X hX hX₂ -
    idemClass σ π hπ 1 IsIdempotentElem.one intertwines_one, ?_, ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, map_idemClass, map_idemClass]
    refine (idemClass_of_eq _ _ _ _ _ hX₁).trans ((idemClass_congr hππ hπ
      (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.zero) IsIdempotentElem.one
      (intertwines_one.fromBlocks intertwines_zero intertwines_zero intertwines_zero)
      intertwines_one (idemEquiv_fromBlocks_zero IsIdempotentElem.one intertwines_one)).trans
      (idemClass_of_eq _ _ _ _ _ (Matrix.map_one _ (map_zero εR) (map_one εR)).symm))
  · rw [map_sub, restrictMap_idemClass, restrictMap_idemClass]
    have h₁ : idemClass σ' ((blockRep π π).comp φ) (hππ.comp hφ) (X.map f)
        (isIdempotentElem_map_algHom hX _) (hX₂.map_restrict hind.equivariant) =
        idemClass σ' (π.comp φ) (hπ.comp hφ) E hE hEq +
          idemClass σ' (π.comp φ) (hπ.comp hφ) (1 - q) hq.one_sub hqq.one_sub := by
      rw [← idemClass_fromBlocks (ρ := π.comp φ) (π := π.comp φ) (hπ.comp hφ) (hπ.comp hφ) hE hq.one_sub hEq hqq.one_sub]
      refine (idemClass_of_eq _ _ _ _ _ hX₃).trans
        (idemClass_congr (ρ := (blockRep π π).comp φ) (hππ.comp hφ) _ hP' _ hP'q _ (IdemEquiv.of_conj (w := w) (w' := w) ?_ ?_
          hww hww hP' hP'q ?_))
      · exact hwq
      · exact hwq
      · show w * (w * P * w) = P * w
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hww, Matrix.one_mul]
    have h₂ : idemClass σ' (π.comp φ) (hπ.comp hφ) q hq hqq +
        idemClass σ' (π.comp φ) (hπ.comp hφ) (1 - q) hq.one_sub hqq.one_sub =
        idemClass σ' (π.comp φ) (hπ.comp hφ) 1 IsIdempotentElem.one intertwines_one := by
      rw [← idemClass_fromBlocks (ρ := π.comp φ) (π := π.comp φ) (hπ.comp hφ) (hπ.comp hφ) hq hq.one_sub hqq hqq.one_sub]
      exact idemClass_congr _ _ _ IsIdempotentElem.one _ intertwines_one
        (idemEquiv_add_complement hq hqq)
    rw [h₁, idemClass_of_eq (ρ := π.comp φ) (hπ.comp hφ) _ IsIdempotentElem.one _ intertwines_one
      (Matrix.map_one _ (map_zero f) (map_one f)), ← h₂, hqcl]
    abel

/-- The homomorphism of an induced map between the classes of rank zero. -/
def k0Hom (hind : IsInducedMap σ σ' φ f εR εS) (hφ : Continuous φ) :
    (equivariantK0.map εR hind.augmentation_source_one).ker →+
      (equivariantK0.map εS hind.augmentation_target_one).ker :=
  ((restrictMap hind.equivariant hφ).comp (AddSubgroup.subtype _)).codRestrict _
    fun x => hind.restrictMap_mem hφ x.2

/-- An induced map gives an isomorphism of the classes of rank zero, the equivariant `K_0` of
the algebras without unit. -/
theorem k0_bijective (hind : IsInducedMap σ σ' φ f εR εS) (hφ : Continuous φ)
    (hsum : HasRestrictedSummands φ) : Function.Bijective (hind.k0Hom hφ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_, fun y => ?_⟩
  · exact hind.restrictMap_injective hφ hsum x.2 (congrArg Subtype.val hx)
  · obtain ⟨x, hx, hxy⟩ := hind.restrictMap_surjective hφ hsum y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end IsInducedMap

end KTheory
