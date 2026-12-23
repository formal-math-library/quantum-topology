import Canon.Lemmas.LieSuper.Ladder.PlaneTable
import Canon.Published2.LieSuper.TripleSystem

/-!
# The structure constants of the Lie superalgebra of an orthogonal triple system

The proofs compute in the Lie superalgebras `F(4)` and `G(3)` with a table of structure constants,
`LieSuperalgebraB.PlaneTable.blkTable`. It gives the brackets of the official Lie superalgebra
`Published2.LieSuper.ofTripleSystem` of an orthogonal triple system.

## Main definitions

* `Published2.Links.LieSuper.planeVec`: the vectors `e`, `f`, `h` of `sl(2)`, those of a family in
  the Lie algebra and the tensor products of the basis of the plane with a family in the module.

## Main results

* `Published2.Links.LieSuper.bracket_planeVec`: the table gives the brackets of these vectors.
-/

open LieAlgebra.SpecialLinear LieSuperalgebraB LieSuperalgebraB.PlaneTable
open LieSuperalgebraB.LadderTable

namespace Published2.Links.LieSuper

variable {F K V : Type*} [Field F] [LieRing K] [LieAlgebra F K] [AddCommGroup V] [Module F V]
  {a d : ℕ}

variable (F K V) in
/-- Pairs of elements of `V` as elements of the tensor product of the plane with `V`. -/
def planeArrow : ((sl (Fin 2) F × K) × (V × V)) ≃ₗ[F] ((sl (Fin 2) F × K) × (Fin 2 → V)) :=
  (LinearEquiv.refl F _).prodCongr (LinearEquiv.finTwoArrow F V).symm

/-- The vectors that the table of the proofs refers to: `e`, `f`, `h` in `sl(2)`, the family `bK` in
the Lie algebra `K`, and the products of the two basis vectors of the plane with the family `bV` in
the module `V`. -/
def planeVec (bK : Fin a → K) (bV : Fin d → V) (p : Blk) : (sl (Fin 2) F × K) × (Fin 2 → V) :=
  planeArrow F K V (blkVec bK bV p)

attribute [local instance] LieRing.ofAssociativeRing

variable [LieRingModule K V] [LieModule F K V] {b : LinearMap.BilinForm F V} {φ : V →ₗ[F] V →ₗ[F] K}
  (symmetric : ∀ x y, b x y = b y x)
  (invariant : ∀ (X : K) (x y : V), b ⁅X, x⁆ y + b x ⁅X, y⁆ = 0)
  (alternating : ∀ x y, φ x y = -φ y x)
  (equivariant : ∀ (X : K) (x y : V), ⁅X, φ x y⁆ = φ ⁅X, x⁆ y + φ x ⁅X, y⁆)
  (triple : ∀ x y z : V, ⁅φ x y, z⁆ + ⁅φ x z, y⁆ = b x y • z + b x z • y - (2 * b y z) • x)

/-- The bracket of the official Lie superalgebra on pairs of elements of `V`. -/
theorem bracket_planeArrow (x y : (sl (Fin 2) F × K) × (V × V)) :
    (Published2.LieSuper.ofTripleSystem b φ symmetric invariant alternating equivariant
      triple).bracket (planeArrow F K V x) (planeArrow F K V y) =
      planeArrow F K V (⁅x.1, y.1⁆ + planePair (-b) φ 1 x.2 y.2,
        planeAct (LieModule.toEnd F K V : K →ₗ[F] Module.End F V) x.1 y.2 -
          planeAct (LieModule.toEnd F K V : K →ₗ[F] Module.End F V) y.1 x.2) := by
  obtain ⟨⟨A, X⟩, S⟩ := x
  obtain ⟨⟨A', X'⟩, T⟩ := y
  refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (funext fun i => by fin_cases i <;> rfl)
  refine congrArg (⁅A, A'⁆.1 + ·) (?_ : !![b S.1 T.2 + b S.2 T.1, -2 * b S.1 T.1;
    2 * b S.2 T.2, -(b S.1 T.2 + b S.2 T.1)] =
      (1 : F) • (planeMoment (-b) S T : Matrix (Fin 2) (Fin 2) F))
  rw [one_smul, planeMoment_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

variable (bK : Fin a → K) (bV : Fin d → V) (cK R Ph : ℕ → ℕ → List (ℕ × ℤ)) (c₀ : ℤ)

/-- **The table of the proofs gives the brackets of the official Lie superalgebra** of an orthogonal
triple system, when the tables `cK`, `R`, `Ph` give the brackets in `K`, the action of `K` on `V`
and the map `φ`, and the family in `V` is orthogonal with square lengths `-c₀`. -/
theorem bracket_planeVec (hcK : ∀ k l : Fin a, ⁅bK k, bK l⁆ = comb (extend bK) (cK k l))
    (hR : ∀ (k : Fin a) (m : Fin d), ⁅bK k, bV m⁆ = comb (extend bV) (R k m))
    (hPh : ∀ m m' : Fin d, φ (bV m) (bV m') = comb (extend bK) (Ph m m'))
    (hb : ∀ m m' : Fin d, b (bV m) (bV m') = if m = m' then -(c₀ : F) else 0)
    (p q : Blk) (hp : valid a d p = true) (hq : valid a d q = true) :
    (Published2.LieSuper.ofTripleSystem b φ symmetric invariant alternating equivariant
      triple).bracket (planeVec bK bV p) (planeVec bK bV q) =
      comb (planeVec bK bV) (blkTable cK R Ph c₀ p q) := by
  refine (bracket_planeArrow symmetric invariant alternating equivariant triple _ _).trans
    ((congrArg (planeArrow F K V) ?_).trans
      (map_comb (planeArrow F K V).toLinearMap.toAddMonoidHom (blkVec bK bV) _))
  have hV : ∀ {m : ℕ} (hm : m < d), extend bV m = bV ⟨m, hm⟩ := fun hm => extend_val bV ⟨_, hm⟩
  have hK : ∀ {k : ℕ} (hk : k < a), extend bK k = bK ⟨k, hk⟩ := fun hk => extend_val bK ⟨_, hk⟩
  have hB : ∀ {m m' : ℕ} (hm : m < d) (hm' : m' < d),
      b (bV ⟨m, hm⟩) (bV ⟨m', hm'⟩) = if m = m' then -(c₀ : F) else 0 := fun hm hm' => by
    simpa using hb ⟨_, hm⟩ ⟨_, hm'⟩
  cases p with
  | sl i =>
    have hi : i < 3 := by simpa [valid] using hp
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      simp only [blkTable, comb_emb_sl, ← slVec_lie F i j hi hj]
      simp [blkVec]
    | alg l => simp [blkTable, blkVec]
    | up m =>
      interval_cases i <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
    | dn m =>
      interval_cases i <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
  | alg k =>
    have hk : k < a := by simpa [valid] using hp
    cases q with
    | sl j => simp [blkTable, blkVec]
    | alg l =>
      have hl : l < a := by simpa [valid] using hq
      simp only [blkTable, comb_emb_alg, ← hcK ⟨k, hk⟩ ⟨l, hl⟩]
      simp [blkVec, hK hk, hK hl]
    | up m =>
      have hm : m < d := by simpa [valid] using hq
      simp only [blkTable, comb_emb_up, ← hR ⟨k, hk⟩ ⟨m, hm⟩]
      simp [blkVec, hK hk, hV hm, planeAct_apply]
    | dn m =>
      have hm : m < d := by simpa [valid] using hq
      simp only [blkTable, comb_emb_dn, ← hR ⟨k, hk⟩ ⟨m, hm⟩]
      simp [blkVec, hK hk, hV hm, planeAct_apply]
  | up m =>
    have hm : m < d := by simpa [valid] using hp
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases j <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
    | alg l =>
      have hl : l < a := by simpa [valid] using hq
      simp only [blkTable, comb_negl, comb_emb_up, ← hR ⟨l, hl⟩ ⟨m, hm⟩]
      simp [blkVec, hK hl, hV hm, planeAct_apply]
    | up m' =>
      have hm' : m' < d := by simpa [valid] using hq
      simp only [blkTable, blkVec, hV hm, hV hm', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, LinearMap.neg_apply, hB hm hm', one_smul]
      by_cases h : m = m'
      · simp [h, blkVec, ← Int.cast_smul_eq_zsmul F]
      · simp [h]
    | dn m' =>
      have hm' : m' < d := by simpa [valid] using hq
      simp only [blkTable, blkVec, hV hm, hV hm', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, LinearMap.neg_apply, hB hm hm', one_smul, comb_append, comb_emb_alg,
        ← hPh ⟨m, hm⟩ ⟨m', hm'⟩]
      by_cases h : m = m'
      · simp [h, blkVec, ← Int.cast_smul_eq_zsmul F]
      · simp [h]
  | dn m =>
    have hm : m < d := by simpa [valid] using hp
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases j <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
    | alg l =>
      have hl : l < a := by simpa [valid] using hq
      simp only [blkTable, comb_negl, comb_emb_dn, ← hR ⟨l, hl⟩ ⟨m, hm⟩]
      simp [blkVec, hK hl, hV hm, planeAct_apply]
    | up m' =>
      have hm' : m' < d := by simpa [valid] using hq
      simp only [blkTable, blkVec, hV hm, hV hm', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, LinearMap.neg_apply, hB hm hm', one_smul, comb_append, comb_negl,
        comb_emb_alg, ← hPh ⟨m, hm⟩ ⟨m', hm'⟩]
      by_cases h : m = m'
      · simp [h, blkVec, ← Int.cast_smul_eq_zsmul F]
      · simp [h]
    | dn m' =>
      have hm' : m' < d := by simpa [valid] using hq
      simp only [blkTable, blkVec, hV hm, hV hm', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, LinearMap.neg_apply, hB hm hm', one_smul]
      by_cases h : m = m'
      · simp [h, blkVec, ← Int.cast_smul_eq_zsmul F]
      · simp [h]

end Published2.Links.LieSuper
