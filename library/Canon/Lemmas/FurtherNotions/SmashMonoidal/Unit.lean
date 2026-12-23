import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.SuspensionProduct
import Canon.Lemmas.FurtherNotions.SmashMonoidal.Iterated

/-!
# Maps of smash products of orthogonal spectra

The exchange of the factors, the unit and the associativity of the smash product of orthogonal
spectra.  A map out of a smash product is determined by the elements `x ∧ y`.

## Main definitions

* `OrthogonalSpectrum.SmashMonoidal.twistIso`: the isomorphism `x ∧ y ↦ y ∧ x`.
* `OrthogonalSpectrum.SmashMonoidal.unitIso`: the isomorphism `x ∧ v ↦ σ(x, v)` from the smash
  product with the sphere.
* `OrthogonalSpectrum.SmashMonoidal.assocIso`: the isomorphism `(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`.

## Main results

* `OrthogonalSpectrum.SmashMonoidal.smash_ext`, `OrthogonalSpectrum.SmashMonoidal.smash_ext₃`,
  `OrthogonalSpectrum.SmashMonoidal.smash_ext₄`
-/

open ComplementaryLemmas ComplementaryLemmas.OrthogonalSmash CategoryTheory KTop MatrixGroupSpectrum Topology

noncomputable section

namespace OrthogonalSpectrum.SmashMonoidal

variable {X Y Z W V : OrthogonalSpectrum.{0}}

/-! ### Elements of smash products -/

/-- The element `x ∧ y`. -/
abbrev tmul {n m k : ℕ} (h : n + m = k) (x : X.X n) (y : Y.X m) : (smash X Y).X k :=
  (pairing X Y).map n m k h x y

/-- Every element of a smash product is `C · (x ∧ y)`. -/
theorem exists_eq_act_tmul {k : ℕ} (w : (smash X Y).X k) :
    ∃ (n m : ℕ) (h : n + m = k) (C : Matrix.orthogonalGroup (Fin k) ℝ) (x : X.X n) (y : Y.X m),
      w = (smash X Y).act k C (tmul h x y) := by
  induction w using Quotient.ind with | _ w => ?_
  exact ⟨_, _, w.1.2, w.2.1, (fromK w.2.2).1, (fromK w.2.2).2,
    Quotient.sound fun T _ b => by rw [eval_actWord, eval_pairWord, eval]⟩

/-- Maps out of a smash product that agree on the elements `x ∧ y` are equal. -/
theorem smash_ext {φ ψ : smash X Y ⟶ Z} (h : ∀ n m k (h : n + m = k) (x : X.X n) (y : Y.X m),
    φ.f k (tmul h x y) = ψ.f k (tmul h x y)) : φ = ψ :=
  smash_hom_ext (bimorphism_ext (funext fun n => funext fun m => funext fun k => funext fun e =>
    funext fun x => funext fun y => h n m k e x y))

/-- `(C · w) ∧ z = (C ⊕ 1) · (w ∧ z)`. -/
theorem act_tmul {n m k : ℕ} (h : n + m = k) (C : Matrix.orthogonalGroup (Fin n) ℝ) (w : X.X n)
    (z : Y.X m) : tmul h (X.act n C w) z = (smash X Y).act k (blockSum h C 1) (tmul h w z) := by
  have := (pairing X Y).map_equivariant n m k h C 1 (blockSum h C 1) rfl w z
  rwa [Y.act_one] at this

/-- `w ∧ (C · z) = (1 ⊕ C) · (w ∧ z)`. -/
theorem tmul_act {n m k : ℕ} (h : n + m = k) (C : Matrix.orthogonalGroup (Fin m) ℝ) (w : X.X n)
    (z : Y.X m) : tmul h w (Y.act m C z) = (smash X Y).act k (blockSum h 1 C) (tmul h w z) := by
  have := (pairing X Y).map_equivariant n m k h 1 C (blockSum h 1 C) rfl w z
  rwa [X.act_one] at this

/-- Maps out of `(X ∧ Y) ∧ Z` that agree on the elements `(x ∧ y) ∧ z` are equal. -/
theorem smash_ext₃ {φ ψ : smash (smash X Y) Z ⟶ W}
    (h : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) (x : X.X n) (y : Y.X m) (z : Z.X p),
      φ.f l (tmul h₂ (tmul h₁ x y) z) = ψ.f l (tmul h₂ (tmul h₁ x y) z)) : φ = ψ :=
  smash_ext fun k p l h₂ w z => by
    obtain ⟨n, m, h₁, C, x, y, rfl⟩ := exists_eq_act_tmul w
    rw [act_tmul, φ.f_act, ψ.f_act, h]

/-- Maps out of `((X ∧ Y) ∧ Z) ∧ W` that agree on the elements `((x ∧ y) ∧ z) ∧ w` are equal. -/
theorem smash_ext₄ {φ ψ : smash (smash (smash X Y) Z) W ⟶ V}
    (h : ∀ n m p q k l r (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : l + q = r) (x : X.X n) (y : Y.X m)
      (z : Z.X p) (w : W.X q), φ.f r (tmul h₃ (tmul h₂ (tmul h₁ x y) z) w) =
        ψ.f r (tmul h₃ (tmul h₂ (tmul h₁ x y) z) w)) : φ = ψ :=
  smash_ext₃ fun k p q l r h₂ h₃ w z v => by
    obtain ⟨n, m, h₁, C, x, y, rfl⟩ := exists_eq_act_tmul w
    rw [act_tmul, act_tmul, φ.f_act, ψ.f_act, h]

/-! ### Maps of smash products -/

/-- The map `x ∧ y ↦ f(x) ∧ g(y)` of smash products. -/
def smashMap (f : X ⟶ Z) (g : Y ⟶ W) : smash X Y ⟶ smash Z W :=
  desc ((pairing Z W).precomp f g) (hasConvenientLevels_smash Z W)

theorem smashMap_tmul (f : X ⟶ Z) (g : Y ⟶ W) {n m k : ℕ} (h : n + m = k) (x : X.X n) (y : Y.X m) :
    (smashMap f g).f k (tmul h x y) = tmul h (f.f n x) (g.f m y) :=
  eval_pairWord ((pairing Z W).precomp f g) h x y

variable (X Y) in
/-- The isomorphism `x ∧ y ↦ y ∧ x`, up to the order of the coordinates. -/
def twistIso : smash X Y ≅ smash Y X where
  hom := twist X Y
  inv := twist Y X
  hom_inv_id := smash_ext fun n m k h x y => by
    have h' : m + n = k := by omega
    change (twist Y X).f k ((twist X Y).f k (tmul h x y)) = tmul h x y
    rw [twist_map h h', (twist Y X).f_act, twist_map h' h, ← (smash X Y).act_mul,
      exchange_zero_mul_exchange_zero h h', (smash X Y).act_one]
  inv_hom_id := smash_ext fun n m k h x y => by
    have h' : m + n = k := by omega
    change (twist X Y).f k ((twist Y X).f k (tmul h x y)) = tmul h x y
    rw [twist_map h h', (twist X Y).f_act, twist_map h' h, ← (smash Y X).act_mul,
      exchange_zero_mul_exchange_zero h h', (smash Y X).act_one]

variable (X Y Z) in
/-- The map `(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`. -/
def assocHom : smash (smash X Y) Z ⟶ smash X (smash Y Z) :=
  desc (assocRight (pairing Y Z) (pairing X (smash Y Z)) (hasConvenientLevels_smash X (smash Y Z)))
    (hasConvenientLevels_smash X (smash Y Z))

variable (X Y Z) in
/-- The map `x ∧ (y ∧ z) ↦ (x ∧ y) ∧ z`. -/
def assocInv : smash X (smash Y Z) ⟶ smash (smash X Y) Z :=
  desc (assocLeft (pairing X Y) (pairing (smash X Y) Z) (hasConvenientLevels_smash (smash X Y) Z))
    (hasConvenientLevels_smash (smash X Y) Z)

section

variable {n m p k q l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q) (h₄ : n + q = l)
  (x : X.X n) (y : Y.X m) (z : Z.X p)

theorem assocHom_tmul :
    (assocHom X Y Z).f l (tmul h₂ (tmul h₁ x y) z) = tmul h₄ x (tmul h₃ y z) :=
  (eval_pairWord (assocRight (pairing Y Z) (pairing X (smash Y Z))
    (hasConvenientLevels_smash X (smash Y Z))) h₂ (tmul h₁ x y) z).trans
      (assocRight_map _ _ _ h₁ h₂ h₃ h₄ x y z)

theorem assocInv_tmul :
    (assocInv X Y Z).f l (tmul h₄ x (tmul h₃ y z)) = tmul h₂ (tmul h₁ x y) z :=
  (eval_pairWord (assocLeft (pairing X Y) (pairing (smash X Y) Z)
    (hasConvenientLevels_smash (smash X Y) Z)) h₄ x (tmul h₃ y z)).trans
      (assocLeft_map _ _ _ h₃ h₄ h₁ h₂ x y z)

end

variable (X Y Z) in
/-- The isomorphism `(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`. -/
def assocIso : smash (smash X Y) Z ≅ smash X (smash Y Z) where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := smash_ext₃ fun n m p k l h₁ h₂ x y z => by
    have h₄ : n + (m + p) = l := by omega
    exact (congrArg ((assocInv X Y Z).f l) (assocHom_tmul h₁ h₂ rfl h₄ x y z)).trans
      (assocInv_tmul h₁ h₂ rfl h₄ x y z)
  inv_hom_id := smash_ext fun n q l h₄ x w => by
    obtain ⟨m, p, h₃, C, y, z, rfl⟩ := exists_eq_act_tmul w
    have h₂ : n + m + p = l := by omega
    rw [tmul_act, MatrixGroupSpectrum.Hom.f_act, MatrixGroupSpectrum.Hom.f_act]
    exact congrArg ((smash X (smash Y Z)).act l _)
      ((congrArg ((assocHom X Y Z).f l) (assocInv_tmul rfl h₂ h₃ h₄ x y z)).trans
        (assocHom_tmul rfl h₂ h₃ h₄ x y z))

/-! ### The unit -/

/-- `σ(σ(x, v), w) = σ(x, (v, w))`. -/
theorem σ_σ {n m p k q l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q) (h₄ : n + q = l)
    (x : X.X n) (v : OnePoint (Fin m → ℝ)) (w : OnePoint (Fin p → ℝ)) :
    X.σ k p l h₂ (X.σ n m k h₁ x v) w = X.σ n q l h₄ x (sphereSmash m p q h₃ v w) := by
  rw [sphereSmash_eq_sphereJoin]
  induction v using OnePoint.rec with
  | infty =>
    refine Eq.trans ?_ (X.σ_infty n q l h₄ x).symm
    rw [X.σ_infty, X.σ_base]
  | coe v => induction w using OnePoint.rec with
    | infty => exact (X.σ_infty k p l h₂ _).trans (X.σ_infty n q l h₄ x).symm
    | coe w =>
      subst h₃
      exact X.σ_assoc n m p k l h₁ h₂ x v w

/-- `(w, v)` is the image of `(v, w)` under the exchange of the two blocks. -/
theorem sphereSmash_comm {m p q : ℕ} (h : m + p = q) (h' : p + m = q) (v : OnePoint (Fin m → ℝ))
    (w : OnePoint (Fin p → ℝ)) : sphereSmash p m q h' w v =
      (sphere ℝ).act q (exchange 0 m p (by omega)) (sphereSmash m p q h v w) := by
  rw [sphereSmash_eq_sphereJoin, sphereSmash_eq_sphereJoin]
  induction v using OnePoint.rec with
  | infty => induction w using OnePoint.rec <;> rfl
  | coe v => induction w using OnePoint.rec with
    | infty => rfl
    | coe w => exact congrArg OnePoint.some (exchange_zero_join h h' v w).symm

/-- `σ(σ(x, u), v)` and `σ(σ(x, v), u)` agree up to the exchange of the last two blocks. -/
theorem σ_exchange {n m p q k l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ a b c, C.1.mulVec (join h₄ (join h₃ a b) c) = join h₂ (join h₁ a c) b) (x : X.X n)
    (v : OnePoint (Fin m → ℝ)) (u : OnePoint (Fin p → ℝ)) :
    X.σ q m l h₂ (X.σ n p q h₁ x u) v = X.act l C (X.σ k p l h₄ (X.σ n m k h₃ x v) u) := by
  have h₅ : p + m = m + p := Nat.add_comm p m
  have h₆ : n + (m + p) = l := by omega
  have e := X.σ_equivariant n (m + p) l h₆ 1 (exchange 0 m p (by omega))
    (blockSum h₆ 1 (exchange 0 m p (by omega))) rfl x (sphereSmash m p (m + p) rfl v u)
  rw [X.act_one] at e
  rw [σ_σ h₁ h₂ h₅ h₆, σ_σ h₃ h₄ rfl h₆, sphereSmash_comm rfl h₅]
  refine e.trans (congrArg (X.act l · _) (orthogonal_ext fun w => ?_))
  obtain ⟨w, c, rfl⟩ := exists_join h₄ w
  obtain ⟨a, b, rfl⟩ := exists_join h₃ w
  rw [hC, join_join h₃ h₄ rfl h₆, blockSum_join, exchange_zero_join rfl h₅, OneMemClass.coe_one,
    Matrix.one_mulVec, ← join_join h₁ h₂ h₅ h₆]

variable (X) in
/-- The bimorphism `(x, v) ↦ σ(x, v)` of the structure maps of a spectrum. -/
noncomputable def structureMap : Bimorphism X (sphere ℝ) X where
  map := X.σ
  continuous_map n m k h := (X.continuous_σ n m k h).continuousGeneratedBy
  map_base n m k h x v := ⟨X.σ_base n m k h v, X.σ_infty n m k h x⟩
  map_equivariant := X.σ_equivariant
  map_σ_right _ _ _ _ _ _ h₁ h₂ h₃ h₄ x v u := (σ_σ h₃ h₄ h₁ h₂ x v u).symm
  map_σ_left _ _ _ _ _ _ h₁ h₂ h₃ h₄ C hC x v u := σ_exchange h₁ h₂ h₃ h₄ C hC x v u

variable (X) in
/-- The map `x ↦ x ∧ 1` to the smash product with the sphere. -/
def tmulOne (hX : HasConvenientLevels X) : X ⟶ smash X (sphere ℝ) where
  f n x := tmul rfl x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  continuous_f n := by
    have := (KTop.isGeneratedBy_iff (X.X n)).2 (hX n).1
    exact (IsGeneratedBy.continuous_iff KTest.{0} _).2 fun K g =>
      (pairing X (sphere ℝ)).continuous_map n 0 n rfl ⟨fun z => (g z, _),
        g.continuous.prodMk continuous_const⟩
  f_base n := ((pairing X (sphere ℝ)).map_base n 0 n rfl (X.base n) _).1
  f_act n A x := (act_tmul rfl A x _).trans
    (congrArg ((smash X (sphere ℝ)).act n · _) (blockSum_empty A 1))
  f_σ n m k h x v := by
    have := (pairing X (sphere ℝ)).map_σ_left n 0 m k n k h rfl rfl h 1 (fun a b c => by
      change (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (join h (join rfl a b) c) =
        join rfl (join h a c) b
      rw [join_empty, join_empty, Matrix.one_mulVec]) x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) v
    rwa [(smash X (sphere ℝ)).act_one] at this

variable (X) in
/-- The isomorphism `x ∧ v ↦ σ(x, v)` from the smash product with the sphere. -/
def unitIso (hX : HasConvenientLevels X) : smash X (sphere ℝ) ≅ X where
  hom := desc (structureMap X) hX
  inv := tmulOne X hX
  hom_inv_id := smash_ext fun n m k h x v => by
    refine (congrArg ((tmulOne X hX).f k) (eval_pairWord (structureMap X) h x v)).trans
      (((tmulOne X hX).f_σ n m k h x v).trans ?_)
    exact ((pairing X (sphere ℝ)).map_σ_right n 0 m m n k (Nat.zero_add m) h rfl h x
      ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) v).symm.trans
        (congrArg (tmul h x) (FurtherTheory.SphereRing.sphereSmash_zero v))
  inv_hom_id := OrthogonalSpectrum.hom_ext (funext fun n => funext fun x =>
    (eval_pairWord (structureMap X) rfl x _).trans (X.σ_zero n x))

end OrthogonalSpectrum.SmashMonoidal
