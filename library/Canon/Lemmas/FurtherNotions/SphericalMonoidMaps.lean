import Canon.Lemmas.FurtherNotions.SphericalMonoidRing
import Canon.Lemmas.FurtherNotions.UnitCentral

/-!
# Maps from a spherical monoid ring

The space `A_0` of an orthogonal ring spectrum `A` is a monoid. For a compact Hausdorff monoid `M`
the maps of ring spectra `S[M] → A` correspond to the continuous homomorphisms `M → A_0`.

## Main definitions

* `FurtherNotions.sphericalMonoidRingEquiv`: the correspondence.
-/

open CategoryTheory OnePoint MatrixGroupSpectrum FurtherTheory Topology

noncomputable section

namespace FurtherNotions

namespace SphericalMonoidRing

variable (A : OrthogonalRing) {n m k : ℕ}

/-- The elements of `A_0` commute with the unit maps. -/
theorem unit_mul_comm (x : A.X 0) (v : OnePoint (Fin n → ℝ)) :
    A.μ n 0 n rfl (A.σ 0 n n (Nat.zero_add n) A.ι v) x = A.σ 0 n n (Nat.zero_add n) x v := by
  refine (Eq.trans ?_ (UnitCentral.mul_unit_comm A n (Nat.zero_add n) rfl 1 (fun i => ?_) x
    v).symm).trans (A.σ_eq_μ 0 n n _ x v).symm
  · rw [UnitCentral.permutationMatrix_one, A.act_one]
  · rw [if_neg (Nat.not_lt_zero _)]
    rfl

/-- The product of `σ(x, v)` and `σ(y, w)` for `x` and `y` in `A_0`. -/
theorem σ_mul_σ (h : n + m = k) (x y : A.X 0) (v : OnePoint (Fin n → ℝ))
    (w : OnePoint (Fin m → ℝ)) :
    A.μ n m k h (A.σ 0 n n (Nat.zero_add n) x v) (A.σ 0 m m (Nat.zero_add m) y w) =
      A.σ 0 k k (Nat.zero_add k) (A.μ 0 0 0 rfl x y) (sphereSmash n m k h v w) := by
  have assoc {p q r s t l : ℕ} (h₁ : p + q = s) (h₂ : s + r = l) (h₃ : q + r = t) (h₄ : p + t = l)
      (a : A.X p) (b : A.X q) (c : A.X r) : A.μ s r l h₂ (A.μ p q s h₁ a b) c =
        A.μ p t l h₄ a (A.μ q r t h₃ b c) := by
    subst h₃
    exact A.μ_assoc p q r s l h₁ h₂ a b c
  rw [A.σ_eq_μ 0 k k, RingSpectrumUnit.σ_smash, A.σ_eq_μ n m k, A.σ_eq_μ 0 n n _ x,
    A.σ_eq_μ 0 m m _ y, assoc (Nat.zero_add n) h h (Nat.zero_add k),
    ← assoc (s := n) rfl h (Nat.zero_add m) h, unit_mul_comm, A.σ_eq_μ 0 n n _ y,
    assoc (Nat.zero_add n) h h (Nat.zero_add k),
    assoc (s := 0) rfl (Nat.zero_add k) (Nat.zero_add k) (Nat.zero_add k)]

/-- The point of `M₊ ∧ S⁰` at an element of `M`. -/
def point {M : Type} (a : M) : OnePoint (M × (Fin 0 → ℝ)) :=
  proj (a, ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))

theorem smash_point_proj {M : Type} (f : M → M → M) (a : M) (p : M × OnePoint (Fin n → ℝ)) :
    smash f (Nat.zero_add n) (point a) (proj p) = proj (f a p.1, p.2) := by
  refine (smash_proj f _ (a, _) p).trans (congrArg (fun v => proj (f a p.1, v)) ?_)
  exact SphereRing.sphereSmash_zero p.2

/-- The map `M₊ ∧ Sⁿ → A_n` that a map `f` from `M` to `A_0` gives. -/
def extend {M : Type} (f : M → A.X 0) (n : ℕ) (x : OnePoint (M × (Fin n → ℝ))) : A.X n :=
  x.elim (A.base n) fun p => A.σ 0 n n (Nat.zero_add n) (f p.1) p.2

theorem extend_proj {M : Type} (f : M → A.X 0) (p : M × OnePoint (Fin n → ℝ)) :
    extend A f n (proj p) = A.σ 0 n n (Nat.zero_add n) (f p.1) p.2 := by
  obtain ⟨a, v⟩ := p
  induction v using OnePoint.rec with
  | infty => exact (A.σ_infty 0 n n _ _).symm
  | coe v => rfl

theorem hom_ext {R A : OrthogonalRing} {φ ψ : R ⟶ A} (h : ∀ n x, φ.f n x = ψ.f n x) : φ = ψ := by
  have h := funext₂ h
  obtain ⟨⟨f, _⟩⟩ := φ
  obtain ⟨⟨g, _⟩⟩ := ψ
  cases h
  rfl

end SphericalMonoidRing

open SphericalMonoidRing

variable (M : Type) [Monoid M] [TopologicalSpace M] [CompactSpace M] [T2Space M] [ContinuousMul M]
  (A : OrthogonalRing)

/-- The maps of ring spectra `S[M] → A` are the continuous homomorphisms `M → A_0`. -/
def sphericalMonoidRingEquiv : (sphericalMonoidRing M ⟶ A) ≃
    {f : C(M, A.X 0) // f 1 = A.ι ∧ ∀ a b, f (a * b) = A.μ 0 0 0 rfl (f a) (f b)} where
  toFun φ := ⟨⟨fun a => φ.f 0 (point a),
    (φ.continuous_f 0).comp (continuous_proj.comp (continuous_id.prodMk continuous_const))⟩,
    φ.f_ι, fun a b => (congrArg (φ.f 0) (smash_point_proj (· * ·) a (b, _)).symm).trans
      (φ.f_μ 0 0 0 rfl (point a) (point b))⟩
  invFun f :=
    { f := extend A f.1
      continuous_f := fun n => by
        refine (isProperMap_proj.isClosedMap.isQuotientMap continuous_proj
          proj_surjective).continuous_iff.2 ?_
        exact ((A.continuous_σ 0 n n (Nat.zero_add n)).comp
          ((f.1.continuous.comp continuous_fst).prodMk continuous_snd)).congr fun p =>
            (extend_proj A f.1 p).symm
      f_base := fun n => rfl
      f_act := fun n B x => by
        obtain ⟨p, rfl⟩ := proj_surjective x
        refine (congrArg (extend A f.1 n) (act_proj B p)).trans ?_
        rw [extend_proj, extend_proj]
        exact (congrArg (A.σ 0 n n _ · _) (A.act_one 0 _)).symm.trans
          (A.σ_equivariant 0 n n _ 1 B B (RingSpectrumUnit.eq_reindex _ _) _ _)
      f_σ := fun n m k h x v => by
        obtain ⟨p, rfl⟩ := proj_surjective x
        refine (congrArg (extend A f.1 k) (smash_proj (· * ·) h p (1, v))).trans ?_
        rw [extend_proj, extend_proj, A.σ_eq_μ n m k, σ_mul_σ, (A.μ_unit 0 _).2, mul_one]
      f_μ := fun n m k h x y => by
        obtain ⟨p, rfl⟩ := proj_surjective x
        obtain ⟨q, rfl⟩ := proj_surjective y
        refine (congrArg (extend A f.1 k) (smash_proj (· * ·) h p q)).trans ?_
        rw [extend_proj, extend_proj, extend_proj, σ_mul_σ, f.2.2]
      f_ι := (extend_proj A f.1 (1, _)).trans ((A.σ_zero 0 _).trans f.2.1) }
  left_inv φ := hom_ext fun n x => by
    obtain ⟨p, rfl⟩ := proj_surjective x
    refine (extend_proj A _ p).trans ((φ.f_σ 0 n n _ (point p.1) p.2).symm.trans
      (congrArg (φ.f n) ((smash_point_proj (· * ·) p.1 (1, p.2)).trans ?_)))
    rw [mul_one]
  right_inv f := Subtype.ext (ContinuousMap.ext fun a => A.σ_zero 0 _)

end FurtherNotions
