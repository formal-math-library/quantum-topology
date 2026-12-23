import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.MonoidRing
import Canon.Lemmas.FurtherNotions.RingSpectrumUnit
import Canon.Lemmas.FurtherNotions.SmashMonoidal.Category
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Orthogonal ring spectra are monoids

An orthogonal ring spectrum `A` has the multiplication `x ∧ y ↦ xy` and the unit map from the
sphere.  Thus `A` is a monoid for the smash product of orthogonal spectra.  Every monoid arises so.

## Main result

* `OrthogonalSpectrum.SmashMonoidal.exists_equivalence_mon`: **orthogonal ring spectra are the
  monoids** for the smash product.
-/

open ComplementaryLemmas ComplementaryLemmas.OrthogonalSmash CategoryTheory MatrixGroupSpectrum FurtherNotions

noncomputable section

namespace OrthogonalSpectrum.SmashMonoidal

section Ring

variable {A : OrthogonalRing} (hA : HasConvenientLevels A.toMatrixGroupSpectrum)

/-- The multiplication `x ∧ y ↦ xy` of a ring spectrum. -/
def mulHom : smash A.toMatrixGroupSpectrum A.toMatrixGroupSpectrum ⟶ A.toMatrixGroupSpectrum :=
  desc (productPairing (𝟙 A) (𝟙 A)) hA

theorem mulHom_tmul {n m k : ℕ} (h : n + m = k) (x : A.X n) (y : A.X m) :
    (mulHom hA).f k (tmul h x y) = A.μ n m k h x y :=
  eval_pairWord (productPairing (𝟙 A) (𝟙 A)) h x y

variable (A) in
/-- The unit map `v ↦ σ(1, v)` from the sphere to a ring spectrum. -/
def unitHom : sphere ℝ ⟶ A.toMatrixGroupSpectrum :=
  (ringSpectrumUnit A).toHom

theorem unit_mul {n m k : ℕ} (h : n + m = k) (h' : m + n = k) (v : OnePoint (Fin n → ℝ))
    (x : A.X m) : A.μ n m k h (A.σ 0 n n (Nat.zero_add n) A.ι v) x =
      A.act k (exchange 0 m n (by omega)) (A.σ m n k h' x v) := by
  rw [A.σ_eq_μ m n k h', mul_unit_comm A h' h, blockSwap_eq_exchange, ← A.act_mul,
    exchange_zero_mul_exchange_zero h h', A.act_one]

theorem smashMap_unitHom_mulHom :
    smashMap (unitHom A) (𝟙 A.toMatrixGroupSpectrum) ≫ mulHom hA = (leftUnitIso hA).hom :=
  smash_ext fun n m k h v x => by
    have h' : m + n = k := by omega
    rw [comp_f, smashMap_tmul, mulHom_tmul, leftUnitIso_tmul hA h h']
    exact unit_mul h h' v x

theorem smashMap_mulHom_unitHom :
    smashMap (𝟙 A.toMatrixGroupSpectrum) (unitHom A) ≫ mulHom hA =
      (unitIso A.toMatrixGroupSpectrum hA).hom :=
  smash_ext fun n m k h x v => by
    rw [comp_f, smashMap_tmul, mulHom_tmul, unitIso_tmul]
    exact (A.σ_eq_μ n m k h x v).symm

theorem smashMap_mulHom_mulHom :
    smashMap (mulHom hA) (𝟙 A.toMatrixGroupSpectrum) ≫ mulHom hA =
      assocHom _ _ _ ≫ smashMap (𝟙 A.toMatrixGroupSpectrum) (mulHom hA) ≫ mulHom hA :=
  smash_ext₃ fun n m p k l h₁ h₂ x y z => by
    have h₄ : n + (m + p) = l := by omega
    rw [comp_f, comp_f, comp_f, assocHom_tmul h₁ h₂ rfl h₄]
    simp only [smashMap_tmul, mulHom_tmul]
    exact A.μ_assoc n m p k l h₁ h₂ x y z

/-- A ring spectrum is a monoid for the smash product. -/
abbrev ringMonObj : MonObj (⟨A.toMatrixGroupSpectrum, hA⟩ : ConvenientSpectrum.{0}) where
  one := ObjectProperty.homMk (unitHom A)
  mul := ObjectProperty.homMk (mulHom hA)
  one_mul := ObjectProperty.hom_ext _ (smashMap_unitHom_mulHom hA)
  mul_one := ObjectProperty.hom_ext _ (smashMap_mulHom_unitHom hA)
  mul_assoc := ObjectProperty.hom_ext _ (smashMap_mulHom_mulHom hA)

end Ring

/-- The orthogonal ring spectra with compactly generated weak Hausdorff levels. -/
abbrev ConvenientRing : Type 1 :=
  ObjectProperty.FullSubcategory fun A : OrthogonalRing =>
    HasConvenientLevels A.toMatrixGroupSpectrum

/-- Ring spectra as monoids for the smash product. -/
def ringMon : ConvenientRing ⥤ Mon ConvenientSpectrum.{0} where
  obj A :=
    { X := ⟨A.obj.toMatrixGroupSpectrum, A.property⟩
      mon := ringMonObj A.property }
  map {A B} φ := Mon.Hom.mk' (ObjectProperty.homMk φ.hom.toHom)
    (ObjectProperty.hom_ext _ (OrthogonalSpectrum.hom_ext (funext fun n => funext fun v =>
      (φ.hom.f_σ 0 n n (Nat.zero_add n) A.obj.ι v).trans
        (congrArg (B.obj.σ 0 n n _ · v) φ.hom.f_ι))))
    (ObjectProperty.hom_ext _ (smash_ext fun n m k h x y =>
      (congrArg (φ.hom.f k) (mulHom_tmul A.property h x y)).trans
        ((φ.hom.f_μ n m k h x y).trans
          ((congrArg ((mulHom B.property).f k) (smashMap_tmul φ.hom.toHom φ.hom.toHom h x y)).trans
            (mulHom_tmul B.property h _ _)).symm)))

instance : ringMon.Faithful where
  map_injective h :=
    ObjectProperty.hom_ext _ (ringHom_ext fun n x => congrArg (fun f => f.hom.hom.f n x) h)

instance : ringMon.Full where
  map_surjective {A B} f := by
    refine ⟨ObjectProperty.homMk
      { toHom := f.hom.hom
        f_μ := fun n m k h x y => ?_
        f_ι := ?_ }, rfl⟩
    · exact (congrArg (f.hom.hom.f k) (mulHom_tmul A.property h x y)).symm.trans
        ((congrArg (fun φ => φ.hom.f k (tmul h x y)) (IsMonHom.mul_hom f.hom)).trans
          ((congrArg ((mulHom B.property).f k) (smashMap_tmul f.hom.hom f.hom.hom h x y)).trans
            (mulHom_tmul B.property h _ _)))
    · exact (congrArg (f.hom.hom.f 0) (A.obj.σ_zero 0 A.obj.ι)).symm.trans
        ((congrArg (fun φ => φ.hom.f 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
          (IsMonHom.one_hom f.hom)).trans (B.obj.σ_zero 0 B.obj.ι))

section Monoid

variable (M : Mon ConvenientSpectrum.{0}) {n m k : ℕ} (h : n + m = k)

theorem mul_tmul_one (x : M.X.obj.X n) (v : OnePoint (Fin m → ℝ)) :
    M.mon.mul.hom.f k (tmul h x (M.mon.one.hom.f m v)) = M.X.obj.σ n m k h x v :=
  (congrArg (M.mon.mul.hom.f k) (smashMap_tmul (𝟙 _) M.mon.one.hom h x v).symm).trans
    ((congrArg (fun φ => φ.hom.f k (tmul h x v)) M.mon.mul_one).trans
      (unitIso_tmul M.X.property h x v))

theorem mul_one_tmul (h' : m + n = k) (v : OnePoint (Fin n → ℝ)) (x : M.X.obj.X m) :
    M.mon.mul.hom.f k (tmul h (M.mon.one.hom.f n v) x) =
      M.X.obj.act k (exchange 0 m n (by omega)) (M.X.obj.σ m n k h' x v) :=
  (congrArg (M.mon.mul.hom.f k) (smashMap_tmul M.mon.one.hom (𝟙 _) h v x).symm).trans
    ((congrArg (fun φ => φ.hom.f k (tmul h v x)) M.mon.one_mul).trans
      (leftUnitIso_tmul M.X.property h h' v x))

theorem mul_tmul_mul {p q l : ℕ} (h₂ : k + p = l) (h₃ : m + p = q) (h₄ : n + q = l)
    (x : M.X.obj.X n) (y : M.X.obj.X m) (z : M.X.obj.X p) :
    M.mon.mul.hom.f l (tmul h₂ (M.mon.mul.hom.f k (tmul h x y)) z) =
      M.mon.mul.hom.f l (tmul h₄ x (M.mon.mul.hom.f q (tmul h₃ y z))) :=
  (congrArg (M.mon.mul.hom.f l)
    (smashMap_tmul M.mon.mul.hom (𝟙 _) h₂ (tmul h x y) z).symm).trans
      ((congrArg (fun φ => φ.hom.f l (tmul h₂ (tmul h x y) z)) M.mon.mul_assoc).trans
        (congrArg (M.mon.mul.hom.f l) ((congrArg ((smashMap (𝟙 _) M.mon.mul.hom).f l)
          (assocHom_tmul h h₂ h₃ h₄ x y z)).trans
            (smashMap_tmul (𝟙 _) M.mon.mul.hom h₄ x (tmul h₃ y z)))))

theorem σ_one (v : OnePoint (Fin m → ℝ)) : M.X.obj.σ 0 m m (Nat.zero_add m)
    (M.mon.one.hom.f 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v = M.mon.one.hom.f m v :=
  (M.mon.one.hom.f_σ 0 m m (Nat.zero_add m) _ v).symm.trans
    (congrArg (M.mon.one.hom.f m) (FurtherTheory.SphereRing.sphereSmash_zero v))

/-- The ring spectrum of a monoid for the smash product. -/
def monRing : OrthogonalRing where
  toMatrixGroupSpectrum := M.X.obj
  μ n m k h x y := M.mon.mul.hom.f k (tmul h x y)
  ι := M.mon.one.hom.f 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  kcont_μ := ((pairing M.X.obj M.X.obj).postcomp M.mon.mul.hom).continuous_map
  μ_base := ((pairing M.X.obj M.X.obj).postcomp M.mon.mul.hom).map_base
  μ_equivariant := ((pairing M.X.obj M.X.obj).postcomp M.mon.mul.hom).map_equivariant
  μ_assoc n m p k l h₁ h₂ x y z := mul_tmul_mul M h₁ h₂ rfl _ x y z
  μ_unit n x := by
    have e := M.X.obj.σ_zero n x
    refine ⟨(mul_one_tmul M (Nat.zero_add n) rfl _ x).trans ?_, (mul_tmul_one M rfl x _).trans e⟩
    rw [e, ← one_mul (exchange 0 n 0 _), mul_exchange_zero_right, M.X.obj.act_one]
  σ_eq_μ n m k h x v := by
    rw [σ_one, mul_tmul_one]
  central n g hg x t := by
    obtain rfl := eq_exchange hg
    rw [σ_one, mul_tmul_one, mul_one_tmul M (Nat.add_comm 1 n) rfl, ← M.X.obj.act_mul,
      exchange_zero_mul_exchange_zero rfl (Nat.add_comm 1 n), M.X.obj.act_one]

end Monoid

/-- A monoid is the monoid of its ring spectrum. -/
def ringMonIso (M : Mon ConvenientSpectrum.{0}) : ringMon.obj ⟨monRing M, M.X.property⟩ ≅ M :=
  Mon.mkIso (Iso.refl _)
    (ObjectProperty.hom_ext _ (OrthogonalSpectrum.hom_ext (funext fun _ => funext (σ_one M))))
    (ObjectProperty.hom_ext _ (smash_ext fun _ _ k h x y =>
      (mulHom_tmul (A := monRing M) M.X.property h x y).trans
        (congrArg (M.mon.mul.hom.f k) (smashMap_tmul (𝟙 _) (𝟙 _) h x y).symm)))

instance : ringMon.EssSurj where
  mem_essImage M := ⟨_, ⟨ringMonIso M⟩⟩

/-- **Orthogonal ring spectra are the monoids** for the smash product of orthogonal spectra.  The
multiplication of the monoid of a ring spectrum is `x ∧ y ↦ xy`, and the maps of ring spectra are
the maps of monoids. -/
theorem exists_equivalence_mon :
    ∃ (E : ObjectProperty.FullSubcategory (fun A : OrthogonalRing =>
        HasConvenientLevels A.toMatrixGroupSpectrum) ≌ Mon ConvenientSpectrum.{0})
      (i : ∀ A, (E.functor.obj A).X ≅ ⟨A.obj.toMatrixGroupSpectrum, A.property⟩),
      (∀ A n m k h x y, (i A).hom.hom.f k ((E.functor.obj A).mon.mul.hom.f k (tmul h x y)) =
        A.obj.μ n m k h ((i A).hom.hom.f n x) ((i A).hom.hom.f m y)) ∧
      ∀ A B (φ : A ⟶ B) n x, (i B).hom.hom.f n ((E.functor.map φ).hom.hom.f n x) =
        φ.hom.f n ((i A).hom.hom.f n x) := by
  have : ringMon.IsEquivalence := {}
  exact ⟨ringMon.asEquivalence, fun _ => Iso.refl _,
    fun A _ _ _ h x y => mulHom_tmul A.property h x y, fun _ _ _ _ _ => rfl⟩

end OrthogonalSpectrum.SmashMonoidal
