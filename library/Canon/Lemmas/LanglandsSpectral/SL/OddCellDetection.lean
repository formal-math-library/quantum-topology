import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Split
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects

/-!
# Maps bijective on homology after adjoining odd cells at functions with nilpotent product

Let `φ : R ⟶ T` be a map of commutative dg algebras and `g`, `h` cycles of degree zero of `R` whose
product has nilpotent class.  If the maps `R[e_g] ⟶ T[e_g]` and `R[e_h] ⟶ T[e_h]` are bijective on
homology, so is `φ`: each of them makes the homology of the cone of `φ` divisible by the function,
and a nilpotent class then kills it.

## Main definitions and results

* `LanglandsSpectral.IsConeDivisible`: classes of the cone are multiples of a function.
* `LanglandsSpectral.IsConeDivisible.of_isOddCell`: from the extensions by one odd cell.
* `LanglandsSpectral.isHomologyBijective_of_isOddCell`: the detection.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {R T A B : CommDGAlgCat.{u} k}

/-- Every cycle `(y, x)` of the cone of `φ` is `g` times a cycle, up to a boundary. -/
def IsConeDivisible (φ : R ⟶ T) (g : R.obj.carrier) : Prop :=
  ∀ (y : T.obj.carrier) (x : R.obj.carrier), R.obj.d x = 0 → T.obj.d y = φ.hom.toAlgHom x →
    ∃ y' x' b a, R.obj.d x' = 0 ∧ T.obj.d y' = φ.hom.toAlgHom x' ∧ x = g * x' + R.obj.d a ∧
      y = φ.hom.toAlgHom g * y' + φ.hom.toAlgHom a + T.obj.d b

/-- Bijectivity of the extensions by one odd cell makes the cone divisible. -/
theorem IsConeDivisible.of_isOddCell {φ : R ⟶ T} {ι : R ⟶ A} {κ : T ⟶ B} {ψ : A ⟶ B}
    {g : R.obj.carrier} {e : A.obj.carrier} (hA : IsOddCell ι.hom g e)
    (hB : IsOddCell κ.hom (φ.hom.toAlgHom g) (ψ.hom.toAlgHom e)) (hsq : ι ≫ ψ = φ ≫ κ)
    (hψ : IsHomologyBijective ψ) : IsConeDivisible φ g := by
  intro y x hx hy
  have hψι : ∀ a, ψ.hom.toAlgHom (ι.hom.toAlgHom a) = κ.hom.toAlgHom (φ.hom.toAlgHom a) :=
    fun a => congrArg (fun F : R ⟶ B => F.hom.toAlgHom a) hsq
  have hψc : ∀ c, ψ.hom.toAlgHom c = κ.hom.toAlgHom (φ.hom.toAlgHom (hA.fst c)) +
      ψ.hom.toAlgHom e * κ.hom.toAlgHom (φ.hom.toAlgHom (hA.snd c)) := fun c => by
    conv_lhs => rw [← hA.map_fst_add_gen_mul_snd c]
    rw [map_add, map_mul, hψι, hψι]
  obtain ⟨c₀, hc₀⟩ := hψ.2 (ι.hom.toAlgHom x) (by rw [← ι.hom.map_d, hx, map_zero])
    ⟨κ.hom.toAlgHom y, by rw [← κ.hom.map_d, hy, hψι]⟩
  obtain ⟨c₁, w, hc₁, hw⟩ := hψ.1 (κ.hom.toAlgHom y - ψ.hom.toAlgHom c₀)
    (by rw [map_sub, ← κ.hom.map_d, hy, ← ψ.hom.map_d, hc₀, hψι, sub_self])
  obtain ⟨c, hdc, hyc⟩ : ∃ c, A.obj.d c = ι.hom.toAlgHom x ∧
      ψ.hom.toAlgHom c + B.obj.d w = κ.hom.toAlgHom y := by
    refine ⟨c₀ + c₁, by rw [map_add, hc₀, hc₁, add_zero], ?_⟩
    rw [map_add]
    linear_combination (norm := abel) hw
  have e₁ : R.obj.d (hA.fst c) + g * hA.snd c = x := by rw [← hA.fst_d, hdc, hA.fst_map]
  have e₂ : R.obj.d (hA.snd c) = 0 := by
    have := hA.snd_d c
    rwa [hdc, hA.snd_map, eq_comm, neg_eq_zero] at this
  have e₃ : φ.hom.toAlgHom (hA.fst c) +
      (T.obj.d (hB.fst w) + φ.hom.toAlgHom g * hB.snd w) = y := by
    have := congrArg hB.fst hyc
    rwa [map_add, hB.fst_d, hB.fst_map, (congrArg hB.fst (hψc c)).trans (hB.fst_apply _ _)] at this
  have e₄ : φ.hom.toAlgHom (hA.snd c) + -T.obj.d (hB.snd w) = 0 := by
    have := congrArg hB.snd hyc
    rwa [map_add, hB.snd_d, hB.snd_map, (congrArg hB.snd (hψc c)).trans (hB.snd_apply _ _)] at this
  refine ⟨hB.snd w, hA.snd c, hB.fst w, hA.fst c, e₂, (add_neg_eq_zero.1 e₄).symm, ?_, ?_⟩
  · rw [← e₁, add_comm]
  · rw [← e₃]
    abel

/-- Divisibility composes along a product with a cycle of degree zero. -/
theorem IsConeDivisible.mul {φ : R ⟶ T} {g h : R.obj.carrier} (hg : IsConeDivisible φ g)
    (hh : IsConeDivisible φ h) (hg₀ : g ∈ R.obj.deg 0) (hdg : R.obj.d g = 0) :
    IsConeDivisible φ (g * h) := by
  intro y x hx hy
  obtain ⟨y₁, x₁, b₁, a₁, hx₁, hy₁, ex₁, ey₁⟩ := hg y x hx hy
  obtain ⟨y₂, x₂, b₂, a₂, hx₂, hy₂, ex₂, ey₂⟩ := hh y₁ x₁ hx₁ hy₁
  refine ⟨y₂, x₂, b₁ + φ.hom.toAlgHom g * b₂, a₁ + g * a₂, hx₂, hy₂, ?_, ?_⟩
  · rw [ex₁, ex₂, map_add, R.obj.d_mul a₂ hg₀, hdg, zero_mul, zero_add, Int.negOnePow_zero,
      Units.val_one, one_smul, mul_add, mul_assoc]
    abel
  · rw [ey₁, ey₂, map_mul, map_add, map_mul, map_add, T.obj.d_mul b₂ (φ.hom.map_mem hg₀),
      ← φ.hom.map_d, hdg, map_zero, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul, mul_add, mul_add, mul_assoc]
    abel

/-- The unit divides. -/
theorem isConeDivisible_one (φ : R ⟶ T) : IsConeDivisible φ 1 := fun y x hx hy =>
  ⟨y, x, 0, 0, hx, hy, by rw [one_mul, map_zero, add_zero],
    by rw [map_one, one_mul, map_zero, map_zero, add_zero, add_zero]⟩

/-- Divisibility passes to powers. -/
theorem IsConeDivisible.pow {φ : R ⟶ T} {g : zeroCycles R} (hg : IsConeDivisible φ g.1) :
    ∀ N : ℕ, IsConeDivisible φ (g ^ N : zeroCycles R).1
  | 0 => by simpa using isConeDivisible_one φ
  | N + 1 => by
    rw [pow_succ']
    exact hg.mul (hg.pow N) g.2.1 g.2.2

/-- A cone divisible by a boundary is acyclic. -/
theorem IsConeDivisible.isHomologyBijective {φ : R ⟶ T} {v : R.obj.carrier}
    (hv : IsConeDivisible φ v) {w : R.obj.carrier} (hw : w ∈ R.obj.deg 1)
    (hdw : R.obj.d w = v) : IsHomologyBijective φ := by
  have key : ∀ y x, R.obj.d x = 0 → T.obj.d y = φ.hom.toAlgHom x →
      ∃ a b, x = R.obj.d a ∧ y = φ.hom.toAlgHom a + T.obj.d b := by
    intro y x hx hy
    obtain ⟨y', x', b, a, hx', hy', rfl, rfl⟩ := hv y x hx hy
    refine ⟨w * x' + a, φ.hom.toAlgHom w * y' + b, ?_, ?_⟩
    · rw [map_add, R.obj.d_mul x' hw, hdw, hx', mul_zero, smul_zero, add_zero]
    · rw [map_add, map_mul, map_add, T.obj.d_mul y' (φ.hom.map_mem hw), ← φ.hom.map_d, hdw, hy',
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]
      abel
  refine ⟨fun y hy => ?_, fun x hx ⟨y, hy⟩ => ?_⟩
  · obtain ⟨a, b, ha, hb⟩ := key y 0 (map_zero _) (hy.trans (map_zero _).symm)
    exact ⟨a, b, ha.symm, hb.symm⟩
  · obtain ⟨a, -, ha, -⟩ := key y x hx hy
    exact ⟨a, ha.symm⟩

/-- **Detection by two odd cells.**  A map is bijective on homology when its extensions by the odd
cells of two functions with nilpotent product in `H₀` are. -/
theorem isHomologyBijective_of_isOddCell {A' B' : CommDGAlgCat.{u} k} {φ : R ⟶ T}
    {g h : zeroCycles R} {ι : R ⟶ A} {κ : T ⟶ B} {ψ : A ⟶ B} {e : A.obj.carrier}
    (hA : IsOddCell ι.hom g.1 e)
    (hB : IsOddCell κ.hom (φ.hom.toAlgHom g.1) (ψ.hom.toAlgHom e)) (hsq : ι ≫ ψ = φ ≫ κ)
    (hψ : IsHomologyBijective ψ) {ι' : R ⟶ A'} {κ' : T ⟶ B'} {ψ' : A' ⟶ B'} {e' : A'.obj.carrier}
    (hA' : IsOddCell ι'.hom h.1 e')
    (hB' : IsOddCell κ'.hom (φ.hom.toAlgHom h.1) (ψ'.hom.toAlgHom e')) (hsq' : ι' ≫ ψ' = φ ≫ κ')
    (hψ' : IsHomologyBijective ψ') (hgh : IsNilpotent (toZeroHomology R (g * h : zeroCycles R))) :
    IsHomologyBijective φ := by
  obtain ⟨N, hN⟩ := hgh
  rw [← map_pow] at hN
  obtain ⟨w, hw, hdw⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hN
  have hdiv : IsConeDivisible φ (g * h : zeroCycles R).1 :=
    (IsConeDivisible.of_isOddCell hA hB hsq hψ).mul
      (IsConeDivisible.of_isOddCell hA' hB' hsq' hψ') g.2.1 g.2.2
  exact (hdiv.pow N).isHomologyBijective hw hdw

end LanglandsSpectral

end
