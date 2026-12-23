import Canon.Lemmas.Links3.Proofs.DAHA.GenusTwo
import Canon.Published3.DAHA.LoopGenerator
import Canon.Published3.DAHA.MacdonaldBasis

/-!
# The Macdonald basis in terms of excesses

The proofs about the genus two spherical DAHA use a basis of the symmetric polynomials that is
indexed by the excesses `(x, y, z)` of an admissible triple `(y + z, x + z, x + y)`. For generic
parameters it is the basis of genus two Macdonald polynomials, after each member is multiplied by
the factors of its three labels. So both bases have the same Gaussian operators.

## Main results

* `isMacdonaldBasis_iff_eigenBasis`: the only Macdonald basis is the rescaled basis of the
  eigenvectors.
* `isMacdonaldBasis_iff_eigenElement`: its members are the rescaled eigenvectors.
* `gaussianOperator_eq`: the Gaussian operators of the Macdonald basis.
* `exists_isTwistFamily_iff_twistB`: the twist automorphisms of the B loops.
* `loopGenerator_eq`, `restrictedOperator_eq`: the generators of the spherical DAHA.
-/

noncomputable section

open GenusTwoDAHA (IsAdmissible IsGeneric IsMacdonaldFamily IsTwistFamily Loop eigenBasis
  eigenBasis_apply eigenElement exists_excess excessLabel gaussianWeight labelFactor
  labelFactor_ne_zero loopTwist macdonaldElement_eq qtBracket restrictedOperator sphericalDAHA
  symmetricPolynomials twistB)
open Published3.GenusTwoDAHA (IsMacdonaldBasis)

namespace Published3.Links.GenusTwoBasis

variable {K : Type*} [Field K] {u w : Kˣ}

/-- The admissible triple with the excesses `d`. -/
def excessTriple (d : ℕ × ℕ × ℕ) : {j : Fin 3 → ℤ // IsAdmissible j} :=
  ⟨![d.2.1 + d.2.2, d.1 + d.2.2, d.1 + d.2.1], fun k => by fin_cases k <;> simp <;> omega,
    fun k => by fin_cases k <;> simp <;> omega, d.1 + d.2.1 + d.2.2, by simp; ring⟩

/-- An admissible triple is given by its excesses. -/
theorem bijective_excessTriple : Function.Bijective excessTriple := by
  refine ⟨fun d e h => ?_, fun j => ?_⟩
  · have h' := congrArg Subtype.val h
    have h0 : (d.2.1 : ℤ) + d.2.2 = e.2.1 + e.2.2 := congrFun h' 0
    have h1 : (d.1 : ℤ) + d.2.2 = e.1 + e.2.2 := congrFun h' 1
    have h2 : (d.1 : ℤ) + d.2.1 = e.1 + e.2.1 := congrFun h' 2
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2⟩ := exists_excess j.2
    lift a to ℕ using ha
    lift b to ℕ using hb
    lift c to ℕ using hc
    refine ⟨(a, b, c), Subtype.ext (funext fun k => ?_)⟩
    fin_cases k
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm

/-- Excesses and admissible triples correspond to each other. -/
def excessEquiv : ℕ × ℕ × ℕ ≃ {j : Fin 3 → ℤ // IsAdmissible j} :=
  Equiv.ofBijective excessTriple bijective_excessTriple

/-- The product of the factors of the three labels with the excesses `d`. -/
def excessFactor (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (d : ℕ × ℕ × ℕ) : Kˣ :=
  Units.mk0 (labelFactor u w (d.2.1 + d.2.2)) (labelFactor_ne_zero h _) *
    Units.mk0 (labelFactor u w (d.1 + d.2.2)) (labelFactor_ne_zero h _) *
    Units.mk0 (labelFactor u w (d.1 + d.2.1)) (labelFactor_ne_zero h _)

variable [CharZero K]

/-- For generic parameters, a basis of the symmetric polynomials is the **Macdonald basis** if and
only if its members are the eigenvectors multiplied by the factors of their labels. -/
theorem isMacdonaldBasis_iff_eigenElement (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0)
    (b : Module.Basis {j : Fin 3 → ℤ // IsAdmissible j} K (symmetricPolynomials K)) :
    IsMacdonaldBasis u w b ↔ ∀ d : ℕ × ℕ × ℕ,
      b (excessEquiv d) = (labelFactor u w (d.2.1 + d.2.2) * labelFactor u w (d.1 + d.2.2) *
        labelFactor u w (d.1 + d.2.1)) • eigenElement u w d.1 d.2.1 d.2.2 := by
  have hm := GenusTwoDAHA.isMacdonaldFamily_macdonaldElement h h₂
  have he : ∀ d : ℕ × ℕ × ℕ, GenusTwoDAHA.macdonaldElement u w (excessEquiv d).1 =
      (labelFactor u w (d.2.1 + d.2.2) * labelFactor u w (d.1 + d.2.2) *
        labelFactor u w (d.1 + d.2.1)) • eigenElement u w d.1 d.2.1 d.2.2 :=
    fun d => macdonaldElement_eq u w rfl rfl rfl
  refine ⟨fun ⟨Ψ, hΨ, hb⟩ d => Subtype.ext ?_, fun hb => ⟨_, hm, fun j => ?_⟩⟩
  · rw [hb, hΨ.unique hm, ← he]
  · obtain ⟨d, rfl⟩ := excessEquiv.surjective j
    rw [hb, he]

/-- For generic parameters, the only **Macdonald basis** is the basis of the eigenvectors, when
each of them is multiplied by the factors of its labels and has its triple as index. -/
theorem isMacdonaldBasis_iff_eigenBasis (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0)
    (b : Module.Basis {j : Fin 3 → ℤ // IsAdmissible j} K (symmetricPolynomials K)) :
    IsMacdonaldBasis u w b ↔
      b = ((eigenBasis h).unitsSMul (excessFactor h)).reindex excessEquiv := by
  have he : ∀ d : ℕ × ℕ × ℕ,
      ((eigenBasis h).unitsSMul (excessFactor h)).reindex excessEquiv (excessEquiv d) =
        (labelFactor u w (d.2.1 + d.2.2) * labelFactor u w (d.1 + d.2.2) *
          labelFactor u w (d.1 + d.2.1)) • eigenElement u w d.1 d.2.1 d.2.2 := fun d => by
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.unitsSMul_apply,
      eigenBasis_apply, Units.smul_def]
    rfl
  rw [isMacdonaldBasis_iff_eigenElement h h₂]
  refine ⟨fun hb => Module.Basis.eq_of_apply_eq fun j => ?_, fun hb d => hb ▸ he d⟩
  obtain ⟨d, rfl⟩ := excessEquiv.surjective j
  rw [hb, he]

/-- For generic parameters, the **Gaussian operators** of the Macdonald basis are those of the basis
of eigenvectors. -/
theorem gaussianOperator_eq (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (k : Fin 3) :
    Published3.GenusTwoDAHA.gaussianOperator u w k = _root_.GenusTwoDAHA.gaussianOperator h k := by
  have hex : ∃ b, IsMacdonaldBasis u w b := ⟨_, (isMacdonaldBasis_iff_eigenBasis h h₂ _).2 rfl⟩
  refine LinearEquiv.toLinearMap_injective (hex.choose.ext fun j => ?_)
  obtain ⟨d, rfl⟩ := excessEquiv.surjective j
  have hl : (excessEquiv d).1 k = excessLabel k d.1 d.2.1 d.2.2 := rfl
  simp only [LinearEquiv.coe_coe]
  rw [Published3.GenusTwoDAHA.gaussianOperator, dif_pos hex, Module.Basis.equiv_apply,
    Equiv.refl_apply, Module.Basis.unitsSMul_apply, hl,
    (isMacdonaldBasis_iff_eigenElement h h₂ _).1 hex.choose_spec d, map_smul,
    _root_.GenusTwoDAHA.gaussianOperator_apply, smul_comm, Units.smul_def]
  rfl

/-- For generic parameters, `twistB h k` is the only automorphism of the spherical DAHA that is the
**twist automorphism** of the loop `B k`. -/
theorem exists_isTwistFamily_iff_twistB (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (k : Fin 3)
    (β : sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w) :
    (∃ τ, IsTwistFamily u w τ ∧ τ (.B k) = β) ↔ β = twistB h k := by
  simp only [Published3.Links.GenusTwoDAHA.isTwistFamily_iff h h₂, exists_eq_left]
  exact eq_comm

/-- The restriction of a knot operator to the symmetric polynomials is the **generator** of its loop
in the spherical DAHA. -/
theorem restrictedOperator_eq (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (l : Loop) :
    restrictedOperator h l = (Published3.GenusTwoDAHA.loopGenerator u w l).1 :=
  rfl

/-- For generic parameters, the two **generators** of a loop in the spherical DAHA are equal. -/
theorem loopGenerator_eq (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (l : Loop) :
    _root_.GenusTwoDAHA.loopGenerator h l = Published3.GenusTwoDAHA.loopGenerator u w l :=
  rfl

end Published3.Links.GenusTwoBasis
