import Canon.Lemmas.FurtherTheorems.PointedHopf.CartanType
import Canon.Lemmas.FurtherTheorems.PointedHopf.GenericRootVector

/-!
# Root vectors for a braiding of Cartan type

Let the diagonal entries of a braiding of finite Cartan type have odd order, prime to three at a
triple bond.  They are powers of one scalar `ζ` on each component of the Dynkin diagram, and the
root vectors of the component are polynomials in the generators `E i` with coefficients that are
regular at `ζ`.  So they have values in the De Concini–Kac form at `ζ`, and these values have
homogeneous preimages in the free algebra.

## Main statements

* `FurtherTheorems.PointedHopf.IsOddCartanType.eq_posRootVector_iff`: the values of the root vectors.
* `FurtherTheorems.PointedHopf.IsOddCartanType.exists_lift_E_twist_eq`: their preimages.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {ι k : Type*} [Field k] [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {t : ι → kˣ}
  (h : IsOddCartanType C t)
include h

/-- The scalar of a component is a good value of the parameter for the Cartan datum of the
component. -/
theorem IsOddCartanType.isGoodValue {i : ι} {ζ : kˣ} (hodd : Odd (orderOf ζ))
    (hζ : ∀ j, C.component j = C.component i → t j = ζ ^ (2 * C.d j)) :
    IsGoodValue (restrictCartan C fun j => component C j = component C i) ζ := by
  have ho := h.orderOf_eq_of_forall hodd fun j hj => hζ j (component_eq_component_iff.1 hj)
  exact isGoodValue_of_isPrimitiveRoot (isFiniteType_restrictCartan C _ h.semisimple.1)
    (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hodd.pos.ne', fun h1 =>
      h.ne_one i (orderOf_eq_one_iff.1 (ho.symm.trans h1))⟩) hodd
    (fun j => ho ▸ h.coprime_d j.2.symm)
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf ζ))

variable {w : List ι} (hw : C.IsLongestWord w) (r : Fin w.length)
include hw

section Scalar

variable {ζ : kˣ} (hodd : Odd (orderOf ζ))
  (hζ : ∀ j, C.component j = C.component (w.get r) → t j = ζ ^ (2 * C.d j))
include hodd hζ

/-- **Root vectors for a braiding of Cartan type** are homogeneous polynomials with coefficients
that are regular at the scalar of the component, and the values of the coefficients give the root
vectors of the De Concini–Kac form there. -/
theorem IsOddCartanType.exists_wordSum_eq :
    ∃ c : List ι →₀ regularAt k (ζ : k), (∀ m ∈ c.support, wordDegree m = C.wordRoot w r) ∧
      lift (RatFunc k) (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
          (wordSum (algebraMap (regularAt k (ζ : k)) (RatFunc k)) c) =
        Uq.posRootVector (RatFunc k) (genericParameter k) C w r ∧
      toSpec C ζ (wordSum (evalAt k (ζ : k)) c) =
        deConciniKacSpecialization.posRootVector k C ζ w r := by
  let p := fun i => component C i = component C (w.get r)
  have hp : ∀ i j, p i → ¬p j → C.cartan i j = 0 := cartan_eq_zero_of_component
  have hfin := isFiniteType_restrictCartan C p h.semisimple.1
  obtain ⟨c, hc, e⟩ := exists_wordSum_eq_posRootVector hfin (h.isGoodValue hodd hζ)
    (isLongestWord_subword hp hw) (subPos r rfl)
  refine ⟨c.mapDomain (List.map Subtype.val), fun _ hs => ?_, ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    funext i
    rw [wordRoot_eq_mapDomain hp r rfl]
    by_cases hi : p i
    · exact (wordDegree_map_val m ⟨i, hi⟩).trans ((congrFun (hc m hm) ⟨i, hi⟩).trans
        (Finsupp.mapDomain_apply Subtype.val_injective _ _).symm)
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hi)]
      exact Nat.cast_eq_zero.2 (List.count_eq_zero.2 (by simp [hi]))
  · rw [wordSum_mapDomain, lift_E_incl_eq_posRootVector_iff hp _ _ r rfl]
    exact e
  · rw [wordSum_mapDomain, toSpec_incl_eq_posRootVector_iff hp _ _ r rfl]
    exact toSpec_wordSum_eq_posRootVector hfin (h.isGoodValue hodd hζ) e

/-- **The value of a root vector at the scalar of its component** is the class of a multiple
`p(v) E_β` in the De Concini–Kac form, for a polynomial with `p(ζ) = 1`. -/
theorem IsOddCartanType.eq_posRootVector_iff {z : deConciniKacSpecialization k C ζ} :
    z = deConciniKacSpecialization.posRootVector k C ζ w r ↔
      ∃ (p : Polynomial k) (y : deConciniKacFormBase k (RootDatum.rootLattice C)),
        p.eval (ζ : k) = 1 ∧ algebraMap _ (RatFunc k) p •
          Uq.posRootVector (RatFunc k) (genericParameter k) C w r = y ∧
        z = deConciniKacSpecialization.mk k C ζ y := by
  obtain ⟨c, -, e, e'⟩ := h.exists_wordSum_eq hw r hodd hζ
  obtain ⟨x, hx, hx'⟩ := exists_dckLocalMk_eq (C := C) c
  rw [e] at hx
  rw [← e', ← hx', dckLocalMk_apply, ← hx]
  constructor
  · rintro rfl
    obtain ⟨p, hp, hy⟩ := exists_smul_mem_formBase x.2
    refine ⟨Polynomial.C (p.eval (ζ : k))⁻¹ * p, formBaseSMul (Polynomial.C (p.eval (ζ : k))⁻¹)
      ⟨_, hy⟩, by simp [hp], by rw [map_mul, mul_smul]; rfl, ?_⟩
    rw [dckLocalMkFun_eq x hp ⟨_, hy⟩ rfl, mk_formBaseSMul, Polynomial.eval_C]
  · rintro ⟨p, y, hp, hy, rfl⟩
    rw [dckLocalMkFun_eq x (hp ▸ one_ne_zero) y hy.symm, hp, inv_one, one_smul]

end Scalar

/-- **Root vectors have homogeneous preimages** in the free algebra, also after a twist. -/
theorem IsOddCartanType.exists_lift_E_twist_eq : ∃ ζ : kˣ, Odd (orderOf ζ) ∧
    (∀ j, C.component j = C.component (w.get r) → t j = ζ ^ (2 * C.d j)) ∧
    ∀ δ : ι → ι → k, (∀ a b, δ a b ≠ 0) → ∃ x ∈ freePiece k (C.wordRoot w r),
      lift k (deConciniKacSpecialization.E k C ζ) (twist δ x) =
        deConciniKacSpecialization.posRootVector k C ζ w r := by
  obtain ⟨ζ, ho, hj⟩ := h.exists_root (w.get r)
  have hodd : Odd (orderOf ζ) := ho ▸ h.odd _
  have hζ (j) (hj' : C.component j = C.component (w.get r)) : t j = ζ ^ (2 * C.d j) :=
    hj j (component_eq_component_iff.2 hj')
  obtain ⟨c, hc, -, e⟩ := h.exists_wordSum_eq hw r hodd hζ
  refine ⟨ζ, hodd, hζ, fun δ hδ => ⟨twist (fun a b => (δ a b)⁻¹) (wordSum (evalAt k (ζ : k)) c),
    twist_mem_freePiece (wordSum_mem_freePiece _ hc), ?_⟩⟩
  rw [twist_twist, show δ * (fun a b => (δ a b)⁻¹) = 1 from
    funext fun a => funext fun b => mul_inv_cancel₀ (hδ a b), twist_one_matrix]
  exact e

end FurtherTheorems.PointedHopf
