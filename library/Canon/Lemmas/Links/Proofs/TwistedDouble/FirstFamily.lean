/-
The first family of Mignard and Schauenburg, as induced modules over the twisted quantum double.
-/
import Canon.Lemmas.Links.TwistedDouble.SectorModule
import Canon.Lemmas.TensorCat.MignardSchauenburg.Objects

/-!
# The first family of modules over the twisted double of a semidirect product

Let `G` be the semidirect product of `ZMod q` by `ZMod p` in which the generator of `ZMod p` acts as
multiplication by `n`, and let `ω` be a 3-cocycle of `G` inflated from `ZMod p`. The sector datum
`TensorCat.MignardSchauenburg.Frame.pSector k m` consists of basis vectors with the degrees `(i, k)`
and of a monomial matrix for each element of `G`.

For prime numbers `p` and `q`, and in general whenever the degrees are conjugate to each other,
these matrices are those of the module over `D^ω G` induced from the projective representation of
dimension one of the centralizer of `(0, k)` in which an element with second coordinate `t` acts as
`exp (2πi (u k t / p ^ 2 + m t / p))`, where `u` is the exponent of `ω`.

## Main results

* `Published.Links.FirstFamily.exists_basis`: the degrees and the matrices of the sector datum are
  those of the induced module, in a basis.
* `Published.Links.FirstFamily.iso`: the module of the central object of the sector datum is the
  induced module.
* `Published.Links.FirstFamily.exists_iso_inducedModule_iff`: the module is induced from a
  centralizer exactly if `k = 0` or `n ^ k - 1` is invertible, which always holds for prime `p` and
  `q`.
-/

open CategoryTheory groupCohomology RepresentationTheory TwistedQuantumDouble
open TensorCat.MignardSchauenburg Published.TwistedDouble

noncomputable section

namespace Published.Links.FirstFamily

variable {G : Type} [Group G] {p q : ℕ} [NeZero p] [NeZero q] (F : Frame G p q)

/-- Conjugation by `g` moves the degree of a basis vector as `Frame.pMove` says. -/
theorem deg_mul (k m : ZMod p) (g : G) (i : F.PIdx k) :
    (F.pSector k m).deg i * g = g * (F.pSector k m).deg (F.pMove k g i) := by
  refine not_imp_comm.1 ((F.pSector k m).N_deg g i (F.pMove k g i)) ?_
  rw [Frame.pSector_N_apply, if_pos rfl]
  exact Units.ne_zero _

/-- The degrees of the basis vectors are distinct. -/
theorem deg_injective (k m : ZMod p) : Function.Injective (F.pSector k m).deg := fun _ _ h =>
  Subtype.ext (congrArg Prod.fst (F.coord.symm.injective h))

omit [NeZero q] in
/-- The group permutes the basis vectors transitively if `k = 0` or `n ^ k - 1` is invertible. -/
theorem exists_pMove_eq {k : ZMod p} (hk : k = 0 ∨ IsUnit ((F.act k : ZMod q) - 1))
    (i j : F.PIdx k) : ∃ g, F.pMove k g i = j := by
  rcases hk with rfl | hk
  · exact ⟨1, Subtype.ext (((F.pMove 0 1 i).2 rfl).trans (j.2 rfl).symm)⟩
  · obtain ⟨c, hc⟩ := hk.exists_right_inv
    refine ⟨F.elem (c * (j.1 - i.1)) 0, Subtype.ext ?_⟩
    simp only [Frame.pMove, Frame.coord_elem, neg_zero, Frame.act_zero, one_mul]
    linear_combination (j.1 - i.1) * hc

/-- The degrees are conjugate to each other exactly if `k = 0` or `n ^ k - 1` is invertible. -/
theorem forall_isConj_iff (k m : ZMod p) :
    (∀ i j, IsConj ((F.pSector k m).deg i) ((F.pSector k m).deg j)) ↔
      k = 0 ∨ IsUnit ((F.act k : ZMod q) - 1) := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hk => ?_
    obtain ⟨g, hg⟩ := isConj_iff.1 (h ⟨0, fun _ => rfl⟩ ⟨1, fun h => absurd h hk⟩)
    have h1 := congrArg (fun x => (F.coord x).1) (mul_inv_eq_iff_eq_mul.1 hg)
    simp only [Frame.coord_mul', Frame.coord_elem, mul_zero, add_zero] at h1
    exact IsUnit.of_mul_eq_one (-(F.coord g).1) (by linear_combination h1)
  · intro hk i j
    obtain ⟨g, rfl⟩ := exists_pMove_eq F hk i j
    refine isConj_iff.2 ⟨g⁻¹, ?_⟩
    rw [inv_inv, mul_assoc, deg_mul, inv_mul_cancel_left]

omit [NeZero q] in
/-- For prime numbers `p` and `q` the number `n ^ k - 1` is invertible for all `k ≠ 0`. -/
theorem eq_zero_or_isUnit [Fact p.Prime] [Fact q.Prime] (k : ZMod p) :
    k = 0 ∨ IsUnit ((F.act k : ZMod q) - 1) :=
  or_iff_not_imp_left.2 fun hk => (sub_ne_zero.2 (F.act_ne_one hk)).isUnit

variable (u : ℕ)

/-- The root of unity `exp (2πi (u k t / p ^ 2 + m t / p))` for an element of `G` with second
coordinate `t`. -/
def scalar (k m : ZMod p) (g : G) : ℂˣ :=
  Sector.phase u k g F.proj * rootChar p (m * (F.coord g).2)

/-- The basis vector of degree `(0, k)`. -/
abbrev base (k : ZMod p) : F.PIdx k :=
  ⟨0, fun _ => rfl⟩

/-- An element of the centralizer of `(0, k)` acts on the basis vector of this degree as the scalar
`scalar`. -/
theorem scalar_eq (k m : ZMod p) (c : Subgroup.centralizer {F.elem 0 k}) :
    (scalar F u k m c : ℂ) = (Sector.phase u (F.pSector k m).k (c : G) F.proj : ℂ) *
      (F.pSector k m).N c (base F k) (base F k) := by
  have h : F.pMove k c (base F k) = base F k := deg_injective F k m (mul_left_cancel
    ((deg_mul F k m c (base F k)).symm.trans (Subgroup.mem_centralizer_singleton_iff.1 c.2).symm))
  rw [Frame.pSector_N_apply, if_pos h]
  rfl

variable [Fintype G] [DecidableEq G]
  (hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle F.proj u).1 a b c)

/-- The projective representation of dimension one of the centralizer of `(0, k)` in which an
element with second coordinate `t` acts as `exp (2πi (u k t / p ^ 2 + m t / p))`. -/
def character (k m : ZMod p) : TwistedFDRep.Obj.{0, 0, 0} ℂ (Subgroup.centralizer {F.elem 0 k})
    (stabilizerCocycle (onTriples (inflCocycle F.proj u)) (F.elem 0 k)) :=
  lineRep (fun c => scalar F u k m c) (mul_eq_stabilizerCocycle_mul (S := F.pSector k m)
    (i₀ := base F k) (fun _ h => deg_injective F k m h) (scalar_eq F u k m))

section Iso

variable {k : ZMod p} (hk : k = 0 ∨ IsUnit ((F.act k : ZMod q) - 1)) (m : ZMod p)

/-- The module over `D^ω G` of the central object of a sector datum of the first family is induced
from a projective representation of dimension one of the centralizer of `(0, k)`. -/
def iso : centerModule hω ((F.pSector k m).obj u) ≅
    inducedModule (F.elem 0 k) (character F u k m) hω :=
  sectorIsoLine (S := F.pSector k m) (i₀ := base F k) hω (fun _ h => deg_injective F k m h)
    (scalar_eq F u k m) ((forall_isConj_iff F k m).2 hk _)

/-- The function on `G` that the isomorphism assigns to a vector with the coordinates `v`. -/
theorem iso_apply (v : F.PIdx k → ℂ) (x : G) :
    ((iso F u hω hk m).hom.1 v : inducedModule (F.elem 0 k) (character F u k m) hω).1 x =
      (scalar F u k m x : ℂ) * v (F.pMove k x (base F k)) := by
  refine (op_sector (F.pSector k m) hω (F.elem 0 k) x v (base F k)).trans ((if_pos rfl).trans ?_)
  rw [Fintype.sum_eq_single (F.pMove k x (base F k)) fun j hj =>
    mul_eq_zero_of_left (if_neg (Ne.symm hj)) _, Frame.pSector_N_apply, if_pos rfl, ← mul_assoc]
  rfl

include hk in
/-- **The first family.** Let `k = 0` or `n ^ k - 1` be invertible, as is the case for all `k` if
`p` and `q` are prime numbers (`eq_zero_or_isUnit`). Then the sector datum
`TensorCat.MignardSchauenburg.Frame.pSector k m` describes the module
`Published.TwistedDouble.inducedModule` over `D^ω G` that is induced from the projective
representation `character` of dimension one of the centralizer of `(0, k)`: this module has a basis,
indexed like the sector datum, in which the element `e (g, x)` of `D^ω G` acts by the rows of degree
`g` of the matrix of `x`, times `exp (2πi u k t / p ^ 2)` for the second coordinate `t` of `x`. -/
theorem exists_basis :
    ∃ b : Module.Basis (F.PIdx k) ℂ (inducedModule (F.elem 0 k) (character F u k m) hω),
      ∀ (g x : G) (j : F.PIdx k),
        (inducedModule (F.elem 0 k) (character F u k m) hω).op g x (b j) =
          ∑ i, (if (F.pSector k m).deg i = g then
            (Sector.phase u k x F.proj : ℂ) * (F.pSector k m).N x i j else 0) • b i := by
  let e := iso F u hω hk m
  let E : (F.PIdx k → ℂ) ≃ₗ[ℂ] inducedModule (F.elem 0 k) (character F u k m) hω :=
    { e.hom.1 with
      invFun := e.inv.1
      left_inv := LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id)
      right_inv := LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) }
  refine ⟨(Pi.basisFun ℂ (F.PIdx k)).map E, fun g x j => ?_⟩
  have h (f : F.PIdx k → ℂ) : E f = ∑ i, f i • (Pi.basisFun ℂ (F.PIdx k)).map E i := by
    simp only [Module.Basis.map_apply, ← map_smul, ← map_sum]
    exact congrArg E ((Pi.basisFun ℂ (F.PIdx k)).sum_equivFun f).symm
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  refine (RepObj.map_op e.hom g x (Pi.single j 1 : F.PIdx k → ℂ)).symm.trans ((h _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  refine (op_sector (F.pSector k m) hω g x (Pi.single j 1 : F.PIdx k → ℂ) i).trans ?_
  refine if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
  refine (Fintype.sum_eq_single j fun i' hi' => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi', mul_zero]
  · rw [Pi.single_eq_same, mul_one]

end Iso

/-- The module over `D^ω G` of a sector datum of the first family is induced from a projective
representation of the centralizer of an element exactly if `k = 0` or `n ^ k - 1` is invertible. For
prime numbers `p` and `q` this always holds (`eq_zero_or_isUnit`). -/
theorem exists_iso_inducedModule_iff (k m : ZMod p) :
    (∃ (g : G) (V : TwistedFDRep.Obj.{0, 0, 0} ℂ (Subgroup.centralizer {g})
      (stabilizerCocycle (onTriples (inflCocycle F.proj u)) g)),
        Nonempty (centerModule hω ((F.pSector k m).obj u) ≅ inducedModule g V hω)) ↔
      k = 0 ∨ IsUnit ((F.act k : ZMod q) - 1) := by
  refine ⟨?_, fun hk => ⟨_, _, ⟨iso F u hω hk m⟩⟩⟩
  rintro ⟨g, V, ⟨e⟩⟩
  refine (forall_isConj_iff F k m).1 ?_
  have h (i : F.PIdx k) : IsConj g ((F.pSector k m).deg i) := by
    let v : centerModule hω ((F.pSector k m).obj u) := (Pi.single i 1 : F.PIdx k → ℂ)
    have hv : v ∈ component (centerModule hω ((F.pSector k m).obj u)) ((F.pSector k m).deg i) :=
      (mem_component_centerModule hω).2 fun j hj =>
        Pi.single_eq_of_ne (M := fun _ : F.PIdx k => ℂ) (fun h => hj (by rw [h]; rfl)) 1
    refine isConj_of_component_ne_bot (V := V) (hω := hω) ((Submodule.ne_bot_iff _).2
      ⟨e.hom.1 v, mem_component.2 (RepObj.proj_map e.hom (mem_component.1 hv)), fun h0 => ?_⟩)
    have h1 : e.inv.1 (e.hom.1 v) = v :=
      LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) v
    rw [h0, map_zero] at h1
    have h2 := congrFun (show (0 : F.PIdx k → ℂ) = Pi.single i 1 from h1) i
    rw [Pi.single_eq_same] at h2
    exact zero_ne_one h2
  exact fun i j => (h i).symm.trans (h j)

end Published.Links.FirstFamily
