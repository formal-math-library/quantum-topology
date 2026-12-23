/-
The algebra of a separable monad on a graded 2-vector space is semisimple.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.MonadAlgebra

/-!
# Separable monads on graded 2-vector spaces have semisimple algebras

The separability 2-morphism gives coefficients `E t w` with `∑ E t w • (t * w) = 1` and with
`b * ∑ E t w • t ⊗ w = ∑ E t w • t ⊗ w * b`; averaging a projection with them gives an equivariant
one, so every left ideal has a complement.

## Main results

* `HigherFusion.GradedTwoVect.exists_separability_coeff`: the coefficients.
* `HigherFusion.GradedTwoVect.isSemisimpleRing_monadVec`: semisimplicity.
-/

universe u v

open CategoryTheory Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X : GradedTwoVect k G} {p : X ⟶ X} [MonObj p]

/-- The coefficient of a pair of basis vectors in the value of a 2-morphism into `p ≫ p`. -/
def comulCoeff (c : p ⟶ p ≫ p) (e u w : p.basis) : k :=
  if h : p.tgt u = p.src w then c.mat e (Meet.mk u w h) else 0

omit [MonObj p] in
theorem comulCoeff_of_meet (c : p ⟶ p ≫ p) (e : p.basis) (r : (p ≫ p).basis) :
    comulCoeff c e r.fst r.snd = c.mat e r :=
  dif_pos r.meet

omit [MonObj p] in
theorem comulCoeff_ends {c : p ⟶ p ≫ p} {e u w : p.basis} (h : comulCoeff c e u w ≠ 0) :
    p.tgt u = p.src w ∧ p.src u = p.src e ∧ p.tgt w = p.tgt e := by
  rw [comulCoeff] at h
  by_cases hm : p.tgt u = p.src w
  · rw [dif_pos hm] at h
    exact ⟨hm, (Hom₂.ends _ h).1.symm, (Hom₂.ends _ h).2.symm⟩
  · rw [dif_neg hm] at h
    exact absurd rfl h

/-- The multiplication on the left moves through the section. -/
theorem sum_comul_left {c : p ⟶ p ≫ p}
    (hc : monadMul p ≫ c = p ◁ c ≫ (α_ p p p).inv ≫ monadMul p ▷ p) (b b' u w : p.basis) :
    ∑ e, mulCoeff p b b' e * comulCoeff c e u w =
      ∑ t, mulCoeff p b t u * comulCoeff c b' t w := by
  by_cases hb : p.tgt b = p.src b'
  swap
  · refine Eq.trans (Finset.sum_eq_zero fun e _ => by simp [mulCoeff, hb])
      (Finset.sum_eq_zero fun t _ => mul_eq_zero.2 ?_).symm
    by_contra! h
    exact hb ((mulCoeff_ends p h.1).1.trans (comulCoeff_ends h.2).2.1)
  by_cases hu : p.tgt u = p.src w
  swap
  · refine Eq.trans (Finset.sum_eq_zero fun e _ => by simp [comulCoeff, hu])
      (Finset.sum_eq_zero fun t _ => mul_eq_zero.2 ?_).symm
    by_contra! h
    exact hu ((mulCoeff_ends p h.1).2.2.trans (comulCoeff_ends h.2).1)
  have h := congrArg (fun t : p ≫ p ⟶ p ≫ p => t.mat (Meet.mk b b' hb) (Meet.mk u w hu)) hc
  simp only [associator_eq, monoIso_inv] at h
  rw [comp_mat, comp_mat] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun e _ =>
      congrArg₂ (· * ·) (dif_pos hb) (dif_pos hu)
  · simp only [monoHom_comp_mat, Units.val_one, inv_one, one_mul, whiskerLeft_mat,
      whiskerRight_mat, assocEquiv, Equiv.coe_fn_symm_mk, Meet.mk_fst, Meet.mk_snd]
    calc _ = ∑ r : (p ≫ p ≫ p).basis,
          (if b = r.fst then c.mat b' r.snd else 0) *
            (if r.snd.snd = w then mulCoeff p r.fst r.snd.fst u else 0) := by
          refine Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) rfl ?_
          split_ifs with hr
          · exact (mulCoeff_of_meet p (Meet.mk r.fst r.snd.fst r.meet) u).symm
          · rfl
      _ = ∑ r : (p ≫ p).basis, c.mat b' r * (if r.snd = w then mulCoeff p b r.fst u else 0) := by
          refine Eq.trans (sum_meet (f := p) (g := p ≫ p) fun b₀ r =>
            (if b = b₀ then c.mat b' r else 0) *
              (if r.snd = w then mulCoeff p b₀ r.fst u else 0)) ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single b]
          · by_cases hm : p.tgt b = (p ≫ p).src r
            · simp [hm]
            · have hm' : ¬p.tgt b = p.src r.fst := hm
              simp [hm, mulCoeff, hm']
          · intro b₀ _ h₀
            simp [Ne.symm h₀]
          · simp
      _ = _ := by
          refine Eq.trans (Finset.sum_congr rfl fun r _ =>
            congrArg (· * _) (comulCoeff_of_meet c b' r).symm) ?_
          refine Eq.trans (sum_meet (f := p) (g := p) fun t w' => comulCoeff c b' t w' *
            (if w' = w then mulCoeff p b t u else 0)) ?_
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single w]
          · by_cases hm : p.tgt t = p.src w
            · simp [hm, mul_comm]
            · simp [hm, comulCoeff]
          · intro w' _ hw
            simp [hw]
          · simp

/-- The multiplication on the right moves through the section. -/
theorem sum_comul_right {c : p ⟶ p ≫ p}
    (hc : monadMul p ≫ c = c ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p) (b b' u w : p.basis) :
    ∑ e, mulCoeff p b b' e * comulCoeff c e u w =
      ∑ t, comulCoeff c b u t * mulCoeff p t b' w := by
  by_cases hb : p.tgt b = p.src b'
  swap
  · refine Eq.trans (Finset.sum_eq_zero fun e _ => by simp [mulCoeff, hb])
      (Finset.sum_eq_zero fun t _ => mul_eq_zero.2 ?_).symm
    by_contra! h
    exact hb ((comulCoeff_ends h.1).2.2.symm.trans (mulCoeff_ends p h.2).1)
  by_cases hu : p.tgt u = p.src w
  swap
  · refine Eq.trans (Finset.sum_eq_zero fun e _ => by simp [comulCoeff, hu])
      (Finset.sum_eq_zero fun t _ => mul_eq_zero.2 ?_).symm
    by_contra! h
    exact hu ((comulCoeff_ends h.1).1.trans (mulCoeff_ends p h.2).2.1.symm)
  have h := congrArg (fun t : p ≫ p ⟶ p ≫ p => t.mat (Meet.mk b b' hb) (Meet.mk u w hu)) hc
  simp only [associator_eq, monoIso_hom] at h
  rw [comp_mat, comp_mat] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun e _ =>
      congrArg₂ (· * ·) (dif_pos hb) (dif_pos hu)
  · simp only [monoHom_comp_mat, Units.val_one, one_mul, whiskerLeft_mat,
      whiskerRight_mat, assocEquiv, Equiv.coe_fn_mk, Meet.mk_fst, Meet.mk_snd]
    calc _ = ∑ r : ((p ≫ p) ≫ p).basis,
          (if b' = r.snd then c.mat b r.fst else 0) *
            (if r.fst.fst = u then mulCoeff p r.fst.snd r.snd w else 0) := by
          refine Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) rfl ?_
          split_ifs with hr
          · exact (mulCoeff_of_meet p (Meet.mk r.fst.snd r.snd r.meet) w).symm
          · rfl
      _ = ∑ r : (p ≫ p).basis, c.mat b r * (if r.fst = u then mulCoeff p r.snd b' w else 0) := by
          refine Eq.trans (sum_meet (f := p ≫ p) (g := p) fun r b₀ =>
            (if b' = b₀ then c.mat b r else 0) *
              (if r.fst = u then mulCoeff p r.snd b₀ w else 0)) ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single b']
          · by_cases hm : (p ≫ p).tgt r = p.src b'
            · simp [hm]
            · have hm' : ¬p.tgt r.snd = p.src b' := hm
              simp [hm, mulCoeff, hm']
          · intro b₀ _ h₀
            simp [Ne.symm h₀]
          · simp
      _ = _ := by
          refine Eq.trans (Finset.sum_congr rfl fun r _ =>
            congrArg (· * _) (comulCoeff_of_meet c b r).symm) ?_
          refine Eq.trans (sum_meet (f := p) (g := p) fun u' t => comulCoeff c b u' t *
            (if u' = u then mulCoeff p t b' w else 0)) ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single u]
          · by_cases hm : p.tgt u = p.src t
            · simp [hm]
            · simp [hm, comulCoeff]
          · intro u' _ hu'
            simp [hu']
          · simp

/-- The coefficients of a separability idempotent. -/
theorem exists_separability_coeff (hp : IsSeparableMonad p) :
    ∃ E : p.basis → p.basis → k,
      (∑ t, ∑ w, E t w • ((vec t : MonadVec p) * vec w)) = 1 ∧
      ∀ b u w, ∑ t, mulCoeff p b t u * E t w = ∑ t, E u t * mulCoeff p t b w := by
  obtain ⟨c, hl, hr, hs⟩ := hp
  refine ⟨fun t w => ∑ e, (1 : MonadVec p) e * comulCoeff c e t w, ?_, fun b u w => ?_⟩
  · have hs' : ∀ e d, ∑ t, ∑ w, comulCoeff c e t w * mulCoeff p t w d =
        if e = d then 1 else 0 := fun e d => by
      have h := congrArg (fun t : p ⟶ p => t.mat e d) hs
      rw [comp_mat, id_mat] at h
      refine Eq.trans ?_ h
      refine Eq.trans ?_ ((sum_meet (f := p) (g := p) fun t w =>
        comulCoeff c e t w * mulCoeff p t w d).symm.trans (Finset.sum_congr rfl fun r _ =>
          congrArg₂ (· * ·) (comulCoeff_of_meet c e r) (mulCoeff_of_meet p r d)))
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases hm : p.tgt t = p.src w
      · simp [hm]
      · simp [hm, comulCoeff]
    simp only [vec_mul_vec, Finset.smul_sum, smul_smul]
    ext d
    simp only [sum_apply, smul_apply]
    calc _ = ∑ t, ∑ w, ∑ e, (1 : MonadVec p) e * (comulCoeff c e t w * mulCoeff p t w d) := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single d (fun x _ hx => by simp [vec, hx]) (by simp)]
          simp [vec, Finset.sum_mul, mul_assoc]
      _ = ∑ e, (1 : MonadVec p) e * ∑ t, ∑ w, comulCoeff c e t w * mulCoeff p t w d := by
          simp only [Finset.mul_sum]
          exact (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          simp only [hs']
          rw [Finset.sum_eq_single d (fun e _ he => by simp [he]) (by simp)]
          simp
  · have key : ∀ (F : p.basis → k) (b : p.basis),
        ∑ b', (1 : MonadVec p) b' * ∑ e, mulCoeff p b b' e * F e = F b := fun F b => by
      calc _ = ∑ e, ((vec b : MonadVec p) * 1) e * F e := by
            simp only [mul_apply, vec, ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            refine Eq.trans ?_ (Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx])
              (by simp)).symm
            exact Finset.sum_congr rfl fun b' _ => by simp [mul_assoc]
        _ = F b := by simp [vec]
    have key' : ∀ (F : p.basis → k) (b : p.basis),
        ∑ b', (1 : MonadVec p) b' * ∑ e, mulCoeff p b' b e * F e = F b := fun F b => by
      calc _ = ∑ e, (1 * (vec b : MonadVec p)) e * F e := by
            simp only [mul_apply, vec, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            refine Finset.sum_congr rfl fun b' _ => ?_
            refine Eq.trans ?_ (Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx])
              (by simp)).symm
            simp [mul_assoc]
        _ = F b := by simp [vec]
    calc _ = ∑ b', (1 : MonadVec p) b' * ∑ t, mulCoeff p b t u * comulCoeff c b' t w := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun t _ => by ring
      _ = comulCoeff c b u w := by
          simp only [← sum_comul_left hl]
          exact key (fun e => comulCoeff c e u w) b
      _ = ∑ b', (1 : MonadVec p) b' * ∑ t, comulCoeff c b' u t * mulCoeff p t b w := by
          simp only [← sum_comul_right hr]
          exact (key' (fun e => comulCoeff c e u w) b).symm
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b' _ => by ring

/-- The algebra of a separable monad is semisimple. -/
theorem isSemisimpleRing_monadVec (hp : IsSeparableMonad p) : IsSemisimpleRing (MonadVec p) := by
  obtain ⟨E, hone, hE⟩ := exists_separability_coeff hp
  refine { exists_isCompl := fun N => ?_ }
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective
    (N.restrictScalars k).subtype (Submodule.ker_subtype _)
  let π : MonadVec p →ₗ[k] MonadVec p := (N.restrictScalars k).subtype.comp q
  have hπ : ∀ y, π y ∈ N := fun y => (q y).2
  have hπN : ∀ y ∈ N, π y = y := fun y hy =>
    congrArg Subtype.val (LinearMap.congr_fun hq ⟨y, hy⟩)
  let φ : MonadVec p → MonadVec p := fun y => ∑ t, ∑ w, E t w • (vec t * π (vec w * y))
  have hb : ∀ b y, φ (vec b * y) = vec b * φ y := fun b y => by
    calc φ (vec b * y)
        = ∑ t, ∑ w, (∑ d, E t d * mulCoeff p d b w) • (vec t * π (vec w * y)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          calc _ = ∑ d, ∑ w, (E t d * mulCoeff p d b w) • (vec t * π (vec w * y)) :=
                Finset.sum_congr rfl fun d _ => by
                  rw [← mul_assoc, vec_mul_vec, Finset.sum_mul, map_sum, Finset.mul_sum,
                    Finset.smul_sum]
                  exact Finset.sum_congr rfl fun w _ => by
                    rw [smul_mul_assoc, map_smul, mul_smul_comm, smul_smul]
            _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => Finset.sum_smul.symm)
      _ = ∑ t, ∑ w, (∑ d, mulCoeff p b d t * E d w) • (vec t * π (vec w * y)) := by
          simp only [hE]
      _ = vec b * φ y := by
          simp only [φ, Finset.mul_sum, mul_smul_comm, ← mul_assoc, vec_mul_vec, Finset.sum_mul,
            Finset.smul_sum, Finset.sum_smul, smul_mul_assoc, smul_smul]
          refine Eq.trans Finset.sum_comm ?_
          refine Eq.trans (Finset.sum_congr rfl fun w _ => Finset.sum_comm) ?_
          refine Finset.sum_comm.trans ?_
          exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w _ =>
            Finset.sum_congr rfl fun t _ => by rw [mul_comm (mulCoeff p b d t)]
  have hadd : ∀ y z, φ (y + z) = φ y + φ z := fun y z => by
    simp only [φ, mul_add, map_add, smul_add, Finset.sum_add_distrib]
  have hsmul : ∀ (r : k) y, φ (r • y) = r • φ y := fun r y => by
    simp only [φ, mul_smul_comm, map_smul, Finset.smul_sum, smul_comm r]
  let Φ : MonadVec p →ₗ[MonadVec p] N :=
    { toFun := fun y => ⟨φ y, Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun w _ =>
        Submodule.smul_of_tower_mem N _ (N.smul_mem (vec t) (hπ _))⟩
      map_add' := fun y z => Subtype.ext (hadd y z)
      map_smul' := fun a y => Subtype.ext (by
        let L : MonadVec p →ₗ[k] MonadVec p := ⟨⟨φ, hadd⟩, hsmul⟩
        change L (a * y) = a * L y
        conv_lhs => rw [eq_sum_vec a]
        conv_rhs => rw [eq_sum_vec a]
        rw [Finset.sum_mul, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by
          rw [smul_mul_assoc, map_smul, smul_mul_assoc]
          exact congrArg (a b • ·) (hb b y)) }
  refine ⟨LinearMap.ker Φ, LinearMap.isCompl_of_proj fun y => Subtype.ext ?_⟩
  calc φ y = ∑ t, ∑ w, E t w • (vec t * (vec w * (y : MonadVec p))) :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ =>
          congrArg (fun z => E t w • (vec t * z)) (hπN _ (N.smul_mem (vec w) y.2))
    _ = (∑ t, ∑ w, E t w • ((vec t : MonadVec p) * vec w)) * y := by
        simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc]
    _ = y := by rw [hone, one_mul]

end HigherFusion.GradedTwoVect

end
