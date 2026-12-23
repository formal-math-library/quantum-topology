/-
A solid torus around whose core the fibres wind once may be left out.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsMaps
import Canon.Lemmas.FurtherProofs.GraphManifold.SlopeMoves

/-!
# Leaving out a solid torus

A pair of pants times the circle with a solid torus glued to it, around whose core the fibres wind
once, is the product of a torus and an interval.  So it may be left out of a tree.

## Main results

* `GraphManifold.Code.Realises.drop_filling`: a solid torus that fills the hole may be left out.
* `GraphManifold.ClosedCode.Realises.drop`: so may any around whose core the fibres wind once.
-/

open Topology Manifold3 Metric Set unitInterval

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-! ### The product of an annulus and the circle -/

/-- The round annulus. -/
abbrev Annulus : Type := {z : ℂ // 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

/-- The pair of pants in the annulus, times the circle. -/
def pantsInclusion (p : holedAnnulus 1 × Circle) : Annulus × Circle :=
  (⟨p.1, (mem_pants.1 p.1.2).1, (mem_pants.1 p.1.2).2.1⟩, p.2)

/-- The product of the annulus and the circle is that of the torus and the interval. -/
theorem exists_annulus_coordinates : ∃ C : (Circle × Circle) × I → Annulus × Circle,
    IsClosedEmbedding C ∧ Function.Surjective C ∧
      (∀ x, C (x, 0) = pantsInclusion (pantsTorus 1 x)) ∧
      ∀ x, C (x, 1) = pantsInclusion (pantsTorus 0 (x.1⁻¹, x.2)) := by
  have hr : ∀ t : I, (0 : ℝ) < (1 + 7 * t) / 4 := fun t => by linarith [t.2.1]
  have hC : ∀ (u : Circle) (t : I), 1 / 4 ≤ ‖(((1 + 7 * t) / 4 : ℝ) : ℂ) * (u⁻¹ : Circle)‖ ∧
      ‖(((1 + 7 * t) / 4 : ℝ) : ℂ) * (u⁻¹ : Circle)‖ ≤ 2 := fun u t => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr t).le]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  refine ⟨fun q => (⟨_, hC q.1.1 q.2⟩, q.1.2), ?_, ?_, ?_, ?_⟩
  · refine Continuous.isClosedEmbedding (by fun_prop) fun p q h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := eq_of_mul_circle_eq (hr _) (hr _).le (congrArg Subtype.val h1)
    exact Prod.ext (Prod.ext (inv_injective h4) h2) (Subtype.ext (by linarith))
  · rintro ⟨⟨z, hz1, hz2⟩, w⟩
    obtain ⟨u, hu⟩ := exists_circle_mul z
    refine ⟨((u⁻¹, w), ⟨(4 * ‖z‖ - 1) / 7, by linarith, by linarith⟩),
      Prod.ext (Subtype.ext ?_) rfl⟩
    refine Eq.trans ?_ hu.symm
    dsimp only
    rw [inv_inv]
    push_cast
    ring
  · refine fun x => Prod.ext (Subtype.ext ?_) rfl
    change (((1 + 7 * (0 : ℝ)) / 4 : ℝ) : ℂ) * (x.1⁻¹ : Circle) = ((1 / 4 : ℝ) : ℂ) * _
    norm_num
  · refine fun x => Prod.ext (Subtype.ext ?_) rfl
    change (((1 + 7 * (1 : ℝ)) / 4 : ℝ) : ℂ) * (x.1⁻¹ : Circle) = ((2 : ℝ) : ℂ) * _
    norm_num

/-- The gluing of a solid torus to a pair of pants times the circle that fills the hole. -/
def fillingGluing : Gluing :=
  ⟨!![1, 0; 0, -1], by simp⟩

/-- The product of the annulus and the circle is glued from that of the pair of pants and a solid
torus. -/
theorem exists_isGluedAlong_annulus : ∃ k : closedBall (0 : ℂ) 1 × Circle → Annulus × Circle,
    IsGluedAlong pantsInclusion k (pantsTorus 2 ∘ fillingGluing.homeo)
      (fun x => (⟨x.1, by simp [x.1.norm_coe]⟩, x.2)) := by
  have hk : ∀ y : closedBall (0 : ℂ) 1, 1 / 4 ≤ ‖3 / 4 + 1 / 4 * starRingEnd ℂ y‖ ∧
      ‖3 / 4 + 1 / 4 * starRingEnd ℂ y‖ ≤ 2 := fun y => by
    have h1 := mem_closedBall_zero_iff.1 y.2
    have h2 := norm_sub_le_norm_add (3 / 4 : ℂ) (1 / 4 * starRingEnd ℂ y)
    have h3 := norm_add_le (3 / 4 : ℂ) (1 / 4 * starRingEnd ℂ y)
    rw [norm_mul, RCLike.norm_conj] at h2 h3
    norm_num at h2 h3
    exact ⟨by linarith, by linarith⟩
  have hi : Function.Injective pantsInclusion := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Subtype.ext (congrArg (fun z : Annulus => (z : ℂ)) h1)) h2
  refine ⟨fun q => (⟨_, hk q.1⟩, q.2⁻¹), ?_, ?_, ?_, ?_⟩
  · refine Continuous.isClosedEmbedding ?_ hi
    unfold pantsInclusion
    fun_prop
  · refine Continuous.isClosedEmbedding (by fun_prop) fun p q h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 := congrArg Subtype.val h1
    refine Prod.ext (Subtype.ext ((starRingEnd ℂ).injective ?_)) (inv_injective h2)
    exact mul_left_cancel₀ (by norm_num) (add_left_cancel h3)
  · refine eq_univ_of_forall ?_
    rintro ⟨⟨z, hz1, hz2⟩, w⟩
    rcases le_total (1 / 4) ‖z - 3 / 4‖ with h | h
    · exact Or.inl ⟨(⟨z, mem_pants.2 ⟨hz1, hz2, h⟩⟩, w), rfl⟩
    · refine Or.inr ⟨(⟨starRingEnd ℂ (4 * (z - 3 / 4)), ?_⟩, w⁻¹), Prod.ext (Subtype.ext ?_) ?_⟩
      · rw [mem_closedBall_zero_iff, RCLike.norm_conj, norm_mul]
        norm_num
        linarith
      · dsimp only
        rw [Complex.conj_conj]
        ring
      · exact inv_inv w
  · have hb : ∀ x : Circle × Circle, pantsInclusion (pantsTorus 2 (fillingGluing.homeo x)) =
        (⟨_, hk ⟨x.1, by simp [x.1.norm_coe]⟩⟩, x.2⁻¹) := fun x => by
      have h : fillingGluing.homeo x = (x.1, x.2⁻¹) := by
        simp [Gluing.homeo_apply, Torus.monomialMap_apply, fillingGluing]
      rw [h]
      refine Prod.ext (Subtype.ext ?_) rfl
      change holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((x.1⁻¹ : Circle) : ℂ) = _
      rw [holeCentre_one, Circle.coe_inv_eq_conj]
      norm_num
    rintro ⟨p, w⟩ ⟨y, v⟩
    constructor
    · intro h
      have h1 : (p : ℂ) = 3 / 4 + 1 / 4 * starRingEnd ℂ y :=
        congrArg Subtype.val (Prod.ext_iff.1 h).1
      have h2 := (mem_pants.1 p.2).2.2
      rw [h1, add_sub_cancel_left, norm_mul, RCLike.norm_conj] at h2
      norm_num at h2
      obtain ⟨u, hu⟩ := exists_circle_mul (y : ℂ)
      rw [le_antisymm (mem_closedBall_zero_iff.1 y.2) h2, Complex.ofReal_one, one_mul] at hu
      obtain rfl : y = ⟨u, by simp [u.norm_coe]⟩ := Subtype.ext hu
      exact ⟨(u, v), hi (h.trans (hb (u, v)).symm), rfl⟩
    · rintro ⟨x, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact (congrArg pantsInclusion h1).trans (hb x)

/-! ### Leaving out the solid torus -/

/-- An attached part meets the pair of pants times the circle in the torus. -/
theorem IsAttached.eq_iff {M : Type u} [TopologicalSpace M] {j : holedAnnulus 1 × Circle → M}
    {i : Fin 3} {A : Gluing} {K : Set M} {f : Circle × Circle → K} (h : IsAttached j i A K f)
    (hj : Function.Injective j) (p : holedAnnulus 1 × Circle) (k : K) :
    j p = k ↔ ∃ x, p = pantsTorus i (A.homeo x) ∧ k = f x := by
  constructor
  · intro e
    obtain ⟨x, hx⟩ := h.range_inter_eq.subset ⟨⟨p, rfl⟩, e ▸ k.2⟩
    obtain ⟨x, rfl⟩ := A.homeo.surjective x
    exact ⟨x, hj hx.symm, Subtype.ext (e.symm.trans (hx.symm.trans (h.apply_eq x).symm))⟩
  · rintro ⟨x, rfl, rfl⟩
    exact (h.apply_eq x).symm

/-- A solid torus that fills the hole of a pair of pants may be left out. -/
theorem Code.Realises.drop_filling {A : Gluing} {s : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : (Code.node A s fillingGluing .solid).Realises M φ) :
    s.Realises M (φ ∘ Torus.monomialMap (!![-1, 0; 0, 1] * A.1)) := by
  obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ⟨e, he⟩, hKL, hcov, rfl⟩ := h
  obtain ⟨k, hk⟩ := exists_isGluedAlong_annulus
  obtain ⟨C, hC, hCs, hC0, hC1⟩ := exists_annulus_coordinates
  obtain ⟨i, hi, hij, hik⟩ := hk.exists_isClosedEmbedding hj
    (hL.isClosed.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding) fun p q => by
      refine (hL.eq_iff hj.injective p (e q)).trans (exists_congr fun x => and_congr_right
        fun _ => ?_)
      rw [← Prod.mk.eta (p := x), he, e.injective.eq_iff]
  have hc : IsGluedAlong (Subtype.val : K → M) (fun q => i (C (A.homeo q.1, q.2))) f
      (fun x => (x, 0)) := by
    refine ⟨hK.isClosed.isClosedEmbedding_subtypeVal, (hi.comp hC).comp
      (A.homeo.prodCongr (Homeomorph.refl _)).isClosedEmbedding, ?_, ?_⟩
    · have hw : ∀ w, i w ∈ range fun q : (Circle × Circle) × I => i (C (A.homeo q.1, q.2)) := by
        intro w
        obtain ⟨⟨x, t⟩, rfl⟩ := hCs w
        exact ⟨(A.homeo.symm x, t), by simp⟩
      refine eq_univ_of_forall fun m => ?_
      rcases hcov.symm.subset (mem_univ m) with (⟨p, rfl⟩ | h) | h
      · exact Or.inr (hij p ▸ hw _)
      · exact Or.inl ⟨⟨m, h⟩, rfl⟩
      · obtain ⟨q, hq⟩ := e.surjective ⟨m, h⟩
        have hm : i (k q) = m := (hik q).trans (congrArg Subtype.val hq)
        exact Or.inr (hm ▸ hw _)
    · rintro m ⟨y, t⟩
      constructor
      · intro h
        rcases hk.cover.symm.subset (mem_univ (C (A.homeo y, t))) with ⟨p, hp⟩ | ⟨q, hq⟩
        · obtain ⟨x, rfl, hx⟩ := (hK.eq_iff hj.injective p m).1
            ((hij p).symm.trans ((congrArg i hp).trans h.symm))
          rw [← hC0] at hp
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (hC.injective hp)
          exact ⟨x, hx, Prod.ext (A.homeo.injective h1.symm) rfl⟩
        · refine (Set.disjoint_left.1 hKL m.2 ?_).elim
          have hm : (m : M) = e q := h.trans ((congrArg i hq).symm.trans (hik q))
          exact hm ▸ (e q).2
      · rintro ⟨x, rfl, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [hC0, hij]
        exact hK.apply_eq y
  convert hs.absorb hc using 1
  funext x
  rw [hC1, hij, Torus.monomialMap_mul]
  refine congrArg (fun y => j (pantsTorus 0 y)) ?_
  simp [Torus.monomialMap_apply, Gluing.homeo_apply]

/-- **A solid torus around whose core the fibres wind once may be left out** of a closed tree, with
the pair of pants times the circle that it is glued to. -/
theorem ClosedCode.Realises.drop {r s : Code} {A B C D : Gluing} {Y : Type u} [TopologicalSpace Y]
    (hB : |B.1 0 0| = 1) (hD : A.1 * D.1 = !![-1, 0; B.1 1 0 * B.1 0 0, 1] * C.1)
    (h : (⟨.node A s B .solid, C, r⟩ : ClosedCode).Realises Y) :
    (⟨s, D, r⟩ : ClosedCode).Realises Y := by
  have hd := B.2
  have hm : B.1 0 0 * B.1 0 0 = 1 := by rw [← abs_mul_abs_self, hB, one_mul]
  rw [Matrix.det_fin_two] at hd
  have hA : A.shear 0 = A := Subtype.ext (by
    conv_rhs => rw [Matrix.eta_fin_two A.1]
    simp [Gluing.shear])
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ :=
    h.shear (a := 0) (b := -(B.1 1 0 * B.1 0 0)) (c := B.1 1 0 * B.1 0 0) (by ring)
  rw [hA] at hf
  have hs := (hf.node_solid (B' := fillingGluing) (P := !![B.1 0 0, -B.1 0 1; 0, B.1 0 0]) rfl (by
    refine Eq.trans ?_ (Matrix.mul_fin_two _ _ _ _ _ _ _ _).symm
    have e1 : B.1 0 0 * B.1 0 0 + B.1 0 1 * 0 = 1 := by linear_combination hm
    have e2 : B.1 0 0 * -B.1 0 1 + B.1 0 1 * B.1 0 0 = 0 := by ring
    have e3 : (B.1 1 0 + -(B.1 1 0 * B.1 0 0) * B.1 0 0) * B.1 0 0 +
        (B.1 1 1 + -(B.1 1 0 * B.1 0 0) * B.1 0 1) * 0 = 0 := by
      linear_combination (-B.1 1 0 * B.1 0 0) * hm
    have e4 : (B.1 1 0 + -(B.1 1 0 * B.1 0 0) * B.1 0 0) * -B.1 0 1 +
        (B.1 1 1 + -(B.1 1 0 * B.1 0 0) * B.1 0 1) * B.1 0 0 = -1 := by
      linear_combination hd
    rw [e1, e2, e3, e4]
    rfl)).drop_filling
  have hE : !![-1, 0; 0, 1] * A.1 * D.1 = (C.shear (B.1 1 0 * B.1 0 0)).1 := by
    rw [mul_assoc, hD, Matrix.eta_fin_two C.1, ← mul_assoc, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [Gluing.shear, add_comm]
  have hfD : ∀ x, (f ∘ Torus.monomialMap (!![-1, 0; 0, 1] * A.1)) (D.homeo x) =
      f ((C.shear (B.1 1 0 * B.1 0 0)).homeo x) := fun x => by
    rw [Gluing.homeo_apply (C.shear _), ← hE, Torus.monomialMap_mul _ D.1]
    rfl
  refine ⟨K, L, _, g, hK, hL, hs, hg, hcov, ?_, fun x =>
    (hfg x).trans (congrArg Subtype.val (hfD x).symm)⟩
  rw [hKL, ← (C.shear _).homeo.surjective.range_comp fun x => (f x : Y),
    ← D.homeo.surjective.range_comp fun x => ((f ∘ _) x : Y)]
  exact congrArg range (funext fun x => congrArg Subtype.val (hfD x).symm)

/-- The solid torus may be left out with some gluing of the other two trees. -/
theorem ClosedCode.Realises.exists_drop {r s : Code} {A B C : Gluing} {Y : Type u}
    [TopologicalSpace Y] (hB : |B.1 0 0| = 1)
    (h : (⟨.node A s B .solid, C, r⟩ : ClosedCode).Realises Y) :
    ∃ D : Gluing, (⟨s, D, r⟩ : ClosedCode).Realises Y := by
  refine ⟨⟨A.symm.1 * (!![-1, 0; B.1 1 0 * B.1 0 0, 1] * C.1), ?_⟩, h.drop hB ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, A.symm.2, C.2, Matrix.det_fin_two_of]
    norm_num
  · rw [← mul_assoc]
    simp [Gluing.symm, Matrix.mul_adjugate, A.2]

end FurtherProofs.GraphManifold
