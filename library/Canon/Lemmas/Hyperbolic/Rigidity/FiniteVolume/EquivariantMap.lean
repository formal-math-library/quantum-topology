/-
Equivariant coarse maps between two discrete actions with matched systems of cusps.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.EquivariantMap
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper

/-!
# Equivariant coarse bilipschitz maps of actions with cusps

Let a group act freely and properly in two ways on the upper half-space, each action with a system
of cusps, such that corresponding cusps have the same stabilisers in the group. Inside a horoball
the equivariant map is a coarsely Lipschitz map of the horosphere, applied horizontally with the
height kept; elsewhere it follows the orbit of the base point.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_equivariant_choice`: an invariant relation that is everywhere
  defined contains an equivariant map.
* `Hyperbolic.HalfSpaceModel.IsCuspSystem.reindex`: the cusps may be renumbered and translated.
* `Hyperbolic.HalfSpaceModel.exists_equivariant_coarseBilipschitz_of_cusps`: the equivariant map,
  coarsely bilipschitz and coarsely onto.
-/

open Real OnePoint

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ} {G : Type*} [Group G]

section general

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A relation that is invariant under two actions, the first of them free, and relates every
point to some point contains an equivariant map. -/
theorem exists_equivariant_choice (r : G →* (X ≃ᵢ X)) (r' : G →* (Y ≃ᵢ Y))
    (hfree : ∀ g x, r g x = x → g = 1) (W : X → Y → Prop)
    (hW : ∀ g x y, W x y → W (r g x) (r' g y)) (hex : ∀ x, ∃ y, W x y) :
    ∃ F : X → Y, (∀ g x, F (r g x) = r' g (F x)) ∧ ∀ x, W x (F x) := by
  let S : Setoid X :=
    ⟨fun p q => ∃ g, r g p = q, fun p => ⟨1, by simp⟩,
      fun {p q} ⟨g, hg⟩ => ⟨g⁻¹, by simp [← hg]⟩,
      fun {p q s} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by simp [hg, hh]⟩⟩
  let rep : X → X := fun p => (Quotient.mk S p).out
  choose α hα using fun p => (show ∃ g, r g (rep p) = p from Quotient.mk_out (s := S) p)
  choose F₀ hF₀ using hex
  have hrep : ∀ g p, rep (r g p) = rep p := fun g p =>
    congrArg Quotient.out (Quotient.sound (show S (r g p) p from ⟨g⁻¹, by simp⟩))
  have hαg : ∀ g p, α (r g p) = g * α p := fun g p => by
    have h : r (α (r g p)) (rep p) = r (g * α p) (rep p) := by
      conv_lhs => rw [← hrep g p, hα]
      simp [hα]
    have h' : r ((g * α p)⁻¹ * α (r g p)) (rep p) = rep p := by
      rw [map_mul, IsometryEquiv.mul_apply, h, map_inv, IsometryEquiv.inv_apply_self]
    exact (inv_mul_eq_one.1 (hfree _ _ h')).symm
  refine ⟨fun p => r' (α p) (F₀ (rep p)), fun g p => ?_, fun p => ?_⟩
  · simp only [hrep, hαg, map_mul, IsometryEquiv.mul_apply]
  · have h := hW (α p) _ _ (hF₀ (rep p))
    rwa [hα] at h

/-- A map that is bounded on steps of length one is coarsely Lipschitz, if any two points are
joined by equal steps. -/
theorem dist_map_le_of_step {F : X → Y} {S : ℝ}
    (hpart : ∀ x y : X, ∀ N : ℕ, 0 < N →
      ∃ c : ℕ → X, c 0 = x ∧ c N = y ∧ ∀ i, dist (c i) (c (i + 1)) = dist x y / N)
    (hstep : ∀ x y, dist x y ≤ 1 → dist (F x) (F y) ≤ S) (x y : X) :
    dist (F x) (F y) ≤ S * dist x y + 2 * S := by
  have hS : 0 ≤ S := dist_nonneg.trans (hstep x x (by simp))
  set N := ⌈dist x y⌉₊ + 1 with hN
  have hdN : dist x y ≤ N := (Nat.le_ceil _).trans (by simp [hN])
  obtain ⟨c, hc0, hcN, hc⟩ := hpart x y N (Nat.succ_pos _)
  have hwalk : ∀ i : ℕ, dist (F (c 0)) (F (c i)) ≤ i * S := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := hstep (c i) (c (i + 1))
        (by rw [hc]; exact (div_le_one (Nat.cast_pos.2 (Nat.succ_pos _))).2 hdN)
      push_cast
      linarith [dist_triangle (F (c 0)) (F (c i)) (F (c (i + 1)))]
  have hN2 : (N : ℝ) ≤ dist x y + 2 := by
    rw [hN]
    push_cast
    linarith [Nat.ceil_lt_add_one (dist_nonneg (x := x) (y := y))]
  have h := hwalk N
  rw [hc0, hcN] at h
  linarith [mul_le_mul_of_nonneg_right hN2 hS]

/-- The finiteness of the elements that move a point little does not depend on the points. -/
theorem finite_dist_apply_le (r : G →* (X ≃ᵢ X)) {p0 : X}
    (hfin : ∀ R, {g | dist (r g p0) p0 ≤ R}.Finite) (p q : X) (R : ℝ) :
    {g | dist (r g p) q ≤ R}.Finite :=
  (hfin (dist p0 p + R + dist q p0)).subset fun g hg => by
    have h := dist_triangle4 (r g p0) (r g p) q p0
    rw [(r g).dist_eq] at h
    exact h.trans (by linarith [hg.out])

/-- A family of elements of bounded displacement has bounded displacement in another action. -/
theorem exists_dist_apply_le (r : G →* (X ≃ᵢ X)) (r' : G →* (Y ≃ᵢ Y)) {p0 : X}
    (hfin : ∀ R, {g | dist (r g p0) p0 ≤ R}.Finite) (p q : X) (p' q' : Y) (R : ℝ) :
    ∃ D, ∀ g h, dist (r g p) (r h q) ≤ R → dist (r' g p') (r' h q') ≤ D := by
  obtain ⟨D, hD⟩ :=
    ((finite_dist_apply_le r hfin p q R).image fun g => dist (r' g p') q').bddAbove
  refine ⟨D, fun g h hgh => ?_⟩
  rw [← (r h).symm.dist_eq] at hgh
  rw [← (r' h).symm.dist_eq]
  refine le_trans ?_ (hD ⟨h⁻¹ * g, ?_, rfl⟩)
  · rw [IsometryEquiv.symm_apply_apply]
    simp only [map_mul, map_inv, IsometryEquiv.mul_apply]
    exact le_refl (dist ((r' h).symm (r' g p')) q')
  · rw [IsometryEquiv.symm_apply_apply] at hgh
    simp only [Set.mem_ofPred_eq, map_mul, map_inv]
    exact hgh

end general

/-- Two points of the same height range and of horizontal distance comparable to the height are
near each other. -/
theorem dist_le_of_height_le {x y : HalfSpaceModel n} {E M : ℝ} (hxy : x.height ≤ E * y.height)
    (hyx : y.height ≤ E * x.height) (hM : ‖horiz x - horiz y‖ ≤ M * x.height) :
    dist x y ≤ 1 + (M ^ 2 + E ^ 2) * E / 2 := by
  have hx := height_pos' x
  have hy := height_pos' y
  have hE0 : 0 < E := pos_of_mul_pos_left (hx.trans_le hxy) hy.le
  have hE1 : 1 ≤ E := by nlinarith [mul_le_mul_of_nonneg_left hyx hE0.le]
  have h1 : (x.height - y.height) ^ 2 ≤ (E * x.height) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith [le_mul_of_one_le_left hx.le hE1]
  have h2 : ‖horiz x - horiz y‖ ^ 2 ≤ (M * x.height) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  refine le_trans ((self_le_sinh_iff.2 dist_nonneg).trans (sinh_lt_cosh _).le) ?_
  rw [cosh_dist_horiz, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg (add_nonneg (sq_nonneg M) (sq_nonneg E))
    hx.le)]

/-- Points at distance at most one have comparable heights and horizontal distance at most a
multiple of the height. -/
theorem height_le_of_dist_le_one {x y : HalfSpaceModel n} (h : dist x y ≤ 1) :
    x.height ≤ exp 1 * y.height ∧ y.height ≤ exp 1 * x.height ∧
      ‖horiz x - horiz y‖ ≤ exp 1 * x.height := by
  have key : ∀ x y : HalfSpaceModel n, dist x y ≤ 1 → x.height ≤ exp 1 * y.height := fun x y h => by
    have h1 := height_mul_exp_neg_dist_le x y
    rw [exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_right (exp_le_exp.2 h) (height_pos' y).le
    have h3 := exp_pos (dist x y)
    field_simp at h1
    linarith
  refine ⟨key x y h, key y x (by rwa [dist_comm]), ?_⟩
  have h1 := norm_sub_le_height_mul_exp_dist x y
  have h2 : ‖horiz x - horiz y‖ ≤ ‖x.1 - y.1‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sub_sq_eq]
    nlinarith [sq_nonneg (x.height - y.height)]
  nlinarith [exp_le_exp.2 h, height_pos' x, exp_pos (1 : ℝ)]

/-- Equal steps along a segment. -/
theorem exists_partition_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E)
    (N : ℕ) (hN : 0 < N) :
    ∃ c : ℕ → E, c 0 = x ∧ c N = y ∧ ∀ i, dist (c i) (c (i + 1)) = dist x y / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨fun i => x + ((i : ℝ) / N) • (y - x), by simp, by simp [hN'.ne'], fun i => ?_⟩
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm, norm_sub_rev y x,
    Nat.cast_succ, ← sub_div, sub_add_cancel_left, norm_div, norm_neg, norm_one, norm_of_nonneg
      hN'.le]
  ring

/-- Two actions on Euclidean space, the first free, proper and cobounded, are intertwined by a
coarsely Lipschitz map. -/
theorem exists_horizontal_map (σ σ' : G →* (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)))
    (hfree : ∀ g v, σ g v = v → g = 1)
    {R : ℝ} (hco : ∀ v, ∃ g, ‖σ g 0 - v‖ ≤ R) (hfin : ∀ M, {g | dist (σ g 0) 0 ≤ M}.Finite) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ∃ S : ℝ, 0 ≤ S ∧
      (∀ g v, f (σ g v) = σ' g (f v)) ∧
      ∀ v w, ‖f v - f w‖ ≤ S * ‖v - w‖ + 2 * S := by
  obtain ⟨f, hf, hW⟩ := exists_equivariant_choice σ σ' hfree
    (fun v w => ∃ g, ‖σ g 0 - v‖ ≤ R ∧ w = σ' g 0)
    (by
      rintro h v w ⟨g, hg, rfl⟩
      refine ⟨h * g, ?_, by simp [IsometryEquiv.mul_apply]⟩
      rw [← dist_eq_norm] at hg ⊢
      rwa [map_mul, IsometryEquiv.mul_apply, (σ h).dist_eq])
    (fun v => let ⟨g, hg⟩ := hco v; ⟨_, g, hg, rfl⟩)
  obtain ⟨S, hS⟩ := exists_dist_apply_le σ σ' hfin 0 0 0 0 (2 * R + 1)
  have hstep : ∀ v w, dist v w ≤ 1 → dist (f v) (f w) ≤ S := fun v w hvw => by
    obtain ⟨g, hg, hfv⟩ := hW v
    obtain ⟨h, hh, hfw⟩ := hW w
    rw [hfv, hfw]
    rw [← dist_eq_norm] at hg hh
    exact hS g h (by linarith [dist_triangle4 (σ g 0) v w (σ h 0), dist_comm w (σ h 0)])
  refine ⟨f, S, dist_nonneg.trans (hstep 0 0 (by simp)), hf, fun v w => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact dist_map_le_of_step exists_partition_segment hstep v w

/-- The stabiliser of a cusp acts by isometries on its horizontal coordinates. -/
theorem exists_horizAction {P : Type*} [Group P] (r : P →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (hfix : ∀ g, boundaryMap (r g) (cuspPoint a) = cuspPoint a)
    (hh : ∀ g x, (a (r g x)).height = (a x).height) :
    ∃ σ : P →* (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
      ∀ g x, horiz (a (r g x)) = σ g (horiz (a x)) := by
  have hex : ∀ g, ∃ φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
      ∀ x, horiz (a (r g x)) = φ (horiz (a x)) := fun g => by
    obtain ⟨s, hs, L, b, hg⟩ := exists_eq_similarity_of_boundaryMap_infty
      (g := (a.symm.trans (r g)).trans a) (by
        rw [boundaryMap_trans, boundaryMap_trans, show boundaryMap a.symm ∞ = cuspPoint a from rfl,
          hfix, boundaryMap_cuspPoint])
    have hx : ∀ x, a (r g x) = similarity s hs L b (a x) := fun x => by simp [← hg]
    have hs1 : s = 1 := by
      have h := hh g (a.symm (mk' 0 1 one_pos))
      simpa [hx] using h
    exact ⟨L.toIsometryEquiv.trans (IsometryEquiv.addRight b), fun x => by simp [hx, hs1]⟩
  choose φ hφ using hex
  refine ⟨MonoidHom.mk' φ fun g h => IsometryEquiv.ext fun v => ?_, hφ⟩
  have := hφ (g * h) (a.symm (mk' v 1 one_pos))
  rw [map_mul, IsometryEquiv.mul_apply, hφ, hφ] at this
  simpa [IsometryEquiv.mul_apply] using this.symm

/-- One direction of the equivariant map: it is coarsely Lipschitz, and in every horoball it keeps
the height and acts on the horizontal coordinate alone. -/
theorem exists_equivariant_coarseLipschitz_of_cusps
    (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) {p0 q0 : HalfSpaceModel n}
    (hfree : ∀ g p, r g p = p → g = 1) (hfin : ∀ R, {g | dist (r g p0) p0 ≤ R}.Finite)
    {k : ℕ} {a a' : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {R R' : ℝ}
    (hC : IsCuspSystem r.range a p0 R) (hC' : IsCuspSystem r'.range a' q0 R')
    (hper : ∀ i g, r g ∈ cuspStab r.range (a i) ↔ r' g ∈ cuspStab r'.range (a' i)) :
    ∃ (L C : ℝ) (F : HalfSpaceModel n → HalfSpaceModel n)
      (f : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 ≤ L ∧ 0 ≤ C ∧ (∀ p q, dist (F p) (F q) ≤ L * dist p q + C) ∧
      (∀ g p, F (r g p) = r' g (F p)) ∧ ∀ i x, 1 ≤ (a i x).height →
        (a' i (F x)).height = (a i x).height ∧ horiz (a' i (F x)) = f i (horiz (a i x)) := by
  let P : Fin k → Subgroup G := fun i => (cuspStab r.range (a i)).comap r
  choose σ hσ using fun i => exists_horizAction (r.comp (P i).subtype) (a i) (fun g => g.2.2)
    (fun g x => hC.height_eq i _ g.2 x)
  choose σ' hσ' using fun i => exists_horizAction (r'.comp (P i).subtype) (a' i)
    (fun g => ((hper i g).1 g.2).2) (fun g x => hC'.height_eq i _ ((hper i g).1 g.2) x)
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply] at hσ hσ'
  set o : Fin k → HalfSpaceModel n := fun i => (a i).symm (mk' 0 1 one_pos) with ho
  have hfreeσ : ∀ i (g : P i) v, σ i g v = v → g = 1 := fun i g v hv => by
    refine Subtype.ext (hfree _ ((a i).symm (mk' v 1 one_pos)) ((a i).injective ?_))
    refine ext_horiz ?_ (hC.height_eq i _ g.2 _)
    rw [hσ]
    simpa using hv
  have hcoσ : ∀ i v, ∃ g : P i, ‖σ i g 0 - v‖ ≤ R := fun i v => by
    obtain ⟨γ, hγ, hv⟩ := hC.cocompact i v
    obtain ⟨g, rfl⟩ := hγ.1
    refine ⟨⟨g, hγ⟩, ?_⟩
    have := hσ i ⟨g, hγ⟩ (o i)
    simp only [ho, IsometryEquiv.apply_symm_apply, horiz_mk'] at this
    rwa [← this]
  have hfinσ : ∀ i M, {g : P i | dist (σ i g 0) 0 ≤ M}.Finite := fun i M => by
    refine ((finite_dist_apply_le r hfin (o i) (o i) (1 + (M ^ 2 + 1 ^ 2) * 1 / 2)).preimage
      Subtype.val_injective.injOn).subset fun g hg => ?_
    have h1 : (a i (r g (o i))).height = 1 := by simp [ho, hC.height_eq i _ g.2]
    change dist (r g (o i)) (o i) ≤ _
    rw [← (a i).dist_eq]
    refine dist_le_of_height_le (by rw [h1]; simp [ho]) (by rw [h1]; simp [ho]) ?_
    rw [hσ, h1]
    simpa [ho, ← dist_eq_norm] using hg.out
  choose f Sf hSf hfσ hf using fun i =>
    exists_horizontal_map (σ i) (σ' i) (hfreeσ i) (hcoσ i) (hfinσ i)
  let lift : Fin k → HalfSpaceModel n → HalfSpaceModel n := fun i x =>
    (a' i).symm (mk' (f i (horiz (a i x))) (a i x).height (height_pos' _))
  have hlift : ∀ i (g : P i) x, lift i (r g x) = r' g (lift i x) := fun i g x => by
    refine (a' i).injective (ext_horiz ?_ ?_)
    · simp only [lift, IsometryEquiv.apply_symm_apply, horiz_mk', hσ, hfσ, hσ']
    · rw [hC'.height_eq i _ ((hper i g).1 g.2)]
      simp [lift, hC.height_eq i _ g.2]
  let Deep : Fin k → G → HalfSpaceModel n → Prop := fun i g x => 1 ≤ (a i (r g⁻¹ x)).height
  -- two horoballs that are at distance at most one coincide
  have hsep : ∀ i j g h p q, Deep i g p → Deep j h q → dist p q ≤ 1 →
      i = j ∧ h⁻¹ * g ∈ P i := fun i j g h p q hp hq hpq => by
    have h1 : exp (-3) ≤ (1 : ℝ) := exp_le_one_iff.2 (by norm_num)
    have h2 := (height_le_of_dist_le_one
      (show dist (a j (r h⁻¹ q)) (a j (r h⁻¹ p)) ≤ 1 by
        rwa [IsometryEquiv.dist_eq, IsometryEquiv.dist_eq, dist_comm])).1
    refine hC.separated i j (r (h⁻¹ * g)) ⟨_, rfl⟩ (r g⁻¹ p) (h1.trans hp) ?_
    have hq1 : 1 ≤ (a j (r h⁻¹ q)).height := hq
    rw [← IsometryEquiv.mul_apply (r (h⁻¹ * g)), ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    calc exp (-3) ≤ exp (-1) * (a j (r h⁻¹ q)).height :=
          (exp_le_exp.2 (by norm_num)).trans (le_mul_of_one_le_right (exp_pos _).le hq1)
      _ ≤ exp (-1) * (exp 1 * (a j (r h⁻¹ p)).height) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  obtain ⟨F, hF, hW⟩ := exists_equivariant_choice r r' hfree
    (fun x y => (∃ i g, Deep i g x ∧ y = r' g (lift i (r g⁻¹ x))) ∨
      (¬ ∃ i g, Deep i g x) ∧ ∃ g, dist x (r g p0) ≤ R ∧ y = r' g q0)
    (by
      rintro h x y (⟨i, g, hg, rfl⟩ | ⟨hx, g, hg, rfl⟩)
      · exact .inl ⟨i, h * g, by simpa [Deep, IsometryEquiv.mul_apply] using hg,
          by simp [IsometryEquiv.mul_apply]⟩
      · refine .inr ⟨fun ⟨i, g', hg'⟩ => hx ⟨i, h⁻¹ * g', ?_⟩, h * g, ?_, ?_⟩
        · simpa [Deep, IsometryEquiv.mul_apply] using hg'
        · rwa [map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
        · simp [IsometryEquiv.mul_apply])
    (fun x => by
      by_cases hx : ∃ i g, Deep i g x
      · obtain ⟨i, g, hg⟩ := hx
        exact ⟨_, .inl ⟨i, g, hg, rfl⟩⟩
      · rcases hC.cover x with ⟨γ, ⟨g, rfl⟩, hg⟩ | ⟨i, γ, ⟨g, rfl⟩, hg⟩
        · exact ⟨_, .inr ⟨hx, g, hg, rfl⟩⟩
        · exact absurd ⟨i, g⁻¹, by simpa [Deep] using hg⟩ hx)
  have hdeep : ∀ i x, 1 ≤ (a i x).height → F x = lift i x := fun i x hx => by
    have hx1 : Deep i 1 x := by simpa [Deep] using hx
    rcases hW x with ⟨j, g, hg, hFx⟩ | ⟨hno, -⟩
    · obtain ⟨rfl, hk⟩ := hsep j i g 1 x x hg hx1 (by simp)
      rw [inv_one, one_mul] at hk
      rw [hFx, ← hlift j ⟨g, hk⟩]
      simp
    · exact absurd ⟨i, 1, hx1⟩ hno
  -- the bounds on steps of length one
  obtain ⟨S₀, hS₀⟩ := exists_dist_apply_le r r' hfin p0 p0 q0 q0 (2 * R + 1)
  set D₁ := 1 + (|R| ^ 2 + exp 1 ^ 2) * exp 1 / 2 with hD₁
  choose D hD using fun i =>
    exists_dist_apply_le r r' hfin (o i) p0 ((a' i).symm (mk' 0 1 one_pos)) q0 (D₁ + 1 + R)
  set D₂ : Fin k → ℝ := fun i =>
    1 + ((Sf i * |R| + 2 * Sf i + ‖f i 0‖) ^ 2 + exp 1 ^ 2) * exp 1 / 2 with hD₂
  set D₃ : Fin k → ℝ := fun i => 1 + ((Sf i * exp 1 + 2 * Sf i) ^ 2 + exp 1 ^ 2) * exp 1 / 2
  set S := |S₀| + ∑ i, (|D i| + |D₂ i| + |D₃ i|) with hS
  have hSi : ∀ i, |D i| + |D₂ i| + |D₃ i| ≤ S := fun i => by
    have := Finset.single_le_sum (f := fun i => |D i| + |D₂ i| + |D₃ i|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    linarith [abs_nonneg S₀]
  have hmix : ∀ p q i g, Deep i g p → (¬ ∃ i g, Deep i g q) → dist p q ≤ 1 →
      dist (F p) (F q) ≤ S := fun p q i g hp hq hpq => by
    rcases hW q with ⟨j, h, hh, -⟩ | ⟨-, h, hh, hFq⟩
    · exact absurd ⟨j, h, hh⟩ hq
    set x := r g⁻¹ p with hx
    set y := r g⁻¹ q with hy
    have hxy : dist (a i x) (a i y) ≤ 1 := by
      rwa [hx, hy, IsometryEquiv.dist_eq, IsometryEquiv.dist_eq]
    have ht : (a i x).height ≤ exp 1 := by
      refine (height_le_of_dist_le_one hxy).1.trans ?_
      exact mul_le_of_le_one_right (exp_pos _).le (le_of_not_ge fun hle => hq ⟨i, g, hle⟩)
    obtain ⟨c, hc⟩ := hcoσ i (horiz (a i x))
    have ho1 : (a i (r c (o i))).height = 1 := by simp [ho, hC.height_eq i _ c.2]
    have hRabs : R ≤ |R| * (a i x).height :=
      (le_abs_self R).trans (le_mul_of_one_le_right (abs_nonneg _) hp)
    have h1 : dist x (r c (o i)) ≤ D₁ := by
      rw [← (a i).dist_eq]
      refine dist_le_of_height_le (by rwa [ho1, mul_one])
        (by rw [ho1]; exact one_le_mul_of_one_le_of_one_le (one_le_exp zero_le_one) hp) ?_
      rw [hσ, ho, IsometryEquiv.apply_symm_apply, horiz_mk', norm_sub_rev]
      exact hc.trans hRabs
    have h2 : dist (r (g * c) (o i)) (r h p0) ≤ D₁ + 1 + R := by
      rw [map_mul, IsometryEquiv.mul_apply]
      have hgx : dist (r g (r c (o i))) p ≤ D₁ := by
        rw [dist_comm] at h1
        rw [← (r g).symm.dist_eq, IsometryEquiv.symm_apply_apply]
        rw [hx, map_inv] at h1
        exact h1
      linarith [dist_triangle4 (r g (r c (o i))) p q (r h p0)]
    have h3 := hD i (g * c) h h2
    rw [map_mul, IsometryEquiv.mul_apply] at h3
    have hFp : F p = r' g (lift i x) := by
      rw [← hdeep i x hp, ← hF, hx]
      simp
    have h4 : dist (F p) (r' g (r' c ((a' i).symm (mk' 0 1 one_pos)))) ≤ D₂ i := by
      rw [hFp, (r' g).dist_eq, ← (a' i).dist_eq]
      have ho2 : (a' i (r' c ((a' i).symm (mk' 0 1 one_pos)))).height = 1 := by
        simp [hC'.height_eq i _ ((hper i c).1 c.2)]
      simp only [lift, IsometryEquiv.apply_symm_apply]
      refine dist_le_of_height_le (by rw [height_mk', ho2, mul_one]; exact ht)
        (by rw [height_mk', ho2]; exact one_le_mul_of_one_le_of_one_le (one_le_exp zero_le_one) hp)
        ?_
      rw [horiz_mk', height_mk', hσ', IsometryEquiv.apply_symm_apply, horiz_mk']
      refine le_trans ?_ (le_mul_of_one_le_right (by have := hSf i; positivity) hp)
      have h5 : ‖f i (σ i c 0) - σ' i c 0‖ = ‖f i 0‖ := by
        rw [hfσ, ← dist_eq_norm, (σ' i c).dist_eq, dist_zero_right]
      have h6 := hf i (horiz (a i x)) (σ i c 0)
      rw [norm_sub_rev (horiz (a i x))] at h6
      have h7 := mul_le_mul_of_nonneg_left (hc.trans (le_abs_self R)) (hSf i)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f i (horiz (a i x))) (f i (σ i c 0))
        (σ' i c 0)]
    rw [hFq]
    linarith [dist_triangle (F p) (r' g (r' c ((a' i).symm (mk' 0 1 one_pos)))) (r' h q0),
      hSi i, le_abs_self (D i), le_abs_self (D₂ i), abs_nonneg (D₃ i)]
  have hstep : ∀ p q, dist p q ≤ 1 → dist (F p) (F q) ≤ S := fun p q hpq => by
    by_cases hq : ∃ i g, Deep i g q <;> by_cases hp : ∃ i g, Deep i g p
    · obtain ⟨i, g, hg⟩ := hp
      obtain ⟨j, h, hh⟩ := hq
      obtain ⟨rfl, hk⟩ := hsep i j g h p q hg hh hpq
      have hFp : F p = r' g (lift i (r g⁻¹ p)) := by rw [← hdeep i _ hg, ← hF]; simp
      have hh' : 1 ≤ (a i (r g⁻¹ q)).height := by
        have := hC.height_eq i _ hk (r g⁻¹ q)
        simp [IsometryEquiv.mul_apply] at this
        simp only [Deep, map_inv] at hh ⊢
        rw [← this]
        exact hh
      have hFq : F q = r' g (lift i (r g⁻¹ q)) := by rw [← hdeep i _ hh', ← hF]; simp
      obtain ⟨h1, h2, h3⟩ := height_le_of_dist_le_one
        (show dist (a i (r g⁻¹ p)) (a i (r g⁻¹ q)) ≤ 1 by
          rwa [IsometryEquiv.dist_eq, IsometryEquiv.dist_eq])
      rw [hFp, hFq, (r' g).dist_eq, ← (a' i).dist_eq]
      simp only [lift, IsometryEquiv.apply_symm_apply]
      refine (dist_le_of_height_le (E := exp 1) (M := Sf i * exp 1 + 2 * Sf i)
        (by simpa using h1) (by simpa using h2) ?_).trans
        ((le_abs_self (D₃ i)).trans (by linarith [hSi i, abs_nonneg (D i), abs_nonneg (D₂ i)]))
      rw [horiz_mk', horiz_mk', height_mk']
      refine (hf i _ _).trans ?_
      rw [add_mul, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left h3 (hSf i))
        (le_mul_of_one_le_right (by linarith [hSf i]) hg)
    · obtain ⟨j, h, hh⟩ := hq
      rw [dist_comm]
      exact hmix q p j h hh hp (by rwa [dist_comm])
    · obtain ⟨i, g, hg⟩ := hp
      exact hmix p q i g hg hq hpq
    · rcases hW p with ⟨i, g, hg, -⟩ | ⟨-, g, hg, hFp⟩
      · exact absurd ⟨i, g, hg⟩ hp
      rcases hW q with ⟨j, h, hh, -⟩ | ⟨-, h, hh, hFq⟩
      · exact absurd ⟨j, h, hh⟩ hq
      rw [hFp, hFq]
      refine (hS₀ g h ?_).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)))
      linarith [dist_triangle4 (r g p0) p q (r h p0), dist_comm p (r g p0), dist_comm q (r h p0)]
  have hS0 : 0 ≤ S := by positivity
  refine ⟨S, 2 * S, F, f, hS0, by linarith, dist_map_le_of_step
    (fun x y N hN => exists_partition_dist x y hN) hstep, hF, fun i x hx => ?_⟩
  simp [hdeep i x hx, lift]

/-- The cusps of a system may be renumbered and replaced by translates under the group. -/
theorem IsCuspSystem.reindex {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {k k' : ℕ}
    {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p0 : HalfSpaceModel n} {R : ℝ}
    (hC : IsCuspSystem Γ a p0 R) (e : Fin k' ≃ Fin k)
    {c : Fin k' → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} (hc : ∀ i, c i ∈ Γ) :
    IsCuspSystem Γ (fun i => (c i).symm.trans (a (e i))) p0 R := by
  have hpt : ∀ i, cuspPoint ((c i).symm.trans (a (e i))) =
      boundaryMap (c i) (cuspPoint (a (e i))) :=
    fun i => boundaryMap_trans (a (e i)).symm (c i) ∞
  have hstab : ∀ i g, g ∈ cuspStab Γ ((c i).symm.trans (a (e i))) ↔
      (c i)⁻¹ * g * c i ∈ cuspStab Γ (a (e i)) := fun i g => by
    simp only [mem_cuspStab, hpt, boundaryMap_mul]
    rw [show (c i)⁻¹ = (c i).symm from rfl]
    constructor
    · rintro ⟨hg, hfix⟩
      exact ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (hc i)) hg) (hc i), by
        rw [hfix, boundaryMap_symm_apply]⟩
    · rintro ⟨hg, hfix⟩
      exact ⟨by simpa [← show (c i)⁻¹ = (c i).symm from rfl, mul_assoc] using
          Γ.mul_mem (Γ.mul_mem (hc i) hg) (Γ.inv_mem (hc i)),
        (boundaryMap_bijective (c i).symm).1 (by rw [hfix, boundaryMap_symm_apply])⟩
  refine ⟨fun x => ?_, fun i g hg x => ?_, fun i j g hg x hi hj => ?_, fun i v => ?_,
    fun g hg h1 hs => ?_⟩
  · refine (hC.cover x).imp id fun ⟨i, g, hg, hx⟩ => ?_
    obtain ⟨i, rfl⟩ := e.surjective i
    exact ⟨i, c i * g, Γ.mul_mem (hc i) hg, by simpa [IsometryEquiv.mul_apply] using hx⟩
  · simpa [IsometryEquiv.mul_apply, ← show (c i)⁻¹ = (c i).symm from rfl] using
      hC.height_eq _ _ ((hstab i g).1 hg) ((c i).symm x)
  · obtain ⟨hij, hk⟩ := hC.separated (e i) (e j) _
      (Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (hc j)) hg) (hc i)) ((c i).symm x) hi
      (by simpa [IsometryEquiv.mul_apply, ← show (c j)⁻¹ = (c j).symm from rfl] using hj)
    obtain rfl := e.injective hij
    exact ⟨rfl, (hstab i g).2 hk⟩
  · obtain ⟨g, hg, hv⟩ := hC.cocompact (e i) v
    refine ⟨c i * g * (c i)⁻¹, (hstab i _).2 (by simpa [mul_assoc] using hg), ?_⟩
    change ‖horiz (a (e i) ((c i)⁻¹ ((c i * g * (c i)⁻¹)
      (c i ((a (e i)).symm (mk' 0 1 one_pos)))))) - v‖ ≤ R
    simpa [IsometryEquiv.mul_apply] using hv
  · obtain ⟨i, h, hh, hmem⟩ := hC.exists_cusp g hg h1 hs
    obtain ⟨i, rfl⟩ := e.surjective i
    refine ⟨i, h * (c i)⁻¹, Γ.mul_mem hh (Γ.inv_mem (hc i)), ?_⟩
    rw [boundaryMap_mul, hpt, show (c i)⁻¹ = (c i).symm from rfl, boundaryMap_symm_apply]
    exact hmem

/-- A map that commutes with an action and preserves every horoball with its heights moves
every point by a bounded distance. -/
theorem exists_dist_self_le_of_cusps (r : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    {p0 : HalfSpaceModel n} {k : ℕ} {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {R : ℝ}
    (hC : IsCuspSystem r.range a p0 R) {L C : ℝ} (hL : 0 ≤ L)
    {K : HalfSpaceModel n → HalfSpaceModel n}
    (hK : ∀ p q, dist (K p) (K q) ≤ L * dist p q + C) (hKr : ∀ g p, K (r g p) = r g (K p))
    (h : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hKh : ∀ i x, 1 ≤ (a i x).height →
      (a i (K x)).height = (a i x).height ∧ horiz (a i (K x)) = h i (horiz (a i x))) :
    ∃ B, ∀ x, dist (K x) x ≤ B := by
  have hnear : ∀ z x g E, dist x (r g z) ≤ E → dist (K x) x ≤ L * E + C + dist (K z) z + E :=
    fun z x g E hE => by
      have h1 := (hK x (r g z)).trans (add_le_add_left (mul_le_mul_of_nonneg_left hE hL) C)
      have h2 := dist_triangle4 (K x) (K (r g z)) (r g z) x
      rw [dist_comm (r g z) x, hKr g z, (r g).dist_eq] at h2
      rw [hKr g z] at h1
      linarith
  set o : Fin k → HalfSpaceModel n := fun i => (a i).symm (mk' 0 1 one_pos) with ho
  set E₁ := 1 + (|R| ^ 2 + 1 ^ 2) * 1 / 2 with hE₁
  set B₁ : Fin k → ℝ := fun i => L * E₁ + C + dist (K (o i)) (o i) + E₁ with hB₁
  refine ⟨|L * R + C + dist (K p0) p0 + R| + ∑ i, |B₁ i|, fun x => ?_⟩
  rcases hC.cover x with ⟨γ, ⟨g, rfl⟩, hg⟩ | ⟨i, γ, ⟨g, rfl⟩, hg⟩
  · exact (hnear p0 x g R hg).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)))
  rw [← (r g).dist_eq, ← hKr]
  set y := r g x
  have hsum : dist (K y) y ≤ B₁ i → dist (K y) y ≤ |L * R + C + dist (K p0) p0 + R| +
      ∑ i, |B₁ i| := fun hy => by
    have := Finset.single_le_sum (f := fun i => |B₁ i|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [le_abs_self (B₁ i), abs_nonneg (L * R + C + dist (K p0) p0 + R)]
  refine hsum ?_
  set z := (a i).symm (mk' (horiz (a i y)) 1 one_pos) with hz
  have hz1 : 1 ≤ (a i z).height := by simp [hz]
  obtain ⟨γ, hγ, hv⟩ := hC.cocompact i (horiz (a i y))
  obtain ⟨c, rfl⟩ := hγ.1
  have hzB : dist (K z) z ≤ B₁ i := by
    refine hnear (o i) z c E₁ ?_
    rw [← (a i).dist_eq]
    have h1 : (a i (r c (o i))).height = 1 := by simp [ho, hC.height_eq i _ hγ]
    refine dist_le_of_height_le (by simp [hz, h1]) (by simp [hz, h1]) ?_
    simp only [hz, IsometryEquiv.apply_symm_apply, horiz_mk', height_mk', mul_one]
    rw [norm_sub_rev]
    exact hv.trans (le_abs_self R)
  refine le_trans ?_ hzB
  -- at a greater height the same horizontal displacement is shorter
  rw [← (a i).dist_eq (K y), ← (a i).dist_eq (K z)]
  refine (cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 dist_nonneg)).1 ?_
  rw [cosh_dist_horiz, cosh_dist_horiz, (hKh i y hg).1, (hKh i y hg).2, (hKh i z hz1).1,
    (hKh i z hz1).2]
  simp only [hz, IsometryEquiv.apply_symm_apply, horiz_mk', height_mk', sub_self,
    add_le_add_iff_left]
  refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
  nlinarith

/-- Two free proper actions of a group with systems of cusps whose stabilisers correspond are
intertwined by a coarsely bilipschitz map that is coarsely onto. -/
theorem exists_equivariant_coarseBilipschitz_of_cusps
    (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) {p0 q0 : HalfSpaceModel n}
    (hfree : ∀ g p, r g p = p → g = 1) (hfin : ∀ R, {g | dist (r g p0) p0 ≤ R}.Finite)
    (hfree' : ∀ g p, r' g p = p → g = 1) (hfin' : ∀ R, {g | dist (r' g q0) q0 ≤ R}.Finite)
    {k k' : ℕ} {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {a' : Fin k' → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {R R' : ℝ}
    (hC : IsCuspSystem r.range a p0 R) (hC' : IsCuspSystem r'.range a' q0 R')
    (e : Fin k ≃ Fin k') (h : Fin k → G)
    (he : ∀ i g, r g ∈ cuspStab r.range (a i) ↔
      r' ((h i)⁻¹ * g * h i) ∈ cuspStab r'.range (a' (e i))) :
    ∃ L C : ℝ, ∃ F : HalfSpaceModel n → HalfSpaceModel n, 1 ≤ L ∧ 0 ≤ C ∧
      (∀ p q, dist (F p) (F q) ≤ L * dist p q + C) ∧
      (∀ p q, dist p q / L - C ≤ dist (F p) (F q)) ∧ (∀ g p, F (r g p) = r' g (F p)) ∧
      ∃ B, ∀ z, ∃ p, dist (F p) z ≤ B := by
  set b := fun i => (r' (h i)).symm.trans (a' (e i)) with hb
  have hCb : IsCuspSystem r'.range b q0 R' := hC'.reindex e fun i => ⟨h i, rfl⟩
  have hper : ∀ i g, r g ∈ cuspStab r.range (a i) ↔ r' g ∈ cuspStab r'.range (b i) := fun i g => by
    rw [he, mem_cuspStab, mem_cuspStab, hb,
      show cuspPoint ((r' (h i)).symm.trans (a' (e i))) =
          boundaryMap (r' (h i)) (cuspPoint (a' (e i))) from
        boundaryMap_trans (a' (e i)).symm (r' (h i)) ∞]
    simp only [map_mul, map_inv, boundaryMap_mul, MonoidHom.mem_range, exists_apply_eq_apply,
      true_and]
    rw [show (r' (h i))⁻¹ = (r' (h i)).symm from rfl]
    refine ⟨fun hx => ?_, fun hx => ⟨⟨(h i)⁻¹ * g * h i, by simp; rfl⟩, ?_⟩⟩
    · exact (boundaryMap_bijective (r' (h i)).symm).1 (by rw [hx.2, boundaryMap_symm_apply])
    · rw [hx, boundaryMap_symm_apply]
  obtain ⟨L₁, C₁, F, f, hL₁, hC₁, hF, hFr, hFf⟩ :=
    exists_equivariant_coarseLipschitz_of_cusps r r' hfree hfin hC hCb hper
  obtain ⟨L₂, C₂, F', f', hL₂, hC₂, hF', hFr', hFf'⟩ :=
    exists_equivariant_coarseLipschitz_of_cusps r' r hfree' hfin' hCb hC fun i g => (hper i g).symm
  obtain ⟨B, hB⟩ := exists_dist_self_le_of_cusps r hC (L := L₂ * L₁) (C := L₂ * C₁ + C₂)
    (by positivity) (K := fun x => F' (F x))
    (fun p q => (hF' _ _).trans (by linarith [mul_le_mul_of_nonneg_left (hF p q) hL₂]))
    (fun g p => by rw [hFr, hFr']) (fun i v => f' i (f i v))
    (fun i x hx => by
      obtain ⟨h1, h2⟩ := hFf i x hx
      obtain ⟨h3, h4⟩ := hFf' i (F x) (h1 ▸ hx)
      exact ⟨h3.trans h1, h4.trans (congrArg (f' i) h2)⟩)
  have hB0 : 0 ≤ B := dist_nonneg.trans (hB p0)
  obtain ⟨B', hB'⟩ := exists_dist_self_le_of_cusps r' hCb (L := L₁ * L₂) (C := L₁ * C₂ + C₁)
    (by positivity) (K := fun z => F (F' z))
    (fun p q => (hF _ _).trans (by linarith [mul_le_mul_of_nonneg_left (hF' p q) hL₁]))
    (fun g p => by rw [hFr', hFr]) (fun i v => f i (f' i v))
    (fun i z hz => by
      obtain ⟨h1, h2⟩ := hFf' i z hz
      obtain ⟨h3, h4⟩ := hFf i (F' z) (h1 ▸ hz)
      exact ⟨h3.trans h1, h4.trans (congrArg (f i) h2)⟩)
  set L := max 1 (max L₁ L₂) with hL
  set C := C₁ + C₂ + 2 * B with hCdef
  refine ⟨L, C, F, le_max_left _ _, by linarith, fun p q => ?_, fun p q => ?_, hFr, B',
    fun z => ⟨F' z, hB' z⟩⟩
  · have hA : L₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    linarith [hF p q, mul_le_mul_of_nonneg_right hA (dist_nonneg (x := p) (y := q))]
  · have hA : L₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right hA (dist_nonneg (x := F p) (y := F q))
    have h4 := dist_triangle4 p (F' (F p)) (F' (F q)) q
    have h5 : dist p q ≤ L * dist (F p) (F q) + C := by
      linarith [hF' (F p) (F q), hB p, hB q, dist_comm p (F' (F p))]
    have hL1 : 1 ≤ L := le_max_left _ _
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_left (show 0 ≤ C by linarith) hL1]

end Hyperbolic.HalfSpaceModel
