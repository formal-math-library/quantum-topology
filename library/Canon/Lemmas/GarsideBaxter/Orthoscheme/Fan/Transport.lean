import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Local
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Proper
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Transport
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Fans of isomorphic spaces and of products

A linear equivalence carries a fan isometrically to the fan of the image subspaces. The fan of the
products of the members of two sets of subspaces is the Euclidean product of their fans: a broken
line of the product projects to broken lines of the factors, and two broken lines, one in each
factor, are subdivided in proportion to their lengths, each pair of pieces then spanning a
straight segment of the product fan.

* `GarsideBaxter.Orthoscheme.Fan.mapIsometry`: the fan along a linear equivalence.
* `GarsideBaxter.Orthoscheme.Fan.prodIsometry`: the fan of products.
* `GarsideBaxter.Orthoscheme.Fan.sumIsometry`: the fan of sums along a decomposition in two
  complementary subspaces.
-/

open Module

namespace GarsideBaxter.Orthoscheme

variable {K : Type*} [Field K] {V W V₁ V₂ : Type*} [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup W] [Module K W] [Finite W] [AddCommGroup V₁] [Module K V₁] [Finite V₁]
  [AddCommGroup V₂] [Module K V₂] [Finite V₂]

namespace Fan

variable {P : Set (Submodule K V)}

/-- A linear equivalence that sends the members of `P` into `Q` maps the fans. -/
noncomputable def mapFun (e : V ≃ₗ[K] W) {Q : Set (Submodule K W)}
    (h : ∀ U ∈ P, U.map (e : V →ₗ[K] W) ∈ Q) (p : Fan P) : Fan Q :=
  ⟨p.flag.map e, fun s => (WeightedFlag.level_map e p.flag s).symm ▸ h _ (p.level_mem s)⟩

/-- A linear equivalence does not increase the distances of fans. -/
theorem dist_mapFun_le (e : V ≃ₗ[K] W) {Q : Set (Submodule K W)}
    (h : ∀ U ∈ P, U.map (e : V →ₗ[K] W) ∈ Q) (p q : Fan P) :
    dist (mapFun e h p) (mapFun e h q) ≤ dist p q := by
  refine (dist_map_le (C := 1) zero_le_one (fun a b hab => ?_) p q).trans_eq (one_mul _)
  rw [one_mul, ← WeightedFlag.dist_map e a.flag b.flag]
  exact (dist_eq_of_comonotone (p := mapFun e h a) (q := mapFun e h b) fun x y => @hab _ _).le

/-- A linear equivalence carrying `P` onto `Q` is an isometry of their fans. -/
noncomputable def mapIsometry (e : V ≃ₗ[K] W) {Q : Set (Submodule K W)}
    (h : ∀ U, U.map (e : V →ₗ[K] W) ∈ Q ↔ U ∈ P) : Fan P ≃ᵢ Fan Q :=
  have h' : ∀ U ∈ Q, U.map (e.symm : W →ₗ[K] V) ∈ P := fun U hU => by
    rwa [← h, ← Submodule.map_comp, e.comp_symm, Submodule.map_id]
  have left : ∀ p, mapFun e.symm h' (mapFun e (fun U => (h U).2) p) = p := fun p =>
    Fan.ext (WeightedFlag.ext (funext fun x => congrArg p.flag (e.symm_apply_apply x)))
  { toFun := mapFun e fun U => (h U).2
    invFun := mapFun e.symm h'
    left_inv := left
    right_inv := fun q =>
      Fan.ext (WeightedFlag.ext (funext fun x => congrArg q.flag (e.apply_symm_apply x)))
    isometry_toFun := Isometry.of_dist_eq fun p q => (dist_mapFun_le e _ p q).antisymm <| by
      conv_lhs => rw [← left p, ← left q]
      exact dist_mapFun_le _ _ _ _ }

section Prod

variable {P : Set (Submodule K V₁)} {Q : Set (Submodule K V₂)}

/-- The point of the fan of products with two given components. -/
noncomputable def pair (p : Fan P) (q : Fan Q) : Fan (Set.image2 (fun A B => A.prod B) P Q) :=
  ⟨p.flag.prod q.flag, fun s =>
    ⟨_, p.level_mem s, _, q.level_mem s, (p.flag.level_prod q.flag s).symm⟩⟩

/-- Two steps, one in each factor, span a straight segment in the fan of products. -/
theorem dist_pair_le_step {p p' : Fan P} {q q' : Fan Q} (hp : p.flag.Comonotone p'.flag)
    (hq : q.flag.Comonotone q'.flag) :
    dist (pair p q) (pair p' q') ≤ √(dist p.flag p'.flag ^ 2 + dist q.flag q'.flag ^ 2) := by
  refine (dist_eq_dist_flag fun t ⟨h0, h1⟩ s => ?_).trans_le
    ((Real.sqrt_sq dist_nonneg).symm.trans
      (congrArg Real.sqrt (WeightedFlag.dist_sq_prod _ _ _ _))).le
  obtain ⟨b, a, c, ha, hc⟩ := WeightedFlag.exists_common_adapted p.flag p'.flag
  obtain ⟨b', a', c', ha', hc'⟩ := WeightedFlag.exists_common_adapted q.flag q'.flag
  have hseg := WeightedFlag.adapted_segment (ha.prod ha') (hc.prod hc') h0 h1
  have hsum := (WeightedFlag.adapted_segment ha hc h0 h1).prod
    (WeightedFlag.adapted_segment ha' hc' h0 h1)
  have hval : (fun i => (1 - t) * Sum.elim a a' i + t * Sum.elim c c' i) =
      Sum.elim (fun i => (1 - t) * a i + t * c i) fun i => (1 - t) * a' i + t * c' i := by
    funext i; cases i <;> rfl
  change ((p.flag.prod q.flag).segment (p'.flag.prod q'.flag) t).level s ∈ _
  rw [hval] at hseg
  rw [hseg.eq hsum, WeightedFlag.level_prod]
  refine ⟨_, ?_, _, ?_, rfl⟩
  · exact hp.level_segment_mem p.level_mem p'.level_mem h0 h1 s
  · exact hq.level_segment_mem q.level_mem q'.level_mem h0 h1 s

/-- Splitting a pair of lengths in one proportion splits their Euclidean norm. -/
private theorem sqrt_add_sqrt_proportional {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (x y : ℝ) :
    √((μ * x) ^ 2 + (μ * y) ^ 2) + √(((1 - μ) * x) ^ 2 + ((1 - μ) * y) ^ 2) =
      √(x ^ 2 + y ^ 2) := by
  rw [mul_pow, mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0, Real.sqrt_sq (sub_nonneg.2 h1)]
  ring

/-- A step in the first factor and a broken line in the second. -/
theorem dist_pair_le_of_step {p p' : Fan P} (hp : p.flag.Comonotone p'.flag) {q q' : Fan Q}
    {L : ℝ} (hq : IsBrokenLine q q' L) :
    dist (pair p q) (pair p' q') ≤ √(dist p.flag p'.flag ^ 2 + L ^ 2) := by
  induction hq generalizing p with
  | refl q =>
    refine (dist_pair_le_step hp q.flag.comonotone_self).trans_eq ?_
    rw [dist_self]
  | @cons q r q' M hqr hrq ih =>
    set l := dist p.flag p'.flag
    set e := dist q.flag r.flag
    have hM := dist_nonneg.trans hrq.dist_flag_le
    have hμ0 : 0 ≤ e / (e + M) := div_nonneg dist_nonneg (by positivity)
    have hμ1 : e / (e + M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have he : e / (e + M) * (e + M) = e :=
      div_mul_cancel_of_imp fun hz => by linarith [dist_nonneg (x := q.flag) (y := r.flag)]
    obtain ⟨x, hpx, hxp, e₁, e₂⟩ := Fan.exists_cut_step hp hμ0 hμ1
    refine (dist_triangle _ (pair x r) _).trans ((add_le_add (dist_pair_le_step hpx hqr)
      (ih hxp)).trans_eq ?_)
    have key := sqrt_add_sqrt_proportional hμ0 hμ1 l (e + M)
    rw [he, show (1 - e / (e + M)) * (e + M) = M by
      rw [sub_mul, one_mul, he, add_sub_cancel_left]] at key
    rwa [e₁, e₂]

/-- Two broken lines, one in each factor, bound the distance by the norm of their lengths. -/
theorem dist_pair_le_of_isBrokenLine {p p' : Fan P} {q q' : Fan Q} {L M : ℝ}
    (hp : IsBrokenLine p p' L) (hq : IsBrokenLine q q' M) :
    dist (pair p q) (pair p' q') ≤ √(L ^ 2 + M ^ 2) := by
  induction hp generalizing q M with
  | refl p =>
    exact (dist_pair_le_of_step p.flag.comonotone_self hq).trans_eq
      (by rw [dist_self])
  | @cons p r p' L hpr hrp ih =>
    set l := dist p.flag r.flag
    have hL := dist_nonneg.trans hrp.dist_flag_le
    have hM := dist_nonneg.trans hq.dist_flag_le
    have hμ0 : 0 ≤ l / (l + L) := div_nonneg dist_nonneg (by positivity)
    have hμ1 : l / (l + L) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hl : l / (l + L) * (l + L) = l :=
      div_mul_cancel_of_imp fun hz => by linarith [dist_nonneg (x := p.flag) (y := r.flag)]
    obtain ⟨x, hqx, hxq⟩ :=
      hq.exists_split (mul_nonneg hμ0 hM) (mul_le_of_le_one_left hM hμ1)
    refine (dist_triangle _ (pair r x) _).trans ((add_le_add (dist_pair_le_of_step hpr hqx)
      (ih hxq)).trans_eq ?_)
    have key := sqrt_add_sqrt_proportional hμ0 hμ1 (l + L) M
    rwa [hl, show (1 - l / (l + L)) * (l + L) = L by
      rw [sub_mul, one_mul, hl, add_sub_cancel_left], sub_mul, one_mul] at key

/-- The distance of two points of the fan of products is at most that of their components. -/
theorem dist_pair_le (p p' : Fan P) (q q' : Fan Q) :
    dist (pair p q) (pair p' q') ≤ √(dist p p' ^ 2 + dist q q' ^ 2) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨L, hL, hp⟩ := exists_isBrokenLine_lt p p' (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hq⟩ := exists_isBrokenLine_lt q q' (lt_add_of_pos_right _ (half_pos hε))
  refine (dist_pair_le_of_isBrokenLine hp hq).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (dist p p')) (sq_nonneg (dist q q')))
  have h₁ : dist p p' ≤ √(dist p p' ^ 2 + dist q q' ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : dist q q' ≤ √(dist p p' ^ 2 + dist q q' ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  nlinarith [pow_le_pow_left₀ (dist_nonneg.trans hp.dist_flag_le) hL.le 2,
    pow_le_pow_left₀ (dist_nonneg.trans hq.dist_flag_le) hM.le 2,
    mul_le_mul_of_nonneg_left h₁ hε.le, mul_le_mul_of_nonneg_left h₂ hε.le]

/-- The first component of a point of the fan of products. -/
noncomputable def fst (u : Fan (Set.image2 (fun A B => A.prod B) P Q)) : Fan P :=
  ⟨u.flag.restrict (LinearMap.inl K V₁ V₂) LinearMap.inl_injective, fun s => by
    obtain ⟨A, hA, B, -, h⟩ := u.level_mem s
    rwa [WeightedFlag.level_restrict, ← h, Submodule.prod_comap_inl]⟩

/-- The second component of a point of the fan of products. -/
noncomputable def snd (u : Fan (Set.image2 (fun A B => A.prod B) P Q)) : Fan Q :=
  ⟨u.flag.restrict (LinearMap.inr K V₁ V₂) LinearMap.inr_injective, fun s => by
    obtain ⟨A, -, B, hB, h⟩ := u.level_mem s
    rwa [WeightedFlag.level_restrict, ← h, Submodule.prod_comap_inr]⟩

omit [Finite V₁] [Finite V₂] in
/-- A point of the fan of products is the pair of its components. -/
theorem pair_fst_snd (u : Fan (Set.image2 (fun A B => A.prod B) P Q)) :
    pair (fst u) (snd u) = u := by
  refine Fan.ext (WeightedFlag.eq_of_level_eq fun s => ?_)
  obtain ⟨A, -, B, -, h⟩ := u.level_mem s
  simp only [pair, fst, snd, WeightedFlag.level_prod, WeightedFlag.level_restrict, ← h,
    Submodule.prod_comap_inl, Submodule.prod_comap_inr]

/-- The distance in a Euclidean product of fans. -/
theorem dist_prodLp (x y : WithLp 2 (Fan P × Fan Q)) :
    dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  simp [WithLp.prod_dist_eq_add, Real.sqrt_eq_rpow]

/-- The fan of products is the Euclidean product of the fans. -/
noncomputable def prodIsometry (P : Set (Submodule K V₁)) (Q : Set (Submodule K V₂)) :
    Fan (Set.image2 (fun A B => A.prod B) P Q) ≃ᵢ WithLp 2 (Fan P × Fan Q) where
  toFun u := WithLp.toLp 2 (fst u, snd u)
  invFun x := pair x.fst x.snd
  left_inv := pair_fst_snd
  right_inv x := by
    have hp : fst (pair x.fst x.snd) = x.fst := Fan.ext (WeightedFlag.ext (funext fun z => by
      simp [fst, pair, x.snd.flag.map_zero']))
    have hq : snd (pair x.fst x.snd) = x.snd := Fan.ext (WeightedFlag.ext (funext fun z => by
      simp [snd, pair, x.fst.flag.map_zero']))
    exact WithLp.ofLp_injective 2 (Prod.ext hp hq)
  isometry_toFun := by
    refine Isometry.of_dist_eq fun u v => le_antisymm ?_ ?_
    · refine (dist_map_le (f := fun u => WithLp.toLp 2 (fst u, snd u)) (C := 1) zero_le_one
        (fun a b h => ?_) u v).trans_eq (one_mul _)
      have h₁ : (fst a).flag.Comonotone (fst b).flag := fun x y => @h (x, 0) (y, 0)
      have h₂ : (snd a).flag.Comonotone (snd b).flag := fun x y => @h (0, x) (0, y)
      refine (dist_prodLp _ _).trans_le ?_
      change √(dist (fst a) (fst b) ^ 2 + dist (snd a) (snd b) ^ 2) ≤ _
      rw [one_mul, dist_eq_of_comonotone h₁, dist_eq_of_comonotone h₂]
      conv_rhs => rw [← pair_fst_snd a, ← pair_fst_snd b]
      exact Real.sqrt_le_iff.2 ⟨dist_nonneg, (WeightedFlag.dist_sq_prod _ _ _ _).ge⟩
    · conv_lhs => rw [← pair_fst_snd u, ← pair_fst_snd v]
      exact (dist_pair_le _ _ _ _).trans_eq
        (dist_prodLp (WithLp.toLp 2 (fst u, snd u))
          (WithLp.toLp 2 (fst v, snd v))).symm

/-- The squared distance in a fan of products is the sum of those of the components. -/
theorem dist_sq_fst_snd (u v : Fan (Set.image2 (fun A B => A.prod B) P Q)) :
    dist u v ^ 2 = dist (fst u) (fst v) ^ 2 + dist (snd u) (snd v) ^ 2 := by
  rw [← (prodIsometry P Q).dist_eq u v, dist_prodLp,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rfl

end Prod

/-- The fan of the sums of members of two sets of subspaces, one in each of two complementary
subspaces, is the Euclidean product of the fans. -/
noncomputable def sumIsometry {U₁ U₂ : Submodule K V} (h : IsCompl U₁ U₂)
    (P : Set (Submodule K U₁)) (Q : Set (Submodule K U₂)) :
    Fan (Set.image2 (fun A B => A.map U₁.subtype ⊔ B.map U₂.subtype) P Q) ≃ᵢ
      WithLp 2 (Fan P × Fan Q) :=
  have hmap : ∀ (A : Submodule K U₁) (B : Submodule K U₂),
      Submodule.map (U₁.prodEquivOfIsCompl U₂ h : U₁ × U₂ →ₗ[K] V) (A.prod B) =
      A.map U₁.subtype ⊔ B.map U₂.subtype := fun A B =>
    (congrArg (Submodule.map · (A.prod B)) (Submodule.coe_prodEquivOfIsCompl U₁ U₂ h)).trans
      (LinearMap.map_coprod_prod U₁.subtype U₂.subtype A B)
  (mapIsometry (U₁.prodEquivOfIsCompl U₂ h) fun U => by
    constructor
    · rintro ⟨A, hA, B, hB, hAB⟩
      exact ⟨A, hA, B, hB, Submodule.map_injective_of_injective
        (U₁.prodEquivOfIsCompl U₂ h).injective ((hmap A B).trans hAB)⟩
    · rintro ⟨A, hA, B, hB, rfl⟩
      exact ⟨A, hA, B, hB, (hmap A B).symm⟩).symm.trans (prodIsometry P Q)

end Fan

end GarsideBaxter.Orthoscheme
