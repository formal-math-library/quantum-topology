import Canon.Lemmas.GeometricCanonicalBasis.InductionSquare
import Canon.Lemmas.GeometricCanonicalBasis.SmoothChart
import Canon.Lemmas.GeometricCanonicalBasis.SplitMinor

/-!
# The ends of an exact sequence of representations

Let `E'` be the scheme of the exact sequences `0 → W → V → T → 0` of representations of a quiver.
The morphism from `E'` to the pairs of a representation `T` and a representation `W` is smooth: near
every point of `E'` certain entries of the matrices of an exact sequence can be chosen freely, and
they determine the others.

## Main results

* `existsUnique_repSequence`: the free entries.
* `smoothOfRelativeDimension_ends`, `smooth_quotMap`, `smooth_subMap`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {T : Scheme.{u}}

/-- Two representations and a split exact sequence of graded vector bundles between them are part of
an exact sequence of representations, whose middle term has a free corner. -/
theorem exists_repSequence {y : T ⟶ repSpace out inn k t} {z : T ⟶ repSpace out inn k w}
    (hyz : z ≫ repSpace out inn k w ↘ Spec (.of k) = y ≫ repSpace out inn k t ↘ Spec (.of k))
    {A : ∀ i, Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(T, ⊤)}
    {B : ∀ i, Matrix (Fin (t i)) (Fin ((t + w) i)) Γ(T, ⊤)}
    {L : ∀ i, Matrix (Fin (w i)) (Fin ((t + w) i)) Γ(T, ⊤)}
    {C : ∀ i, Matrix (Fin ((t + w) i)) (Fin (t i)) Γ(T, ⊤)}
    (h : ∀ i, IsSplitting (A i) (B i) (L i) (C i))
    (b : ∀ a, Matrix (Fin (w (inn a))) (Fin (t (out a))) Γ(T, ⊤)) :
    ∃ q : RepSequence out inn k t w T, q.quot = y ∧ q.sub = z ∧ q.inc = A ∧ q.proj = B ∧
      ∀ a, L (inn a) * pointMatrix q.mid a * C (out a) = b a := by
  let x (a : Ω) := A (inn a) * pointMatrix z a * L (out a) +
    C (inn a) * pointMatrix y a * B (out a) + A (inn a) * b a * B (out a)
  have hA (a) : x a * A (out a) = A (inn a) * pointMatrix z a := by
    simp only [x, Matrix.add_mul, Matrix.mul_assoc, (h _).retraction_mul, (h _).mul_eq_zero,
      Matrix.mul_zero, Matrix.mul_one, add_zero]
  have hB (a) : B (inn a) * x a = pointMatrix y a * B (out a) := by
    simp only [x, Matrix.mul_add, ← Matrix.mul_assoc, (h _).mul_section, (h _).mul_eq_zero,
      Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
  have hb (a) : L (inn a) * x a * C (out a) = b a := by
    simp only [x, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, (h _).retraction_mul,
      (h _).retraction_mul_section, Matrix.zero_mul, Matrix.one_mul, add_zero]
    simp only [Matrix.mul_assoc, (h _).mul_section, (h _).retraction_mul_section, Matrix.mul_zero,
      Matrix.mul_one, zero_add]
  let s := y ≫ repSpace out inn k t ↘ Spec (.of k)
  let X : T ⟶ repSpace out inn k (t + w) :=
    AffineSpace.homOfVector s fun b : Σ h : Ω, _ => x b.1 b.2.1 b.2.2
  have hs : X ≫ repSpace out inn k (t + w) ↘ Spec (.of k) = s := AffineSpace.homOfVector_over _ _
  have hX (a) : pointMatrix X a = x a := RepSequence.pointMatrix_homOfVector s x a
  exact ⟨⟨z, X, y, A, B, hyz.trans hs.symm, hs.symm, fun a => by rw [hX, hA],
    fun a => by rw [hX, hB], fun i => (h i).mul_eq_zero,
    fun i p => ((h i).map (T.evaluation ⊤ p trivial).hom).injective,
    fun i p => ((h i).map (T.evaluation ⊤ p trivial).hom).surjective⟩, rfl, rfl, rfl, rfl,
    fun a => (congrArg (L (inn a) * · * C (out a)) (hX a)).trans (hb a)⟩

/-- An exact sequence whose maps are split is determined by its ends, its maps and a corner of its
middle term. -/
theorem RepSequence.ext_of_isSplitting {q q' : RepSequence out inn k t w T}
    {L : ∀ i, Matrix (Fin (w i)) (Fin ((t + w) i)) Γ(T, ⊤)}
    {C : ∀ i, Matrix (Fin ((t + w) i)) (Fin (t i)) Γ(T, ⊤)}
    (h : ∀ i, IsSplitting (q.inc i) (q.proj i) (L i) (C i)) (hquot : q.quot = q'.quot)
    (hsub : q.sub = q'.sub) (hinc : q.inc = q'.inc) (hproj : q.proj = q'.proj)
    (hmid : ∀ a, L (inn a) * pointMatrix q.mid a * C (out a) =
      L (inn a) * pointMatrix q'.mid a * C (out a)) : q = q' := by
  refine RepSequence.ext hsub (hom_repSpace_ext ?_ fun a => ?_) hquot hinc hproj
  · rw [← q.sub_over, ← q'.sub_over, hsub]
  · rw [(h _).eq_add (h _) (q.mid_mul_inc a) (q.proj_mul_mid a), hmid, hsub, hquot]
    exact ((h _).eq_add (h _) (hinc ▸ q'.mid_mul_inc a) (hproj ▸ q'.proj_mul_mid a)).symm

/-- The exact sequences of representations with given ends for which certain minors are invertible
are described by the free choice of certain entries of their matrices. -/
theorem existsUnique_repSequence (σ : ∀ i, Fin (t i) ⊕ Fin (w i) ≃ Fin ((t + w) i))
    {y : T ⟶ repSpace out inn k t} {z : T ⟶ repSpace out inn k w}
    (hyz : z ≫ repSpace out inn k w ↘ Spec (.of k) = y ≫ repSpace out inn k t ↘ Spec (.of k))
    {A : ∀ i, Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(T, ⊤)}
    {H : ∀ i, Matrix (Fin (t i)) (Fin (t i)) Γ(T, ⊤)}
    (hA : ∀ i, IsUnit ((A i).submatrix (σ i ∘ .inr) id)) (hH : ∀ i, IsUnit (H i))
    (b : ∀ a, Matrix (Fin (w (inn a))) (Fin (t (out a))) Γ(T, ⊤)) :
    ∃! q : RepSequence out inn k t w T, q.quot = y ∧ q.sub = z ∧ q.inc = A ∧
      (∀ i, (q.proj i).submatrix id (σ i ∘ .inl) = H i) ∧
        ∀ a, (pointMatrix q.mid a).submatrix (σ (inn a) ∘ .inr) (σ (out a) ∘ .inl) = b a := by
  choose G hG using fun i => (hA i).exists_left_inv
  choose H' hH' using fun i => (hH i).exists_right_inv
  choose B L C h hB hL hC using fun i => exists_isSplitting_of_minor (σ i) (hG i) (hH' i)
  obtain ⟨q, hy, hz, rfl, rfl, hq⟩ := exists_repSequence hyz h fun a =>
    G (inn a) * b a * H' (out a)
  have key (q' : RepSequence out inn k t w T) (hi : q'.inc = q.inc) (hp : q'.proj = q.proj) (a) :
      (pointMatrix q'.mid a).submatrix (σ (inn a) ∘ .inr) (σ (out a) ∘ .inl) =
        (q.inc (inn a)).submatrix (σ (inn a) ∘ .inr) id *
          (L (inn a) * pointMatrix q'.mid a * C (out a)) * H (out a) := by
    rw [(h _).submatrix_eq (h _) (hi ▸ q'.mid_mul_inc a) (hp ▸ q'.proj_mul_mid a) (hL _) (hC _), hB]
  refine ⟨q, ⟨hy, hz, rfl, hB, fun a => ?_⟩, fun q' ⟨hy', hz', hi, hB', hb⟩ => ?_⟩
  · rw [key q rfl rfl, hq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.1 (hG _),
      Matrix.one_mul, Matrix.mul_assoc, mul_eq_one_comm.1 (hH' _), Matrix.mul_one]
  · have hp : q'.proj = q.proj := funext fun i =>
      (h i).eq_of_minor (hC i) (hi ▸ q'.proj_mul_inc i) ((hB' i).trans (hB i).symm)
    refine Eq.symm <| RepSequence.ext_of_isSplitting h (hy.trans hy'.symm) (hz.trans hz'.symm)
      hi.symm hp.symm fun a => ?_
    have e := congrArg (G (inn a) * · * H' (out a)) ((hb a).symm.trans (key q' hi hp a))
    simp only [← Matrix.mul_assoc, hG, Matrix.one_mul] at e
    rw [hq, e, Matrix.mul_assoc _ (H _), hH', Matrix.mul_one]

variable [Finite I] [Finite Ω]

variable {Y : Scheme.{u}} {a : Y ⟶ repSpace out inn k t} {b : Y ⟶ repSpace out inn k w}
  (h : IsPullback a b (repSpace out inn k t ↘ Spec (.of k)) (repSpace out inn k w ↘ Spec (.of k)))
  {p : sequenceScheme out inn k t w ⟶ Y} (ha : p ≫ a = quotMap out inn k t w)
  (hb : p ≫ b = subMap out inn k t w)

include h ha hb in
/-- Near every point the scheme of the exact sequences `0 → W → V → T → 0` is an open part of an
affine space over the pairs of a representation `T` and a representation `W`. -/
theorem exists_isOpenImmersion_ends (s : sequenceScheme out inn k t w) :
    ∃ (J : Type u) (_ : Finite J) (c : J → Γ(sequenceScheme out inn k t w, ⊤))
      (U : (sequenceScheme out inn k t w).Opens),
      Nat.card J = inductionShift out inn t w + ∑ᶠ i, (t i * t i + w i * w i) ∧ s ∈ U ∧
        IsOpenImmersion (U.ι ≫ AffineSpace.homOfVector p c) := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  let u := universalSequence out inn k t w
  have hs (i : I) := ((u.isExactPair i).exists_isSplitting (by simp) s)
  choose L C hs using hs
  choose σ hσ hσ' using fun i => (hs i).exists_isUnit_submatrix
  let J : Type u := (Σ i, Fin ((t + w) i) × Fin (w i)) ⊕ (Σ i, Fin (t i) × Fin (t i)) ⊕
    (Σ h, Fin (w (inn h)) × Fin (t (out h)))
  let c : J → Γ(sequenceScheme out inn k t w, ⊤) :=
    Sum.elim (fun r => u.inc r.1 r.2.1 r.2.2) <| Sum.elim
      (fun r => u.proj r.1 r.2.1 (σ _ (.inl r.2.2)))
      fun r => pointMatrix u.mid r.1 (σ _ (.inr r.2.1)) (σ _ (.inl r.2.2))
  let A (i : I) : Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(𝔸(J; Y), ⊤) :=
    .of fun a b => AffineSpace.coord Y (.inl ⟨i, a, b⟩)
  let H (i : I) : Matrix (Fin (t i)) (Fin (t i)) Γ(𝔸(J; Y), ⊤) :=
    .of fun a b => AffineSpace.coord Y (.inr (.inl ⟨i, a, b⟩))
  let b' (h : Ω) : Matrix (Fin (w (inn h))) (Fin (t (out h))) Γ(𝔸(J; Y), ⊤) :=
    .of fun a b => AffineSpace.coord Y (.inr (.inr ⟨h, a, b⟩))
  let D : Γ(𝔸(J; Y), ⊤) := ∏ i, ((A i).submatrix (σ i ∘ .inr) id).det * (H i).det
  have hD {R : Type u} [CommRing R] (φ : Γ(𝔸(J; Y), ⊤) →+* R) : IsUnit (φ D) ↔
      ∀ i, IsUnit (((A i).map φ).submatrix (σ i ∘ .inr) id) ∧ IsUnit ((H i).map φ) := by
    simp only [D, map_prod, IsUnit.prod_iff, Finset.mem_univ, true_implies, map_mul, IsUnit.mul_iff,
      Matrix.isUnit_iff_isUnit_det]
    refine forall_congr' fun i => and_congr ?_ ?_
    · rw [RingHom.map_det]; rfl
    · rw [RingHom.map_det]; rfl
  refine ⟨J, inferInstance, c, AffineSpace.homOfVector p c ⁻¹ᵁ 𝔸(J; Y).basicOpen D, ?_, ?_,
    isOpenImmersion_preimage_ι_comp _ _ fun T x hx => ?_⟩
  · simp only [J, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
      Fintype.card_fin, inductionShift_eq, finsum_eq_sum_of_fintype, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun h _ => mul_comm (w (inn h)) (t (out h))]
    ring
  · rw [Scheme.preimage_basicOpen_top, Scheme.mem_basicOpen_top]
    refine (hD (((sequenceScheme out inn k t w).presheaf.germ ⊤ s trivial).hom.comp
      (AffineSpace.homOfVector p c).appTop.hom)).2 fun i => ⟨?_, ?_⟩
    · convert hσ i using 1
      ext a b
      exact congrArg ((sequenceScheme out inn k t w).presheaf.germ ⊤ s trivial)
        (AffineSpace.homOfVector_appTop_coord p c (.inl ⟨i, σ i (.inr a), b⟩))
    · convert hσ' i using 1
      ext a b
      exact congrArg ((sequenceScheme out inn k t w).presheaf.germ ⊤ s trivial)
        (AffineSpace.homOfVector_appTop_coord p c (.inr (.inl ⟨i, a, b⟩)))
  · have hx' := (hD x.appTop.hom).1 (isUnit_appTop_of_forall_mem_basicOpen x hx)
    obtain ⟨q, hq, hu⟩ := existsUnique_repSequence σ (y := x ≫ 𝔸(J; Y) ↘ Y ≫ a)
      (z := x ≫ 𝔸(J; Y) ↘ Y ≫ b) (by simp only [Category.assoc, h.w]) (fun i => (hx' i).1)
      (fun i => (hx' i).2) fun a => (b' a).map x.appTop.hom
    have hm (l : T ⟶ sequenceScheme out inn k t w) (h : Ω) (a b) :
        (pointMatrix (u.pullback l).mid h).submatrix (σ (inn h) ∘ .inr) (σ (out h) ∘ .inl) a b =
          l.appTop (c (.inr (.inr ⟨h, a, b⟩))) :=
      congrFun (congrFun (pointMatrix_comp l u.mid h) _) _
    have key (l : T ⟶ sequenceScheme out inn k t w) : l ≫ AffineSpace.homOfVector p c = x ↔
        (u.pullback l).quot = x ≫ 𝔸(J; Y) ↘ Y ≫ a ∧ (u.pullback l).sub = x ≫ 𝔸(J; Y) ↘ Y ≫ b ∧
          (u.pullback l).inc = (fun i => (A i).map x.appTop.hom) ∧
            (∀ i, ((u.pullback l).proj i).submatrix id (σ i ∘ .inl) = (H i).map x.appTop.hom) ∧
              ∀ h, (pointMatrix (u.pullback l).mid h).submatrix (σ (inn h) ∘ .inr)
                (σ (out h) ∘ .inl) = (b' h).map x.appTop.hom := by
      have e (j) : (l ≫ AffineSpace.homOfVector p c).appTop (AffineSpace.coord Y j) =
          l.appTop (c j) := by
        rw [Scheme.Hom.comp_appTop]
        exact congrArg l.appTop (AffineSpace.homOfVector_appTop_coord p c j)
      refine ⟨?_, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => AffineSpace.hom_ext ?_ fun j => (e j).trans ?_⟩
      · rintro rfl
        refine ⟨?_, ?_, funext fun i => ?_, fun i => ?_, fun h => ?_⟩
        · rw [Category.assoc, AffineSpace.homOfVector_over_assoc, ha]
          rfl
        · rw [Category.assoc, AffineSpace.homOfVector_over_assoc, hb]
          rfl
        · ext a b
          exact (e (.inl ⟨i, a, b⟩)).symm
        · ext a b
          exact (e (.inr (.inl ⟨i, a, b⟩))).symm
        · ext a b
          exact (hm l h a b).trans (e (.inr (.inr ⟨h, a, b⟩))).symm
      · refine h.hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over_assoc, ha,
            Category.assoc]
          exact h₁
        · rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over_assoc, hb,
            Category.assoc]
          exact h₂
      · obtain ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨h, a, b⟩ := j
        · exact congrFun (congrFun (congrFun h₃ i) a) b
        · exact congrFun (congrFun (h₄ i) a) b
        · exact (hm l h a b).symm.trans (congrFun (congrFun (h₅ h) a) b)
    obtain ⟨l, rfl⟩ := (pullback_universalSequence_bijective T).2 q
    exact ⟨l, (key l).2 hq, fun l' hl =>
      (pullback_universalSequence_bijective T).1 (hu _ ((key l').1 hl))⟩

include h ha hb in
/-- The morphism from the scheme of the exact sequences `0 → W → V → T → 0` to the pairs of a
representation `T` and a representation `W` is smooth. Its relative dimension exceeds that of
`imageMap` by `inductionShift`. -/
theorem smoothOfRelativeDimension_ends : SmoothOfRelativeDimension
    (inductionShift out inn t w + ∑ᶠ i, (t i * t i + w i * w i)) p :=
  smoothOfRelativeDimension_of_isOpenImmersion _ p (exists_isOpenImmersion_ends h ha hb)

variable (out inn k t w) in
/-- The map from short exact sequences to the pairs of their ends is smooth. -/
theorem smooth_ends : Smooth (pullback.lift (quotMap out inn k t w) (subMap out inn k t w)
    ((universalSequence out inn k t w).quot_over.trans
      (universalSequence out inn k t w).sub_over.symm)) :=
  (smoothOfRelativeDimension_ends (.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)).smooth

instance (d : I → ℕ) : Smooth (repSpace out inn k d ↘ Spec (.of k)) :=
  (AffineSpace.smoothOfRelativeDimension_over _ _).smooth

instance smooth_quotMap : Smooth (quotMap out inn k t w) := by
  have := smooth_ends out inn k t w
  rw [← pullback.lift_fst (quotMap out inn k t w) (subMap out inn k t w)
    ((universalSequence out inn k t w).quot_over.trans
      (universalSequence out inn k t w).sub_over.symm)]
  infer_instance

instance smooth_subMap : Smooth (subMap out inn k t w) := by
  have := smooth_ends out inn k t w
  rw [← pullback.lift_snd (quotMap out inn k t w) (subMap out inn k t w)
    ((universalSequence out inn k t w).quot_over.trans
      (universalSequence out inn k t w).sub_over.symm)]
  infer_instance

end ComparisonTheorems.GeometricCanonicalBasis
