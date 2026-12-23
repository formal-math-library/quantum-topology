/-
Bases of the cohomology of surfaces that consist of outgoing collars.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedOrientations
import Canon.Lemmas.StatementNotions.OpenModuli.DetLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Coordinates
import Canon.StatementNotions.OpenModuli.GluingSequence

/-!
# Bases for annuli of width zero

## Main results

* `StatementNotions.OpenModuli.exists_isAdapted_of_surjective`: for a surface that consists of
  outgoing collars, bases that are adapted to the sequence of the surface and these collars.
* `StatementNotions.OpenModuli.linePower.apply_eq_mul_of_basis_zero`: products in the lines of trivial
  groups.
-/

open AlgebraicTopology Function Module Set Topology

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

variable {K : Type v} [CommRing K] {d : ℤ}

/-- The sign of a product is trivial, if the first cohomology of the first pair is. -/
theorem negOnePow_zero_smul (q e : ℤ) (a : K) :
    (d * ((0 : ℕ) * (q + e))).negOnePow • a = a := by
  rw [Nat.cast_zero, zero_mul, mul_zero, Int.negOnePow_zero, one_smul]

section Trivial

variable {V W : Type u} [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]

/-- An element of the line of trivial groups has one coordinate. -/
theorem linePower.apply_eq_of_basis_zero (b : Basis (Fin 0) ℤ V) (c : Basis (Fin 0) ℤ W)
    (t : linePower K d V W) {m n : ℕ} (b' : Basis (Fin m) ℤ V) (c' : Basis (Fin n) ℤ W) :
    t.1 m n b' c' = t.1 0 0 b c := by
  obtain rfl : m = 0 := Fin.equiv_iff_eq.1 ⟨b'.indexEquiv b⟩
  obtain rfl : n = 0 := Fin.equiv_iff_eq.1 ⟨c'.indexEquiv c⟩
  rw [Basis.eq_of_apply_eq (b₁ := b') (b₂ := b) finZeroElim,
    Basis.eq_of_apply_eq (b₁ := c') (b₂ := c) finZeroElim]

/-- The sign in a product of elements of the line of trivial groups is trivial. -/
theorem linePower.apply_eq_mul_of_basis_zero (b : Basis (Fin 0) ℤ V) (c : Basis (Fin 0) ℤ W)
    {s s' s'' : linePower K d V W} {p q r t e : ℕ} {x₀ : Basis (Fin p) ℤ V}
    {x₁ : Basis (Fin (r + t)) ℤ W} {y₀ : Basis (Fin (r + q)) ℤ V} {y₁ : Basis (Fin e) ℤ W}
    {z₀ : Basis (Fin (p + q)) ℤ V} {z₁ : Basis (Fin (t + e)) ℤ W}
    (h : s''.1 _ _ z₀ z₁ = (d * (t * (q + e))).negOnePow • (s'.1 _ _ y₀ y₁ * s.1 _ _ x₀ x₁)) :
    s''.1 0 0 b c = s'.1 0 0 b c * s.1 0 0 b c := by
  rw [apply_eq_of_basis_zero b c, apply_eq_of_basis_zero b c s', apply_eq_of_basis_zero b c s,
    (Nat.add_eq_zero_iff.1 (Fin.equiv_iff_eq.1 ⟨x₁.indexEquiv c⟩)).2] at h
  rwa [negOnePow_zero_smul] at h

/-- The coordinate in an odd power of the line at the opposite generator of one of the groups. -/
theorem linePower.apply_map_neg (s : linePower K 1 V W) {m : ℕ} (b : Basis (Fin m) ℤ V)
    (c : Basis (Fin 1) ℤ W) : s.1 m 1 b (c.map (.neg ℤ)) = -s.1 m 1 b c := by
  have h : ((b.isUnit_det b).unit * (c.isUnit_det (c.map (.neg ℤ))).unit) ^ (1 : ℤ) = -1 := by
    refine Units.ext ?_
    rw [zpow_one, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, Basis.det_self, one_mul,
      Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply, Basis.map_apply]
    simp
  rw [s.2 m 1 b b c, h, Units.neg_smul, one_smul]

end Trivial

/-- Embeddings of the members of a sum with one member. -/
theorem isOpenEmbedding_of_sigma {ι S : Type} {Y : ι → Type} [∀ k, TopologicalSpace (Y k)]
    [TopologicalSpace S] (hι : Subsingleton ι) (g : C(Σ k, Y k, S))
    (h : ∀ k, IsOpenEmbedding fun y => g ⟨k, y⟩) : IsOpenEmbedding g := by
  refine .of_continuous_injective_isOpenMap g.continuous ?_
    (isOpenMap_sigma.2 fun k => (h k).isOpenMap)
  rintro ⟨k, p⟩ ⟨l, q⟩ e
  obtain rfl : k = l := Subsingleton.elim k l
  exact congrArg (Sigma.mk k) ((h k).injective e)

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {A E : Set S} {g : C(T, S)}

/-- The cohomology of a surface that consists of outgoing collars, in terms of bases. -/
theorem exists_isAdapted_of_surjective (hA : A = ∅) (hg : IsOpenEmbedding g) (hs : Surjective g)
    (x₀ : Basis (Fin 0) ℤ (relativeCohomology ℤ S ℤ E 0))
    (x₁ : Basis (Fin 0) ℤ (relativeCohomology ℤ S ℤ E 1))
    (x : Basis (Fin 1) ℤ (relativeCohomology ℤ S ℤ ∅ 0))
    (y : Basis (Fin 0) ℤ (relativeCohomology ℤ A ℤ ∅ 0))
    (z : Basis (Fin 1) ℤ (relativeCohomology ℤ S ℤ ∅ 1)) (s : surfaceLine K d A) :
    ∃ (t : pairLine K d E) (u : pairLine K d (∅ : Set T)) (r : pairLine K d A)
      (y₀ : Basis (Fin 1) ℤ (relativeCohomology ℤ T ℤ ∅ 0))
      (y₁ : Basis (Fin 1) ℤ (relativeCohomology ℤ T ℤ ∅ 1))
      (z₀ : Basis (Fin 1) ℤ (relativeCohomology ℤ S ℤ A 0))
      (z₁ : Basis (Fin 1) ℤ (relativeCohomology ℤ S ℤ A 1)),
      t.1 0 0 x₀ x₁ = s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z ∧
        surfaceLine.IsRelative s r ∧ u.1 1 1 y₀ y₁ = 1 ∧ r.1 1 1 z₀ z₁ = t.1 0 0 x₀ x₁ ∧
        y₀ 0 = relativeCohomology.map ℤ ℤ 0 g (mapsTo_empty _ _) (x 0) ∧
        y₁ 0 = relativeCohomology.map ℤ ℤ 1 g (mapsTo_empty _ _) (z 0) ∧
        IsAdapted (A := E) (B := ∅) (C := A) (.id S) g 0 1 0 0 1 x₀ x₁ y₀ y₁ z₀ z₁ := by
  subst hA
  have h : IsPairIso (∅ : Set T) (∅ : Set S) g := ⟨hg, hs, fun _ => .rfl⟩
  obtain ⟨r, hr⟩ := linePower.exists_apply_eq (K := K) (d := d) x z
    (s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z)
  obtain ⟨t, ht⟩ := linePower.exists_apply_eq (K := K) (d := d) x₀ x₁
    (s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z)
  let y₀ := x.map (.ofBijective _ (h.bijective 0 two_pos))
  let y₁ := z.map (.ofBijective _ (h.bijective 1 one_lt_two))
  obtain ⟨u, hu⟩ := linePower.exists_apply_eq (K := K) (d := d) y₀ y₁ 1
  refine ⟨t, u, r, y₀, y₁, x, z, ht, ⟨1, 0, 0, 1, x, z, y, x, z, fun i => ?_, finZeroElim,
    finZeroElim, fun i => ?_, hr.symm⟩, hu, hr.trans ht.symm, Basis.map_apply _ _ _,
      Basis.map_apply _ _ _, finZeroElim, fun i => ⟨h.mapsTo, ?_⟩, finZeroElim, finZeroElim,
        fun i => ⟨h.mapsTo, ?_⟩⟩
  · exact LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ 0 _) _
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ 1 _) _
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (x.map_apply (.ofBijective _ (h.bijective 0 two_pos)) 0).symm
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (z.map_apply (.ofBijective _ (h.bijective 1 one_lt_two)) 0).symm

end StatementNotions.OpenModuli
