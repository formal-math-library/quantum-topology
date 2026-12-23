/-
Products of elements of the determinant lines of glued pairs of spaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedOrientations
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.GluedBases
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Powers
import Canon.FurtherNotions.OpenClosedModuli.OutgoingLine

/-!
# Products of elements of determinant lines

The products of elements of the lines of two pieces are multiples of powers of glued orientations.

## Main results

* `StatementNotions.OpenModuli.IsPairGluing.isLineProduct_iff`: products in terms of orientations.
* `StatementNotions.OpenModuli.IsPairGluing.exists_productEquiv`: the product with a generator.
* `StatementNotions.OpenModuli.IsPairGluing.isLineProduct_pull`: pullbacks of products.
-/

open AlgebraicTopology DetCohomology Function Module Set FurtherNotions.OpenClosedModuli

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The multiples of a power of an orientation are the elements of the line. -/
theorem PairOrientation.exists_powerEquiv (K : Type u) [CommRing K] (d : ℤ) {Z : Type}
    [TopologicalSpace Z] {C : Set Z} [h : Nonempty (Res (relCoboundary C))]
    (o : PairOrientation C) :
    ∃ e : K ≃ₗ[K] pairLine K d C, ∀ r, e r = r • o.power K d :=
  let ⟨_, _, ⟨b⟩, ⟨c⟩⟩ := h.elim exists_bases
  ⟨.ofBijective (LinearMap.toSpanSingleton K _ (o.power K d))
    ⟨fun _ _ h => eq_of_smul_power_eq h b c, fun s => ⟨_, (o.eq_smul_power s b c).symm⟩⟩,
      fun _ => rfl⟩

namespace IsPairGluing

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)}
  [Nonempty (Res (relCoboundary A))] [Nonempty (Res (relCoboundary B))]

/-- Products are multiples of powers of glued orientations. -/
theorem isLineProduct_iff (h : IsPairGluing A B C i j) {a : PairOrientation A}
    {b : PairOrientation B} {c : PairOrientation C} (H : PairOrientation.IsGlued i j a b c)
    {s : pairLine K d A} {s' : pairLine K d B} {s'' : pairLine K d C} {r r' : K}
    (hs : s = r • a.power K d) (hs' : s' = r' • b.power K d) :
    IsLineProduct i j s s' s'' ↔ s'' = (r' * r) • c.power K d := by
  obtain ⟨⟨ra⟩, ⟨rb⟩, ⟨rc⟩⟩ := And.intro ‹Nonempty (Res (relCoboundary A))›
    (And.intro ‹Nonempty (Res (relCoboundary B))› h.nonempty_res)
  have key : ∀ {p q r₀ t e x x' y y' z z'}, IsAdapted (A := A) (B := B) (C := C) i j p q r₀ t e
      x x' y y' z z' → ((r' * r) • c.power K d).1 _ _ z z' =
        (d * (t * (q + e))).negOnePow • (s'.1 _ _ y y' * s.1 _ _ x x') := fun hx => by
    subst hs hs'
    exact PairOrientation.mul_power_eq ((h.apply_eq_of_isGlued ra rb rc H hx).trans
      (mul_right_comm _ _ _)) r' r _ (by push_cast; rfl)
  constructor
  · rintro ⟨p, q, r₀, t, e, x, x', y, y', z, z', hx, hz⟩
    exact linePower.ext_apply z z' (hz.trans (key hx).symm)
  · rintro rfl
    obtain ⟨p, q, r₀, t, e, x, x', y, y', z, z', hx⟩ := h.exists_isAdapted ra rb rc
    exact ⟨p, q, r₀, t, e, x, x', y, y', z, z', hx, key hx⟩

/-- The product with an element that has a coordinate `1`. -/
theorem exists_productEquiv (h : IsPairGluing A B C i j) {u : pairLine K d B} {m n : ℕ}
    {x : Basis (Fin m) ℤ _} {y : Basis (Fin n) ℤ _} (hu : u.1 m n x y = 1) :
    ∃ e : pairLine K d A ≃ₗ[K] pairLine K d C, ∀ t s, IsLineProduct i j t u s ↔ e t = s := by
  have := h.nonempty_res
  obtain ⟨a⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary A)))
  obtain ⟨b⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary B)))
  obtain ⟨c, H⟩ := h.exists_isGlued a.toPair b.toPair
  obtain ⟨p, hp⟩ := a.toPair.exists_powerEquiv K d
  obtain ⟨q, hq⟩ := c.exists_powerEquiv K d
  let r : Kˣ := Units.map (Int.castRingHom K) (b.toPair.1 m n x y ^ d)
  have hr : u = (r : K) • b.toPair.power K d := by
    refine (b.toPair.eq_smul_power u x y).trans (congrArg (· • _) ?_)
    rw [hu, Units.smul_def, zsmul_one]
    rfl
  refine ⟨p.symm.trans ((LinearEquiv.smulOfUnit r).trans q), fun t s => ?_⟩
  obtain ⟨k, rfl⟩ := p.surjective t
  rw [h.isLineProduct_iff H (hp k) hr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, hq]
  exact eq_comm

section Pull

variable {X' Y' Z' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
  {A' : Set X'} {B' : Set Y'} {C' : Set Z'} {i' : C(X', Z')} {j' : C(Y', Z')} {u : C(X', X)}
  {v : C(Y', Y)} {w : C(Z', Z)} [Nonempty (Res (relCoboundary A'))]
  [Nonempty (Res (relCoboundary B'))]

/-- Pullbacks of products are products. -/
theorem isLineProduct_pull (h : IsPairGluing A B C i j) (h' : IsPairGluing A' B' C' i' j')
    (hi : ∀ x, w (i' x) = i (u x)) (hj : ∀ y, w (j' y) = j (v y)) {hu : MapsTo u A' A}
    {hv : MapsTo v B' B} {hw : MapsTo w C' C}
    (bu : ∀ k < 2, Bijective (relativeCohomology.map ℤ ℤ k u hu))
    (bv : ∀ k < 2, Bijective (relativeCohomology.map ℤ ℤ k v hv))
    (bw : ∀ k < 2, Bijective (relativeCohomology.map ℤ ℤ k w hw)) {s : pairLine K d A}
    {s' : pairLine K d B} {s'' : pairLine K d C} (H : IsLineProduct i j s s' s'') :
    IsLineProduct i' j' (pairLine.pull u hu bu s) (pairLine.pull v hv bv s')
      (pairLine.pull w hw bw s'') := by
  obtain ⟨a⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary A)))
  obtain ⟨b⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary B)))
  obtain ⟨c, hc⟩ := h.exists_isGlued a.toPair b.toPair
  obtain ⟨p, hp⟩ := a.toPair.exists_powerEquiv K d
  obtain ⟨q, hq⟩ := b.toPair.exists_powerEquiv K d
  obtain ⟨k, rfl⟩ := p.surjective s
  obtain ⟨l, rfl⟩ := q.surjective s'
  exact (h'.isLineProduct_iff (h.isGlued_of_isPullback h' hi hj ⟨hu, bu, rfl⟩ ⟨hv, bv, rfl⟩
    ⟨hw, bw, rfl⟩ hc) (PairOrientation.pull_smul_power bu (hp k))
      (PairOrientation.pull_smul_power bv (hq l))).2 (PairOrientation.pull_smul_power bw
        ((h.isLineProduct_iff hc (hp k) (hq l)).1 H))

end Pull

end IsPairGluing

end StatementNotions.OpenModuli
