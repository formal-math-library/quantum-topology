import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Parts of complexes on a chain of closed subspaces

Let `Z 1 ⊇ Z 2 ⊇ ...` be closed subspaces with the open complements `U 0 ⊆ U 1 ⊆ ...`, and let `L w`
be complexes with the parts `Φ n (L w)` on `Z n` and `J n w` on `U n`. If the parts `J (n + 1) w`
are built from `J n w` and from `J (n + 1) v` for certain `v`, then `Φ (n + 1) (L w)` is built from
`L v` for certain `v`.
-/

open CategoryTheory Limits ObjectProperty

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D W : Type*} [Category* D] [HasShift D ℤ] [Preadditive D] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `Φ n` be the parts on the closed subspaces and `J n w` the parts of the complexes `L w` on
the complements. If the parts `J (n + 1) w` are built from `J n w` and from `J (n + 1) v` for the
complexes `L v` with the property `s (n + 1)`, then `Φ (n + 1) (L w)` is built from the complexes
with this property. -/
theorem prop_part_of_pieces {L : W → D} {J : ℕ → W → D} {s : ℕ → W → Prop} (Φ : ℕ → D ⥤ D)
    [∀ n, (Φ n).CommShift ℤ] [∀ n, (Φ n).IsTriangulated]
    (hJ : ∀ (n : ℕ) (w : W) (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms],
      Q ((Φ (n + 1)).obj (L w)) → (Q (L w) ↔ Q (J n w)))
    (hs : ∀ (n : ℕ) (w : W) (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms],
      (∀ v, s (n + 1) v → Q (J (n + 1) v)) → Q (J n w) → Q (J (n + 1) w))
    (h0 : ∀ n w, IsZero ((Φ (n + 1)).obj (J n w)))
    (hL : ∀ n v, s n v → Nonempty ((Φ n).obj (L v) ≅ L v))
    (hΦ : ∀ n w, Nonempty ((Φ n).obj ((Φ (n + 1)).obj (L w)) ≅ (Φ (n + 1)).obj (L w)))
    {N : ℕ} (hN : ∀ w, IsZero ((Φ (N + 1)).obj (L w))) {T : ℕ → ObjectProperty D}
    [∀ n, (T n).IsTriangulated] [∀ n, (T n).IsClosedUnderIsomorphisms] (hT : Antitone T)
    (hTs : ∀ n v, s n v → T n (L v)) {n : ℕ} (hn : n ≤ N) (w : W) :
    T (n + 1) ((Φ (n + 1)).obj (L w)) := by
  induction hn using Nat.decreasingInduction generalizing w with
  | self => exact (T _).prop_of_isZero (hN w)
  | of_succ n _ ih =>
    have h (w : W) : (T (n + 1)).inverseImage (Φ (n + 1)) ((Φ (n + 2)).obj (L w)) :=
      (T (n + 1)).prop_of_iso (hΦ (n + 1) w).some.symm (hT n.succ.le_succ _ (ih w))
    refine (hJ (n + 1) w ((T (n + 1)).inverseImage (Φ (n + 1))) (h w)).2
      (hs n w _ (fun v hv ↦ (hJ (n + 1) v _ (h v)).1 ?_) ((T (n + 1)).prop_of_isZero (h0 n w)))
    exact (T (n + 1)).prop_of_iso (hL _ v hv).some.symm (hTs _ v hv)

end ComparisonTheorems.GeometricCanonicalBasis
