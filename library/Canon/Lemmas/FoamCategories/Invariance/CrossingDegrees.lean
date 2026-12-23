/-
The degrees in which the complexes of layers and of sequences of layers live.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Invariance.FoamationKilled
import Canon.Lemmas.FoamCategories.Link.StageWeight
import Canon.Lemmas.FoamCategories.Rickard.Diagrams
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# Degrees of crossings

* `FoamCat.pathComplex_degrees`: the degrees of a composite of layers.
* `FoamCat.layerComplex_degree_zero`: a layer without a crossing lives in degree `0`.
* `FoamCat.rickard_degrees`: at a label `1` for `sl_2` a Rickard complex lives in two degrees.
* `FoamCat.glCrossing_isZero`: so does a crossing, moved by its shift.
* `FoamCat.glCrossing_degrees`: so does the crossing of two strands of colour `1`.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Bicategory Diagram.Layered.Piece KacMoody PresentedBicategory

variable {k : Type} [CommRing k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- A transported complex has zero terms where the complex has. -/
theorem isZero_cast {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] {a a' b b' : B}
    (ha : a = a') (hb : b = b') (K : BoundedHomComplex a b) {i : ℤ}
    (h : Limits.IsZero (K.1.X i)) : Limits.IsZero ((castHomComplex ha hb K).1.X i) := by
  subst ha hb
  exact h

/-- A composite vanishes in a degree that is no sum of degrees of non-zero terms. -/
theorem isZero_hcompComplex_X {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B}
    (K : BoundedHomComplex a b) (L : BoundedHomComplex b c) (m : ℤ)
    (h : ∀ i j, i + j = m → Limits.IsZero (K.1.X i) ∨ Limits.IsZero (L.1.X j)) :
    Limits.IsZero ((hcompComplex K L).1.X m) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  exact (Limits.IsZero.iff_id_eq_zero _).2 (HomologicalComplex.mapBifunctor.hom_ext fun i j hij =>
    (isZero_obj_obj (precomposing a b c) (h i j hij)).eq_of_src _ _)

/-- If the complex of each layer lives in the degrees from `lo` to `hi`, the complex of the
sequence of layers lives between the sums of these bounds. -/
theorem pathComplex_degrees {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]
    (o : List (Strand n) → B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) (lo hi : LinkLayer n → ℤ) :
    ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v),
      (∀ l ∈ ls, ∀ i : ℤ, i < lo l ∨ hi l < i → Limits.IsZero ((piece l).1.X i)) →
      ∀ i : ℤ, i < (ls.map lo).sum ∨ (ls.map hi).sum < i →
        Limits.IsZero ((pathComplex o piece ls u v h).1.X i)
  | [], u, v, h, _, i, hi' => by
    simp only [List.map_nil, List.sum_nil] at hi'
    have : Limits.HasZeroObject (o u ⟶ o u) := Limits.hasZeroObject_of_hasFiniteBiproducts _
    exact isZero_cast _ _ _ (HomologicalComplex.isZero_single_obj_X _ 0 _ i (by omega))
  | l :: ls, u, v, h, hl, i, hi' => by
    simp only [List.map_cons, List.sum_cons] at hi'
    refine isZero_hcompComplex_X _ _ i fun p q hpq => ?_
    by_cases hp : p < lo l ∨ hi l < p
    · exact .inl (isZero_cast _ _ _ (hl l (List.mem_cons_self ..) p hp))
    · exact .inr (pathComplex_degrees o piece lo hi ls _ v h.2
        (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')) q (by omega))

/-- A layer that is no crossing has its complex in degree `0`. -/
theorem layerComplex_degree_zero (hΦ : IsFoamation n Φ) (l : LinkLayer n)
    (hl : ∀ x y over, l.2.1 ≠ cross x y over) {i : ℤ} (hi : i ≠ 0) :
    Limits.IsZero ((layerComplex Φ hΦ.additive hΦ.rickardBounded l).1.X i) := by
  have := completedFunctor_additive Φ hΦ.additive (stageWeight s (l.dom Strand.reverse PEmpty.elim))
    (stageWeight s (l.cod Strand.reverse PEmpty.elim))
  refine Functor.map_isZero (completedFunctor Φ _ _) ?_
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · exact HomologicalComplex.isZero_single_obj_X _ 0 _ i hi
  · exact HomologicalComplex.isZero_single_obj_X _ 0 _ i hi
  · exact absurd rfl (hl x y over)

/-- Two letters of one kind at a label `1` leave the weights bounded by `2`. -/
theorem not_isBounded_two {m : ℕ} (σ : ℤˣ) (j : Fin (m - 1)) (lam : Fin m → ℤ)
    (h₀ : lam ⟨j, by omega⟩ = 1) :
    ¬ IsBounded 2 (wordAct (act (glRoot m)) (List.replicate 2 (σ, j)) lam) := fun h => by
  have h₁ := h ⟨j, by omega⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [List.replicate, act, glRoot, QuantumGroup.ReductiveDatum.gl, h₀, Fin.ext_iff] at h₁

variable {Φ₂ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k 2)}

/-- A word that ends in two equal letters at a label `1` goes to zero for `sl_2`. -/
theorem isZero_map_two (hΦ : IsFoamation 2 Φ₂) {ε σ : ℤˣ} {j : Fin (2 * s - 1)}
    {lam mu : Fin (2 * s) → ℤ} {a b : ℕ} (hb : 2 ≤ b) (h₀ : lam ⟨j, by omega⟩ = 1)
    {w : List (Letter (Fin (2 * s - 1)))}
    (hwe : w = List.replicate a (ε, j) ++ List.replicate b (σ, j))
    (hw : wordAct (act (glRoot (2 * s))) w lam = mu) (t : ℤ) :
    Limits.IsZero (Φ₂.map (glWord k w lam mu hw t)) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  refine hΦ.isZero_map_passesThrough hw (u := List.replicate a (ε, j) ++ List.replicate c (σ, j))
    (v := List.replicate 2 (σ, j)) ?_ (not_isBounded_two σ j lam h₀) t
  rw [hwe, List.append_assoc, List.replicate_append_replicate]

/-- At a label `1` the Rickard complex for `sl_2` lives in the degrees `0`, `1` and its inverse
in the degrees `-1`, `0`, whatever the quantum shift. -/
theorem rickard_degrees (hΦ : IsFoamation 2 Φ₂) (inverse : Bool) (j : Fin (2 * s - 1))
    (lam : Fin (2 * s) → ℤ) (h₀ : lam ⟨j, by omega⟩ = 1) (t p : ℤ)
    (hp : p < (bif inverse then -1 else 0) ∨ (bif inverse then 0 else 1) < p) :
    Limits.IsZero ((completedFunctor Φ₂ lam (glReflect j lam)).obj
      ((glShift lam (glReflect j lam) t).obj ((glRickard j lam inverse).X p))) := by
  have hadd := completedFunctor_additive Φ₂ hΦ.additive lam (glReflect j lam)
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  rcases inverse with - | -
  · simp only [cond_false] at hp
    obtain ⟨r, rfl⟩ | ⟨r, rfl⟩ : (∃ r : ℕ, p = Int.ofNat r) ∨ ∃ r : ℕ, p = Int.negSucc r := by
      cases p <;> simp
    · refine Idempotents.Karoubi.hom_ext _ _ ?_
      have hz : Limits.IsZero ((completedFunctor Φ₂ lam (glReflect j lam)).obj
          ((glShift lam (glReflect j lam) t).obj ((glRickard j lam false).X (Int.ofNat r)))).X :=
        isZero_map_two hΦ (b := r) (by simp at hp; omega) h₀
          (plainWord_twoBlock (rickardSign ((QuantumGroup.ReductiveDatum.gl _).coroot j lam)) j
            (((QuantumGroup.ReductiveDatum.gl _).coroot j lam).natAbs + r) r)
          ((wordAct_plainWord _ _ lam).trans (add_wtDiv_twoBlock _
            (QuantumGroup.ReductiveDatum.gl _).coroot (rickardSign_mul _ r)))
          (divShift (QuantumGroup.glCartan _) (twoBlock
            (rickardSign ((QuantumGroup.ReductiveDatum.gl _).coroot j lam)) j
            (((QuantumGroup.ReductiveDatum.gl _).coroot j lam).natAbs + r) r) +
            -(((QuantumGroup.glCartan _).d j : ℤ) * r) + t)
      exact hz.eq_of_src _ _
    · exact (Functor.map_isZero (completedFunctor Φ₂ lam _)
        ((glShift lam _ t).map_isZero (isZero_reflectZero ..))).eq_of_src _ _
  · simp only [cond_true] at hp
    obtain ⟨r, rfl⟩ | ⟨r, rfl⟩ : (∃ r : ℕ, p = Int.ofNat r) ∨ ∃ r : ℕ, p = Int.negSucc r := by
      cases p <;> simp
    · obtain ⟨r, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by simp at hp; omega⟩
      exact (Functor.map_isZero (completedFunctor Φ₂ lam _)
        ((glShift lam _ t).map_isZero (isZero_reflectZero ..))).eq_of_src _ _
    · refine Idempotents.Karoubi.hom_ext _ _ ?_
      have hz : Limits.IsZero ((completedFunctor Φ₂ lam (glReflect j lam)).obj
          ((glShift lam (glReflect j lam) t).obj
            ((glRickard j lam true).X (Int.negSucc r)))).X :=
        isZero_map_two hΦ
          (b := ((QuantumGroup.ReductiveDatum.gl _).coroot j lam).natAbs + (r + 1))
          (by simp at hp; omega) h₀ (plainWord_twoBlock _ j (r + 1) _)
          ((wordAct_plainWord _ _ lam).trans
            (add_wtDiv_twoBlock _ (QuantumGroup.ReductiveDatum.gl _).coroot
              (rickardInvSign_mul _ (r + 1))))
          (divShift (QuantumGroup.glCartan _) (twoBlock
            (rickardInvSign ((QuantumGroup.ReductiveDatum.gl _).coroot j lam)) j (r + 1)
            (((QuantumGroup.ReductiveDatum.gl _).coroot j lam).natAbs + (r + 1))) +
            ((QuantumGroup.glCartan _).d j : ℤ) * (r + 1 : ℕ) + t)
      exact hz.eq_of_src _ _

/-- The image of a crossing at a label `1` lives in the degrees of the Rickard complex or of its
inverse, moved by its shift. -/
theorem glCrossing_isZero (hΦ : IsFoamation 2 Φ₂) (x y : Strand 2) (over : Bool)
    (j : Fin (2 * s - 1)) (lam mu : Fin (2 * s) → ℤ) (h₀ : lam ⟨j, by omega⟩ = 1)
    (hc : glReflect j lam = mu) {i : ℤ}
    (hi : i + crossingShift x y over < (bif over then -1 else 0) ∨
      (bif over then 0 else 1) < i + crossingShift x y over) :
    Limits.IsZero ((completedFunctor Φ₂ lam mu).obj
      ((glCrossingComplex (k := k) x y over j lam mu).X i)) := by
  subst hc
  unfold glCrossingComplex
  rw [dif_pos rfl]
  exact rickard_degrees hΦ over j lam h₀ (crossingShift x y over)
    (i + crossingShift x y over) hi

/-- The image of a crossing of two forward strands of colour `1` at a label `1` lives in
the degrees `-1`, `0` when the first strand is behind, and `0`, `1` when it is in front. -/
theorem glCrossing_degrees (hΦ : IsFoamation 2 Φ₂) (over : Bool) (j : Fin (2 * s - 1))
    (lam mu : Fin (2 * s) → ℤ) (h₀ : lam ⟨j, by omega⟩ = 1)
    (hc : glReflect j lam = mu) {i : ℤ}
    (hi : i < (bif over then 0 else -1) ∨ (bif over then 1 else 0) < i) :
    Limits.IsZero ((completedFunctor Φ₂ lam mu).obj
      ((glCrossingComplex (k := k) (⟨1, Nat.one_pos, Nat.one_lt_two, true⟩ : Strand 2)
        ⟨1, Nat.one_pos, Nat.one_lt_two, true⟩ over j lam mu).X i)) := by
  refine glCrossing_isZero hΦ _ _ over j lam mu h₀ hc ?_
  rw [show crossingShift (⟨1, Nat.one_pos, Nat.one_lt_two, true⟩ : Strand 2)
      ⟨1, Nat.one_pos, Nat.one_lt_two, true⟩ over = (bif over then -1 else 1) from by
    cases over <;> rfl]
  cases over <;> simp at hi ⊢ <;> omega

end FoamCat

end
