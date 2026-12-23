/-
Maps out of the triple of a thin knot and a point of its axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CokernelMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisWinding

/-!
# Maps of the triple of a thin knot

The product of a thin knot with a point of its axis descends to the modules.  Values of the chords
at all slices that solve the relations, with the right products at equal slices, give a map of the
ring and of the modules.

## Main results

* `KnotContact.Thin.IsAxisTriple.map_toKnot_product`,
  `KnotContact.Thin.IsAxisTriple.map_fromKnot_product`: the product descends.
* `KnotContact.Thin.IsAxisTriple.exists_tripleMap`: maps of the triple.
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H']
  {φ : ChordAlgebra A₀ →+* S}

/-- Values all round the circle that are moved by bijections are given by those at one slice. -/
theorem eq_of_steps {P : Type} {R : ZMod (2 * m) → P → P → Prop}
    (hR : ∀ s, ∃ f : P ≃ P, ∀ x y, R s x y ↔ f x = y) {V W : ZMod (2 * m) → P}
    (hV : ∀ s, R s (V s) (V (s + 1))) (hW : ∀ s, R s (W s) (W (s + 1))) {s : ZMod (2 * m)}
    (hs : V s = W s) : V = W := by
  have h1 (t) : V t = W t ↔ V (t + 1) = W (t + 1) := by
    obtain ⟨f, hf⟩ := hR t
    rw [← (hf _ _).1 (hV t), ← (hf _ _).1 (hW t), f.apply_eq_iff_eq]
  have h2 (d : ℤ) : V (s + d) = W (s + d) := by
    induction d using Int.induction_on with
    | zero => rwa [Int.cast_zero, add_zero]
    | succ d ih => rwa [h1, add_assoc, ← Int.cast_one, ← Int.cast_add] at ih
    | pred d ih => rwa [h1, add_assoc, Int.cast_sub, Int.cast_one, sub_add_cancel]
  refine funext fun t => ?_
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective (t - s)
  rw [← sub_add_cancel t s, ← hd, add_comm, h2]

/-- If all relations of the ring are zero, so are the products with those of the left module. -/
theorem IsAxisTriple.map_toKnot_product (h : IsAxisTriple N C β q T) (hφ : ∀ a, φ (T.pure a) = 0)
    (b : B₁) (y : C₁ →₀ ChordAlgebra A₀) : φ (extendProduct T.product (T.toKnot b) y) = 0 := by
  obtain ⟨E, hE⟩ := exists_rightProduct T.product φ (T.toKnot b)
  rw [← hE]
  suffices h1 : E = 0 from DFunLike.congr_fun h1 y
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring_op ((hE _).trans ?_)
  obtain ⟨⟨s, i⟩, rfl⟩ := N.toWide.surjective b
  obtain ⟨⟨t, j⟩, rfl⟩ := N.fromNarrow.surjective c
  obtain ⟨rank, -, hl⟩ := h.long
  have h1 {r : ℕ} {z} (hz : z ∈ T.lowerIdeal N rank r) : φ z = 0 := by
    refine map_eq_zero_of_mem_span ?_ hz
    rintro _ (⟨p, rfl⟩ | ⟨c, a, w, -, rfl | rfl⟩) <;> simp [hφ]
  by_cases h2 : s + 1 = opposite t
  · obtain ⟨κ, κ', γ, γ', h3, -⟩ := hl s i j
    have h4 := h1 h3
    rw [h2, opposite_involutive, map_sub, map_zsmul, map_mul, map_mul, map_mul, hφ, mul_zero,
      zero_mul, mul_zero, smul_zero, sub_zero] at h4
    exact h4
  by_cases h3 : s = opposite t
  · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, (sub_add_cancel s 1).symm⟩
    obtain ⟨i, rfl⟩ := (β.renumber q s).surjective i
    obtain ⟨κ, κ', γ, γ', -, h4⟩ := hl s i j
    have h5 := h1 h4
    rw [h3, opposite_involutive, map_sub, map_zsmul, map_mul, map_mul, hφ, mul_zero, zero_mul,
      smul_zero, sub_zero] at h5
    rw [h3]
    exact h5
  · refine map_eq_zero_of_mem_span ?_ (h.far s t i j h3 h2)
    rintro _ ⟨p, rfl⟩
    exact hφ _

/-- If all relations of the ring are zero, so are the products with those of the right module. -/
theorem IsAxisTriple.map_fromKnot_product (h : IsAxisTriple N C β q T) (hφ : ∀ a, φ (T.pure a) = 0)
    (x : B₀ →₀ ChordAlgebra A₀) (c : C₂) : φ (extendProduct T.product x (T.fromKnot c)) = 0 := by
  obtain ⟨E, hE⟩ := exists_leftProduct T.product φ (T.fromKnot c)
  rw [← hE]
  suffices h1 : E = 0 from DFunLike.congr_fun h1 x
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  obtain ⟨⟨t, i⟩, rfl⟩ := N.toNarrow.surjective b
  obtain ⟨⟨s, j⟩, rfl⟩ := N.fromWide.surjective c
  refine congrFun (congrFun (eq_of_steps (fun _ => h.exists_leftEquiv S fun _ => hφ _) (s := s + 1)
    (V := fun t i => E (Finsupp.single (N.toNarrow (t, i)) 1)) (W := 0)
    (fun t => ⟨E, fun i => ⟨rfl, rfl, (hE _).trans (h.map_toKnot_product hφ _ _)⟩⟩)
    (fun t => ⟨0, fun i => ⟨rfl, rfl, rfl⟩⟩) (funext fun i => (hE _).trans ?_)) t) i
  refine map_eq_zero_of_mem_span ?_ (h.near_right s i j)
  rintro _ ⟨d, p, -, rfl⟩
  exact hφ _

/-- **Values at all slices** that solve the relations give a map of the triple. -/
theorem IsAxisTriple.exists_tripleMap (h : IsAxisTriple N C β q T) {μ :
      ((B₀ →₀ CokernelRing T.pure) ⧸ leftRelations T.pure T.toKnot) →+
        ((C₁ →₀ CokernelRing T.pure) ⧸ rightRelations T.pure T.fromKnot) →+ CokernelRing T.pure}
    (hμ : ∀ x y, μ (leftClass T.pure T.toKnot x) (rightClass T.pure T.fromKnot y) =
      toCokernelRing T.pure (extendProduct T.product x y)) {μ' : H →+ H' →+ S} (hμ' : IsPairing μ')
    (hφ : ∀ a, φ (T.pure a) = 0) {V : ZMod (2 * m) → Fin n → H} {U : ZMod (2 * m) → Fin n → H'}
    (hV : ∀ s, T.IsLeftStep N φ s (V s) (V (s + 1)))
    (hU : ∀ s, T.IsRightStep N φ s (U s) (U (s + 1)))
    (hVU : ∀ s i j, φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, j))) = μ' (V s i) (U s j)) :
    ∃ (f : CokernelRing T.pure →+* S)
      (g : ((B₀ →₀ CokernelRing T.pure) ⧸ leftRelations T.pure T.toKnot) →+ H)
      (k : ((C₁ →₀ CokernelRing T.pure) ⧸ rightRelations T.pure T.fromKnot) →+ H'),
      (∀ r x, g (r • x) = f r • g x) ∧ (∀ r y, k (op r • y) = op (f r) • k y) ∧
      (∀ x y, f (μ x y) = μ' (g x) (k y)) ∧ (∀ z, f (toCokernelRing T.pure z) = φ z) ∧
      (∀ s i, g (leftClass T.pure T.toKnot (Finsupp.single (N.toNarrow (s, i)) 1)) = V s i) ∧
      ∀ s i, k (rightClass T.pure T.fromKnot (Finsupp.single (N.fromNarrow (s, i)) 1)) = U s i := by
  obtain ⟨f, hf⟩ := exists_ringHom_cokernel hφ
  obtain ⟨E, hE⟩ := exists_leftValue φ fun b => V (N.toNarrow.symm b).1 (N.toNarrow.symm b).2
  obtain ⟨E', hE'⟩ := exists_rightValue φ fun c => U (N.fromNarrow.symm c).1 (N.fromNarrow.symm c).2
  have h1 (s i) : E (Finsupp.single (N.toNarrow (s, i)) 1) = V s i := by simp [hE]
  have h2 (s i) : E' (Finsupp.single (N.fromNarrow (s, i)) 1) = U s i := by simp [hE']
  obtain ⟨g, hg, hg'⟩ := exists_left_cokernel hf fun b => by
    obtain ⟨⟨s, i⟩, rfl⟩ := N.toWide.surjective b
    rw [← hE]
    exact h.map_toKnot_eq_zero (by simpa only [h1] using hV s) i
  obtain ⟨k, hk, hk'⟩ := exists_right_cokernel hf fun c => by
    obtain ⟨⟨s, i⟩, rfl⟩ := N.fromWide.surjective c
    rw [← hE']
    exact h.map_fromKnot_eq_zero (by simpa only [h2] using hU s) i
  refine ⟨f, g, k, hg, hk, fun x y => ?_, hf, fun s i => by rw [hg', ← hE, h1], fun s i => by
    rw [hk', ← hE', h2]⟩
  obtain ⟨x, rfl⟩ := leftClass_surjective _ _ x
  obtain ⟨y, rfl⟩ := rightClass_surjective _ _ y
  rw [hμ, hf, hg', hk', ← hE, ← hE']
  have h3 (s i t j) :
      φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (t, j))) = μ' (V s i) (U t j) := by
    obtain ⟨F, hF⟩ := exists_leftProduct T.product φ (Finsupp.single (N.fromNarrow (t, j)) 1)
    exact congrFun (congrFun (eq_of_steps (fun _ => h.exists_leftEquiv S fun _ => hφ _) (s := t)
      (V := fun s i => φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (t, j))))
      (fun s => ⟨F, fun i => ⟨by rw [hF, extendProduct_single], by rw [hF, extendProduct_single],
        (hF _).trans (h.map_toKnot_product hφ _ _)⟩⟩) (fun s => (hV s).pair hμ' (U t j))
      (funext fun i => hVU t i j)) s) i
  have h4 (s i) : φ (extendProduct T.product (Finsupp.single (N.toNarrow (s, i)) 1) y) =
      μ' (V s i) (E' y) := by
    obtain ⟨F, hF⟩ := exists_rightProduct T.product φ (Finsupp.single (N.toNarrow (s, i)) 1)
    obtain ⟨F', hF'⟩ := exists_rightPairing hμ' (V s i)
    rw [← hF, ← hF', ← LinearMap.comp_apply]
    refine DFunLike.congr_fun (Finsupp.lhom_ext' fun c => LinearMap.ext_ring_op ?_) y
    obtain ⟨⟨t, j⟩, rfl⟩ := N.fromNarrow.surjective c
    exact (hF _).trans ((congrArg φ (extendProduct_single ..)).trans ((h3 s i t j).trans
      ((congrArg (μ' _) (h2 t j)).symm.trans (hF' _).symm)))
  obtain ⟨F, hF⟩ := exists_leftProduct T.product φ y
  obtain ⟨F', hF'⟩ := exists_leftPairing hμ' (E' y)
  rw [← hF, ← hF', ← LinearMap.comp_apply]
  refine DFunLike.congr_fun (Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_) x
  obtain ⟨⟨s, i⟩, rfl⟩ := N.toNarrow.surjective b
  exact (hF _).trans ((h4 s i).trans ((congrArg (μ' · _) (h1 s i)).symm.trans (hF' _).symm))

end KnotContact.Thin
