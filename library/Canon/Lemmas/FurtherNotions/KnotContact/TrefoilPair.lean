/-
The enhanced knot contact homology of the two trefoils.
-/
import Canon.Lemmas.FurtherNotions.KnotContact.TrefoilTriple

/-!
# The enhanced triples of the two trefoils

The groups of the right and of the left trefoil are isomorphic by a map that fixes the meridian and
inverts the longitude.  So their enhanced triples are isomorphic when the classes of the torus are
forgotten.  They are not isomorphic by maps that fix these classes: the class `l * m ^ 6` is
central in the ring of the right trefoil, and not in that of the left one.

## Main results

* `KnotContact.LinkChoices.exists_equiv_trefoils`
* `KnotContact.LinkChoices.not_isomorphicFixingTorus_trefoils`
* `KnotContact.LinkChoices.exists_equiv_not_isomorphicFixingTorus`
-/

open Multiplicative MulOpposite Braid

noncomputable section

namespace KnotContact

section

variable {R R' M M' N N' X X' Y Y' : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R' M'] [AddCommGroup N] [Module Rᵐᵒᵖ N] [AddCommGroup N']
  [Module R'ᵐᵒᵖ N'] {torus : Multiplicative (ℤ × ℤ) → R} {left : X → M} {right : Y → N}
  {product : X → Y → R} {torus' : Multiplicative (ℤ × ℤ) → R'} {left' : X' → M'} {right' : Y' → N'}
  {product' : X' → Y' → R'}

/-- The classes of the torus may be renamed and given signs. -/
theorem AreIsomorphicFixingTorus.smul_comp
    (h : AreIsomorphicFixingTorus torus left right product torus' left' right' product')
    (σ : Multiplicative (ℤ × ℤ) → Multiplicative (ℤ × ℤ)) (s : Multiplicative (ℤ × ℤ) → ℤˣ) :
    AreIsomorphicFixingTorus (fun γ => s γ • torus (σ γ)) left right product
      (fun γ => s γ • torus' (σ γ)) left' right' product' :=
  let ⟨f, g, h, hg, hh, hf, hp⟩ := h
  ⟨f, g, h, hg, hh, fun γ => (map_zsmul f _ _).trans (congrArg (s γ • ·) (hf (σ γ))), hp⟩

/-- Signs cancel. -/
private theorem smul_smul_eq (a b : ℤˣ) (x : R) : (a * b) • b • x = a • x := by
  rw [smul_smul, mul_assoc, Int.units_mul_self, mul_one]

/-- Elements that commute up to a sign of one of them commute. -/
private theorem mul_comm_of_smul {a : ℤˣ} {x y : R} (h : a • x * y = y * a • x) :
    x * y = y * x := by
  rwa [smul_mul_assoc, mul_smul_comm, smul_left_cancel_iff] at h

end

namespace Cord

variable {G G' : Type} [Group G] [Group G'] {t : Multiplicative (ℤ × ℤ) →* G}
  {t' : Multiplicative (ℤ × ℤ) →* G'}

/-- **The triples of cords of isomorphic groups are isomorphic.**  The isomorphism may move the
classes of the torus by an automorphism `σ` that fixes the meridian. -/
theorem areIsomorphicFixingTorus_of_mulEquiv (φ : G ≃* G') (σ : MulAut (Multiplicative (ℤ × ℤ)))
    (hσ : σ (ofAdd (0, 1)) = ofAdd (0, 1)) (h : ∀ γ, φ (t γ) = t' (σ γ)) :
    AreIsomorphicFixingTorus (torus t) (id : ToKnot t → _) (id : FromKnot t → _) (product t)
      (fun γ => torus t' (σ γ)) (id : ToKnot t' → _) (id : FromKnot t' → _) (product t') := by
  let Φ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G' := MonoidAlgebra.mapDomainRingEquiv ℤ φ
  let S : TorusRing ≃+* TorusRing := MonoidAlgebra.mapDomainRingEquiv ℤ σ
  have hS : S gap = gap := by
    rw [gap, map_sub, map_one]
    exact congrArg (1 - ·) ((MonoidAlgebra.mapDomainRingEquiv_single ..).trans (by rw [hσ]; rfl))
  have hΦ (x : TorusRing) : Φ (torusMap t x) = torusMap t' (S x) := by
    have h1 : (MonoidAlgebra.mapDomainRingHom ℤ (φ : G →* G')).comp (torusMap t) =
        (torusMap t').comp (MonoidAlgebra.mapDomainRingHom ℤ (σ : _ →* _)) := by
      rw [← MonoidAlgebra.mapDomainRingHom_comp, ← MonoidAlgebra.mapDomainRingHom_comp]
      exact congrArg _ (MonoidHom.ext h)
    exact RingHom.congr_fun h1 x
  have hgap : Φ (torusMap t gap) = torusMap t' gap := by rw [hΦ, hS]
  let F : PairRing t ≃+* PairRing t' :=
    { (AddEquiv.prodCongr S.toAddEquiv Φ.toAddEquiv :
        TorusRing × MonoidAlgebra ℤ G ≃+ TorusRing × MonoidAlgebra ℤ G') with
      map_mul' := fun a b => PairRing.ext (map_mul S _ _) (by
        show Φ (torusMap t a.1 * b.2 + a.2 * torusMap t b.1 + a.2 * torusMap t gap * b.2) =
          torusMap t' (S a.1) * Φ b.2 + Φ a.2 * torusMap t' (S b.1) +
            Φ a.2 * torusMap t' gap * Φ b.2
        simp only [map_add, map_mul, hΦ, hS]) }
  have hF : (PairRing.relations t).ringCon = (PairRing.relations t').ringCon.comap F := by
    refine RingCon.ext fun a b => ?_
    rw [RingCon.comap_rel, TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff, ← map_sub,
      PairRing.mem_relations, PairRing.mem_relations]
    refine S.toEquiv.exists_congr fun x => and_congr ?_ ?_
    · show _ ↔ S (a - b).1 = gap * S x
      rw [← hS, ← map_mul, S.injective.eq_iff, hS]
    · show _ ↔ Φ (a - b).2 = -torusMap t' (S x)
      rw [← hΦ, ← map_neg Φ, Φ.injective.eq_iff]
  refine ⟨RingCon.congr F hF, Φ.toAddEquiv, Φ.toAddEquiv, fun r x => ?_, fun r x => ?_, fun γ => ?_,
    ?_⟩
  · obtain ⟨r, rfl⟩ := RingCon.mk'_surjective _ r
    show Φ ((torusMap t r.1 + r.2 * torusMap t gap) * ToKnot.equiv t x) =
      (torusMap t' (S r.1) + Φ r.2 * torusMap t' gap) * Φ (ToKnot.equiv t x)
    rw [map_mul, map_add, map_mul, hΦ, hgap]
  · obtain ⟨r, rfl⟩ := RingCon.mk'_surjective _ r
    show Φ (FromKnot.equiv t x * (torusMap t r.1 + torusMap t gap * r.2)) =
      Φ (FromKnot.equiv t x) * (torusMap t' (S r.1) + torusMap t' gap * Φ r.2)
    rw [map_mul, map_add, map_mul, hΦ, hgap]
  · refine congrArg (PairRing.relations t').ringCon.mk' (PairRing.ext ?_ (map_zero Φ))
    exact MonoidAlgebra.mapDomainRingEquiv_single ..
  · rintro x y _ _ rfl rfl
    refine congrArg (PairRing.relations t').ringCon.mk' (PairRing.ext (map_zero S) ?_)
    exact map_mul Φ _ _

/-- A class of the torus goes to the element of the group that it gives. -/
private theorem torusMap_of (t : Multiplicative (ℤ × ℤ) →* G) (γ : Multiplicative (ℤ × ℤ)) :
    torusMap t (MonoidAlgebra.of ℤ _ γ) = MonoidAlgebra.of ℤ G (t γ) :=
  MonoidAlgebra.mapDomain_single ..

/-- A class of the torus is central in the ring of cords if and only if it is in the group. -/
theorem forall_torus_mul_comm_iff {γ : Multiplicative (ℤ × ℤ)} :
    (∀ r, torus t γ * r = r * torus t γ) ↔ ∀ g, t γ * g = g * t γ := by
  refine ⟨fun h g => ?_, fun h r => ?_⟩
  · have h1 := h (cord t (MonoidAlgebra.of ℤ G g))
    have h2 : torus t γ * cord t (MonoidAlgebra.of ℤ G g) =
        cord t (MonoidAlgebra.of ℤ G (t γ * g)) := by
      refine congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (mul_zero _) ?_)
      show torusMap t _ * _ + 0 * torusMap t 0 + 0 * torusMap t gap * _ = _
      rw [torusMap_of, map_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
    have h3 : cord t (MonoidAlgebra.of ℤ G g) * torus t γ =
        cord t (MonoidAlgebra.of ℤ G (g * t γ)) := by
      refine congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (zero_mul _) ?_)
      show torusMap t 0 * 0 + _ * torusMap t _ + _ * torusMap t gap * 0 = _
      rw [torusMap_of, map_mul, mul_zero, mul_zero, zero_add, add_zero]
    exact MonoidAlgebra.of_injective (cord_injective t (h2.symm.trans (h1.trans h3)))
  · obtain ⟨r, rfl⟩ := RingCon.mk'_surjective _ r
    refine congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (mul_comm _ _) ?_)
    show torusMap t _ * r.2 + 0 * torusMap t r.1 + 0 * torusMap t gap * r.2 =
      torusMap t r.1 * 0 + r.2 * torusMap t _ + r.2 * torusMap t gap * 0
    rw [torusMap_of, MonoidAlgebra.of_apply, (MonoidAlgebra.single_commute h (mul_comm 1) r.2).eq]
    simp only [zero_mul, mul_zero, add_zero, zero_add]

end Cord

section Trefoil

/-- The braid word of a trefoil, the left one for `false`. -/
private abbrev trefoilWord (b : Bool) : List (Fin (2 - 1) × Bool) := [(0, b), (0, b), (0, b)]

/-- The word along the strands of a trefoil. -/
private abbrev trefoilLongitude (b : Bool) (k : Fin 2) : FreeGroup (Fin 2) :=
  ((List.range 2).map fun i =>
    strandConjugator (trefoilWord b) ((strandPerm (trefoilWord b))^[i] k)).prod

variable {H : Type} [Group H] (b : Bool) (f : Fin 2 → H)

/-- The Artin relators of the word of a trefoil give the braid relation. -/
private theorem lift_artinRelator_eq_one_iff :
    (∀ k, FreeGroup.lift f (artinRelator (trefoilWord b) k) = 1) ↔
      f 0 * f 1 * f 0 = f 1 * f 0 * f 1 := by
  rw [Fin.forall_fin_two]
  cases b
  · rw [show artinRelator (trefoilWord false) 0 =
      (.of 0 * .of 1 * .of 0)⁻¹ * (.of 1 * .of 0 * .of 1) by decide,
      show artinRelator (trefoilWord false) 1 =
      (.of 1)⁻¹ * (.of 1 * .of 0 * .of 1)⁻¹ * (.of 0 * .of 1 * .of 0) * .of 1 by decide]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    refine ⟨fun h => inv_mul_eq_one.1 h.1, fun h => ?_⟩
    rw [h]
    constructor <;> group
  · rw [show artinRelator (trefoilWord true) 0 =
      (.of 1 * .of 0 * .of 1) * (.of 0 * .of 1 * .of 0)⁻¹ by decide,
      show artinRelator (trefoilWord true) 1 =
      (.of 1)⁻¹ * (.of 0 * .of 1 * .of 0) * (.of 1 * .of 0 * .of 1)⁻¹ * .of 1 by decide]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    refine ⟨fun h => (mul_inv_eq_one.1 h.1).symm, fun h => ?_⟩
    rw [h]
    constructor <;> group

variable {f}

/-- The longitude of a trefoil in two generators. -/
private theorem lift_trefoilLongitude (h : f 0 * f 1 * f 0 = f 1 * f 0 * f 1) (k : Fin 2) :
    FreeGroup.lift f (trefoilLongitude b k) =
      bif b then (f k * f (k + 1) * f k) ^ 2 * (f k ^ 3)⁻¹
      else ((f k * f (k + 1) * f k) ^ 2)⁻¹ * f k ^ 3 := by
  generalize hx : f 0 = x at *
  generalize hy : f 1 = y at *
  cases b <;> fin_cases k <;>
    simp only [cond, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_add, Fin.reduceAdd, hx, hy,
      pow_succ, pow_zero, one_mul]
  · rw [show trefoilLongitude false 0 = (.of 1)⁻¹ * (.of 0)⁻¹ * (.of 0)⁻¹ * (.of 1)⁻¹ * .of 0
      by decide, eq_inv_mul_iff_mul_eq]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hx, hy]
    calc _ = x * y * x * (x * y * x) * (y⁻¹ * x⁻¹ * x⁻¹ * y⁻¹ * x) := by group
      _ = x * y * x * (y * x * y) * (y⁻¹ * x⁻¹ * x⁻¹ * y⁻¹ * x) := by rw [h]
      _ = x * (y * x * y) * (x⁻¹ * y⁻¹ * x) := by group
      _ = x * (x * y * x) * (x⁻¹ * y⁻¹ * x) := by rw [h]
      _ = x * x * x := by group
  · rw [show trefoilLongitude false 1 =
      (.of 1)⁻¹ * (.of 0)⁻¹ * (.of 1)⁻¹ * .of 0 * (.of 1)⁻¹ * (.of 0)⁻¹ * .of 1 by decide,
      eq_inv_mul_iff_mul_eq]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hx, hy]
    calc _ = y * (x * y * x) * (y⁻¹ * x⁻¹ * y) := by group
      _ = y * (y * x * y) * (y⁻¹ * x⁻¹ * y) := by rw [h]
      _ = y * y * y := by group
  · rw [show trefoilLongitude true 0 =
      .of 0 * .of 1 * .of 0 * (.of 1)⁻¹ * .of 0 * .of 1 * (.of 0)⁻¹ by decide,
      eq_mul_inv_iff_mul_eq]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hx, hy]
    calc _ = x * y * x * (y⁻¹ * (x * y * x) * x) := by group
      _ = x * y * x * (y⁻¹ * (y * x * y) * x) := by rw [h]
      _ = x * y * x * (x * y * x) := by group
  · rw [show trefoilLongitude true 1 = .of 0 * .of 1 * .of 1 * .of 0 * (.of 1)⁻¹ by decide,
      eq_mul_inv_iff_mul_eq]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hx, hy]
    calc _ = x * y * (y * x * y) * y := by group
      _ = x * y * (x * y * x) * y := by rw [h]
      _ = x * y * x * (y * x * y) := by group
      _ = y * x * y * (y * x * y) := by rw [h]

/-- Homomorphisms of the group of the torus that agree on a basis are equal. -/
private theorem torus_hom_ext {G : Type} [Group G] {f g : Multiplicative (ℤ × ℤ) →* G} {k : ℤ}
    (h : f (ofAdd (0, 1)) = g (ofAdd (0, 1))) (h' : f (ofAdd (1, k)) = g (ofAdd (1, k))) :
    f = g := by
  refine MonoidHom.ext fun γ => ?_
  have h1 : γ = ofAdd (1, k) ^ γ.toAdd.1 * ofAdd (0, 1) ^ (γ.toAdd.2 - γ.toAdd.1 * k) := by
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, eq_comm, ← toAdd.apply_eq_iff_eq]
    ext <;> simp
  rw [h1, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h, h']

/-- The classes of the torus in the group `⟨X, Y | X Y X = Y X Y⟩` of a trefoil: `m` is `X`, and
`l ^ s * m ^ 6` is the square of `X Y X`. -/
private def IsTrefoil {G : Type} [Group G] (t : Multiplicative (ℤ × ℤ) →* G) (s : ℤ) : Prop :=
  ∃ X Y : G, X * Y * X = Y * X * Y ∧ Subgroup.closure {X, Y} = ⊤ ∧
    (∀ (H : Type) [Group H] (a b : H), a * b * a = b * a * b → ∃ φ : G →* H, φ X = a ∧ φ Y = b) ∧
    t (ofAdd (0, 1)) = X ∧ t (ofAdd (s, 6)) = (X * Y * X) ^ 2

/-- The group of a trefoil, with its meridian and longitude. -/
private theorem isTrefoil {G : Type} [Group G] {t : Multiplicative (ℤ × ℤ) →* G}
    (E : PresentedGroup (Set.range (artinRelator (trefoilWord b))) ≃* G) {k : Fin 2}
    (hk : E (.of k) = t (ofAdd (0, 1)))
    (hl : E (.mk _ (trefoilLongitude b k)) = t (ofAdd (1, bif b then 3 else -3))) :
    IsTrefoil t (bif b then 1 else -1) := by
  have hE (g : FreeGroup (Fin 2)) : E (.mk _ g) = FreeGroup.lift (fun i => E (.of i)) g :=
    FreeGroup.lift_unique (E.toMonoidHom.comp (PresentedGroup.mk _)) fun _ => rfl
  have h1 : E (.of 0) * E (.of 1) * E (.of 0) = E (.of 1) * E (.of 0) * E (.of 1) :=
    (lift_artinRelator_eq_one_iff b fun i => E (.of i)).1 fun k => by
      rw [← hE, EmbeddingLike.map_eq_one_iff]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨k, rfl⟩)
  refine ⟨E (.of k), E (.of (k + 1)), ?_, ?_, fun H _ x y hxy => ?_, hk.symm, ?_⟩
  · fin_cases k
    · exact h1
    · exact h1.symm
  · have h2 : ({E (.of k), E (.of (k + 1))} : Set G) = E '' Set.range .of := by
      ext g
      fin_cases k <;> simp [Fin.exists_fin_two, eq_comm, or_comm]
    rw [h2, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
      ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact E.surjective
  · let f (i : Fin 2) : H := if i = k then x else y
    have hf : f 0 * f 1 * f 0 = f 1 * f 0 * f 1 := by
      fin_cases k
      · exact hxy
      · exact hxy.symm
    refine ⟨(PresentedGroup.toGroup (f := f) (Set.forall_mem_range.2
      ((lift_artinRelator_eq_one_iff b f).2 hf))).comp E.symm.toMonoidHom, ?_, ?_⟩
    · simp [f]
    · simp [f]
  · rw [hE, lift_trefoilLongitude b h1] at hl
    cases b
    · have h2 : (ofAdd ((-1, 6) : ℤ × ℤ)) = ofAdd (0, 1) ^ 3 * (ofAdd (1, -3))⁻¹ := rfl
      show t (ofAdd (-1, 6)) = _
      rw [h2, map_mul, map_pow, map_inv, ← hk, ← show _ = t (ofAdd (1, -3)) from hl]
      exact (congrArg _ (mul_inv_rev _ _)).trans ((mul_inv_cancel_left _ _).trans (inv_inv _))
    · have h2 : (ofAdd ((1, 6) : ℤ × ℤ)) = ofAdd (1, 3) * ofAdd (0, 1) ^ 3 := rfl
      show t (ofAdd (1, 6)) = _
      rw [h2, map_mul, map_pow, ← hk, ← show _ = t (ofAdd (1, 3)) from hl]
      exact inv_mul_cancel_right _ _

/-- The groups of two trefoils are isomorphic, by a map that fixes the meridian. -/
private theorem IsTrefoil.exists_mulEquiv {G G' : Type} [Group G] [Group G']
    {t : Multiplicative (ℤ × ℤ) →* G} {t' : Multiplicative (ℤ × ℤ) →* G'} {s s' : ℤ}
    (h : IsTrefoil t s) (h' : IsTrefoil t' s') :
    ∃ φ : G ≃* G', φ (t (ofAdd (0, 1))) = t' (ofAdd (0, 1)) ∧
      φ (t (ofAdd (s, 6))) = t' (ofAdd (s', 6)) := by
  obtain ⟨X, Y, hXY, hc, hu, hX, hl⟩ := h
  obtain ⟨X', Y', hXY', hc', hu', hX', hl'⟩ := h'
  obtain ⟨φ, hφ, hφ'⟩ := hu G' X' Y' hXY'
  obtain ⟨ψ, hψ, hψ'⟩ := hu' G X Y hXY
  refine ⟨φ.toMulEquiv ψ (MonoidHom.eq_of_eqOn_dense hc ?_) (MonoidHom.eq_of_eqOn_dense hc' ?_),
    ?_, ?_⟩
  · simp [Set.EqOn, *]
  · simp [Set.EqOn, *]
  · simp [*]
  · simp [*]

/-- The square of `X Y X` is central. -/
private theorem mul_comm_of_closure_eq_top {G : Type} [Group G] {X Y : G}
    (h : X * Y * X = Y * X * Y) (hc : Subgroup.closure {X, Y} = ⊤) (g : G) :
    (X * Y * X) ^ 2 * g = g * (X * Y * X) ^ 2 := by
  have h1 : SemiconjBy (X * Y * X) X Y := (congrArg (· * X) h).trans (by simp only [mul_assoc])
  have h2 : SemiconjBy (X * Y * X) Y X := by
    rw [SemiconjBy, mul_assoc, mul_assoc, ← mul_assoc Y, ← h]
  have h3 : Subgroup.closure {X, Y} ≤ Subgroup.centralizer {(X * Y * X) ^ 2} := by
    refine (Subgroup.closure_le _).2 (Set.pair_subset ?_ ?_) <;>
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, pow_two]
    · exact (h2.mul_left h1).eq.symm
    · exact (h1.mul_left h2).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h3 (hc ▸ Subgroup.mem_top g))).symm

/-- The twelfth power of `X` is not central. -/
private theorem pow_mul_ne_mul_pow {G : Type} [Group G] {X Y : G}
    (hu : ∀ (H : Type) [Group H] (a b : H), a * b * a = b * a * b →
      ∃ φ : G →* H, φ X = a ∧ φ Y = b) : X ^ 12 * Y ≠ Y * X ^ 12 := by
  intro h
  obtain ⟨φ, hφ, hφ'⟩ := hu (Equiv.Perm (Fin 5)) c[0, 1, 2, 3, 4] c[0, 2, 4, 3, 1] (by decide)
  have h1 := congrArg φ h
  rw [map_mul, map_mul, map_pow, hφ, hφ'] at h1
  exact absurd h1 (by decide +kernel)

end Trefoil

namespace LinkChoices

variable {K K' : SpaceKnot}

/-- The words of the two trefoils. -/
private theorem isClosure_trefoilWord (b : Bool) :
    IsClosure (BraidGroup.mk 2 (FreeGroup.mk (trefoilWord b)))
      (bif b then Knot.rightTrefoil else Knot.leftTrefoil) := by
  cases b
  · have h := ClosedBraid.isClosure_leftTrefoil
    rwa [← BraidGroup.mk_of, ← map_inv, ← map_pow] at h
  · have h := ClosedBraid.isClosure_rightTrefoil
    rwa [← BraidGroup.mk_of, ← map_pow] at h

/-- There are data on the two trefoils. -/
private theorem exists_data (b : Bool) : ∃ K : SpaceKnot,
    K.IsotopicB (bif b then Knot.rightTrefoil else Knot.leftTrefoil) ∧
      ∃ D : LinkChoices K, D.HasCordTriple :=
  have hβ := isClosure_trefoilWord b
  let ⟨K, hK, hD⟩ := Thin.exists_hasCordTriple le_rfl ⟨by norm_num, hβ.sameCycle_toPerm⟩
  ⟨K, Knot.Link.equivalent_iff_isotopic.1 (hK.equivalent hβ), hD⟩

/-- All data on a trefoil give the triple of cords of its group. -/
private theorem exists_isTrefoil (b : Bool)
    (hK : K.IsotopicB (bif b then Knot.rightTrefoil else Knot.leftTrefoil))
    (D : LinkChoices K) :
    ∃ (G : Type) (_ : Group G) (t : Multiplicative (ℤ × ℤ) →* G),
      IsTrefoil t (bif b then 1 else -1) ∧ Cord.IsCordTriple D t := by
  have hβ := isClosure_trefoilWord b
  obtain ⟨K₁, hK₁, D₁, x, t, ht, hF₁, χ, h₁⟩ := Thin.exists_hasCordTriple le_rfl
    ⟨by norm_num, hβ.sameCycle_toPerm⟩
  have h := Knot.Link.equivalent_iff_isotopic.1 (hK₁.equivalent hβ)
  obtain ⟨hF, hF', h₂⟩ := IsomorphicFixingTorus.of_isotopicB (hK.trans h.symm) D D₁
  refine ⟨_, _, t, ?_, hF, χ, h₂.trans h₁ (leftClass_surjective _ _) (rightClass_surjective _ _)⟩
  obtain ⟨x', t', E, k, ht', -, hk, hl⟩ := exists_cordGroup (List.cons_ne_nil _ _) hK₁
  obtain ⟨e, he, he'⟩ := (Knot.Link.IsotopicB.refl _).exists_mulEquiv_of_isPeripheralPair ht' ht
  have hneg {a : ℤ × ℤ} (h : e (t' (ofAdd a)) = t (ofAdd a)) :
      e (t' (ofAdd (-a))) = t (ofAdd (-a)) := by
    rw [ofAdd_neg, map_inv, map_inv, map_inv, h]
  have het : e.toMonoidHom.comp t' = t := torus_hom_ext (k := 0) (hneg he) (hneg he')
  exact isTrefoil b (E.trans e) (k := k) (by rw [← het, MulEquiv.trans_apply, hk]; rfl) (by
    rw [← het]
    refine (congrArg e hl).trans ?_
    cases b <;> rfl)

variable {D : LinkChoices K} {D' : LinkChoices K'}

/-- **The triples of the two trefoils.**  The rings, the modules and the products are isomorphic, by
maps that invert the longitude and fix the meridian, up to signs. -/
theorem exists_equiv_trefoils (hK : K.IsotopicB Knot.rightTrefoil)
    (hK' : K'.IsotopicB Knot.leftTrefoil) (hD : D.HasFiniteCounts) (hD' : D'.HasFiniteCounts) :
    ∃ (f : RingKK hD ≃+* RingKK hD') (g : ModKp hD ≃+ ModKp hD') (h : ModPK hD ≃+ ModPK hD'),
      (∀ r x, g (r • x) = f r • g x) ∧ (∀ r y, h (op r • y) = op (f r) • h y) ∧
      (∀ x y x' y', g (leftClass (dA hD) (dB hD) x) = leftClass (dA hD') (dB hD') x' →
        h (rightClass (dA hD) (dC hD) y) = rightClass (dA hD') (dC hD') y' →
          f (lowestProduct hD x y) = lowestProduct hD' x' y') ∧
      ∀ i j : ℤ, ∃ s : ℤˣ, f (torusClass (dA hD) (ofAdd (i, j))) =
        s • torusClass (dA hD') (ofAdd (-i, j)) := by
  obtain ⟨G, _, t, ht, _, χ, h₁⟩ := exists_isTrefoil true hK D
  obtain ⟨G', _, t', ht', _, χ', h₁'⟩ := exists_isTrefoil false hK' D'
  obtain ⟨φ, hφ, hφ'⟩ := ht.exists_mulEquiv ht'
  let σ : MulAut (Multiplicative (ℤ × ℤ)) :=
    AddEquiv.toMultiplicative ((AddEquiv.neg ℤ).prodCongr (AddEquiv.refl ℤ))
  have hσ : φ.toMonoidHom.comp t = t'.comp σ.toMonoidHom := torus_hom_ext (k := 6) hφ hφ'
  have h₂ := (Cord.areIsomorphicFixingTorus_of_mulEquiv φ σ rfl (DFunLike.congr_fun hσ)).smul_comp
    id χ
  have h₃ := h₁'.symm.smul_comp σ fun γ => χ γ * χ' (σ γ)
  rw [show (fun γ => (χ γ * χ' (σ γ)) • χ' (σ γ) • Cord.torus t' (σ γ)) =
    fun γ => χ γ • Cord.torus t' (σ γ) from funext fun γ => smul_smul_eq _ _ _] at h₃
  obtain ⟨f, g, h, hg, hh, hf, hp⟩ := (h₁.trans h₂ Function.surjective_id
    Function.surjective_id).trans h₃ Function.surjective_id Function.surjective_id
  exact ⟨f, g, h, hg, hh, hp, fun i j => ⟨_, hf _⟩⟩

/-- **The triples of the two trefoils are not isomorphic** by maps that fix the classes of the
torus. -/
theorem not_isomorphicFixingTorus_trefoils (hK : K.IsotopicB Knot.rightTrefoil)
    (hK' : K'.IsotopicB Knot.leftTrefoil) : ¬ D.IsomorphicFixingTorus D' := by
  rintro ⟨hF, hF', h₀⟩
  obtain ⟨G, _, t, ht, _, χ, h₁⟩ := exists_isTrefoil true hK D
  obtain ⟨G', _, t', ht', _, χ', h₁'⟩ := exists_isTrefoil false hK' D'
  obtain ⟨f, -, -, -, -, hf, -⟩ := (areIsomorphicFixingTorus_smul_iff _ _).1
    ((h₁.symm.trans h₀ (leftClass_surjective _ _) (rightClass_surjective _ _)).trans h₁'
      (leftClass_surjective _ _) (rightClass_surjective _ _))
  obtain ⟨X, Y, hXY, hc, hu, hX, hl⟩ := ht
  obtain ⟨X', Y', hXY', hc', hu', hX', hl'⟩ := ht'
  have h2 : ∀ g, t (ofAdd (1, 6)) * g = g * t (ofAdd (1, 6)) :=
    (show t (ofAdd (1, 6)) = _ from hl) ▸ mul_comm_of_closure_eq_top hXY hc
  have h3 : ∀ g, t' (ofAdd (1, 6)) * g = g * t' (ofAdd (1, 6)) := by
    refine Cord.forall_torus_mul_comm_iff.1 fun r => ?_
    obtain ⟨r, rfl⟩ := f.surjective r
    refine mul_comm_of_smul (a := χ (ofAdd (1, 6)) * χ' (ofAdd (1, 6))) ?_
    refine (congrArg (· * f r) (hf _).symm).trans (.trans ?_ (congrArg (f r * ·) (hf _)))
    rw [← map_mul, ← map_mul, Cord.forall_torus_mul_comm_iff.2 h2]
  have h4 : X' ^ 12 = t' (ofAdd (1, 6)) * (X' * Y' * X') ^ 2 := by
    rw [← hl', ← map_mul, ← hX', ← map_pow]
    rfl
  refine pow_mul_ne_mul_pow hu' ?_
  rw [h4, mul_assoc, mul_comm_of_closure_eq_top hXY' hc', ← mul_assoc, h3, mul_assoc]

/-- **The classes of the torus matter.**  There are data with isomorphic rings, modules and products
that are not isomorphic by maps that fix the classes of the torus. -/
theorem exists_equiv_not_isomorphicFixingTorus :
    ∃ (K K' : SpaceKnot) (D : LinkChoices K) (D' : LinkChoices K')
      (hD : D.HasFiniteCounts) (hD' : D'.HasFiniteCounts) (f : RingKK hD ≃+* RingKK hD')
      (g : ModKp hD ≃+ ModKp hD') (h : ModPK hD ≃+ ModPK hD'),
      (∀ r x, g (r • x) = f r • g x) ∧ (∀ r y, h (op r • y) = op (f r) • h y) ∧
      (∀ x y x' y', g (leftClass (dA hD) (dB hD) x) = leftClass (dA hD') (dB hD') x' →
        h (rightClass (dA hD) (dC hD) y) = rightClass (dA hD') (dC hD') y' →
          f (lowestProduct hD x y) = lowestProduct hD' x' y') ∧ ¬ D.IsomorphicFixingTorus D' := by
  obtain ⟨K, hK, D, -, -, -, hD, -⟩ := exists_data true
  obtain ⟨K', hK', D', -, -, -, hD', -⟩ := exists_data false
  obtain ⟨f, g, h, hg, hh, hp, -⟩ := exists_equiv_trefoils hK hK' hD hD'
  exact ⟨K, K', D, D', hD, hD', f, g, h, hg, hh, hp, not_isomorphicFixingTorus_trefoils hK hK'⟩

end LinkChoices

end KnotContact
