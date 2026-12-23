/-
The Chern classes of a sum of two bundles.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Vanishing
import Canon.Lemmas.FurtherNotions.ChernClass.Coordinates
import Canon.Lemmas.FurtherNotions.ChernClass.InfinityProduct
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing

/-!
# The Chern classes of a sum

The lines in the fibres of `V ⊕ W ⊕ ℂ` with a part in `V` and those with a part in `W ⊕ ℂ` form two
open sets, which cover.  On the first the polynomial of the Chern classes of `V` vanishes, on the
second the relation of `W` holds.  So the product of the two is zero.

## Main definitions

* `FurtherNotions.ChernClass.lineMap`: the lines through the values of an equivariant map.

## Main results

* `FurtherNotions.ChernClass.isChernClasses_sum`: additivity of the Chern classes.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon GromovWitten

noncomputable section

namespace FurtherNotions.ChernClass

/-- The product of two homogeneous polynomials in a central element. -/
theorem sum_mul_sum_eq {A : Type*} [Ring A] {x : A} (hx : ∀ y, Commute x y) {a b : ℕ → A}
    {r s : ℕ} (ha : ∀ i, r < i → a i = 0) (hb : ∀ j, s < j → b j = 0) :
    (∑ i ∈ Finset.range (r + 1), a i * x ^ (r - i)) *
        ∑ j ∈ Finset.range (s + 1), b j * x ^ (s + 1 - j) =
      ∑ k ∈ Finset.range (r + s + 1),
        (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * x ^ (r + s + 1 - k) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1 + p.2) (t := Finset.range (r + s + 1))
      fun p hp => by
        have := Finset.mem_product.1 hp
        simp only [Finset.mem_range] at this ⊢
        omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j), Finset.sum_mul]
  refine Finset.sum_subset_zero_on_sdiff (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (Finset.mem_filter.1 hp).2
  · simp only [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, not_and'] at hp
    have := hp.2 hp.1
    rcases lt_or_ge r p.1 with h | h
    · rw [ha _ h, zero_mul, zero_mul]
    · rw [hb _ (by omega), mul_zero, zero_mul]
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [mul_assoc, ← mul_assoc (x ^ _), ((hx (b p.2)).pow_left _).eq, mul_assoc, ← pow_add,
      ← mul_assoc, ← hp.2]
    congr 2
    omega

section LineMap

variable {V : Type} [MulAction ℂ V] [TopologicalSpace V] {Q : Type} [TopologicalSpace Q]
  [MulAction (Unit → ℂˣ) Q]

/-- The lines through the values of an equivariant map to the pairs. -/
def lineMap (g : C(Q, CompletionCone V)) (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x) :
    C(OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) Q, ProjectiveCompletion V) :=
  (orbitLine V).comp (CharacterFrame.orbitSpaceLift (MonoidHom.id _) g fun t x => hg t x)

/-- The lines through the pairs of an open invariant set form an open part. -/
theorem isOpenEmbedding_lineMap [ContinuousSMul ℂ V]
    {U : SubMulAction (Unit → ℂˣ) (CompletionCone V)} (hU : IsOpen (U : Set (CompletionCone V))) :
    IsOpenEmbedding (lineMap (subInclusion U) (subInclusion_smul U)) := by
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun a b h => ?_)
    fun O hO => ?_
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
    obtain ⟨t, ht⟩ := CompletionCone.toCompletion_eq_iff.1 h
    exact (toOrbitSpace_eq_iff.2 ⟨⟨t, Subgroup.mem_top t⟩, Subtype.ext ht⟩).symm
  · rw [← (CompletionCone.isQuotientMap_toCompletion V).isOpen_preimage]
    convert hU.isOpenMap_subtype_val _ (hO.preimage (toOrbitSpace ⊤).continuous) using 1
    ext q
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨t, rfl⟩ := CompletionCone.toCompletion_eq_iff.1 h
      exact ⟨t • x, mem_of_eq_of_mem (s := O)
        (toOrbitSpace_eq_iff.2 ⟨⟨t, Subgroup.mem_top t⟩, rfl⟩) ha, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩

/-- The class of the hyperplanes pulls back to one class along all equivariant maps. -/
theorem pullback_lineMap_hyperplaneClass [ContinuousSMul ℂ V] [ContinuousConstSMul (Unit → ℂˣ) Q]
    {m : ℕ} {f : Fin m → C(V, ℂ)} (hf : ∀ i (a : ℂ) x, f i (a • x) = a * f i x)
    (hf0 : ∀ x, (∀ i, f i x = 0) → (0 : ℂ) • x = x) {W : Type} [MulAction ℂ W] [TopologicalSpace W]
    [ContinuousSMul ℂ W] (F : CharacterFrame (CompletionCone W) ⊤ scalarCharacter)
    {g : C(Q, CompletionCone V)} (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x)
    {g' : C(Q, CompletionCone W)} (hg' : ∀ (t : Unit → ℂˣ) x, g' (t • x) = t • g' x) :
    ComplexCohomology.pullback (lineMap g' hg') (ComplexCohomology.of 2 (hyperplaneClass F)) =
      ComplexCohomology.pullback (lineMap g hg)
        (ComplexCohomology.of 2 (hyperplaneClass (coneFrame hf hf0))) := by
  let F' : CharacterFrame Q ⊤ scalarCharacter :=
    frame (f := fun i => (coneCoordinate f i).comp g)
      (fun i t x => (congrArg (coneCoordinate f i) (hg t x)).trans
        (isHomogeneous_coneCoordinate hf i t _)) fun x => exists_coneCoordinate_ne_zero hf0 (g x)
  exact (singularCohomologyRingMap_of _ _ _ _).trans (Eq.trans (congrArg _
    ((map_hyperplaneClass F F' g' hg' fun _ => rfl).trans
      (map_hyperplaneClass (coneFrame hf hf0) F' g hg fun _ => rfl).symm))
    (singularCohomologyRingMap_of _ _ _ _).symm)

end LineMap

/-- A polynomial over the cohomology of the base pulls back to one class along two maps. -/
theorem pullback_sum_eq {X Y Z B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace B] {k : C(Z, X)} {l : C(Z, Y)} {π : C(X, B)}
    {π' : C(Y, B)} (h : ∀ z, π (k z) = π' (l z)) {x : ComplexCohomology X} {y : ComplexCohomology Y}
    (hxy : ComplexCohomology.pullback k x = ComplexCohomology.pullback l y)
    (c : ℕ → ComplexCohomology B) (s : Finset ℕ) (e : ℕ → ℕ) :
    ComplexCohomology.pullback k (∑ i ∈ s, ComplexCohomology.pullback π (c i) * x ^ e i) =
      ComplexCohomology.pullback l (∑ i ∈ s, ComplexCohomology.pullback π' (c i) * y ^ e i) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hxy]
  exact congrArg (· * _) ((singularCohomologyRingMap_map _ _ _ _).trans ((congrArg (fun j =>
    ComplexCohomology.pullback j (c i)) (ContinuousMap.ext h)).trans
      (singularCohomologyRingMap_map _ _ _ _).symm))

/-- The vectors other than zero are an open set. -/
theorem isOpen_nonzero {V : Type} [MulAction ℂ V] [TopologicalSpace V] {m : ℕ}
    {f : Fin m → C(V, ℂ)} (hf : ∀ i (a : ℂ) x, f i (a • x) = a * f i x)
    (hf0 : ∀ x, (∀ i, f i x = 0) → (0 : ℂ) • x = x) : IsOpen {x : V | (0 : ℂ) • x ≠ x} := by
  have h : {x : V | (0 : ℂ) • x ≠ x} = ⋃ i, {x | f i x ≠ 0} := by
    ext x
    rw [mem_iUnion, ← not_iff_not, not_exists]
    refine not_not.trans ⟨fun h i => not_not.2 ?_, fun h => hf0 x fun i => not_not.1 (h i)⟩
    rw [← h, hf, zero_mul]
  rw [h]
  exact isOpen_iUnion fun i => isOpen_ne_fun (f i).continuous continuous_const

section Sum

variable {V W S B : Type} [MulAction ℂ V] [MulAction ℂ W] [MulAction ℂ S] [TopologicalSpace V]
  [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace B] [ContinuousSMul ℂ V]
  [ContinuousSMul ℂ W] [ContinuousSMul ℂ S] {p : C(V, B)} {q : C(W, B)} {π : C(S, B)}
  {φ : C(S, V)} {ψ : C(S, W)} {m n : ℕ} {f : Fin m → C(V, ℂ)} {g : Fin n → C(W, ℂ)}

/-- **Additivity of the Chern classes**: those of a sum of two bundles with coordinates are the
products.  The sum is given by its projections `φ` and `ψ` to the summands. -/
theorem isChernClasses_sum {r s : ℕ} (hS : IsComplexOrbibundle π (r + s))
    (hφ : ∀ (a : ℂ) x, φ (a • x) = a • φ x) (hψ : ∀ (a : ℂ) x, ψ (a • x) = a • ψ x)
    (hp : ∀ x, p (φ x) = π x) (hq : ∀ x, q (ψ x) = π x)
    (h0 : ∀ x, (0 : ℂ) • φ x = φ x → (0 : ℂ) • ψ x = ψ x → (0 : ℂ) • x = x)
    (hf : ∀ i (a : ℂ) x, f i (a • x) = a * f i x) (hf0 : ∀ x, (∀ i, f i x = 0) → (0 : ℂ) • x = x)
    (hg : ∀ i (a : ℂ) x, g i (a • x) = a * g i x) (hg0 : ∀ x, (∀ i, g i x = 0) → (0 : ℂ) • x = x)
    {z : C(B, V)} (hz : ∀ x, z (p x) = (0 : ℂ) • x) {c d : ℕ → ComplexCohomology B}
    (hc : IsChernClasses p r c) (hd : IsChernClasses q s d) :
    IsChernClasses π (r + s) fun k => ∑ i ∈ Finset.range (k + 1), c i * d (k - i) := by
  obtain ⟨-, hc0, hcr, hc2, πV, ζV, hπV, hζV, hV⟩ := hc
  obtain ⟨-, hd0, hds, hd2, πW, ζW, hπW, hζW, hW⟩ := hd
  obtain ⟨πS, hπS⟩ := exists_completionProj hS.proj_smul
  let l : Fin (m + n) → C(S, ℂ) := Fin.append (fun i => (f i).comp φ) fun j => (g j).comp ψ
  have hl (i) (a : ℂ) (x) : l i (a • x) = a * l i x := by
    induction i using Fin.addCases with
    | left i => simp [l, hφ, hf]
    | right j => simp [l, hψ, hg]
  have hl0 (x : S) (hx : ∀ i, l i x = 0) : (0 : ℂ) • x = x :=
    h0 x (hf0 _ fun i => by simpa [l] using hx (i.castAdd n))
      (hg0 _ fun j => by simpa [l] using hx (j.natAdd m))
  have hζV' := isInfinityClass_unique (isOpen_nonzero hf hf0) (vectorFrame hf hf0) hζV
    (isInfinityClass_hyperplaneClass (coneFrame hf hf0))
  have hζW' := isInfinityClass_unique (isOpen_nonzero hg hg0) (vectorFrame hg hg0) hζW
    (isInfinityClass_hyperplaneClass (coneFrame hg hg0))
  refine ⟨hS, by simp [hc0, hd0], fun k hk => Finset.sum_eq_zero fun i hi => ?_, fun k => ?_, πS,
    _, hπS, isInfinityClass_hyperplaneClass (coneFrame hl hl0), ?_⟩
  · rcases lt_or_ge r i with h | h
    · rw [hcr i h, zero_mul]
    · rw [hds _ (by omega), mul_zero]
  · obtain ⟨a, ha⟩ := Submodule.sum_mem (LinearMap.range (ComplexCohomology.of (X := B) (2 * k)))
      (t := Finset.range (k + 1)) (f := fun i => c i * d (k - i)) fun i hi => by
        have h := StableMappingClass.Moduli.IsPureDegree.mul (hc2 i) (hd2 (k - i))
        rw [← mul_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at h
        exact h.imp fun _ => Eq.symm
    exact ⟨a, ha.symm⟩
  simp only [map_sum, map_mul]
  refine (sum_mul_sum_eq (a := fun i => ComplexCohomology.pullback πS (c i))
    (b := fun j => ComplexCohomology.pullback πS (d j)) (commute_of_even ℂ even_two _)
    (fun i hi => (congrArg _ (hcr i hi)).trans (map_zero _))
    fun j hj => (congrArg _ (hds j hj)).trans (map_zero _)).symm.trans ?_
  let U : SubMulAction (Unit → ℂˣ) (CompletionCone S) :=
    { carrier := {w | (0 : ℂ) • φ w.1.1 ≠ φ w.1.1}
      smul_mem' := fun t w hw => by
        change (0 : ℂ) • φ ((t () : ℂ) • w.1.1) ≠ φ ((t () : ℂ) • w.1.1)
        rw [hφ]
        exact zero_smul_smul_ne hw (t ()).ne_zero }
  let U' : SubMulAction (Unit → ℂˣ) (CompletionCone S) :=
    { carrier := {w | (0 : ℂ) • ψ w.1.1 ≠ ψ w.1.1 ∨ w.1.2 ≠ 0}
      smul_mem' := fun t w hw => by
        change (0 : ℂ) • ψ ((t () : ℂ) • w.1.1) ≠ ψ ((t () : ℂ) • w.1.1) ∨ (t () : ℂ) * w.1.2 ≠ 0
        rw [hψ]
        exact hw.imp (fun hw => zero_smul_smul_ne hw (t ()).ne_zero)
          (mul_ne_zero (t ()).ne_zero) }
  have hS := continuous_coneVal S
  have hU : IsOpen (U : Set (CompletionCone S)) :=
    (isOpen_nonzero hf hf0).preimage (φ.continuous.comp hS.fst)
  have hU' : IsOpen (U' : Set (CompletionCone S)) :=
    ((isOpen_nonzero hg hg0).preimage (ψ.continuous.comp hS.fst)).union
      (isOpen_ne_fun hS.snd continuous_const)
  let k : C(↥U, NonzeroVector V) := ⟨fun w => ⟨φ w.1.1.1, w.2⟩,
    (φ.continuous.comp (hS.fst.comp continuous_subtype_val)).subtype_mk _⟩
  let k' : C(↥U', CompletionCone W) := ⟨fun w => ⟨(ψ w.1.1.1, w.1.1.2), w.2⟩,
    ((ψ.continuous.comp (hS.fst.comp continuous_subtype_val)).prodMk
      (hS.snd.comp continuous_subtype_val)).subtype_mk _⟩
  refine StableMappingClass.ComplexCohomology.mul_eq_zero_of_cover
    (isOpenEmbedding_lineMap hU).isOpen_range (isOpenEmbedding_lineMap hU').isOpen_range ?_
    ((pullback_restrict_range_eq_zero_iff (isOpenEmbedding_lineMap hU).isEmbedding).2 ?_)
    ((pullback_restrict_range_eq_zero_iff (isOpenEmbedding_lineMap hU').isEmbedding).2 ?_)
  · refine eq_univ_of_forall fun P => ?_
    obtain ⟨w, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion S).surjective P
    by_cases hw : w ∈ U'
    · exact Or.inr ⟨toOrbitSpace ⊤ ⟨w, hw⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := not_or.1 hw
      exact Or.inl ⟨toOrbitSpace ⊤ ⟨w, fun h3 => w.2.elim (fun h => h (h0 _ h3 (not_not.1 h1))) h2⟩,
        rfl⟩
  · let j : C(↥U, CompletionCone V) := (NonzeroVector.pair V).comp ⟨fun w => (k w, 0), by fun_prop⟩
    have hj (t : Unit → ℂˣ) (w : ↥U) : j (t • w) = t • j w :=
      Subtype.ext (Prod.ext (hφ _ _) (mul_zero _).symm)
    refine (pullback_sum_eq (l := lineMap j hj) (π' := πV) (fun w => ?_)
      (pullback_lineMap_hyperplaneClass hf hf0 _ hj _) c _ (r - ·)).trans ?_
    · obtain ⟨w, rfl⟩ := Quotient.mk_surjective w
      exact (hπS _ _ _).trans ((hp _).symm.trans (hπV _ _ _).symm)
    · have hV' := pullback_infinityLine_eq_zero (vectorFrame hf hf0) hz hπV hζV
        (a := ∑ i ∈ Finset.range (r + 1), ComplexCohomology.pullback πV (c i) * ζV ^ (r - i)) <| by
          rw [Finset.sum_mul, ← hV]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [mul_assoc, ← pow_succ, tsub_add_eq_add_tsub (Finset.mem_range_succ_iff.1 hi)]
      rw [← hζV']
      have hlj : lineMap j hj = (infinityLine V).comp
          (CharacterFrame.orbitSpaceLift (MonoidHom.id _) k fun t w => Subtype.ext (hφ _ _)) :=
        ContinuousMap.ext fun w => by
          obtain ⟨w, rfl⟩ := Quotient.mk_surjective w
          rfl
      rw [hlj]
      refine (singularCohomologyRingMap_map _ _ _ _).symm.trans ?_
      exact (congrArg _ hV').trans (map_zero _)
  · have hk' (t : Unit → ℂˣ) (w : ↥U') : k' (t • w) = t • k' w :=
      Subtype.ext (Prod.ext (hψ _ _) rfl)
    refine (pullback_sum_eq (l := lineMap k' hk') (π' := πW) (fun w => ?_)
      (pullback_lineMap_hyperplaneClass hg hg0 _ hk' _) d _ (s + 1 - ·)).trans ?_
    · obtain ⟨w, rfl⟩ := Quotient.mk_surjective w
      exact (hπS _ _ _).trans ((hq _).symm.trans (hπW _ _ _).symm)
    · rw [← hζW', hW, map_zero]

end Sum

end FurtherNotions.ChernClass
