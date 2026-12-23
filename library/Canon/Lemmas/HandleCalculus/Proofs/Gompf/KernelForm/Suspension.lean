/-
The homology of a product with the line modulo the part off a slice.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Tracks
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TubeKernel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Suspension

Let `Q` be an open set of a space `Z`.  The homology of `Z × ℝ` modulo `Q × ℝ` and the part off the
slice at zero is that of `Z` modulo `Q`, one degree lower, with coefficients in any system of rank
one on `Z × ℝ`.

## Main results

* `HandleCalculus.Gompf.pushPair_unitSlice_bijective`: a pair that moves to the slice at one.
* `HandleCalculus.Gompf.injective_pushPair_offSlice`: injectivity after suspension.
* `HandleCalculus.Gompf.iSup_range_pushPair_offSlice`: spans after suspension.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp
open Published2.Links.LocalCoefficients (edgeTwist_ext pushTwisted_mem_within_iff)

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {R : Type}
  [CommRing R] {k : ℕ}

/-- The map at the end of a homotopy is a chain map. -/
theorem boundary_pushEnd (θ : EdgeTwist Y R) (K : C(unitInterval × X, Y))
    (c : TwistedChains X R (k + 1)) : θ.boundary k (θ.pushEnd K (k + 1) c) =
      θ.pushEnd K k ((θ.comap (K.curry 0)).boundary k c) := by
  have h := θ.boundary_prism K c
  rw [eq_sub_iff_add_eq] at h
  rw [← h, map_add, map_add, θ.boundary_boundary, zero_add, ← θ.boundary_pushTwisted]
  obtain _ | k := k
  · rw [θ.boundary_prism_zero, sub_add_cancel]
  · have h' := θ.boundary_prism K ((θ.comap (K.curry 0)).boundary (k + 1) c)
    rw [EdgeTwist.boundary_boundary, map_zero (θ.prism K k), add_zero] at h'
    rw [h', sub_add_cancel]

/-- The chains at the end of a homotopy. -/
theorem pushEnd_mem_within (θ : EdgeTwist Y R) (K : C(unitInterval × X, Y)) {A : Set X} {B : Set Y}
    (h : ∀ x ∈ A, K (1, x) ∈ B) {c : TwistedChains X R k} (hc : c ∈ twistedWithin R A k) :
    θ.pushEnd K k c ∈ twistedWithin R B k := by
  rw [pushEnd, linearCombination_apply, Finsupp.sum]
  refine sum_mem fun σ hσ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (single_mem_supported R 1 ?_))
  rintro _ ⟨t, rfl⟩
  exact h _ (hc hσ ⟨t, rfl⟩)

/-- The image of a chain under the identity. -/
theorem pushTwisted_id (c : TwistedChains X R k) :
    pushTwisted R (ContinuousMap.id X) k c = c :=
  Finsupp.mapDomain_id

/-- A set that deforms into a smaller one, which it keeps, has no homology modulo it. -/
theorem subsingleton_pairHomology_of_homotopy (θ : EdgeTwist X R) (K : C(unitInterval × X, X))
    (h0 : K.curry 0 = ContinuousMap.id X) {A B : Set X} (hA : ∀ t, ∀ x ∈ A, K (t, x) ∈ A)
    (hB : ∀ t, ∀ x ∈ B, K (t, x) ∈ B) (h1 : ∀ x ∈ B, K (1, x) ∈ A) (k : ℕ) :
    Subsingleton (θ.PairHomology B A k) := by
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
  refine relClass_eq_zero.2 ⟨-θ.prism K k z,
    neg_mem (θ.prism_mem_within K hB (mem_of_mem_relCycles hz)), ?_⟩
  have h1' := pushEnd_mem_within θ K h1 (mem_of_mem_relCycles hz)
  have h2 : θ.comap (K.curry 0) = θ := by
    rw [h0]
    exact edgeTwist_ext fun _ => rfl
  obtain _ | k := k
  · have h := θ.boundary_prism_zero K z
    rw [h0, pushTwisted_id] at h
    change z - θ.boundary 0 (-θ.prism K 0 z) ∈ _
    rwa [map_neg, sub_neg_eq_add, h, add_sub_cancel]
  · have h := θ.boundary_prism K z
    rw [h2, h0, pushTwisted_id, ← eq_sub_iff_add_eq] at h
    change z - θ.boundary (k + 1) (-θ.prism K (k + 1) z) ∈ _
    rw [map_neg, sub_neg_eq_add, h, ← add_sub_assoc, add_sub_cancel]
    exact sub_mem h1' (θ.prism_mem_within K hA hz.2)

/-! ### The slice at one -/

/-- The slice at one. -/
def unitSlice (Z : Type) [TopologicalSpace Z] : C(Z, Z × ℝ) :=
  ⟨fun z => (z, 1), by fun_prop⟩

/-- The product with the line moves to the slice. -/
def toSlice (Z : Type) [TopologicalSpace Z] : C(unitInterval × (Z × ℝ), Z × ℝ) :=
  ⟨fun q => (q.2.1, (1 - (q.1 : ℝ)) * q.2.2 + q.1), by fun_prop⟩

/-- The motion to the slice begins with the identity. -/
theorem toSlice_curry_zero : (toSlice Z).curry 0 = ContinuousMap.id (Z × ℝ) := by
  ext q
  · rfl
  · simp [toSlice]

/-- The end of the motion to the slice comes from the slice. -/
theorem exists_pushTwisted_unitSlice (θ : EdgeTwist (Z × ℝ) R) (c : TwistedChains (Z × ℝ) R k) :
    ∃ c', pushTwisted R (unitSlice Z) k c' = θ.pushEnd (toSlice Z) k c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
  | single σ a =>
    refine ⟨single (ContinuousMap.fst.comp σ)
      (a * θ.val (trackSimplex (toSlice Z) (σ (simplexVertex 0)))), ?_⟩
    rw [pushTwisted_single, pushEnd, linearCombination_single, smul_smul, smul_single_one]
    congr 1
    ext t
    · rfl
    · simp [unitSlice, toSlice]

/-- A chain lies in a set if its image under an injective map lies in a set. -/
theorem mem_within_of_injective {f : C(X, Y)} (hf : Injective f) {B : Set Y}
    {c : TwistedChains X R k} (hc : pushTwisted R f k c ∈ twistedWithin R B k) :
    c ∈ twistedWithin R (f ⁻¹' B) k := by
  classical
  have hinj : Injective fun σ : SingularSimplex X k => f.comp σ :=
    fun _ _ h => ContinuousMap.ext fun t => hf (DFunLike.congr_fun h t)
  intro σ hσ
  rintro _ ⟨t, rfl⟩
  refine hc (?_ : f.comp σ ∈ (Finsupp.mapDomain _ c).support) ⟨t, rfl⟩
  rw [Finsupp.mapDomain_support_of_injective hinj]
  exact Finset.mem_image_of_mem _ hσ

/-- The motion to the slice keeps the chains of the slice. -/
theorem pushEnd_pushTwisted_unitSlice (θ : EdgeTwist (Z × ℝ) R) (c : TwistedChains Z R k) :
    θ.pushEnd (toSlice Z) k (pushTwisted R (unitSlice Z) k c) =
      pushTwisted R (unitSlice Z) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    have h1 : trackSimplex (toSlice Z) ((unitSlice Z).comp σ (simplexVertex 0)) =
        ContinuousMap.const _ (unitSlice Z (σ (simplexVertex 0))) := by
      ext t
      · rfl
      · simp [trackSimplex, toSlice, unitSlice]
    have h2 : ((toSlice Z).curry 1).comp ((unitSlice Z).comp σ) = (unitSlice Z).comp σ := by
      ext t
      · rfl
      · simp [toSlice, unitSlice]
    rw [pushTwisted_single, pushEnd, linearCombination_single, h1, val_const, h2, Units.val_one,
      one_smul, smul_single_one]

variable {A B : Set (Z × ℝ)}

/-- **The homology of a pair that moves to the slice is that of the slice.** -/
theorem pushPair_unitSlice_bijective (θ : EdgeTwist (Z × ℝ) R)
    (hA : ∀ t, ∀ q ∈ A, toSlice Z (t, q) ∈ A) (hB : ∀ t, ∀ q ∈ B, toSlice Z (t, q) ∈ B)
    {A₀ B₀ : Set Z} (hA₀ : unitSlice Z ⁻¹' A = A₀) (hB₀ : unitSlice Z ⁻¹' B = B₀) (k : ℕ) :
    Bijective (pushPair θ (unitSlice Z) (hB₀ ▸ mapsTo_preimage (unitSlice Z) B)
      (hA₀ ▸ mapsTo_preimage (unitSlice Z) A) k) := by
  subst hA₀ hB₀
  have hinj : Injective (unitSlice Z) := fun z z' h => congrArg Prod.fst h
  have hid : θ.comap ((toSlice Z).curry 0) = θ := by
    rw [toSlice_curry_zero]
    exact edgeTwist_ext fun _ => rfl
  have hend : ∀ {k : ℕ} (c : TwistedChains (Z × ℝ) R (k + 1)),
      θ.boundary k (θ.pushEnd (toSlice Z) (k + 1) c) = θ.pushEnd (toSlice Z) k (θ.boundary k c) :=
    fun c => by rw [boundary_pushEnd, hid]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := relClass_surjective a
    obtain ⟨w, hw, h⟩ := relClass_eq_zero.1 ha
    change pushTwisted R (unitSlice Z) k x - θ.boundary k w ∈ twistedWithin R A k at h
    obtain ⟨w', hw'⟩ := exists_pushTwisted_unitSlice θ w
    refine relClass_eq_zero.2 ⟨w', mem_within_of_injective hinj ?_, mem_within_of_injective hinj ?_⟩
    · rw [hw']
      exact pushEnd_mem_within θ _ (hB 1) hw
    · have h2 := pushEnd_mem_within θ _ (hA 1) h
      rwa [map_sub, pushEnd_pushTwisted_unitSlice, ← hend, ← hw', ← θ.boundary_pushTwisted,
        ← map_sub] at h2
  · intro b
    obtain ⟨⟨y, hy⟩, rfl⟩ := relClass_surjective b
    obtain ⟨y', hy'⟩ := exists_pushTwisted_unitSlice θ y
    have hyB : y' ∈ twistedWithin R (unitSlice Z ⁻¹' B) k := mem_within_of_injective hinj <| by
      rw [hy']
      exact pushEnd_mem_within θ _ (hB 1) (mem_of_mem_relCycles hy)
    have hP := θ.prism_mem_within (toSlice Z) hB (mem_of_mem_relCycles hy)
    obtain _ | k := k
    · refine ⟨relClass _ _ _ 0 ⟨y', hyB⟩, relClass_eq ⟨_, hP, ?_⟩⟩
      have h := θ.boundary_prism_zero (toSlice Z) y
      rw [toSlice_curry_zero, pushTwisted_id] at h
      change pushTwisted R (unitSlice Z) 0 y' - y - _ ∈ _
      rw [h, hy', sub_self]
      exact zero_mem _
    · refine ⟨relClass _ _ _ (k + 1) ⟨y', hyB, mem_within_of_injective hinj ?_⟩,
        relClass_eq ⟨_, hP, ?_⟩⟩
      · rw [θ.boundary_pushTwisted, hy', hend]
        exact pushEnd_mem_within θ _ (hA 1) hy.2
      · have h := θ.boundary_prism (toSlice Z) y
        rw [hid, toSlice_curry_zero, pushTwisted_id, ← eq_sub_iff_add_eq'] at h
        change pushTwisted R (unitSlice Z) (k + 1) y' - y - _ ∈ _
        rw [hy', ← h]
        exact θ.prism_mem_within (toSlice Z) hA hy.2

/-! ### Suspension -/

/-- The part of the product with the line off the slice at zero, together with `Q`. -/
def offSlice (Q : Set Z) : Set (Z × ℝ) := {q | q.2 ≠ 0 ∨ q.1 ∈ Q}

/-- The part that can move down. -/
def belowSlice (Q : Set Z) : Set (Z × ℝ) := {q | q.2 < 0 ∨ q.1 ∈ Q}

/-- The part that can move up. -/
def aboveSlice (Q : Set Z) : Set (Z × ℝ) := {q | 0 < q.2 ∨ q.1 ∈ Q}

variable {Q : Set Z}

omit [TopologicalSpace Z] in
/-- The two parts cover. -/
theorem belowSlice_union_aboveSlice : belowSlice Q ∪ aboveSlice Q = offSlice Q := by
  ext q
  simp only [belowSlice, aboveSlice, offSlice, mem_union, mem_ofPred_eq, ne_iff_lt_or_gt]
  tauto

/-- The part off the slice is open. -/
theorem isOpen_offSlice (hQ : IsOpen Q) : IsOpen (offSlice Q) :=
  (isOpen_ne_fun continuous_snd continuous_const).union (hQ.preimage continuous_fst)

/-- The part that can move down is open. -/
theorem isOpen_belowSlice (hQ : IsOpen Q) : IsOpen (belowSlice Q) :=
  (isOpen_lt continuous_snd continuous_const).union (hQ.preimage continuous_fst)

/-- The part that can move up is open. -/
theorem isOpen_aboveSlice (hQ : IsOpen Q) : IsOpen (aboveSlice Q) :=
  (isOpen_lt continuous_const continuous_snd).union (hQ.preimage continuous_fst)

/-- The product with the line moves down. -/
def moveDown (Z : Type) [TopologicalSpace Z] : C(unitInterval × (Z × ℝ), Z × ℝ) :=
  ⟨fun q => (q.2.1, (1 - (q.1 : ℝ)) * q.2.2 - q.1), by fun_prop⟩

/-- The motion down begins with the identity. -/
theorem moveDown_curry_zero : (moveDown Z).curry 0 = ContinuousMap.id (Z × ℝ) := by
  ext q
  · rfl
  · simp [moveDown]

/-- The whole product has no homology modulo the part that can move down. -/
theorem subsingleton_pairHomology_belowSlice (θ : EdgeTwist (Z × ℝ) R) (k : ℕ) :
    Subsingleton (θ.PairHomology univ (belowSlice Q) k) := by
  refine subsingleton_pairHomology_of_homotopy θ (moveDown Z) moveDown_curry_zero
    (fun t q hq => ?_) (fun _ _ _ => mem_univ _) (fun q _ => ?_) k
  · refine hq.imp (fun h => ?_) id
    have h0 := t.2.1
    have h1 := t.2.2
    show (1 - (t : ℝ)) * q.2 - t < 0
    obtain h2 | h2 := h0.eq_or_lt
    · rw [← h2]
      simpa using h
    · nlinarith
  · left
    simp [moveDown]

/-- The connecting map of a triple whose largest pair has no homology. -/
theorem pairConnecting_bijective (θ : EdgeTwist X R) {A B C : Set X} (hCB : C ⊆ B) (hBA : B ⊆ A)
    (h : ∀ k, Subsingleton (θ.PairHomology A C k)) (k : ℕ) :
    Bijective (relConnecting (fun _ => θ.boundary_boundary) (twistedWithin R A) (twistedWithin R B)
      (twistedWithin R C) k) := by
  have h1 := exact_projection_connecting (fun _ => θ.boundary_boundary)
    (fun _ => twistedWithin_mono (R := R) hCB) (fun _ => twistedWithin_mono hBA) k
  have h2 := exact_connecting_inclusion (fun _ => θ.boundary_boundary)
    (fun _ => twistedWithin_mono (R := R) hCB) (fun _ => twistedWithin_mono hBA) k
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := (h1 a).1 ha
    rw [(h (k + 1)).elim b 0, map_zero]
  · exact fun b => (h2 b).1 ((h k).elim _ _)

/-- The connecting map of the product with the line. -/
def suspConnecting (θ : EdgeTwist (Z × ℝ) R) (Q : Set Z) (k : ℕ) :
    θ.PairHomology univ (offSlice Q) (k + 1) →ₗ[R] θ.PairHomology (offSlice Q) (belowSlice Q) k :=
  relConnecting (fun _ => θ.boundary_boundary) (twistedWithin R univ) (twistedWithin R (offSlice Q))
    (twistedWithin R (belowSlice Q)) k

/-- The connecting map of the product with the line is an isomorphism. -/
theorem suspConnecting_bijective (θ : EdgeTwist (Z × ℝ) R) (Q : Set Z) (k : ℕ) :
    Bijective (suspConnecting θ Q k) :=
  pairConnecting_bijective θ (belowSlice_union_aboveSlice.subset.trans' subset_union_left)
    (subset_univ _) (subsingleton_pairHomology_belowSlice θ) k

/-- The slice at one can move up. -/
theorem mapsTo_unitSlice_above (Q : Set Z) : MapsTo (unitSlice Z) univ (aboveSlice Q) :=
  fun _ _ => .inl one_pos

/-- The part of the slice at one over `Q` can move up and down. -/
theorem mapsTo_unitSlice_inter (Q : Set Z) : MapsTo (unitSlice Z) Q (belowSlice Q ∩ aboveSlice Q) :=
  fun _ h => ⟨.inr h, .inr h⟩

/-- The slice at one, modulo `Q`, in the part off the slice at zero, modulo the part that can move
down. -/
def suspSlice (θ : EdgeTwist (Z × ℝ) R) (Q : Set Z) (k : ℕ) :
    (θ.comap (unitSlice Z)).PairHomology univ Q k →ₗ[R]
      θ.PairHomology (offSlice Q) (belowSlice Q) k :=
  relInclusion (fun _ => twistedWithin_mono
      (belowSlice_union_aboveSlice.subset.trans' subset_union_right))
    (fun _ => twistedWithin_mono inter_subset_left) k ∘ₗ
      pushPair θ (unitSlice Z) (mapsTo_unitSlice_above Q) (mapsTo_unitSlice_inter Q) k

/-- The slice at one, modulo `Q`, has the homology of the part off the slice at zero, modulo the
part that can move down. -/
theorem suspSlice_bijective (θ : EdgeTwist (Z × ℝ) R) (hQ : IsOpen Q) (k : ℕ) :
    Bijective (suspSlice θ Q k) := by
  refine (relInclusion_excision_bijective θ (isOpen_belowSlice hQ) (isOpen_aboveSlice hQ)
    belowSlice_union_aboveSlice k).comp ?_
  have h1 : unitSlice Z ⁻¹' aboveSlice Q = univ := eq_univ_of_forall fun _ => .inl one_pos
  have h2 : unitSlice Z ⁻¹' (belowSlice Q ∩ aboveSlice Q) = Q := by
    ext z
    refine ⟨fun h => h.1.resolve_left (not_lt.2 zero_le_one), fun h => ⟨.inr h, .inr h⟩⟩
  have hup : ∀ t, ∀ q ∈ aboveSlice Q, toSlice Z (t, q) ∈ aboveSlice Q := fun t q hq => by
    refine hq.imp (fun h => ?_) id
    have h0 := t.2.1
    have h1 := t.2.2
    show 0 < (1 - (t : ℝ)) * q.2 + t
    obtain h2 | h2 := h0.eq_or_lt
    · rw [← h2]
      simpa using h
    · nlinarith
  have hoff : ∀ t, ∀ q ∈ belowSlice Q ∩ aboveSlice Q,
      toSlice Z (t, q) ∈ belowSlice Q ∩ aboveSlice Q := fun t q hq => by
    refine ⟨.inr ?_, hup t q hq.2⟩
    obtain ⟨h3 | h3, h4 | h4⟩ := hq
    · exact absurd h3 (not_lt.2 h4.le)
    all_goals assumption
  exact pushPair_unitSlice_bijective θ hoff hup h2 h1 k

/-- **Suspension and injectivity.**  A map of the product with the line is one to one on homology
modulo `Q × ℝ` and the part off the slice at zero, if it is so on the slice at one modulo `Q`. -/
theorem injective_pushPair_offSlice (η : EdgeTwist Y R) (F : C(Z × ℝ, Y)) (hQ : IsOpen Q)
    {T U L H : Set Y} (hL : IsOpen L) (hH : IsOpen H) (hU : L ∪ H = U) (hT : MapsTo F univ T)
    (hF : MapsTo F (offSlice Q) U) (hFL : MapsTo F (belowSlice Q) L)
    (hFH : MapsTo F (aboveSlice Q) H)
    (h : Injective (pushPair η (F.comp (unitSlice Z)) (hFH.comp (mapsTo_unitSlice_above Q))
      ((hFL.inter_inter hFH).comp (mapsTo_unitSlice_inter Q)) k)) :
    Injective (pushPair η F hT hF (k + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  obtain ⟨a, ha⟩ := (suspSlice_bijective (η.comap F) hQ k).2 (suspConnecting (η.comap F) Q k b)
  have h1 : pushPair η F hF hFL k (suspConnecting (η.comap F) Q k b) = 0 := by
    have h2 := congrArg (relConnecting (fun _ => η.boundary_boundary) (twistedWithin R T)
      (twistedWithin R U) (twistedWithin R L) k) hb
    rw [map_zero] at h2
    rw [← h2]
    obtain ⟨b, rfl⟩ := relClass_surjective b
    exact congrArg (relClass _ _ _ k) (Subtype.ext (η.boundary_pushTwisted F b.1))
  have h3 : a = 0 := by
    refine (injective_iff_map_eq_zero _).1 h a ((relInclusion_excision_bijective η hL hH hU k).1 ?_)
    rw [map_zero, ← h1, ← ha]
    obtain ⟨a, rfl⟩ := relClass_surjective a
    exact congrArg (relClass _ _ _ k) (Subtype.ext (pushTwisted_comp F (unitSlice Z) a.1))
  rw [h3, map_zero] at ha
  exact (suspConnecting_bijective _ Q k).1 (ha.symm.trans (map_zero _).symm)

/-- The product of a map with the line. -/
def prodLine (g : C(X, Z)) : C(X × ℝ, Z × ℝ) := g.prodMap (ContinuousMap.id ℝ)

/-- The product with the line respects the part off the slice. -/
theorem mapsTo_prodLine_offSlice (g : C(X, Z)) (Q : Set Z) :
    MapsTo (prodLine g) (offSlice (g ⁻¹' Q)) (offSlice Q) := fun _ h => h

/-- **Suspension and spans.**  If maps to `Z` span its homology modulo `Q`, then their products with
the line span that of `Z × ℝ` modulo `Q × ℝ` and the part off the slice at zero. -/
theorem iSup_range_pushPair_offSlice {ι : Type*} {X : ι → Type} [∀ j, TopologicalSpace (X j)]
    (θ : EdgeTwist (Z × ℝ) R) (hQ : IsOpen Q) (g : ∀ j, C(X j, Z))
    (h : ⨆ j, LinearMap.range (pushPair (θ.comap (unitSlice Z)) (g j) (mapsTo_univ _ univ)
      (mapsTo_preimage (g j) Q) k) = ⊤) :
    ⨆ j, LinearMap.range (pushPair θ (prodLine (g j)) (mapsTo_univ _ univ)
      (mapsTo_prodLine_offSlice (g j) Q) (k + 1)) = ⊤ := by
  refine eq_top_iff.2 fun b hb => ?_
  clear hb
  obtain ⟨a, ha⟩ := (suspSlice_bijective θ hQ k).2 (suspConnecting θ Q k b)
  have ha' : a ∈ ⨆ j, LinearMap.range (pushPair (θ.comap (unitSlice Z)) (g j) (mapsTo_univ _ univ)
      (mapsTo_preimage (g j) Q) k) := h ▸ Submodule.mem_top
  clear h
  induction ha' using Submodule.iSup_induction' generalizing b with
  | mem j a haj =>
    obtain ⟨a, rfl⟩ := haj
    obtain ⟨c, hc⟩ := (suspConnecting_bijective (θ.comap (prodLine (g j))) (g j ⁻¹' Q) k).2
      (suspSlice (θ.comap (prodLine (g j))) (g j ⁻¹' Q) k a)
    refine Submodule.mem_iSup_of_mem j ⟨c, (suspConnecting_bijective θ Q k).1 ?_⟩
    have h2 := congrArg (pushPair θ (prodLine (g j)) (mapsTo_prodLine_offSlice (g j) Q)
      (B := belowSlice (g j ⁻¹' Q)) (B' := belowSlice Q) (fun _ h => h) k) hc
    refine Eq.trans ?_ (h2.trans (Eq.trans ?_ ha))
    · obtain ⟨c, rfl⟩ := relClass_surjective c
      exact congrArg (relClass _ _ _ k)
        (Subtype.ext (θ.boundary_pushTwisted (prodLine (g j)) c.1).symm)
    · obtain ⟨a, rfl⟩ := relClass_surjective a
      refine congrArg (relClass _ _ _ k) (Subtype.ext ?_)
      exact (pushTwisted_comp (prodLine (g j)) (unitSlice (X j)) a.1).symm.trans
        (pushTwisted_comp (unitSlice Z) (g j) a.1)
  | zero =>
    rw [map_zero] at ha
    rw [(suspConnecting_bijective θ Q k).1 (ha.symm.trans (map_zero _).symm)]
    exact zero_mem _
  | add a₁ a₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨b₁, hb₁⟩ := (suspConnecting_bijective θ Q k).2 (suspSlice θ Q k a₁)
    have hb₂ : suspSlice θ Q k a₂ = suspConnecting θ Q k (b - b₁) := by
      rw [map_sub, hb₁, ← ha, map_add, add_sub_cancel_left]
    exact add_sub_cancel b₁ b ▸ add_mem (ih₁ b₁ hb₁.symm) (ih₂ _ hb₂)

/-! ### Two lines -/

/-- The part of the product with two lines off the axis. -/
abbrev offAxis (S : Type) : Set ((S × ℝ) × ℝ) := offSlice (offSlice (∅ : Set S))

/-- The product with two lines is that with the plane. -/
def planeHomeomorph (S : Type) [TopologicalSpace S] :
    (S × ℝ) × ℝ ≃ₜ S × EuclideanSpace ℝ (Fin 2) where
  toFun q := (q.1.1, !₂[-q.2, -q.1.2])
  invFun q := ((q.1, -q.2 1), -q.2 0)
  left_inv q := by simp
  right_inv q := by
    ext i
    · rfl
    · fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The points off the axis. -/
theorem mem_offAxis {S : Type} {q : (S × ℝ) × ℝ} : q ∈ offAxis S ↔ !₂[-q.2, -q.1.2] ≠ 0 := by
  rw [ne_eq, PiLp.ext_iff, Fin.forall_fin_two]
  refine ⟨fun h h0 => ?_, fun h => ?_⟩
  · exact h.elim (fun h => h (neg_eq_zero.1 h0.1)) fun h => h.elim
      (fun h => h (neg_eq_zero.1 h0.2)) id
  · by_cases h2 : q.2 = 0
    · exact .inr (.inl fun h1 => h ⟨neg_eq_zero.2 h2, neg_eq_zero.2 h1⟩)
    · exact .inl h2

end HandleCalculus.Gompf
