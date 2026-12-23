/-
Skeins between a 3-manifold with a tangle and a test manifold.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointAlgebra
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointRadical

/-!
# Skeins between a 3-manifold with a tangle and a test manifold

Let `Σ` be a surface with banded points, `F` a 3-manifold with boundary `Σ` and a tangle that ends
at these points, and `t` a test manifold.  A framed link of the thickened surface without the
intervals of the points is put between `F` and `t`, in the cylinder over `Σ` with the straight
strands, and gives a value of the invariant `θ_p`.  This is one linear functional on the skeins of
the thickened surface without the intervals.

When it vanishes at a skein `z` for every `F` with a turnback, it depends on the vector of `F`
alone, and with the product of `z` and `x` it is a matrix coefficient of the action of `x`.

## Main definitions

* `FurtherNotions.JointFaithful.pairing t F`: the functional.

## Main results

* `FurtherNotions.JointFaithful.pairing_mk`: its values.
* `FurtherNotions.JointFaithful.pairing_eq_zero_of_mem_radical`: it vanishes on the radical.
* `FurtherNotions.JointFaithful.exists_pairing_mul_eq`: the matrix coefficients.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.JointFaithful

open PointAction
open PointFilling (Test testValue)
open QuantumAction (cylinder collarChart)
open Skein (SkeinModule SkeinAlgebra FramedLink)

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- **A link next to the test manifold can be put into it**, below any height `ε` up to which the
tangle of the test manifold is straight. -/
theorem exists_isTangle_testValue_eq (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {E' : ExtendedSurface} [hE : IsEmpty E'.surface.carrier] {N : ExtendedBordismB S E'}
    {K : Set N.toBordismB.carrier} (hK : P.IsTangle N.toBordismB.inCollar K) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε →
      (N.toBordismB.inCollar q ∈ K ↔ q.2 ∈ P.cableSet)) {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    ∃ hT : P.IsTangle N.toBordismB.inCollar
        ((collarChart N.toBordismB ε β ∘ offSqueeze P) '' L ∪ K),
      ∀ {F : PointFilling P} {X : ExtendedBordismB F.1.1 S} {LX : Set X.toBordismB.carrier}
        (hLX : P.IsTangle X.toBordismB.outCollar LX)
        {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
        {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier},
        F.2.1.IsGluing (cylinder S) X j₁ j₂ →
        LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L ∪ P.strands) →
        testValue p A (⟨⟨E', hE⟩, N, K, hK⟩ : Test P) (⟨F.1, X, LX, hLX⟩ : PointFilling P) =
          testValue p A (⟨⟨E', hE⟩, N, _, hT⟩ : Test P) F := by
  obtain ⟨i₂, hN, hNK, hNc, -⟩ := exists_isGluing_inCollar N hε hc hβ
  obtain ⟨hi, hii, hio⟩ := exists_framedLink_offSqueeze (P := P) hN.1.contMDiff_left
    hN.1.injective_left hN.1.preserves_left
  have hT : P.IsTangle N.toBordismB.inCollar
      ((collarChart N.toBordismB ε β ∘ offSqueeze P) '' L ∪ K) :=
    isTangle_image_union hK hi hii hio (by
      rw [disjoint_left]
      rintro _ ⟨q, rfl⟩ hq
      exact offSqueeze_snd_notMem P q (cableSet_subset_intervalSet P ((hNc _).1 hq))) L
      ((PointStateSpace.isTangle_empty_inCollar_iff N _).2 ⟨_, FramedLink.coe_map hi hii hio L⟩)
  refine ⟨hT, fun {F X LX} hLX {j₁ j₂} hj hset => ?_⟩
  obtain ⟨z, hz⟩ := exists_isGluedValue hp hA (⟨F.1, X, LX, hLX⟩ : PointFilling P) N hK
  have key : F.IsGluedValue p A N ((collarChart N.toBordismB ε β ∘ offSqueeze P) '' L ∪ K) z := by
    obtain ⟨Z, LZ, k₁, k₂, h, hLZ, hz⟩ := hz
    refine ⟨Z, LZ, _, _, hj.assoc hN h, hLZ.trans (Eq.trans (congrArg₂ _ (congrArg _ hset) rfl) ?_),
      hz⟩
    rw [image_comp _ (offSqueeze P), image_union_union _ (offSqueeze P '' L) hNK]
    exact image_gluing_assoc hj.1 hN.1 h.1 _ _ _
  exact (PointFilling.testValue_eq (t := ⟨⟨E', hE⟩, N, K, hK⟩) hp hA hz).trans
    (PointFilling.testValue_eq (t := ⟨⟨E', hE⟩, N, _, hT⟩) hp hA key).symm

/-- A framed link between a 3-manifold with a tangle and a test manifold can be put into the test
manifold. -/
theorem exists_test_eq (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (t : Test P)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    ∃ t' : Test P, ∀ {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
      {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
      {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
      {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier},
      F.2.1.IsGluing (cylinder S) X j₁ j₂ →
      LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L ∪ P.strands) →
      testValue p A t (⟨F.1, X, LX, hLX⟩ : PointFilling P) = testValue p A t' F := by
  obtain ⟨E', N, K, hK⟩ := t
  have := E'.2
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨ε, hε, hc⟩ := hK.2
  obtain ⟨hT, h⟩ := exists_isTangle_testValue_eq hp hA hK hε hc hβ L
  exact ⟨⟨E', N, _, hT⟩, h⟩

variable (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

include hp hA in
/-- The values of the framed links between a 3-manifold with a tangle and a test manifold are the
values of one linear functional. -/
theorem exists_pairing (t : Test P) (F : PointFilling P) :
    ∃ (φ : SkeinModule (offOrientation P) ℂ A →ₗ[ℂ] ℂ) (Z : ExtendedBordismB F.1.1 t.1.1)
      (Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ)
      (κ : QuantumRep.punctured (intervalSet P) × ℝ → Z.toBordismB.carrier)
      (J : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier),
      (∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
        {X : ExtendedBordismB F.1.1 S} {LX : Set X.toBordismB.carrier}
        (hLX : P.IsTangle X.toBordismB.outCollar LX)
        {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
        {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier},
        F.2.1.IsGluing (cylinder S) X j₁ j₂ →
        LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L ∪ P.strands) →
        φ (SkeinModule.mk (offOrientation P) ℂ A L) =
          testValue p A t (⟨F.1, X, LX, hLX⟩ : PointFilling P)) ∧
      (∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K))) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ κ ∧ Injective κ ∧
      (offOrientation P).Preserves Z.toBordismB.orientation κ ∧
      Disjoint (range κ) (J : Set Z.toBordismB.carrier) ∧
      ∀ x, φ x =
        Φ (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A κ J x) := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have := F.1.2
  have := t.1.2
  obtain ⟨j₁, j₂, hj, hjT, -, hjc⟩ := exists_isGluing_collar F
  obtain ⟨Z, k₁, k₂, hZ⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 t.2.1
  obtain ⟨J, hJ⟩ := F.2.2.2.exists_framedLink_union hZ.1 t.2.2.2
  obtain ⟨Φ, hΦ⟩ := exists_skeinValue hp hA' Z
  have hJ' := hJ.trans (by rw [hjT] : _ = k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' P.strands) ∪ k₂ '' t.2.2.1)
  obtain ⟨hκ, hκi, hκo⟩ := embedding_offSqueeze hj hZ
  refine ⟨Φ.comp (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A _ J), Z, Φ,
    _, J, fun L X LX hLX i₁ i₂ hX hset => ?_, hΦ, hκ, hκi, hκo, disjoint_range_offSqueeze hj hZ hJ',
    fun _ => rfl⟩
  obtain ⟨t', ht'⟩ := exists_test_eq hp hA' t L
  rw [ht' hLX hX hset, ← ht' (isTangle_collar hj hjc L) hj
    (image_union_union j₂ (offSqueeze P '' L) hjT)]
  exact (testValue_eq_skeinValue hj hZ hJ' hp hA' hΦ L _
    (image_union_union j₂ (offSqueeze P '' L) hjT)).symm

/-- The functional on the skeins between a 3-manifold with a tangle and a test manifold. -/
def pairing (t : Test P) (F : PointFilling P) : SkeinModule (offOrientation P) ℂ A →ₗ[ℂ] ℂ :=
  (exists_pairing hp hA t F).choose

/-- **The pairing of a framed link** is the value of the test with the link added. -/
theorem pairing_mk (t : Test P) {F : PointFilling P}
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    {X : ExtendedBordismB F.1.1 S} {LX : Set X.toBordismB.carrier}
    (hLX : P.IsTangle X.toBordismB.outCollar LX)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (hX : F.2.1.IsGluing (cylinder S) X j₁ j₂)
    (hset : LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L ∪ P.strands)) :
    pairing hp hA t F (SkeinModule.mk (offOrientation P) ℂ A L) =
      testValue p A t (⟨F.1, X, LX, hLX⟩ : PointFilling P) := by
  obtain ⟨Z, Φ, κ, J, h, -⟩ := (exists_pairing hp hA t F).choose_spec
  exact h L hLX hX hset

/-- **The pairing of the radical is zero.** -/
theorem pairing_eq_zero_of_mem_radical [ConnectedSpace S.surface.carrier]
    (hP : (markedPoints P).Nonempty) (t : Test P) (F : PointFilling P)
    {x : SkeinModule (offOrientation P) ℂ A}
    (hx : offEquiv P A x ∈ QuantumRep.radical (markedOrientation P) A) :
    pairing hp hA t F x = 0 := by
  obtain ⟨Z, Φ, κ, J, -, hΦ, hκ, hκi, hκo, hd, h⟩ := (exists_pairing hp hA t F).choose_spec
  have := F.1.2
  have := t.1.2
  exact (h x).trans (value_eq_zero_of_mem_radical hp hA hP hx hΦ hκ hκi hκo hd)

/-- The pairing of a framed link is the value of one test on all the 3-manifolds. -/
theorem exists_pairing_mk_eq (t : Test P)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    ∃ t' : Test P, ∀ F : PointFilling P,
      pairing hp hA t F (SkeinModule.mk (offOrientation P) ℂ A L) = testValue p A t' F := by
  obtain ⟨t', ht'⟩ := exists_test_eq hp
    (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) t L
  refine ⟨t', fun F => ?_⟩
  obtain ⟨j₁, j₂, hj, hjT, -, hjc⟩ := exists_isGluing_collar F
  have h := image_union_union j₂ (offSqueeze P '' L) hjT
  exact (pairing_mk hp hA t L (isTangle_collar hj hjc L) hj h).trans (ht' _ hj h)

/-- **A link next to the 3-manifold can be put into it**: the pairing of a stack of two framed links
is that of the upper one with the 3-manifold to which the lower one is added. -/
theorem pairing_mk_mul_mk (t : Test P) {F : PointFilling P}
    (L₁ L₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    {X : ExtendedBordismB F.1.1 S} {LX : Set X.toBordismB.carrier}
    (hLX : P.IsTangle X.toBordismB.outCollar LX)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (hX : F.2.1.IsGluing (cylinder S) X j₁ j₂)
    (hset : LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L₂ ∪ P.strands)) :
    pairing hp hA t F (SkeinModule.mk (offOrientation P) ℂ A L₁ *
        SkeinModule.mk (offOrientation P) ℂ A L₂ : SkeinAlgebra (S.surface.orientation.restrictOpens
          (QuantumRep.punctured (intervalSet P))) ℂ A) =
      pairing hp hA t (⟨F.1, X, LX, hLX⟩ : PointFilling P)
        (SkeinModule.mk (offOrientation P) ℂ A L₁) := by
  obtain ⟨l₁, l₂, U, hl, hlU, hU⟩ := exists_isGluing_stack (A := A) L₁ L₂
  set G : PointFilling P := ⟨F.1, X, LX, hLX⟩
  obtain ⟨k₁, k₂, hk, hkT, -, hkc⟩ := exists_isGluing_collar G
  rw [← hU]
  refine (pairing_mk hp hA t (F := F) U (isTangle_collar hk hkc L₁) (hX.assoc hl hk) ?_).trans
    (pairing_mk hp hA t L₁ _ hk (image_union_union k₂ (offSqueeze P '' L₁) hkT)).symm
  rw [image_union_union k₂ _ hkT, ← hlU]
  exact (congrArg₂ _ (congrArg _ hset) rfl).trans (image_gluing_assoc hX.1 hl.1 hk.1 _ _ _)

/-- **Matrix coefficients.**  If a skein `z` has pairing zero with every 3-manifold whose tangle has
a turnback, then its pairing with a 3-manifold depends linearly on the vector of the latter, and a
skein next to the 3-manifold acts on this vector. -/
theorem exists_pairing_mul_eq (t : Test P) {z : SkeinAlgebra (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (intervalSet P))) ℂ A}
    (hz : ∀ F : PointFilling P, F.HasTurnback → pairing hp hA t F z = 0) :
    ∃ Y : PointStateSpace p A P →ₗ[ℂ] ℂ, ∀ (F : PointFilling P)
      (x : SkeinAlgebra (S.surface.orientation.restrictOpens
        (QuantumRep.punctured (intervalSet P))) ℂ A),
      pairing hp hA t F (z * x) = Y (pointMap hp hA P x (PointStateSpace.mk p A F)) := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (SkeinModule.span_range_mk (offOrientation P) ℂ A ▸ Submodule.mem_top :
      z ∈ Submodule.span ℂ (range (SkeinModule.mk (offOrientation P) ℂ A)))
  choose t' ht' using exists_pairing_mk_eq hp hA t
  have hsum : ∀ F, pairing hp hA t F
      (a.sum fun L c => c • SkeinModule.mk (offOrientation P) ℂ A L) =
        ∑ L : a.support, a L * testValue p A (t' L) F := fun F => by
    rw [Finsupp.sum, map_sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun L _ => by rw [map_smul, ht', smul_eq_mul]
  obtain ⟨Y, hY⟩ := PointStateSpace.exists_functional (p := p) (A := A)
    (fun L : a.support => a L) (fun L => t' L) fun F hF => (hsum F).symm.trans (hz F hF)
  have hY' : ∀ F, Y (PointStateSpace.mk p A F) = pairing hp hA t F
      (a.sum fun L c => c • SkeinModule.mk (offOrientation P) ℂ A L) := fun F => by
    have h := hY (Finsupp.single F 1)
    simp only [PointStateSpace.mkLinear_single, one_smul, PointFilling.testEval_single,
      one_mul] at h
    rw [h, hsum]
  refine ⟨Y, fun F x => ?_⟩
  induction x using SkeinModule.induction_on with
  | hmk L₂ =>
    obtain ⟨j₁, j₂, hj, hjT, -, hjc⟩ := exists_isGluing_collar F
    have hG := image_union_union j₂ (offSqueeze P '' L₂) hjT
    have hT := isTangle_collar hj hjc L₂
    have h1 : pointMap hp hA P (SkeinModule.mk (offOrientation P) ℂ A L₂)
        (PointStateSpace.mk p A F) = PointStateSpace.mk p A ⟨F.1, F.2.1, _, hT⟩ := by
      rw [pointMap_mk]
      exact pointOperator_mk hp hA hj L₂ hT hG
    refine Eq.trans ?_ ((congrArg Y h1).trans (hY' _)).symm
    rw [Finsupp.sum, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, smul_mul_assoc, map_smul]
    exact congrArg _ (pairing_mk_mul_mk hp hA t L L₂ hT hj hG)
  | hadd x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, ← hx, ← hy, ← map_add]
    exact congrArg _ (mul_add _ x y)
  | hsmul c x hx =>
    rw [map_smul, LinearMap.smul_apply, map_smul, ← hx, ← map_smul]
    exact congrArg _ (mul_smul_comm c _ x)

end FurtherNotions.JointFaithful
