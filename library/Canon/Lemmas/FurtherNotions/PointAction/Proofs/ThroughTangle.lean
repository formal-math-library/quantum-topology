/-
Tangles of bordisms between surfaces with banded points, and their linear maps.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointOperator

/-!
# Tangles that run through a bordism

A bordism between two surfaces with banded points may carry a tangle that joins the strands of the
points, of one end or of both ends.  Glued behind the 3-manifolds with tangles of the first surface
it gives such 3-manifolds of the second one.  This is a linear map of their formal combinations
modulo those which no test manifold can tell from zero, and the gluing of two tangles that run
through gives the composite.

## Main definitions

* `FurtherNotions.PointAction.IsThrough P Q W V`: the tangle `V` of the bordism `W` runs through from
  the strands of `P` to those of `Q`.
* `FurtherNotions.PointAction.RawSpace p A P`: the formal combinations of 3-manifolds with tangles.
* `FurtherNotions.PointAction.throughMap hp hA hV`: the linear map of a tangle that runs through.

## Main results

* `FurtherNotions.PointAction.IsThrough.union`: gluing tangles that run through.
* `FurtherNotions.PointAction.throughMap_rawMk`: the values of the linear map.
* `FurtherNotions.PointAction.throughMap_comp`: gluings are composites.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.PointAction

open PointFilling (Test testValue testEval)

/-- The tangle `V` of a bordism *runs through* from the strands of the banded points `P` of its
incoming surface to those of the banded points `Q` of its outgoing surface: these are its framed
points, and it is a product near the two surfaces.  A strand may join two points of one surface. -/
structure IsThrough {R S : ExtendedSurface} (P : BandedPoints R) (Q : BandedPoints S)
    (W : BordismB R.surface S.surface) (V : Set W.carrier) : Prop where
  /-- The framed points are the strands of the two ends. -/
  isRelLink : Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ
    (Fin.append (fun j t => W.outCollar (halfLineMk 0, Q.cable j t))
      fun j t => W.inCollar (halfLineMk 0, P.cable j (-t))) V
  /-- Near the incoming surface the tangle is a product. -/
  exists_inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × R.surface.carrier,
    halfLineCoord q.1 < ε → (W.inCollar q ∈ V ↔ q.2 ∈ P.cableSet)
  /-- Near the outgoing surface the tangle is a product. -/
  exists_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
    halfLineCoord q.1 < ε → (W.outCollar q ∈ V ↔ q.2 ∈ Q.cableSet)

variable {R S T : ExtendedSurface} {P : BandedPoints R} {Q : BandedPoints S} {Q' : BandedPoints T}

/-- **Gluing tangles that run through.** -/
theorem IsThrough.union {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
    {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) {V₁ : Set W₁.carrier} {V₂ : Set W₂.carrier}
    (h₁ : IsThrough P Q W₁ V₁) (h₂ : IsThrough Q Q' W₂ V₂) :
    IsThrough P Q' X (j₁ '' V₁ ∪ j₂ '' V₂) := by
  obtain ⟨ε₁, hε₁, hi₁⟩ := h₁.exists_inCollar
  obtain ⟨δ₁, hδ₁, ho₁⟩ := h₁.exists_outCollar
  obtain ⟨ε₂, hε₂, hi₂⟩ := h₂.exists_inCollar
  obtain ⟨δ₂, hδ₂, ho₂⟩ := h₂.exists_outCollar
  obtain ⟨ε, hε, hin⟩ := h.exists_inCollar
  obtain ⟨δ, hδ, hout⟩ := h.exists_outCollar
  have h0 : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun h => by simpa [halfLineMk] using h
  have key := h.exists_relLink_union Q.contMDiffOn_cable Q.mfderivWithin_cable_ne_zero
    (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht')
    (F₁ := fun j t => W₁.inCollar (halfLineMk 0, P.cable j (-t)))
    (fun i t _ ⟨q, _, he⟩ => disjoint_left.1 W₁.disjoint_range (mem_range_self _) ⟨q, he⟩)
    (h₁.isRelLink.reindex finAddFlip fun i t _ => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp) hδ₁ ho₁
    (F₂ := fun j t => W₂.outCollar (halfLineMk 0, Q'.cable j t))
    (fun i t _ ⟨q, _, he⟩ => disjoint_left.1 W₂.disjoint_range ⟨q, he⟩ (mem_range_self _))
    h₂.isRelLink hε₂ hi₂
  refine ⟨key.reindex finAddFlip fun i t _ => ?_, ⟨min ε ε₁, lt_min hε hε₁, fun q hq => ?_⟩,
    ⟨min δ δ₂, lt_min hδ hδ₂, fun q hq => ?_⟩⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using (hout _ (h0 hδ)).symm
    · simpa using (hin _ (h0 hε)).symm
  · rw [← hin q (hq.trans_le (min_le_left _ _)), ← hi₁ q (hq.trans_le (min_le_right _ _))]
    refine ⟨?_, fun hq' => Or.inl ⟨_, hq', rfl⟩⟩
    rintro (⟨x, hx', hx⟩ | ⟨x, -, hx⟩)
    · rwa [← h.injective_left hx]
    · obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hx.symm
      exact (disjoint_left.1 W₁.disjoint_range (mem_range_self q) ⟨_, hy.symm⟩).elim
  · rw [← hout q (hq.trans_le (min_le_left _ _)), ← ho₂ q (hq.trans_le (min_le_right _ _))]
    refine ⟨?_, fun hq' => Or.inr ⟨_, hq', rfl⟩⟩
    rintro (⟨x, -, hx⟩ | ⟨x, hx', hx⟩)
    · obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hx
      exact (disjoint_left.1 W₂.disjoint_range ⟨_, hy.symm⟩ (mem_range_self q)).elim
    · rwa [← h.injective_right hx]

/-- A surface without points has no strands. -/
theorem strandCount_eq_zero [h : IsEmpty R.surface.carrier] (P : BandedPoints R) :
    P.strandCount = 0 := by
  by_contra hn
  exact h.elim (P.cable ⟨0, Nat.pos_of_ne_zero hn⟩ 0)

/-- A tangle which runs through is one of the outgoing end, if the incoming end has no strands. -/
theorem IsThrough.isTangle_outCollar {W : BordismB R.surface S.surface} {V : Set W.carrier}
    (h : IsThrough P Q W V) (h0 : P.strandCount = 0) : Q.IsTangle W.outCollar V := by
  obtain ⟨ε, hε, hV⟩ := h.exists_outCollar
  refine .of_outCollar (h.isRelLink.reindex (finCongr (by rw [h0, add_zero])) fun i t _ => ?_) hε hV
  rw [show finCongr _ i = Fin.castAdd _ i from Fin.ext rfl, Fin.append_left]

/-- A tangle which runs through is one of the incoming end, if the outgoing end has no strands. -/
theorem IsThrough.isTangle_inCollar {W : BordismB R.surface S.surface} {V : Set W.carrier}
    (h : IsThrough P Q W V) (h0 : Q.strandCount = 0) : P.IsTangle W.inCollar V := by
  obtain ⟨ε, hε, hV⟩ := h.exists_inCollar
  refine .of_inCollar (h.isRelLink.comp_neg.reindex (finCongr (by rw [h0, zero_add]))
    fun i t _ => ?_) hε hV
  rw [show finCongr _ i = Fin.natAdd _ i from Fin.ext (by simp [h0]), Fin.append_right, neg_neg]

/-- A tangle of the outgoing end of a bordism from a surface without points runs through. -/
theorem isThrough_iff_outCollar [IsEmpty R.surface.carrier] (P : BandedPoints R)
    {W : BordismB R.surface S.surface} {V : Set W.carrier} :
    IsThrough P Q W V ↔ Q.IsTangle W.outCollar V := by
  have h0 := strandCount_eq_zero P
  refine ⟨fun h => h.isTangle_outCollar h0, fun h => ⟨h.isRelLink.reindex
    (finCongr (by rw [h0, add_zero])) fun i t _ => ?_, ⟨1, one_pos, fun q => isEmptyElim q.2⟩, h.2⟩⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    rfl
  · exact (Fin.cast h0 i).elim0

/-- A tangle of the incoming end of a bordism to a surface without points runs through. -/
theorem isThrough_iff_inCollar [IsEmpty S.surface.carrier] (Q : BandedPoints S)
    {W : BordismB R.surface S.surface} {V : Set W.carrier} :
    IsThrough P Q W V ↔ P.IsTangle W.inCollar V := by
  have h0 := strandCount_eq_zero Q
  refine ⟨fun h => h.isTangle_inCollar h0, fun h => ⟨h.isRelLink.comp_neg.reindex
    (finCongr (by rw [h0, zero_add])) fun i t _ => ?_, h.2, ⟨1, one_pos, fun q => isEmptyElim q.2⟩⟩⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact (Fin.cast h0 i).elim0
  · rw [Fin.append_right]
    congr 3
    exact Fin.ext (by simp [h0])

section Raw

/-- The formal combinations of 3-manifolds with boundary the surface and tangles at the banded
points, modulo those that no test manifold can tell from zero.  Turnbacks are not divided out. -/
def RawSpace (p : ℕ) (A : ℂˣ) {R : ExtendedSurface} (P : BandedPoints R) : Type 1 :=
  (PointFilling P →₀ ℂ) ⧸ pointKernel p A P
deriving AddCommGroup, Module ℂ

/-- The class of a formal combination. -/
def toRaw (p : ℕ) (A : ℂˣ) {R : ExtendedSurface} (P : BandedPoints R) :
    (PointFilling P →₀ ℂ) →ₗ[ℂ] RawSpace p A P := (pointKernel p A P).mkQ

/-- The class of a 3-manifold with a tangle. -/
def rawMk (p : ℕ) (A : ℂˣ) {R : ExtendedSurface} {P : BandedPoints R} (F : PointFilling P) :
    RawSpace p A P := toRaw p A P (Finsupp.single F 1)

/-- The vector of the surface with banded points of a class. -/
def toState (p : ℕ) (A : ℂˣ) {R : ExtendedSurface} (P : BandedPoints R) :
    RawSpace p A P →ₗ[ℂ] PointStateSpace p A P := Submodule.factor le_sup_left

variable {p : ℕ} {A : ℂˣ}

/-- A combination of 3-manifolds with tangles. -/
theorem toRaw_single (F : PointFilling P) (c : ℂ) :
    toRaw p A P (Finsupp.single F c) = c • rawMk p A F := by
  rw [rawMk, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every element is the class of a formal combination. -/
theorem surjective_toRaw : Surjective (toRaw p A P) := Submodule.mkQ_surjective _

/-- Linear maps which agree on the classes of the 3-manifolds with tangles are equal. -/
theorem raw_hom_ext {V : Type*} [AddCommGroup V] [Module ℂ V] {T T' : RawSpace p A P →ₗ[ℂ] V}
    (h : ∀ F, T (rawMk p A F) = T' (rawMk p A F)) : T = T' := by
  refine (LinearMap.cancel_right surjective_toRaw).1 (Finsupp.lhom_ext fun F c => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toRaw_single, map_smul, map_smul, h]

/-- Every vector comes from a formal combination. -/
theorem surjective_toState : Surjective (toState p A P) := fun x => by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨toRaw p A P a, rfl⟩

variable (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
include hp hA

/-- A formal combination has the class zero if and only if every test kills it. -/
theorem toRaw_eq_zero_iff {a : PointFilling P →₀ ℂ} :
    toRaw p A P a = 0 ↔ ∀ t : Test P, testEval p A t a = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro ha t
    refine ha t.1 t.2.1 t.2.2 ⟨testValue p A t, fun F => ?_⟩
    by_cases h : ∃ z, F.IsGluedValue p A t.2.1 t.2.2.1 z
    · exact Or.inl (by rw [PointFilling.testValue, dif_pos h]; exact h.choose_spec)
    · exact Or.inr ⟨h, PointFilling.testValue_eq_zero h⟩
  · intro h E' N K z
    have hz : z.1 = testValue p A (⟨E', N, K⟩ : Test P) := funext fun F => by
      rcases z.2 F with hF | ⟨hF, hF0⟩
      · exact (PointFilling.testValue_eq hp hA (t := ⟨E', N, K⟩) hF).symm
      · rw [hF0, PointFilling.testValue_eq_zero (t := (⟨E', N, K⟩ : Test P)) hF]
    rw [hz]
    exact h ⟨E', N, K⟩

/-- Two combinations of 3-manifolds with tangles are equal as soon as all tests agree on them. -/
theorem sum_smul_rawMk_eq {ι κ : Type*} {s : Finset ι} {s' : Finset κ} {a : ι → ℂ} {b : κ → ℂ}
    {F : ι → PointFilling P} {G : κ → PointFilling P}
    (h : ∀ t : Test P,
      ∑ i ∈ s, a i * testValue p A t (F i) = ∑ j ∈ s', b j * testValue p A t (G j)) :
    ∑ i ∈ s, a i • rawMk p A (F i) = ∑ j ∈ s', b j • rawMk p A (G j) := by
  simp only [← toRaw_single, ← map_sum]
  rw [← sub_eq_zero, ← map_sub, toRaw_eq_zero_iff hp hA]
  intro t
  simp only [map_sub, map_sum, PointFilling.testEval_single, h t, sub_self]

/-- 3-manifolds with tangles on which all tests agree have one class. -/
theorem rawMk_eq {F G : PointFilling P} (h : ∀ t : Test P, testValue p A t F = testValue p A t G) :
    rawMk p A F = rawMk p A G := by
  simpa using sum_smul_rawMk_eq hp hA (s := {()}) (s' := {()}) (a := fun _ => 1) (b := fun _ => 1)
    (F := fun _ => F) (G := fun _ => G) (by simpa using h)

end Raw

section Map

variable {p : ℕ} {A : ℂˣ} {M : ExtendedBordismB R S} {V : Set M.toBordismB.carrier}

/-- A 3-manifold with a tangle, continued by a tangle that runs through. -/
theorem IsThrough.isTangle (hV : IsThrough P Q M.toBordismB V) {F : PointFilling P}
    {X : ExtendedBordismB F.1.1 S} {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : M.toBordismB.carrier → X.toBordismB.carrier} (h : F.2.1.IsGluing M X j₁ j₂) :
    Q.IsTangle X.toBordismB.outCollar (j₁ '' F.2.2.1 ∪ j₂ '' V) := by
  have := F.1.2
  exact (isThrough_iff_outCollar (BandedPoints.empty _)).1
    (((isThrough_iff_outCollar (BandedPoints.empty _)).2 F.2.2.2).union h.1 hV)

/-- **A tangle that runs through can be put into the tests.** -/
theorem IsThrough.exists_test (hV : IsThrough P Q M.toBordismB V) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (t : Test Q) :
    ∃ t' : Test P, ∀ {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
      {L : Set X.toBordismB.carrier} (hL : Q.IsTangle X.toBordismB.outCollar L)
      {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
      {j₂ : M.toBordismB.carrier → X.toBordismB.carrier}, F.2.1.IsGluing M X j₁ j₂ →
      L = j₁ '' F.2.2.1 ∪ j₂ '' V →
      testValue p A t (⟨F.1, X, L, hL⟩ : PointFilling Q) = testValue p A t' F := by
  obtain ⟨E', N, K, hK⟩ := t
  have := E'.2
  obtain ⟨MN, l₂, l₃, hl⟩ := ExtendedBordismB.exists_extendedGluing M N
  have hT : P.IsTangle MN.toBordismB.inCollar (l₃ '' K ∪ l₂ '' V) := union_comm _ _ ▸
    (isThrough_iff_inCollar (BandedPoints.empty _)).1
      (hV.union hl.1 ((isThrough_iff_inCollar (BandedPoints.empty _)).2 hK))
  refine ⟨⟨E', MN, _, hT⟩, fun {F X L} hL {j₁ j₂} hj hset => ?_⟩
  obtain ⟨z, hz⟩ := exists_isGluedValue hp hA (⟨F.1, X, L, hL⟩ : PointFilling Q) N hK
  have key : F.IsGluedValue p A MN (l₃ '' K ∪ l₂ '' V) z := by
    obtain ⟨Z, LZ, k₁, k₂, h, hLZ, hz⟩ := hz
    refine ⟨Z, LZ, _, _, hj.assoc hl h, hLZ.trans (Eq.trans (congrArg₂ _ (congrArg _ hset) rfl) ?_),
      hz⟩
    exact image_gluing_assoc hj.1 hl.1 h.1 _ _ _
  exact (PointFilling.testValue_eq (t := ⟨E', N, K, hK⟩) hp hA hz).trans
    (PointFilling.testValue_eq (t := ⟨E', MN, _, hT⟩) hp hA key).symm

variable (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))

include hp hA in
/-- A tangle that runs through gives a linear map. -/
theorem IsThrough.exists_map (hV : IsThrough P Q M.toBordismB V) :
    ∃ T : RawSpace p A P →ₗ[ℂ] RawSpace p A Q,
      ∀ {F : PointFilling P} {X : ExtendedBordismB F.1.1 S} {L : Set X.toBordismB.carrier}
        (hL : Q.IsTangle X.toBordismB.outCollar L)
        {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
        {j₂ : M.toBordismB.carrier → X.toBordismB.carrier}, F.2.1.IsGluing M X j₁ j₂ →
        L = j₁ '' F.2.2.1 ∪ j₂ '' V →
          T (rawMk p A F) = rawMk p A (⟨F.1, X, L, hL⟩ : PointFilling Q) := by
  choose X j₁ j₂ hj using fun F : PointFilling P =>
    ExtendedBordismB.exists_extendedGluing F.2.1 M
  let f : PointFilling P → PointFilling Q := fun F => ⟨F.1, X F, _, hV.isTangle (hj F)⟩
  have hle : pointKernel p A P ≤ (pointKernel p A Q).comap (Finsupp.lmapDomain ℂ ℂ f) := by
    intro a ha
    refine (Submodule.Quotient.mk_eq_zero (pointKernel p A Q)).1
      ((toRaw_eq_zero_iff hp hA).2 fun t => ?_)
    obtain ⟨t', ht'⟩ := hV.exists_test hp hA t
    have h := (toRaw_eq_zero_iff hp hA).1
      ((Submodule.Quotient.mk_eq_zero (pointKernel p A P)).2 ha) t'
    rw [Finsupp.lmapDomain_apply, PointFilling.testEval, Finsupp.linearCombination_mapDomain]
    rw [PointFilling.testEval] at h
    convert h using 3
    exact funext fun F => ht' (hV.isTangle (hj F)) (hj F) rfl
  refine ⟨Submodule.mapQ _ _ _ hle, fun {F Y L} hL {i₁ i₂} hi hset => ?_⟩
  have h1 : Submodule.mapQ _ _ _ hle (rawMk p A F) = rawMk p A (f F) :=
    (Submodule.mapQ_apply _ _ _ _).trans (congrArg (toRaw p A Q) Finsupp.mapDomain_single)
  refine h1.trans (rawMk_eq hp hA fun t => ?_)
  obtain ⟨t', ht'⟩ := hV.exists_test hp hA t
  exact (ht' (hV.isTangle (hj F)) (hj F) rfl).trans (ht' hL hi hset).symm

/-- **The linear map of a tangle that runs through.** -/
def throughMap (hV : IsThrough P Q M.toBordismB V) : RawSpace p A P →ₗ[ℂ] RawSpace p A Q :=
  (hV.exists_map hp hA).choose

/-- **The class of a gluing** with a tangle that runs through. -/
theorem throughMap_rawMk (hV : IsThrough P Q M.toBordismB V) {F : PointFilling P}
    {X : ExtendedBordismB F.1.1 S} {L : Set X.toBordismB.carrier}
    (hL : Q.IsTangle X.toBordismB.outCollar L)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : M.toBordismB.carrier → X.toBordismB.carrier} (h : F.2.1.IsGluing M X j₁ j₂)
    (hset : L = j₁ '' F.2.2.1 ∪ j₂ '' V) :
    throughMap hp hA hV (rawMk p A F) = rawMk p A (⟨F.1, X, L, hL⟩ : PointFilling Q) :=
  (hV.exists_map hp hA).choose_spec hL h hset

/-- **Gluings are composites.** -/
theorem throughMap_comp {N : ExtendedBordismB S T} {MN : ExtendedBordismB R T}
    {W : Set N.toBordismB.carrier} {VW : Set MN.toBordismB.carrier}
    {l₂ : M.toBordismB.carrier → MN.toBordismB.carrier}
    {l₃ : N.toBordismB.carrier → MN.toBordismB.carrier} (h : M.IsGluing N MN l₂ l₃)
    (hV : IsThrough P Q M.toBordismB V) (hW : IsThrough Q Q' N.toBordismB W)
    (hVW : IsThrough P Q' MN.toBordismB VW) (hset : VW = l₂ '' V ∪ l₃ '' W) :
    throughMap hp hA hVW = throughMap hp hA hW ∘ₗ throughMap hp hA hV := by
  refine raw_hom_ext fun F => ?_
  obtain ⟨X, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 M
  obtain ⟨Z, k₁, k₂, hk⟩ := ExtendedBordismB.exists_extendedGluing X N
  have hF := hV.isTangle hj
  have hZ := hW.isTangle (F := ⟨F.1, X, _, hF⟩) hk
  rw [LinearMap.comp_apply, throughMap_rawMk hp hA hV hF hj rfl,
    throughMap_rawMk hp hA hW (F := ⟨F.1, X, _, hF⟩) hZ hk rfl]
  refine throughMap_rawMk hp hA hVW hZ (hj.assoc h hk) ?_
  rw [hset, union_comm (l₂ '' V)]
  exact image_gluing_assoc hj.1 h.1 hk.1 _ _ _

end Map

end FurtherNotions.PointAction
