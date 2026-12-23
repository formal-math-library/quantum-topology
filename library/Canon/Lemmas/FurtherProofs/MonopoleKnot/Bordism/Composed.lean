/-
Restrictions of spin-c structures on bordisms to their parts.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Cylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Glue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Restrict

/-!
# Structures on composites and closures

Let a bordism consist of two parts.  A spin-c structure on the whole is restricted to both parts,
and the restrictions are unique.  The vector fields on the necks are those at the ends of the parts.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_isIso`,
  `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_isIso`: restrictions exist.
* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_isComposedOf`,
  `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_isComposedOf`: with data at the ends.
* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.isEquiv`,
  `FurtherProofs.MonopoleKnot.Bordism.IsClosure.isEquiv`: they are unique.
* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.hasField`: if two ends are joined by a cylinder,
  the fields on both necks agree.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open FurtherProofs.PropertyP (lateTime)

section Necks

variable {L R M : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {κ : Type*} {Z : κ → FramedSlice}
  {ε ε' : κ → ℝ}

/-- The ends `e k` and `e' k` of two manifolds overlap in necks of the manifold with the metric
`T`. -/
structure HasNecks (e : ∀ k, (Z k).EndOf T₁ (ε k)) (e' : ∀ k, (Z k).EndOf T₂ (ε' k))
    (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (j : OpenPartialHomeomorph L M)
    (j' : OpenPartialHomeomorph R M) (r : ℝ) : Prop where
  three_lt : 3 < r
  sign_mul_self (k : κ) : ε k * ε k = 1
  sign_eq (k : κ) : ε' k = -ε k
  disjoint_left : Pairwise (onFun Disjoint fun k => (e k).map.target)
  disjoint_right : Pairwise (onFun Disjoint fun k => (e' k).map.target)
  isIdentification_left : T₁.IsIdentification T j
  isIdentification_right : T₂.IsIdentification T j'
  source_left : j.source = (latePart e r)ᶜ
  source_right : j'.source = (latePart e' r)ᶜ
  apply_eq (k : κ) (t t' : ℝ) (y : (Z k).Slice) : t < r → t' < r → t + t' = r + 3 →
    j ((e k).map (ε k * t, y)) = j' ((e' k).map (ε' k * t', y))
  union_target : j.target ∪ j'.target = univ
  exists_apply_eq (p : M) : p ∈ j.target → p ∈ j'.target →
    ∃ k, ∃ t ∈ Ioo 3 r, ∃ y, j ((e k).map (ε k * t, y)) = p

variable {e : ∀ k, (Z k).EndOf T₁ (ε k)} {e' : ∀ k, (Z k).EndOf T₂ (ε' k)}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {j : OpenPartialHomeomorph L M}
  {j' : OpenPartialHomeomorph R M} {r : ℝ}

/-- The part of a manifold at small times on some ends. -/
private theorem source_eq_latePart {σ : M → ℝ} {s : L → ℝ} (hr : 0 < r)
    (hε : ∀ k, ε k * ε k = 1) (hs : IsEndTime (fun k => (e k).toEnd (hε k)) s)
    (he : Pairwise (onFun Disjoint fun k => (e k).map.target)) (h : T₁.IsNeckHalf T j s σ r) :
    j.source = (latePart e (2 * r + 3))ᶜ := by
  rw [h.source_eq]
  ext x
  by_cases hx : x ∈ ⋃ k, (e k).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (e k).map.source, (e k).map p = x :=
      ⟨_, (e k).map.map_target hk, (e k).map.right_inv hk⟩
    have h1 : s ((e k).map p) = lateTime (ε k * p.1 - 1) := hs.apply_map k p hp
    rw [mem_compl_iff, map_mem_latePart_iff hε he (by positivity) hp, mem_ofPred_eq, h1,
      PropertyP.lateTime_lt_iff (by positivity), not_le]
    constructor <;> intro h <;> linarith
  · have h1 : s x = -1 := hs.eq_neg_one x hx
    refine iff_of_true ?_ fun h => hx (latePart_subset hε (by positivity) h)
    rw [mem_ofPred_eq, h1]
    linarith

/-- The ends in another form. -/
private theorem Bordism.isOverlap_toEnd {Φ : κ → T₁.End (𝓡 3)} {Φ' : κ → T₂.End (𝓡 3)}
    {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice} (h : IsOverlap Φ Φ' g T j j')
    (hε : ∀ k, ε k * ε k = 1) (hε' : ∀ k, ε' k * ε' k = 1)
    (hΦ : ∀ k, Φ k = (e k).toEnd (hε k)) (hΦ' : ∀ k, Φ' k = (e' k).toEnd (hε' k))
    (hg : ∀ k, HEq (g k) (Homeomorph.refl (Z k).Slice)) :
    IsOverlap (fun k => (e k).toEnd (hε k)) (fun k => (e' k).toEnd (hε' k))
      (fun k => .refl (Z k).Slice) T j j' := by
  obtain rfl : Φ = _ := funext hΦ
  obtain rfl : Φ' = _ := funext hΦ'
  obtain rfl : g = fun k => Homeomorph.refl (Z k).Slice := funext fun k => eq_of_heq (hg k)
  exact h

/-- Manifolds which overlap have necks. -/
theorem Bordism.IsOverlap.exists_hasNecks {hε : ∀ k, ε k * ε k = 1} {hε' : ∀ k, ε' k * ε' k = 1}
    (h : IsOverlap (fun k => (e k).toEnd (hε k)) (fun k => (e' k).toEnd (hε' k))
      (fun k => .refl (Z k).Slice) T j j') : ∃ r, HasNecks e e' T j j' r := by
  obtain ⟨a, a', c, s, s', r, b, hJ, hs, hs', hst, -, X, rfl, rfl⟩ := h.exists_longNeck
  refine ⟨2 * r + 3, by linarith [X.pos], hε, hJ.sign_eq, hJ.disjoint_left, hJ.disjoint_right,
    X.isNeckHalf_left.toIsIdentification, X.isNeckHalf_right.toIsIdentification,
    source_eq_latePart X.pos hε hs hJ.disjoint_left X.isNeckHalf_left,
    source_eq_latePart X.pos hε' hs' hJ.disjoint_right X.isNeckHalf_right,
    fun k t t' y ht ht' htt => ?_, ?_, fun p hp hp' => ?_⟩
  · have h0 : ε' k = -ε k := hJ.sign_eq k
    have h1 : ε' k * t' = ε k * (t - (2 * r + 6)) := by
      rw [h0, neg_mul, ← mul_neg]
      congr 1
      linarith
    rw [h1]
    exact (hst.apply_map_left k t y ⟨by linarith, ht⟩).2.trans
      (hst.apply_map_right k t y ⟨by linarith, by linarith⟩).2.symm
  · rw [X.isNeckHalf_left.target_eq, X.isNeckHalf_right.target_eq]
    refine eq_univ_of_forall fun p => (lt_or_ge (X.time p) r).imp id fun hp => ?_
    show -X.time p < r
    linarith [X.pos]
  · obtain ⟨k, t, ht, y, h1⟩ := hst.exists_of_mem_source (X.left.symm p)
      ⟨X.left.map_target hp, (congrArg (· ∈ X.right.target) (X.left.right_inv hp)).mpr hp'⟩
    exact ⟨k, t, ht, y, h1 ▸ X.left.right_inv hp⟩

namespace HasNecks

variable (h : HasNecks e e' T j j' r)
include h

/-- The necks seen from the other side. -/
theorem symm : HasNecks e' e T j' j r where
  three_lt := h.three_lt
  sign_mul_self k := by rw [h.sign_eq, neg_mul_neg, h.sign_mul_self]
  sign_eq k := by rw [h.sign_eq, neg_neg]
  disjoint_left := h.disjoint_right
  disjoint_right := h.disjoint_left
  isIdentification_left := h.isIdentification_right
  isIdentification_right := h.isIdentification_left
  source_left := h.source_right
  source_right := h.source_left
  apply_eq k t t' y ht ht' htt := (h.apply_eq k t' t y ht' ht (by rw [add_comm, htt])).symm
  union_target := union_comm _ _ ▸ h.union_target
  exists_apply_eq p hp hp' := by
    obtain ⟨k, t, ht, y, rfl⟩ := h.exists_apply_eq p hp' hp
    exact ⟨k, r + 3 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, y,
      (h.apply_eq k t (r + 3 - t) y ht.2 (by linarith [ht.1]) (by ring)).symm⟩

/-- The necks have positive length. -/
theorem pos : 0 < r := by linarith [h.three_lt]

/-- The points of an end which belong to the part. -/
theorem map_mem_iff {k : κ} {p : ℝ × (Z k).Slice} (hp : p ∈ (e k).map.source) :
    (e k).map p ∈ j.source ↔ ε k * p.1 < r := by
  rw [h.source_left, mem_compl_iff, map_mem_latePart_iff h.sign_mul_self h.disjoint_left h.pos hp,
    not_le]

/-- The points of a neck. -/
theorem mem_source_trans {k : κ} {t : ℝ} {y : (Z k).Slice} (ht : 0 < t) (htr : t < r) :
    (ε k * t, y) ∈ ((e k).map.trans j).source := by
  have h1 : (ε k * t, y) ∈ (e k).map.source := (map_mem_source_iff h.sign_mul_self).2 ht
  exact ⟨h1, (h.map_mem_iff h1).2 (by rwa [← mul_assoc, h.sign_mul_self, one_mul])⟩

/-- **The field on a neck** is that at the end of the part. -/
theorem hasField_left {S : SpincStructure T} {S₁ : SpincStructure T₁} {g : L → ℂ}
    (hS : S₁.bundle.IsIso S.bundle j g) {k : κ} {v : (y : (Z k).Slice) → TangentSpace (𝓡 3) y}
    (hv : S.bundle.HasField ((e k).map.trans j) v) : S₁.bundle.HasField (e k).map v := by
  obtain ⟨O, hO, hOs⟩ := (e k).exists_source_eq
  refine .of_restrOpen hO hOs (S₁.isIdentification_frame (e k).isIdentification)
    ((isOpen_Iio (a := r)).preimage (continuous_const_mul (ε k))) ⟨ε k * (r / 2), ?_, (hOs.le
      (h.mem_source_trans (y := Classical.arbitrary _) (half_pos h.pos) (half_lt_self h.pos)).1).1⟩
      (hv.of_isIso hS.symm fun p hp => ?_)
  · rw [mem_preimage, ← mul_assoc, h.sign_mul_self, one_mul]
    exact half_lt_self h.pos
  · have h1 := (h.map_mem_iff hp.1).2 hp.2
    exact ⟨⟨hp.1, h1⟩, j.map_source h1, (j.left_inv h1).symm⟩

/-- **The field on a neck** seen from the other side. -/
theorem hasField_right {S : SpincStructure T} {k : κ}
    {v : (y : (Z k).Slice) → TangentSpace (𝓡 3) y}
    (hv : S.bundle.HasField ((e k).map.trans j) v) : S.bundle.HasField ((e' k).map.trans j') v := by
  have h' := h.symm
  obtain ⟨O, hO, hOs⟩ := exists_source_trans_eq h'.sign_mul_self h'.disjoint_left h.pos
    h'.source_left k
  have h3 := h.three_lt
  refine .of_restrOpen hO hOs (S.isIdentification_frame
    (((e' k).isIdentification.trivial (V := ℝ)).trans
      (h.isIdentification_right.trivial (V := ℝ))).toIsIdentification)
    ((isOpen_Ioi (a := 3)).preimage (continuous_const_mul (ε' k))) ⟨ε' k * ((r + 3) / 2), ?_,
      (hOs.le (h'.mem_source_trans (y := Classical.arbitrary _) (by linarith) (by linarith))).1⟩
      (hv.of_translate (ε k * (r + 3)) fun p hp => ?_)
  · rw [mem_preimage, ← mul_assoc, h'.sign_mul_self, one_mul, mem_Ioi]
    linarith
  · have h1 : ε' k * p.1 < r := (h'.map_mem_iff hp.1.1).1 hp.1.2
    have h2 : 3 < ε' k * p.1 := hp.2
    have h4 := h.apply_eq k (r + 3 - ε' k * p.1) (ε' k * p.1) p.2 (by linarith) h1 (by ring)
    rw [← mul_assoc, h'.sign_mul_self, one_mul] at h4
    have h5 : translate (Z k).Slice (ε k * (r + 3)) p = (ε k * (r + 3 - ε' k * p.1), p.2) := by
      refine Prod.ext ?_ rfl
      show p.1 + ε k * (r + 3) = _
      rw [mul_sub, ← mul_assoc (ε k), h.sign_eq, mul_neg, h.sign_mul_self]
      ring
    exact h5 ▸ ⟨h.mem_source_trans (by linarith) (by linarith), h4.symm⟩

/-- **The field at another end** of the part. -/
theorem hasField_of_disjoint {S : SpincStructure T} {S₁ : SpincStructure T₁} {g : L → ℂ}
    (hS : S₁.bundle.IsIso S.bundle j g) {Y : FramedSlice} {a : ℝ} {c : Y.EndOf T₁ a}
    {c' : Y.EndOf T a} (hc : ∀ k, Disjoint c.map.target (e k).map.target)
    (hcc : ∀ p, 0 < a * p.1 → c'.map p = j (c.map p)) {v : (y : Y.Slice) → TangentSpace (𝓡 3) y}
    (hv : S.bundle.HasField c'.map v) : S₁.bundle.HasField c.map v := by
  refine hv.of_isIso hS.symm fun p hp => ?_
  have h1 := (c.mem_source_map p).1 hp
  have h2 : c.map p ∈ j.source := h.source_left ▸ fun h2 => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (latePart_subset h.sign_mul_self h.pos h2)
    exact (hc k).notMem_of_mem_left (c.map.map_source hp) hk
  rw [hcc p h1]
  exact ⟨(c'.mem_source_map p).2 h1, j.map_source h2, (j.left_inv h2).symm⟩

/-- **Restrictions** to both parts. -/
theorem exists_isIso [Finite κ] [T2Space L] [T2Space R] (S : SpincStructure T) :
    ∃ (S₁ : SpincStructure T₁) (S₂ : SpincStructure T₂), (∃ g, S₁.bundle.IsIso S.bundle j g) ∧
      ∃ g, S₂.bundle.IsIso S.bundle j' g := by
  have h' := h.symm
  obtain ⟨S₁, h1⟩ := exists_isIso_of_ends h.sign_mul_self h.disjoint_left h.pos h.source_left
    h.isIdentification_left S
  obtain ⟨S₂, h2⟩ := exists_isIso_of_ends h'.sign_mul_self h'.disjoint_left h.pos h'.source_left
    h'.isIdentification_left S
  exact ⟨S₁, S₂, h1, h2⟩

/-- The restriction to a part is unique. -/
theorem exists_isIso_refl [Finite κ] [T2Space L] {S : SpincStructure T} {S₁ S₂ : SpincStructure T₁}
    (h₁ : ∃ g, S₁.bundle.IsIso S.bundle j g) (h₂ : ∃ g, S₂.bundle.IsIso S.bundle j g) :
    ∃ g, S₁.bundle.IsIso S₂.bundle (.refl L) g := by
  obtain ⟨⟨g, hg⟩, g', hg'⟩ := h₁, h₂
  exact exists_isIso_refl_of_ends h.sign_mul_self h.disjoint_left h.pos h.source_left hg hg'

end HasNecks

end Necks

namespace Bordism

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
  {Y'' : Fin n → FramedSlice} {K : FramedSlice} {N : ∀ i, (Y i).FloerData}
  {N' : ∀ i, (Y' i).FloerData} {N'' : ∀ i, (Y'' i).FloerData} {D D' : K.FloerData}

section Composite

variable {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}
  (h : X.IsComposite L R j j')
include h

/-- The necks of a composite. -/
theorem IsComposite.exists_hasNecks : ∃ r, HasNecks L.outgoing R.incoming X.frame j j' r :=
  h.toIsOverlap.exists_hasNecks

/-- **Spin-c structures are restricted** to the parts of a composite. -/
theorem IsComposite.exists_isIso (S : SpincStructure X.frame) : ∃ (S₁ : SpincStructure L.frame)
    (S₂ : SpincStructure R.frame), (∃ g, S₁.bundle.IsIso S.bundle j g) ∧
      ∃ g, S₂.bundle.IsIso S.bundle j' g :=
  h.exists_hasNecks.choose_spec.exists_isIso S

/-- A structure on a composite with known fields on the necks is that of structures with data at the
ends. -/
theorem IsComposite.exists_isComposedOf (S : X.Structure N N'')
    (hS : ∀ k, S.bundle.HasField ((L.outgoing k).map.trans j) (N' k).field) :
    ∃ (S₁ : L.Structure N N') (S₂ : R.Structure N' N''), S.IsComposedOf S₁ S₂ j j' := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨S₁, S₂, ⟨g, hg⟩, g', hg'⟩ := hr.exists_isIso S.toSpincStructure
  refine ⟨⟨S₁, fun i => hr.hasField_of_disjoint hg (fun k => L.isEndSystem.disjoint (i := .inl i)
    (j := .inr k) (by simp)) (fun p hp => h.incoming i p (by linarith)) (S.incoming i),
      fun k => hr.hasField_left hg (hS k)⟩, ⟨S₂, fun k => hr.symm.hasField_left hg'
        (hr.hasField_right (hS k)), fun i => hr.symm.hasField_of_disjoint hg' (fun k =>
          R.isEndSystem.disjoint (i := .inr i) (j := .inl k) (by simp)) (fun p hp =>
            h.outgoing i p (by linarith)) (S.outgoing i)⟩, ⟨g, hg⟩, g', hg'⟩

/-- The restrictions are unique. -/
theorem IsComposite.isEquiv {S : X.Structure N N''} {S₁ T₁ : L.Structure N N'}
    {S₂ T₂ : R.Structure N' N''} (hS : S.IsComposedOf S₁ S₂ j j')
    (hT : S.IsComposedOf T₁ T₂ j j') : S₁.IsEquiv T₁ ∧ S₂.IsEquiv T₂ := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  exact ⟨hr.exists_isIso_refl hS.1 hT.1, hr.symm.exists_isIso_refl hS.2 hT.2⟩

end Composite

section Closure

variable {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
  {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K}
  {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}
  (h : X.IsClosure L R j j')
include h

/-- The ends which are joined in a closure. -/
theorem IsClosure.isOverlap : IsOverlap
    (fun b => (Bool.rec (L.incoming 0) (L.outgoing 0) b :
      K.EndOf L.frame (bif b then 1 else -1)).toEnd (by cases b <;> norm_num))
    (fun b => (Bool.rec (R.outgoing 0) (R.incoming 0) b :
      K.EndOf R.frame (bif b then -1 else 1)).toEnd (by cases b <;> norm_num))
    (fun _ => .refl K.Slice) X.frame j j' :=
  isOverlap_toEnd h.toIsOverlap _ _ (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> rfl)

/-- The necks of a closure. -/
theorem IsClosure.exists_hasNecks : ∃ r, HasNecks (Z := fun _ : Bool => K)
    (ε := fun b => bif b then 1 else -1) (ε' := fun b => bif b then -1 else 1)
    (Bool.rec (L.incoming 0) (L.outgoing 0)) (Bool.rec (R.outgoing 0) (R.incoming 0)) X.frame j j'
      r :=
  h.isOverlap.exists_hasNecks

/-- **Spin-c structures are restricted** to the parts of a closure. -/
theorem IsClosure.exists_isIso (S : SpincStructure X.frame) : ∃ (S₁ : SpincStructure L.frame)
    (S₂ : SpincStructure R.frame), (∃ g, S₁.bundle.IsIso S.bundle j g) ∧
      ∃ g, S₂.bundle.IsIso S.bundle j' g :=
  h.exists_hasNecks.choose_spec.exists_isIso S

/-- The field of a structure at an incoming end is that of its restriction. -/
theorem IsClosure.hasField_incoming {S : SpincStructure X.frame} {S₁ : SpincStructure L.frame} {g}
    (hg : S₁.bundle.IsIso S.bundle j g) (i : Fin l) {v : (y : (Y i).Slice) → TangentSpace (𝓡 3) y}
    (hv : S.bundle.HasField (X.incoming i).map v) :
    S₁.bundle.HasField (Y := Y i) (L.incoming i.succ).map v := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  refine hr.hasField_of_disjoint hg (c := L.incoming i.succ) (c' := X.incoming i) ?_
    (fun p hp => h.incoming i p (by linarith)) hv
  rintro (_ | _)
  exacts [L.isEndSystem.disjoint (i := .inl i.succ) (j := .inl 0) (by simp),
    L.isEndSystem.disjoint (i := .inl i.succ) (j := .inr 0) (by simp)]

/-- A structure on a closure with known fields on the necks is that of structures with data at the
ends. -/
theorem IsClosure.exists_isComposedOf (S : X.Structure N N')
    (h₁ : S.bundle.HasField ((L.outgoing 0).map.trans j) D'.field)
    (h₂ : S.bundle.HasField ((L.incoming 0).map.trans j) D.field) :
    ∃ (S₁ : L.Structure (consData D N) (consData D' N'))
      (S₂ : R.Structure (fun _ => D') fun _ => D), S.IsComposedOf S₁ S₂ j j' := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨S₁, S₂, ⟨g, hg⟩, g', hg'⟩ := hr.exists_isIso S.toSpincStructure
  have h4 (i : Fin m) : S₁.bundle.HasField (Y := Y' i) (L.outgoing i.succ).map (N' i).field := by
    refine hr.hasField_of_disjoint hg (c := L.outgoing i.succ) (c' := X.outgoing i) ?_
      (fun p hp => h.outgoing i p (by linarith)) (S.outgoing i)
    rintro (_ | _)
    exacts [L.isEndSystem.disjoint (i := .inr i.succ) (j := .inl 0) (by simp),
      L.isEndSystem.disjoint (i := .inr i.succ) (j := .inr 0) (by simp)]
  exact ⟨⟨S₁, Fin.cases (hr.hasField_left hg (k := false) h₂) fun i =>
      h.hasField_incoming hg i (S.incoming i),
    Fin.cases (hr.hasField_left hg (k := true) h₁) h4⟩,
    ⟨S₂, Fin.forall_fin_one.2 (hr.symm.hasField_left hg' (k := true)
      (hr.hasField_right (k := true) h₁)), Fin.forall_fin_one.2 (hr.symm.hasField_left hg'
        (k := false) (hr.hasField_right (k := false) h₂))⟩, ⟨g, hg⟩, g', hg'⟩

/-- The same if the fields at the ends which are joined are known for all structures on `L`. -/
theorem IsClosure.exists_isComposedOf_of_forall {P : K.FloerData → Prop}
    (hL : ∀ S : SpincStructure L.frame,
      (∀ i, S.bundle.HasField (Y := Y i) (L.incoming i.succ).map (N i).field) →
      ∀ v, S.bundle.HasField (Y := K) (L.outgoing 0).map v ∨
          S.bundle.HasField (Y := K) (L.incoming 0).map v →
        ∃ D, SmoothEulerStructure.Homologous (𝓡 3) v D.field ∧ P D) (S : X.Structure N N') :
    ∃ D D', P D ∧ P D' ∧ ∃ (S₁ : L.Structure (consData D N) (consData D' N'))
      (S₂ : R.Structure (fun _ => D') fun _ => D), S.IsComposedOf S₁ S₂ j j' := by
  obtain ⟨S₁, -, ⟨g, hg⟩, -⟩ := h.exists_isIso S.toSpincStructure
  have hneck {ε : ℝ} (e : K.EndOf L.frame ε)
      (he : ∀ v, S₁.bundle.HasField e.map v → S₁.bundle.HasField (Y := K) (L.outgoing 0).map v ∨
        S₁.bundle.HasField (Y := K) (L.incoming 0).map v) :
      ∃ D, S.bundle.HasField (e.map.trans j) D.field ∧ P D := by
    obtain ⟨O, hO, hOs⟩ := e.exists_source_eq
    obtain ⟨v, hv⟩ := S₁.bundle.exists_hasField hO hOs
      (S₁.isIdentification_frame e.isIdentification)
    obtain ⟨D, hD, hP⟩ := hL S₁ (fun i => h.hasField_incoming hg i (S.incoming i)) v (he v hv)
    exact ⟨D, (hv.of_homologous D.contMDiff_field D.field_ne_zero hD).of_isIso hg fun p hp =>
      ⟨hp.1, hp.2, rfl⟩, hP⟩
  obtain ⟨D', h₁, hD'⟩ := hneck (L.outgoing 0) fun _ => .inl
  obtain ⟨D, h₂, hD⟩ := hneck (L.incoming 0) fun _ => .inr
  exact ⟨D, D', hD, hD', h.exists_isComposedOf S h₁ h₂⟩

/-- The restrictions are unique. -/
theorem IsClosure.isEquiv {S : X.Structure N N'}
    {S₁ T₁ : L.Structure (consData D N) (consData D N')}
    {S₂ T₂ : R.Structure (fun _ => D) fun _ => D} (hS : S.IsComposedOf S₁ S₂ j j')
    (hT : S.IsComposedOf T₁ T₂ j j') : S₁.IsEquiv T₁ ∧ S₂.IsEquiv T₂ := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  exact ⟨hr.exists_isIso_refl hS.1 hT.1, hr.symm.exists_isIso_refl hS.2 hT.2⟩

/-- If two ends are joined by a cylinder, the fields on both necks agree. -/
theorem IsClosure.hasField {c} (hR : R.IsCylinder c) {S : SpincStructure X.frame}
    {v : (y : K.Slice) → TangentSpace (𝓡 3) y}
    (hv : S.bundle.HasField (Y := K) ((L.outgoing 0).map.trans j) v) :
    S.bundle.HasField (Y := K) ((L.incoming 0).map.trans j) v := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨S₁, S₂, ⟨g, hg⟩, g', hg'⟩ := hr.exists_isIso S
  have h1 : S₂.bundle.HasField (R.incoming 0).map v :=
    hr.symm.hasField_left hg' (k := true) (hr.hasField_right (k := true) hv)
  have h2 : S.bundle.HasField ((R.outgoing 0).map.trans j') v :=
    (hR.hasField_outgoing (hR.hasField_of_incoming h1)).of_isIso hg' fun p hp =>
      ⟨hp.1, hp.2, rfl⟩
  exact hr.symm.hasField_right (k := false) h2

end Closure

end Bordism

end FurtherProofs.MonopoleKnot
