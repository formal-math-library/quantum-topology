/-
Parts of four-orbifolds with their whole ends, and how they are cut along necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.NeckLevel
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks

/-!
# Parts which are cut again

A bordism which is a part of a four-orbifold is determined by its ends far out.  If the part is cut
again, then the new necks must not meet the ends, so these are given from the time zero on.

## Main definition

* `FurtherProofs.Orbifold.Bordism.IsExactPart X F U e e' m m' a R`: a part with its whole ends.

## Main results

* `FurtherProofs.Orbifold.IsMarkedCut.exists_isExactPart`: the second part of a four-orbifold
  which is cut along necks.
* `FurtherProofs.Orbifold.Bordism.IsExactPart.exists_isComposite`: **a part which is cut along
  necks** is a composite.
* `FurtherProofs.Orbifold.Bordism.IsExactPart.exists_isComposite_of_level`: the same for one neck
  at a level of a function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut earlyEnd isCut_of_level lateEnd)
open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Only the ends and the marks far out matter. -/
theorem Bordism.IsPart.of_eqOn {X : Bordism N N'} {U e e' m m' a R}
    (h : X.IsPart F U e e' m m' a R) {g : ∀ i, ℝ × (datum (N i)).Slice → M}
    {g' : ∀ k, ℝ × (datum (N' k)).Slice → M}
    {l : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {l' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hg : ∀ i, ∀ p : ℝ × (datum (N i)).Slice, p.1 < -1 → e i p = g i p)
    (hg' : ∀ k, ∀ p : ℝ × (datum (N' k)).Slice, 1 < p.1 → e' k p = g' k p)
    (hl : ∀ i, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (m i) (l i) {p | p.1 < -1})
    (hl' : ∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (m' k) (l' k) {p | 1 < p.1}) :
    X.IsPart F U g g' l l' a R where
  __ := h
  incoming i p hp := (h.incoming i p hp).trans (hg i p hp)
  outgoing k p hp := (h.outgoing k p hp).trans (hg' k p hp)
  eqOn_incoming i z hz hp := (h.eqOn_incoming i z hz hp).trans (hl i z hz hp)
  eqOn_outgoing k z hz hp := (h.eqOn_outgoing k z hz hp).trans (hl' k z hz hp)

/-- The four-orbifold may be replaced by another one which contains the piece of a cylinder. -/
theorem IsMark.trans {K : 𝒮} {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M}
    {m : ℝ × (datum K).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsMark F K c m) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M']
    [OrbifoldSpace I' M'] {T' : MetricFrame I' M' 4} {F' : QuaternionBundle T'}
    {b : OpenPartialHomeomorph M M'} {S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hb : T.IsPositive T' b)
    (hS : ∀ x p q, S x (p * q) = S x p * S x q) (hF : F.IsCovered F'.toMetricBundle b S) :
    IsMark F' K (c.trans b) fun p => (m p).trans (S (c p)) :=
  ⟨h.isPositive.trans hb, fun x p q => by simp [h.map_mul, hS], h.isCovered.trans hF⟩

end

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}

/-- A bordism is a four-orbifold with ends. -/
theorem Bordism.isMarkedSpace (X : Bordism N N') : IsMarkedSpace X.bundle X.incoming X.outgoing
    (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ _ => .refl ℝ ℍ[ℝ] where
  hasIndexStep := X.hasIndexStep
  source_incoming := X.source_incoming
  source_outgoing := X.source_outgoing
  isMark_incoming i := ⟨(X.agreesAlong_incoming i).isPositive, fun _ _ _ => rfl,
    (X.agreesAlong_incoming i).isCovered⟩
  isMark_outgoing k := ⟨(X.agreesAlong_outgoing k).isPositive, fun _ _ _ => rfl,
    (X.agreesAlong_outgoing k).isCovered⟩
  isClosed_incoming := X.isClosed_incoming
  isClosed_outgoing := X.isClosed_outgoing
  disjoint := X.disjoint
  isCompact := X.isCompact
  exists_mem_target := X.exists_mem_target

/-- The bordism `X` is the part `U` of a four-orbifold, and its ends are `e` and `e'` from the time
zero on. -/
structure Bordism.IsExactPart (X : Bordism N N') (F : QuaternionBundle T) (U : Set M)
    (e : ∀ i, ℝ × (datum (N i)).Slice → M) (e' : ∀ k, ℝ × (datum (N' k)).Slice → M)
    (m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a : OpenPartialHomeomorph X.Space M)
    (R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop extends X.IsPart F U e e' m m' a R where
  apply_incoming (i : ι) (p : ℝ × (datum (N i)).Slice) : p.1 < 0 → a (X.incoming i p) = e i p
  apply_outgoing (k : κ) (p : ℝ × (datum (N' k)).Slice) : 0 < p.1 → a (X.outgoing k p) = e' k p

/-- The ends may be numbered in another way. -/
theorem Bordism.IsExactPart.exists_reindex {X : Bordism N N'} {U e e' m m' a R}
    (h : X.IsExactPart F U e e' m m' a R) {ι' κ' : Type} {P : ι' → 𝒮} {P' : κ' → 𝒮} {g g' l l'}
    (f : ι' ≃ ι) (f' : κ' ≃ κ) (hP : ∀ i, P i = N (f i)) (hP' : ∀ k, P' k = N' (f' k))
    (hg : ∀ i, HEq (g i) (e (f i))) (hg' : ∀ k, HEq (g' k) (e' (f' k)))
    (hl : ∀ i, HEq (l i) (m (f i))) (hl' : ∀ k, HEq (l' k) (m' (f' k))) :
    ∃ (Y : Bordism P P') (b : _) (S : _), Y.IsExactPart F U g g' l l' b S := by
  obtain rfl : P = fun i => N (f i) := funext hP
  obtain rfl : P' = fun k => N' (f' k) := funext hP'
  obtain rfl : g = fun i => e (f i) := funext fun i => eq_of_heq (hg i)
  obtain rfl : g' = fun k => e' (f' k) := funext fun k => eq_of_heq (hg' k)
  obtain rfl : l = fun i => m (f i) := funext fun i => eq_of_heq (hl i)
  obtain rfl : l' = fun k => m' (f' k) := funext fun k => eq_of_heq (hl' k)
  exact ⟨X.reindex f f', a, R, h.toIsPart.reindex f f', fun i => h.apply_incoming (f i),
    fun k => h.apply_outgoing (f' k)⟩

variable {ι₁ ι₂ κ₁ κ₂ η : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
  {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮} {K : η → 𝒮}

/-- **The second part** of a four-orbifold which is cut along necks. -/
theorem IsMarkedCut.exists_isExactPart [T2Space M]
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M} {m m'}
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M} {n} {U V : Set M}
    (h : IsMarkedCut F e e' m m' c n U V) :
    ∃ (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)) (a : _) (S : _), R.IsExactPart F V
      (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
      (Sum.rec (fun k => e' (.inr k)) fun k => k.elim)
      (Sum.rec (fun i => m (.inr i)) fun k p => n k ((1 - p.1)⁻¹, p.2))
      (Sum.rec (fun k => m' (.inr k)) fun k => k.elim) a S := by
  obtain ⟨F₁, S, hSm, hS, h₁, h₁', h₂, hin, hout, -, hearly⟩ := h.exists_agreesAlong
  obtain ⟨R, a, hR⟩ := (h.isFragment_right h₁ h₁' h₂).exists_isEmbedded h.hasIndexStep
    h.nonempty_right
  refine ⟨R, a, _, hR.isPart (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive hSm hS
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun i => hin (.inr i)) hearly) (Sum.rec (fun k => hout (.inr k)) fun k => k.elim),
    ?_, ?_⟩
  · rintro (i | k) p hp
    exacts [hR.incoming (.inl i) p hp, hR.incoming (.inr k) p hp]
  · rintro (k | k) p hp
    exacts [hR.outgoing (.inl k) p hp, k.elim]

/-- **A part of a four-orbifold which is cut along necks** is a composite. -/
theorem Bordism.IsExactPart.exists_isComposite
    {Q : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {O e e' m m' a S}
    (h : Q.IsExactPart F O e e' m m' a S)
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M}
    {n : ∀ k, ℝ × (datum (K k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hc : ∀ k, IsMark F (K k) (c k) (n k))
    (hcO : ∀ k, (c k).target ⊆ O) (hd : Pairwise (onFun Disjoint fun k => (c k).target))
    (hce : ∀ k i, ∀ p : ℝ × (datum (Sum.elim N₁ N₂ i)).Slice, p.1 < 0 → e i p ∉ (c k).target)
    (hce' : ∀ k i, ∀ p : ℝ × (datum (Sum.elim N₁' N₂' i)).Slice, 0 < p.1 → e' i p ∉ (c k).target)
    {A B : Set M} (hAB : IsCut c
      (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) M) A B)
    (hA : (O ∩ A).Nonempty) (hB : (O ∩ B).Nonempty)
    (h₁ : ∀ i, ∀ p : ℝ × (datum (N₁ i)).Slice, p.1 < 0 → e (.inl i) p ∈ A)
    (h₂ : ∀ i, ∀ p : ℝ × (datum (N₂ i)).Slice, p.1 < 0 → e (.inr i) p ∈ B)
    (h₁' : ∀ k, ∀ p : ℝ × (datum (N₁' k)).Slice, 0 < p.1 → e' (.inl k) p ∈ A)
    (h₂' : ∀ k, ∀ p : ℝ × (datum (N₂' k)).Slice, 0 < p.1 → e' (.inr k) p ∈ B) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)) (left : _) (right : _) (b : _) (b' : _)
      (a : _) (a₁ : _) (a₂ : _) (S : _) (S₁ : _) (S₂ : _), X.IsComposite L R left right b b' ∧
      X.IsPart F O e e' m m' a S ∧
      L.IsPart F (O ∩ A) (Sum.rec (fun i => e (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k))
        (Sum.rec (fun i => m (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => m' (.inl k)) fun k p => n k (-(1 + p.1)⁻¹, p.2)) a₁ S₁ ∧
      R.IsPart F (O ∩ B) (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
        (Sum.rec (fun k => e' (.inr k)) fun k => k.elim)
        (Sum.rec (fun i => m (.inr i)) fun k p => n k ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun k => m' (.inr k)) fun k => k.elim) a₂ S₂ := by
  have hau (x : Q.Space) : x ∈ a.source := h.source_eq.ge trivial
  have haO (x : Q.Space) : a x ∈ O := h.target_eq ▸ a.map_source (hau x)
  have hr {x : M} (hx : x ∈ O) : a (a.symm x) = x := a.right_inv (h.target_eq ▸ hx)
  have hcon : Continuous a := by
    have := a.continuousOn
    rwa [h.source_eq, continuousOn_univ] at this
  have hcs (k : η) : ((c k).trans a.symm).source = Ioo (-1) 1 ×ˢ univ := by
    rw [OpenPartialHomeomorph.trans_source, ← hAB.source_eq k]
    exact inter_eq_left.2 fun p hp => h.target_eq.ge (hcO k ((c k).map_source hp))
  have hcp (k : η) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : (datum (K k)).Slice) : c k (t, y) ∈ O :=
    hcO k ((c k).map_source ((hAB.source_eq k).ge ⟨ht, trivial⟩))
  have hS (x : M) (p q : ℍ[ℝ]) : (S (a.symm x)).symm (p * q) =
      (S (a.symm x)).symm p * (S (a.symm x)).symm q :=
    (S (a.symm x)).injective (by simp [h.map_mul])
  have hct (k : η) : ((c k).trans a.symm).target ⊆ a ⁻¹' (c k).target := inter_subset_right
  have htarget {P : 𝒮} {d : OpenPartialHomeomorph (ℝ × (datum P).Slice) Q.Space} {s : Set _}
      (hd : d.source = s) {x : Q.Space} (hx : x ∈ d.target) : ∃ p ∈ s, d p = x :=
    ⟨d.symm x, hd ▸ d.map_target hx, d.right_inv hx⟩
  have hcut : IsMarkedCut Q.bundle Q.incoming Q.outgoing (fun _ _ => .refl ℝ ℍ[ℝ])
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun k => (c k).trans a.symm)
      (fun k p => (n k p).trans (S (a.symm (c k p))).symm) (a ⁻¹' A) (a ⁻¹' B) := {
    toIsMarkedSpace := Q.isMarkedSpace
    isCut := {
      isOpen_left := hAB.isOpen_left.preimage hcon
      isOpen_right := hAB.isOpen_right.preimage hcon
      disjoint := hAB.disjoint.preimage a
      compl_eq := by
        have h1 (k : η) : a ⁻¹' (range fun y => c k (0, y)) =
            range fun y => (c k).trans a.symm (0, y) := by
          ext x
          refine exists_congr fun y => ⟨fun h2 => ?_, fun h2 => ?_⟩
          · exact (congrArg a.symm h2).trans (a.left_inv (hau x))
          · rw [← h2]
            exact (hr (hcp k ⟨neg_lt_zero.2 one_pos, one_pos⟩ y)).symm
        rw [← preimage_union, ← preimage_compl, hAB.compl_eq, preimage_union, preimage_iUnion,
          iUnion_congr h1]
        refine congrArg _ ?_
        rw [iUnion_of_empty, iUnion_of_empty, preimage_empty]
      source_eq := hcs
      source_eq' := fun k => k.elim
      mem_left := fun k t y h0 h1 => by
        show a (a.symm (c k (t, y))) ∈ A
        rw [hr (hcp k ⟨h0, h1.trans one_pos⟩ y)]
        exact hAB.mem_left k t y h0 h1
      mem_right := fun k t y h0 h1 => by
        show a (a.symm (c k (t, y))) ∈ B
        rw [hr (hcp k ⟨(neg_lt_zero.2 one_pos).trans h0, h1⟩ y)]
        exact hAB.mem_right k t y h0 h1
      mem_right' := fun k => k.elim
      mem_left' := fun k => k.elim }
    nonempty_left := by
      obtain ⟨x, hx, hxA⟩ := hA
      exact ⟨a.symm x, by rwa [mem_preimage, hr hx]⟩
    nonempty_right := by
      obtain ⟨x, hx, hxB⟩ := hB
      exact ⟨a.symm x, by rwa [mem_preimage, hr hx]⟩
    isMark := fun k => (hc k).trans h.isPositive.symm hS h.isCovered.symm
    disjoint_neck := by
      have h1 (k i) : Disjoint ((c k).trans a.symm).target (Q.incoming i).target :=
        disjoint_left.2 fun x hx hx' => by
          obtain ⟨p, hp, rfl⟩ := htarget (Q.source_incoming i) hx'
          exact hce k i p hp (h.apply_incoming i p hp ▸ hct k hx)
      have h2 (k i) : Disjoint ((c k).trans a.symm).target (Q.outgoing i).target :=
        disjoint_left.2 fun x hx hx' => by
          obtain ⟨p, hp, rfl⟩ := htarget (Q.source_outgoing i) hx'
          exact hce' k i p hp (h.apply_outgoing i p hp ▸ hct k hx)
      rintro (k | k | k) (l | l | l) hkl
      · exact ((hd fun h3 => hkl (congrArg _ h3)).preimage a).mono (hct k) (hct l)
      · exact h1 k l
      · exact h2 k l
      · exact (h1 l k).symm
      · exact Q.disjoint fun h3 => hkl (congrArg _ h3)
      · exact Q.disjoint fun h3 => hkl (congrArg _ h3)
      · exact (h2 l k).symm
      · exact Q.disjoint fun h3 => hkl (congrArg _ h3)
      · exact Q.disjoint fun h3 => hkl (congrArg _ h3)
    incoming_inl := fun i x hx => by
      obtain ⟨p, hp, rfl⟩ := htarget (Q.source_incoming (.inl i)) hx
      rw [mem_preimage, h.apply_incoming _ p hp]
      exact h₁ i p hp
    incoming_inr := fun i x hx => by
      obtain ⟨p, hp, rfl⟩ := htarget (Q.source_incoming (.inr i)) hx
      rw [mem_preimage, h.apply_incoming _ p hp]
      exact h₂ i p hp
    outgoing_inl := fun k x hx => by
      obtain ⟨p, hp, rfl⟩ := htarget (Q.source_outgoing (.inl k)) hx
      rw [mem_preimage, h.apply_outgoing _ p hp]
      exact h₁' k p hp
    outgoing_inr := fun k x hx => by
      obtain ⟨p, hp, rfl⟩ := htarget (Q.source_outgoing (.inr k)) hx
      rw [mem_preimage, h.apply_outgoing _ p hp]
      exact h₂' k p hp }
  obtain ⟨X, L, R, left, right, b, b', a₀, a₁, a₂, S₀, S₁, S₂, hX, hXp, hLp, hRp⟩ :=
    hcut.exists_isComposite
  have hO : a '' univ = O := by
    rw [← h.source_eq, a.image_source_eq_target, h.target_eq]
  have himage (D : Set M) : a '' (a ⁻¹' D) = O ∩ D := by
    rw [image_preimage_eq_range_inter, ← image_univ, hO]
  have hlt {p : ℝ} (hp : p < -1) : p < 0 := hp.trans (neg_lt_zero.2 one_pos)
  have hgt {p : ℝ} (hp : 1 < p) : 0 < p := one_pos.trans hp
  have hin (i) (p : ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) (hp : p.1 < -1) :=
    h.apply_incoming i p (hlt hp)
  have hout (k) (p : ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) (hp : 1 < p.1) :=
    h.apply_outgoing k p (hgt hp)
  have hlate {t : ℝ} (ht : 1 < t) : -(1 + t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 + t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 + t by linarith)
    constructor <;> linarith
  have hearly {t : ℝ} (ht : t < -1) : (1 - t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 - t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 - t by linarith)
    constructor <;> linarith
  have hi (i) : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans
      (S (Q.incoming i p))) (m i) {p | p.1 < -1} := fun z hz hp =>
    (LinearIsometryEquiv.refl_trans _).trans (h.eqOn_incoming i z hz hp)
  have ho (k) : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans
      (S (Q.outgoing k p))) (m' k) {p | 1 < p.1} := fun z hz hp =>
    (LinearIsometryEquiv.refl_trans _).trans (h.eqOn_outgoing k z hz hp)
  have hS' (f g : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : (f.trans g.symm).trans g = f := by
    rw [← LinearIsometryEquiv.trans_assoc, LinearIsometryEquiv.symm_trans_self,
      LinearIsometryEquiv.trans_refl]
  exact ⟨X, L, R, left, right, b, b', _, _, _, _, _, _, hX,
    (hO ▸ hXp.trans h.isPositive h.map_mul h.isCovered (h.source_eq ▸ subset_rfl)).of_eqOn hin hout
      hi ho,
    (himage A ▸ hLp.trans h.isPositive h.map_mul h.isCovered
      (h.source_eq ▸ subset_univ _)).of_eqOn (Sum.rec (fun i => hin (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => hout (.inl k)) fun k p hp => hr (hcp k (hlate hp) p.2))
        (Sum.rec (fun i => hi (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => ho (.inl k)) fun k z _ _ => hS' _ _),
    (himage B ▸ hRp.trans h.isPositive h.map_mul h.isCovered
      (h.source_eq ▸ subset_univ _)).of_eqOn
        (Sum.rec (fun i => hin (.inr i)) fun k p hp => hr (hcp k (hearly hp) p.2))
        (Sum.rec (fun k => hout (.inr k)) fun k => k.elim)
        (Sum.rec (fun i => hi (.inr i)) fun k z _ _ => hS' _ _)
        (Sum.rec (fun k => ho (.inr k)) fun k => k.elim)⟩

/-- **A part which is cut along one neck**, at a level of a function. -/
theorem Bordism.IsExactPart.exists_isComposite_of_level {K : 𝒮} [Nonempty (datum K).Slice]
    {Q : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {O e e' m m' a S}
    (h : Q.IsExactPart F O e e' m m' a S) {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} {n}
    (hc : IsMark F K c n) (hcs : c.source = Ioo (-1) 1 ×ˢ univ) (hcO : c.target ⊆ O) {φ : M → ℝ}
    (hφ : Continuous φ) {r ε : ℝ} (hε : 0 < ε)
    (hφc : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, φ (c (t, y)) = r + ε * t) (hr : ∀ x, φ x = r → x ∈ c.target)
    (h₁ : ∀ i, ∀ p : ℝ × (datum (N₁ i)).Slice, p.1 < 0 → φ (e (.inl i) p) ≤ r - ε)
    (h₂ : ∀ i, ∀ p : ℝ × (datum (N₂ i)).Slice, p.1 < 0 → r + ε ≤ φ (e (.inr i) p))
    (h₁' : ∀ k, ∀ p : ℝ × (datum (N₁' k)).Slice, 0 < p.1 → φ (e' (.inl k) p) ≤ r - ε)
    (h₂' : ∀ k, ∀ p : ℝ × (datum (N₂' k)).Slice, 0 < p.1 → r + ε ≤ φ (e' (.inr k) p)) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K))
      (R : Bordism (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)) (left : _) (right : _)
      (b : _) (b' : _) (a : _) (a₁ : _) (a₂ : _) (S : _) (S₁ : _) (S₂ : _),
      X.IsComposite L R left right b b' ∧ X.IsPart F O e e' m m' a S ∧
      L.IsPart F (O ∩ {x | φ x < r}) (Sum.rec (fun i => e (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => e' (.inl k)) fun _ => lateEnd c)
        (Sum.rec (fun i => m (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => m' (.inl k)) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a₁ S₁ ∧
      R.IsPart F (O ∩ {x | r < φ x}) (Sum.rec (fun i => e (.inr i)) fun _ => earlyEnd c)
        (Sum.rec (fun k => e' (.inr k)) fun k => k.elim)
        (Sum.rec (fun i => m (.inr i)) fun _ p => n ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun k => m' (.inr k)) fun k => k.elim) a₂ S₂ := by
  have hcut := isCut_of_level (c := fun _ : Unit => c)
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) M)
    (fun _ => hcs) hφ hε (fun _ => hφc) fun x hx => ⟨(), hr x hx⟩
  have hlevel {x : M} (hx : x ∈ c.target) : φ x ∈ Ioo (r - ε) (r + ε) := by
    have h1 := hcs.le (c.map_target hx)
    have h2 := hφc _ h1.1 (c.symm x).2
    rw [show ((c.symm x).1, (c.symm x).2) = c.symm x from rfl, c.right_inv hx] at h2
    rw [h2]
    constructor <;> nlinarith [h1.1.1, h1.1.2]
  have hmem {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y) : c (t, y) ∈ O :=
    hcO (c.map_source (hcs.ge ⟨ht, trivial⟩))
  let y : (datum K).Slice := Classical.arbitrary _
  have h0 : r - ε < r := sub_lt_self r hε
  have h0' : r < r + ε := lt_add_of_pos_right r hε
  exact h.exists_isComposite (K := fun _ : Unit => K) (fun _ => hc) (fun _ => hcO)
    Subsingleton.pairwise
    (fun _ => Sum.rec (fun i p hp hx => (h₁ i p hp).not_gt (hlevel hx).1)
      fun i p hp hx => (h₂ i p hp).not_gt (hlevel hx).2)
    (fun _ => Sum.rec (fun k p hp hx => (h₁' k p hp).not_gt (hlevel hx).1)
      fun k p hp hx => (h₂' k p hp).not_gt (hlevel hx).2) hcut
    ⟨c (-1 / 2, y), hmem (by norm_num) y, hcut.mem_left () _ y (by norm_num) (by norm_num)⟩
    ⟨c (1 / 2, y), hmem (by norm_num) y, hcut.mem_right () _ y (by norm_num) (by norm_num)⟩
    (fun i p hp => (h₁ i p hp).trans_lt h0) (fun i p hp => h0'.trans_le (h₂ i p hp))
    (fun k p hp => (h₁' k p hp).trans_lt h0) fun k p hp => h0'.trans_le (h₂' k p hp)

end FurtherProofs.Orbifold
