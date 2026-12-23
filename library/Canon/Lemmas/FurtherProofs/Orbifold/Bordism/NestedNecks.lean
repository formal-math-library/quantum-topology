/-
Parities of bordisms which are cut along two necks, one inside of the other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Embedded
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExactPart
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parity
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Reindex

/-!
# Two necks, one inside of the other

A bordism is cut along a neck and along another neck inside of it.  The parities of the three parts
add up to that of the bordism.

## Main definition

* `FurtherProofs.Orbifold.IsLevelNeck`: a neck on which a function is the time.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsPart.hasParity`: a part of a four-orbifold has one parity.
* `FurtherProofs.Orbifold.Bordism.exists_nested`: the three parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut earlyEnd isCut_of_level lateEnd)
open OrbifoldSpace SliceType

section

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- The neck `c` is a piece of the cylinder over the slice `K`, and the function `φ` is the time on
it.  The other points of the four-orbifold lie on its two sides. -/
structure IsLevelNeck (F : QuaternionBundle T) (K : 𝒮)
    (c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M)
    (m : ℝ × (datum K).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (φ : M → ℝ) : Prop extends IsMark F K c m where
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  continuous : Continuous φ
  apply_neck (t : ℝ) (y : (datum K).Slice) : t ∈ Ioo (-1) 1 → φ (c (t, y)) = t
  mem_target (x : M) : φ x ∈ Ioo (-1) 1 → x ∈ c.target

/-- The times on the neck. -/
theorem IsLevelNeck.mem_Ioo {F : QuaternionBundle T} {K : 𝒮}
    {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} {m φ} (h : IsLevelNeck F K c m φ) {x : M}
    (hx : x ∈ c.target) : φ x ∈ Ioo (-1) 1 := by
  have h1 := (h.source_eq.le (c.map_target hx)).1
  have h2 := h.apply_neck _ (c.symm x).2 h1
  rw [Prod.mk.eta, c.right_inv hx] at h2
  exact h2 ▸ h1

end

/-- A bordism is cut along a neck off its ends. -/
theorem IsLevelNeck.isMarkedCut {N N' J : FloerSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
    {c : OpenPartialHomeomorph (ℝ × J.Space) X.Space} {n φ} (h : IsLevelNeck X.bundle J c n φ)
    (hin : ∀ p, p.1 < 0 → 1 ≤ φ (X.incoming () p))
    (hout : ∀ p, 0 < p.1 → 1 ≤ φ (X.outgoing () p)) :
    IsMarkedCut X.bundle (N₁ := noSlice) (N₂ := fun _ : Unit => N) (N₁' := noSlice)
      (N₂' := fun _ : Unit => N') (K := fun _ : Unit => J)
      (Sum.rec (fun k => k.elim) fun _ => X.incoming ())
      (Sum.rec (fun k => k.elim) fun _ => X.outgoing ())
      (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ])
      (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ => c) (fun _ => n)
      {x | φ x < 0} {x | 0 < φ x} := by
  have hM : IsMarkedSpace X.bundle
      (N := Sum.elim noSlice fun _ : Unit => N) (N' := Sum.elim noSlice fun _ : Unit => N')
      (Sum.rec (fun k => k.elim) fun _ => X.incoming ())
      (Sum.rec (fun k => k.elim) fun _ => X.outgoing ())
      (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ])
      (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ]) :=
    .of_reindex (.emptySum Empty Unit) (.emptySum Empty Unit) X.isMarkedSpace
  have hend {P : FloerSlice} {e : OpenPartialHomeomorph (ℝ × P.Space) X.Space} {s : Set ℝ}
      (he : e.source = {p | p.1 ∈ s}) (h1 : ∀ p, p.1 ∈ s → 1 ≤ φ (e p)) :
      e.target ⊆ {x | 0 < φ x} \ c.target := fun x hx => by
    have h2 := h1 _ (he.le (e.map_target hx))
    rw [e.right_inv hx] at h2
    exact ⟨one_pos.trans_le h2, fun h3 => (h.mem_Ioo h3).2.not_ge h2⟩
  have : Nonempty (datum J).Slice := inferInstanceAs (Nonempty J.Space)
  exact hM.isMarkedCut (K := J) h.toIsMark (isCut_of_level (c := fun _ : Unit => c)
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : FloerSlice)).Slice) _)
    (fun _ => h.source_eq) h.continuous (r := 0) (ε := 1) one_pos
    (fun _ t ht y => (h.apply_neck t y ht).trans (by ring))
    fun x hx => ⟨(), h.mem_target x (by rw [hx]; norm_num)⟩) (fun k => k.elim)
    (fun _ => hend (s := Iio 0) (X.source_incoming ()) hin) (fun k => k.elim)
    fun _ => hend (s := Ioi 0) (X.source_outgoing ()) hout

namespace Bordism

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {c : ZMod 2}

/-- The parity does not depend on the numbering of the ends. -/
theorem HasParity.reindex {X : Bordism N N'} (hX : X.HasParity c) (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    (X.reindex e e').HasParity c := by
  intro m Λ _ _ _ P hP
  obtain ⟨W, hW, h1, h2⟩ := m.exists_isReindexed
  have h3 := hX { m with ends := W, exists_incoming := h1, exists_outgoing := h2 }
    (hW.isCylindrical hP)
  refine h3.of_withLimits fun x => ?_
  obtain ⟨y, hy⟩ : ∃ y : ∀ i, (N i).Generator, ∀ i, y (e i) = x (.inl i) :=
    ⟨_, e.piCongrLeft_apply_apply (fun i => (N i).Generator) fun i => x (.inl i)⟩
  obtain ⟨y', hy'⟩ : ∃ y : ∀ k, (N' k).Generator, ∀ k, y (e' k) = x (.inr k) :=
    ⟨_, e'.piCongrLeft_apply_apply (fun k => (N' k).Generator) fun k => x (.inr k)⟩
  refine ⟨limits y y', (hW.withLimits_eq (heq_sumCongr_symm (fun i => heq_of_eq (hy i).symm)
    fun k => heq_of_eq (hy' k).symm)).superset, congrArg (c + ·) ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Fintype.sum_equiv e _ _ fun i => congrArg (N (e i)).degree (hy i).symm)
    (Fintype.sum_equiv e' _ _ fun k => congrArg (N' (e' k)).degree (hy' k).symm)

/-- A part of a four-orbifold has one parity, for all numberings of its ends. -/
theorem IsPart.hasParity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {X : Bordism N N'} {U e e' m m' a S} (h : X.IsPart F U e e' m m' a S) {P : ι' → FloerSlice}
    {P' : κ' → FloerSlice} {Y : Bordism P P'} {g g' l l' b S'} (h' : Y.IsPart F U g g' l l' b S')
    (f : ι' ≃ ι) (f' : κ' ≃ κ) (hP : ∀ i, P i = N (f i)) (hP' : ∀ k, P' k = N' (f' k))
    (hg : ∀ i, HEq (g i) (e (f i))) (hg' : ∀ k, HEq (g' k) (e' (f' k)))
    (hl : ∀ i, HEq (l i) (m (f i))) (hl' : ∀ k, HEq (l' k) (m' (f' k))) (hX : X.HasParity c) :
    Y.HasParity c := by
  obtain rfl : P = fun i => N (f i) := funext hP
  obtain rfl : P' = fun k => N' (f' k) := funext hP'
  obtain rfl : g = fun i => e (f i) := funext fun i => eq_of_heq (hg i)
  obtain rfl : g' = fun k => e' (f' k) := funext fun k => eq_of_heq (hg' k)
  obtain rfl : l = fun i => m (f i) := funext fun i => eq_of_heq (hl i)
  obtain rfl : l' = fun k => m' (f' k) := funext fun k => eq_of_heq (hl' k)
  exact ((h.reindex f f').isIsomorphism h').choose_spec.hasParity (hX.reindex f f')

/-- **Two necks**, one inside of the other. -/
theorem exists_nested {N N' J K : FloerSlice} [Nonempty J.Generator] [Nonempty K.Generator]
    (X : Bordism (fun _ : Unit => N) fun _ : Unit => N')
    {c : OpenPartialHomeomorph (ℝ × J.Space) X.Space} {n φ} (h : IsLevelNeck X.bundle J c n φ)
    {d : OpenPartialHomeomorph (ℝ × K.Space) X.Space} {l ψ} (h' : IsLevelNeck X.bundle K d l ψ)
    (hφψ : ∀ x, φ x < 1 → ψ x ≤ -1) (hin : ∀ p, p.1 < 0 → 1 ≤ ψ (X.incoming () p))
    (hout : ∀ p, 0 < p.1 → 1 ≤ ψ (X.outgoing () p)) :
    ∃ (A : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J))
      (B : Bordism (Sum.elim (fun _ : Unit => J) noSlice) (Sum.elim noSlice fun _ : Unit => K))
      (R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => K)
        (Sum.elim (fun _ : Unit => N') noSlice))
      (a : _) (b : _) (a' : _) (S : _) (S' : _) (S'' : _),
      A.IsPart X.bundle {x | φ x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ => lateEnd c) (Sum.rec (fun k => k.elim) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S ∧
      B.IsPart X.bundle ({x | 0 < φ x} ∩ {x | ψ x < 0})
        (Sum.rec (fun _ => earlyEnd c) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ => lateEnd d)
        (Sum.rec (fun _ p => n ((1 - p.1)⁻¹, p.2)) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ p => l (-(1 + p.1)⁻¹, p.2)) b S' ∧
      R.IsPart X.bundle {x | 0 < ψ x} (Sum.rec (fun _ => X.incoming ()) fun _ => earlyEnd d)
        (Sum.rec (fun _ => X.outgoing ()) fun k => k.elim)
        (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => l ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a' S'' ∧
      ∀ ⦃p q r⦄, A.HasParity p → B.HasParity q → R.HasParity r → X.HasParity (p + q + r) := by
  have hφ (x) (hx : -1 < ψ x) : 1 ≤ φ x := not_lt.1 fun h1 => (hφψ x h1).not_gt hx
  have : Nonempty (datum J).Slice := inferInstanceAs (Nonempty J.Space)
  have : Nonempty (datum K).Slice := inferInstanceAs (Nonempty K.Space)
  have hcut := h.isMarkedCut (fun p hp => hφ _ (by linarith [hin p hp]))
    fun p hp => hφ _ (by linarith [hout p hp])
  obtain ⟨X₁, A, R₁, left, right, _, _, _, a₁, a₂, _, S₁, S₂, hX₁, hX₁p, hA, hR₁⟩ :=
    hcut.exists_isComposite
  obtain ⟨W, _, _, hW⟩ := hcut.exists_isExactPart
  obtain ⟨W', _, _, hW'⟩ := hW.exists_reindex (P := Sum.elim (fun _ : Unit => J) fun _ : Unit => N)
    (P' := Sum.elim noSlice fun _ : Unit => N') (.sumComm _ _) (.sumComm _ _)
    (g := Sum.rec (fun _ => earlyEnd c) fun _ => X.incoming ())
    (g' := Sum.rec (fun k => k.elim) fun _ => X.outgoing ())
    (l := Sum.rec (fun _ p => n ((1 - p.1)⁻¹, p.2)) fun _ _ => .refl ℝ ℍ[ℝ])
    (l' := Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ])
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
  have hearly {t : ℝ} (ht : t < 0) : (1 - t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 - t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 - t by linarith)
    constructor <;> linarith
  obtain ⟨X₂, B, R, _, _, _, _, _, b, a', _, S', S'', hX₂, hX₂p, hB, hR⟩ :=
    hW'.exists_isComposite_of_level h'.toIsMark h'.source_eq (φ := ψ) (r := 0) (ε := 1)
      (fun x hx => one_pos.trans_le (hφ x (h'.mem_Ioo hx).1)) h'.continuous one_pos
      (fun t ht y => (h'.apply_neck t y ht).trans (by ring))
      (fun x hx => h'.mem_target x (by rw [hx]; norm_num))
      (fun _ p hp => (hφψ _ ((h.apply_neck _ p.2 (hearly hp)).trans_lt
        (hearly hp).2)).trans_eq (zero_sub 1).symm)
      (fun _ p hp => (zero_add 1).trans_le (hin p hp)) (fun k => k.elim)
      fun _ p hp => (zero_add 1).trans_le (hout p hp)
  have hU : {x | 0 < φ x} ∩ {x | 0 < ψ x} = {x | 0 < ψ x} :=
    inter_eq_right.2 fun x (hx : 0 < ψ x) => one_pos.trans_le (hφ x (by linarith))
  refine ⟨A, B, R, a₁, b, a', S₁, S', S'',
    hA.of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl),
    hB.of_eqOn (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl),
    (hU ▸ hR).of_eqOn (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl)
      (Sum.rec (fun _ _ _ => rfl) fun k => k.elim) (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim), fun p q r hp hq hr => ?_⟩
  have : Nonempty A.Space := ⟨A.outgoing (.inr ()) (1, Classical.arbitrary J.Space)⟩
  have : Nonempty R₁.Space := ⟨R₁.incoming (.inr ()) (-1, Classical.arbitrary J.Space)⟩
  have : Nonempty B.Space := ⟨B.outgoing (.inr ()) (1, Classical.arbitrary K.Space)⟩
  have : Nonempty R.Space := ⟨R.incoming (.inr ()) (-1, Classical.arbitrary K.Space)⟩
  have h1 := hX₂.hasParity hq hr fun _ => inferInstance
  have h2 : R₁.HasParity (q + r) := hX₂p.hasParity hR₁ (.sumComm _ _) (.sumComm _ _)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim) h1
  have h3 := hX₁.hasParity hp h2 fun _ => inferInstance
  rw [add_assoc]
  exact hX₁p.hasParity (isEmbedded_refl X).isPart_refl (.symm (.emptySum Empty Unit))
    (.symm (.emptySum Empty Unit)) (fun _ => rfl) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl)
    (fun _ => .rfl) (fun _ => .rfl) h3

end Bordism

end FurtherProofs.Orbifold
