/-
Parities inside of a neck, outside of it and between two necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderParity
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NestedParts
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckProduct

/-!
# Parities of necks

The slice of a neck is even.  If the bordism around it has a map which is not zero, then solutions
inside of the neck are counted, so its inside is even.  This gives the parity between two necks and
outside of a neck in a cylinder.

## Main results

* `FurtherProofs.SkeinTriangle.hasParity_between`: **between two necks** the parity is even.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.hasParity`: **the outside** of a neck in a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Function GaugeAnalysis.CubePages Manifold Set SingularInstanton

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot.Join (earlyEnd lateEnd)
open Orbifold OrbifoldSpace SliceType

variable {N J K : FloerSlice}

/-- The map of the matrix zero. -/
private theorem homologyMap_zero :
    FloerSlice.homologyMap (0 : Matrix N.Generator N.Generator ℤ) = 0 := by
  refine AddMonoidHom.ext fun s => ?_
  obtain ⟨z, rfl⟩ := classOf_surjective _ s
  refine (inducedHom_classOf (FloerSlice.isChainHom_ofMatrix (by rw [mul_zero, zero_mul])) z).trans
    ((congrArg _ (Subtype.ext (DFunLike.coe_injective ?_))).trans (map_zero _))
  exact (FloerSlice.coe_ofMatrix _ _).trans (Matrix.vecMul_zero _)

/-- A slice whose homology has a map which is not zero has generators. -/
private theorem nonempty_generator {f : N.homology →+ N.homology} (hf : f ≠ 0) :
    Nonempty N.Generator := by
  by_contra! h
  refine hf (AddMonoidHom.ext fun s => ?_)
  obtain ⟨z, rfl⟩ := classOf_surjective _ s
  obtain rfl : z = 0 := Subtype.ext (Subsingleton.elim _ _)
  exact (congrArg f (map_zero (classOf N.boundary))).trans (map_zero f)

/-- A bordism which is cut along a neck has a map which is not zero.  Then the inside is even. -/
private theorem hasParity_of_isComposite (hJ : J.IsEven) {M : Type} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {F : QuaternionBundle T} {U : Set M}
    {X : Bordism (Sum.elim noSlice fun _ : Unit => N) (Sum.elim noSlice fun _ : Unit => N)}
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)}
    {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} {left right c c'}
    (hX : X.IsComposite L R left right c c') {e e' m m' a S} (hXp : X.IsPart F U e e' m m' a S)
    {Y : Bordism (fun _ : Unit => N) fun _ : Unit => N} {a' S'}
    (hY : Y.IsPart F U (fun _ => e (.inr ())) (fun _ => e' (.inr ())) (fun _ => m (.inr ()))
      (fun _ => m' (.inr ())) a' S') {f : N.homology →+ N.homology} (hf : Y.IsMap f)
    (hf0 : f ≠ 0) : Nonempty J.Generator ∧ L.HasParity 0 ∧
      ∀ ⦃r⦄, R.HasParity r → Y.HasParity r := by
  obtain ⟨q, hq⟩ := Countable.exists_injective_nat (Empty ⊕ Empty)
  obtain ⟨q', hq'⟩ := Countable.exists_injective_nat (Empty ⊕ Unit)
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat (Unit ⊕ Unit)
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  obtain ⟨u, hu⟩ := L.exists_isCount hq hq'
  obtain ⟨b, hb⟩ := R.exists_isCount hr hr'
  obtain ⟨v, s, hv, rfl⟩ := hf
  obtain ⟨s', k, hk⟩ := exists_sum_outsideMatrix hJ hX hu R.isIsomorphism_refl hb hXp hY hv
  have h1 : ∃ θ : J.Generator, u (Sum.rec isEmptyElim isEmptyElim)
      (Sum.rec isEmptyElim fun _ => θ) ≠ 0 := by
    by_contra! h1
    refine hf0 ?_
    have h2 : ∑ η : J.Generator, u (Sum.rec isEmptyElim isEmptyElim)
        (Sum.rec isEmptyElim fun _ => η) • outsideMatrix b η = 0 :=
      Finset.sum_eq_zero fun η _ => by rw [h1 η, zero_smul]
    rw [h2] at hk
    have h3 := FloerSlice.homologyMap_eq_smul (A := (0 : Matrix N.Generator N.Generator ℤ))
      (by rw [mul_zero, zero_mul]) hv.matrix_mul hk
    rw [h3, homologyMap_zero, smul_zero, smul_zero]
  obtain ⟨θ, hθ⟩ := h1
  have hL0 : L.HasParity 0 := by
    obtain ⟨c, hc⟩ := L.exists_hasParity
    have h2 := hu.sum_degrees_eq hc hθ
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h2
    obtain rfl : 0 = c := by simpa [degrees, hJ θ] using h2
    exact hc
  refine ⟨⟨θ⟩, hL0, fun r hr => ?_⟩
  have : Nonempty L.Space := ⟨L.outgoing (.inr ()) (1, Classical.arbitrary J.Space)⟩
  have : Nonempty R.Space := ⟨R.incoming (.inr ()) (-1, Classical.arbitrary J.Space)⟩
  have h1 := hX.hasParity hL0 hr fun _ => ⟨θ⟩
  rw [zero_add] at h1
  exact hXp.hasParity hY (.symm (.emptySum Empty Unit)) (.symm (.emptySum Empty Unit))
    (fun _ => rfl) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl) h1

/-- The inside of a neck in a bordism with a map which is not zero. -/
private theorem exists_inside (hJ : J.IsEven) {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    {c : OpenPartialHomeomorph (ℝ × J.Space) X.Space} {n φ} (h : IsLevelNeck X.bundle J c n φ)
    (hin : ∀ p, p.1 < 0 → 1 ≤ φ (X.incoming () p)) (hout : ∀ p, 0 < p.1 → 1 ≤ φ (X.outgoing () p))
    {f : N.homology →+ N.homology} (hf : X.IsMap f) (hf0 : f ≠ 0) : Nonempty J.Generator ∧
    ∃ (L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J))
      (R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
        (Sum.elim (fun _ : Unit => N) noSlice)) (a : _) (a' : _) (S : _) (S' : _),
      L.IsPart X.bundle {x | φ x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ => lateEnd c) (Sum.rec (fun k => k.elim) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S ∧
      R.IsPart X.bundle {x | 0 < φ x} (Sum.rec (fun _ => X.incoming ()) fun _ => earlyEnd c)
        (Sum.rec (fun _ => X.outgoing ()) fun k => k.elim)
        (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a' S' ∧
      L.HasParity 0 ∧ ∀ ⦃r⦄, R.HasParity r → X.HasParity r := by
  obtain ⟨X₁, L, R, left, right, _, _, a, a₁, a₂, S, S₁, S₂, hX₁, hX₁p, hL, hR⟩ :=
    (h.isMarkedCut hin hout).exists_isComposite
  obtain ⟨h1, h2⟩ := hasParity_of_isComposite hJ hX₁ hX₁p X.isEmbedded_refl.isPart_refl hf hf0
  exact ⟨h1, L, R, a₁, a₂, S₁, S₂, hL.of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl),
    hR.of_eqOn (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl)
      (Sum.rec (fun _ _ _ => rfl) fun k => k.elim) (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim), h2⟩

/-- Between two necks, one inside of the other, the parity is even if the bordism has a map which is
not zero. -/
private theorem exists_between (hJ : J.IsEven) (hK : K.IsEven)
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    {c : OpenPartialHomeomorph (ℝ × J.Space) X.Space} {m φ} (h : IsLevelNeck X.bundle J c m φ)
    {d : OpenPartialHomeomorph (ℝ × K.Space) X.Space} {n ψ} (h' : IsLevelNeck X.bundle K d n ψ)
    (hφψ : ∀ x, φ x < 1 → ψ x ≤ -1) (hin : ∀ p, p.1 < 0 → 1 ≤ ψ (X.incoming () p))
    (hout : ∀ p, 0 < p.1 → 1 ≤ ψ (X.outgoing () p)) {f : N.homology →+ N.homology} (hf : X.IsMap f)
    (hf0 : f ≠ 0) : Nonempty J.Generator ∧ Nonempty K.Generator ∧
      ∃ (B : Bordism (Sum.elim (fun _ : Unit => J) noSlice) (Sum.elim noSlice fun _ : Unit => K))
        (a : _) (S : _), B.IsPart X.bundle ({x | 0 < φ x} ∩ {x | ψ x < 0})
          (Sum.rec (fun _ => earlyEnd c) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun _ => lateEnd d)
          (Sum.rec (fun _ p => m ((1 - p.1)⁻¹, p.2)) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S ∧ B.HasParity 0 := by
  have hφ (x) (hx : 1 ≤ ψ x) : 1 ≤ φ x := not_lt.1 fun h1 => by linarith [hφψ x h1]
  obtain ⟨hJ', L, -, _, -, _, -, hL, -, hL0, -⟩ := exists_inside hJ h (fun p hp => hφ _ (hin p hp))
    (fun p hp => hφ _ (hout p hp)) hf hf0
  obtain ⟨hK', -, R, -, _, -, _, -, hR, -, hRX⟩ := exists_inside hK h' hin hout hf hf0
  obtain ⟨A, B, Z, _, b, _, _, S, _, hA, hB, hZ, hX⟩ := X.exists_nested h h' hφψ hin hout
  refine ⟨hJ', hK', B, b, S, hB, ?_⟩
  obtain ⟨q, hq⟩ := B.exists_hasParity
  obtain ⟨r, hr⟩ := R.exists_hasParity
  have h1 := hX ((hL.isIsomorphism hA).choose_spec.hasParity hL0) hq
    ((hR.isIsomorphism hZ).choose_spec.hasParity hr)
  have hN := nonempty_generator hf0
  have h2 := h1.eq (hRX hr) (fun _ => hN) fun _ => hN
  obtain rfl : q = 0 := by linear_combination h2
  exact hq

/-- **Between two necks** in a four-orbifold the parity is even if the same is found in a bordism
with a map which is not zero. -/
theorem hasParity_between (hJ : J.IsEven) (hK : K.IsEven) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [OrbifoldSpace I M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {c : OpenPartialHomeomorph (ℝ × J.Space) M} {m φ} (h : IsLevelNeck F J c m φ)
    {d : OpenPartialHomeomorph (ℝ × K.Space) M} {n ψ} (h' : IsLevelNeck F K d n ψ)
    (hφψ : ∀ x, φ x < 1 → ψ x ≤ -1) {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    {f : N.homology →+ N.homology} (hf : X.IsMap f) (hf0 : f ≠ 0)
    {j : OpenPartialHomeomorph M X.Space} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hj : T.IsPositive X.frame j)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hF : F.IsCovered X.bundle.toMetricBundle j U)
    {φ' ψ' : X.Space → ℝ} (hφ' : Continuous φ') (hψ' : Continuous ψ')
    (hs : ∀ x, -1 < φ x → ψ x < 1 →
      x ∈ j.source ∧ φ' (j x) = min (φ x) 1 ∧ ψ' (j x) = min (ψ x) 1)
    (ht : ∀ y, -1 < φ' y → ψ' y < 1 → ∃ x, -1 < φ x ∧ ψ x < 1 ∧ j x = y)
    (hφψ' : ∀ y, φ' y < 1 → ψ' y ≤ -1) (hin : ∀ p, p.1 < 0 → 1 ≤ ψ' (X.incoming () p))
    (hout : ∀ p, 0 < p.1 → 1 ≤ ψ' (X.outgoing () p)) : Nonempty J.Generator ∧
      Nonempty K.Generator ∧ ∀ {B : Bordism (Sum.elim (fun _ : Unit => J) noSlice)
        (Sum.elim noSlice fun _ : Unit => K)} {a S}, B.IsPart F ({x | 0 < φ x} ∩ {x | ψ x < 0})
          (Sum.rec (fun _ => earlyEnd c) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun _ => lateEnd d)
          (Sum.rec (fun _ p => m ((1 - p.1)⁻¹, p.2)) fun k => k.elim)
          (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S → B.HasParity 0 := by
  have hφ {x} (hx : φ x ∈ Ioo (-1) 1) := hs x hx.1 ((hφψ x hx.2).trans_lt (by norm_num))
  have hψ {x} (hx : ψ x ∈ Ioo (-1) 1) := hs x (by
    by_contra! h1
    linarith [hφψ x (by linarith), hx.1]) hx.2
  have h1 : IsLevelNeck X.bundle J (c.trans j) (fun p => (m p).trans (U (c p))) φ' :=
    h.trans hj hU hF (fun x hx => (hφ (h.mem_Ioo hx)).1) hφ'
      (fun x hx => (hφ (h.mem_Ioo hx)).2.1.trans (min_eq_left (h.mem_Ioo hx).2.le)) fun y hy => by
        obtain ⟨x, hx, hx', rfl⟩ := ht y hy.1 ((hφψ' y hy.2).trans_lt (by norm_num))
        exact ⟨x, h.mem_target x ⟨hx, (min_lt_iff.1 ((hs x hx hx').2.1 ▸ hy.2)).resolve_right
          (lt_irrefl 1)⟩, rfl⟩
  have h2 : IsLevelNeck X.bundle K (d.trans j) (fun p => (n p).trans (U (d p))) ψ' :=
    h'.trans hj hU hF (fun x hx => (hψ (h'.mem_Ioo hx)).1) hψ'
      (fun x hx => (hψ (h'.mem_Ioo hx)).2.2.trans (min_eq_left (h'.mem_Ioo hx).2.le)) fun y hy => by
        obtain ⟨x, hx, hx', rfl⟩ := ht y (by
          by_contra! h1
          linarith [hφψ' y (by linarith), hy.1]) hy.2
        exact ⟨x, h'.mem_target x ⟨(lt_min_iff.1 ((hs x hx hx').2.2 ▸ hy.1)).1, hx'⟩, rfl⟩
  obtain ⟨hJ', hK', B', a', S', hB', h0⟩ := exists_between hJ hK h1 h2 hφψ' hin hout hf hf0
  refine ⟨hJ', hK', fun {B a S} hB => ?_⟩
  have h3 : j '' ({x | 0 < φ x} ∩ {x | ψ x < 0}) = {x | 0 < φ' x} ∩ {x | ψ' x < 0} := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · have h3 := (hs x ((by norm_num : (-1 : ℝ) < 0).trans hx.1) (lt_trans hx.2 one_pos)).2
      exact ⟨(congrArg (0 < ·) h3.1).mpr (lt_min hx.1 one_pos),
        (congrArg (· < 0) h3.2).mpr ((min_le_left _ _).trans_lt hx.2)⟩
    · obtain ⟨x, hx, hx', rfl⟩ := ht y ((by norm_num : (-1 : ℝ) < 0).trans hy.1)
        (lt_trans hy.2 one_pos)
      have h3 := (hs x hx hx').2
      exact ⟨x, ⟨(lt_min_iff.1 ((congrArg (0 < ·) h3.1).mp hy.1)).1,
        (min_lt_iff.1 ((congrArg (· < 0) h3.2).mp hy.2)).resolve_right (by norm_num)⟩, rfl⟩
  have h4 := hB.trans hj hU hF fun x hx =>
    (hs x ((by norm_num : (-1 : ℝ) < 0).trans hx.1) (lt_trans hx.2 one_pos)).1
  exact (hB'.isIsomorphism ((h3 ▸ h4).of_eqOn (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl))).choose_spec.hasParity h0

/-- **The outside of a neck in a cylinder** is even. -/
theorem IsInnerNeck.hasParity {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)} {n f β δ}
    (h : IsInnerNeck N J c n f β δ) (hJ : J.IsEven) [Nontrivial N.homology]
    {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} (hR : R.IsOuter c n f β) : R.HasParity 0 := by
  obtain ⟨X, L, R', _, _, _, _, a, S, hX, hXp, -, a₂, S₂, hR'⟩ := h.exists_isComposite
  obtain ⟨a₃, S₃, hR⟩ := hR
  obtain ⟨Y, hY⟩ := N.exists_isCylinder
  have hrefl := MetricBundle.AgreesAlong.refl N.bundle.cylinder.toMetricBundle
  obtain ⟨a₅, S₅, hYp⟩ := IsMark.exists_isPart (F := N.bundle.cylinder) (N := N) (c := .refl _)
    (m := fun _ => .refl ℝ ℍ[ℝ]) ⟨hrefl.isPositive, fun _ _ _ => rfl, hrefl.isCovered⟩ rfl
    h.pos_left.le hY
  have h0 : AddMonoidHom.id N.homology ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := exists_ne (0 : N.homology)
    exact hx (DFunLike.congr_fun h0 x)
  obtain ⟨-, -, h1⟩ := hasParity_of_isComposite hJ hX hXp hYp hY.isMap h0
  obtain ⟨r, hr⟩ := R'.exists_hasParity
  have hN := nonempty_generator h0
  obtain rfl : r = 0 := (h1 hr).eq hY.hasParity (fun _ => hN) fun _ => hN
  exact (hR'.isIsomorphism hR).choose_spec.hasParity hr

end FurtherProofs.SkeinTriangle
