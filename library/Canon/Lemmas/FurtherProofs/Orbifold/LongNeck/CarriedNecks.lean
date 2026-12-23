/-
The signs of necks in two orbifolds which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OneNeckSign
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Reframed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniqueNeckSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameOrientations

/-!
# The signs of necks which correspond

Two four-orbifolds have necks, and sections over the orbifolds and over the halves of the necks
correspond to each other.  If the signs of the linearised equations do so, too, up to signs for the
orbifolds and for the halves, then the signs of longer and longer necks are the same up to the
product of these signs.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.AreCopies`: necks which correspond.

## Main results

* `FurtherProofs.Orbifold.LongNeck.AreCopies.isCarried_longerPieces`: the cuts of longer necks.
* `FurtherProofs.Orbifold.LongNeck.AreCopies.eventuallyEq`: **the signs**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm Orientation Slab TimeChange imaginaryMap imaginaryMap_one)

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I M₁] [MeasurableSpace M₁]
  [BorelSpace M₁] {T S : MetricFrame I M 4} {T₁ S₁ : MetricFrame I M₁ 4} {F : QuaternionBundle T}
  {D : QuaternionBundle S} {F₁ : QuaternionBundle T₁} {D₁ : QuaternionBundle S₁} {Λ Λ₁ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
  {P : Family F Λ} {Q : Family D Λ} {P₁ : Family F₁ Λ₁} {Q₁ : Family D₁ Λ₁}
  {B : M → Matrix (Fin 4) (Fin 4) ℝ} {B₁ : M₁ → Matrix (Fin 4) (Fin 4) ℝ}
  {a : F.imaginaryForms.jets ≃L[ℝ] D.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 S.volume}
  {a₁ : F₁.imaginaryForms.jets ≃L[ℝ] D₁.imaginaryForms.jets}
  {b₁ : Lp (ImaginaryForm 4) 2 T₁.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 S₁.volume}
  {c : F₁.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets}
  {d : Lp (ImaginaryForm 4) 2 T₁.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {φ : M₁ → M}
  {A C : M₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}

omit [I.Boundaryless] in
/-- Sections which correspond do so in other frames. -/
private theorem IsCarriedAlong.reframe (h : IsCarriedAlong c.symm d.symm φ A C)
    (hP : P.IsReframed Q B a b) (hP₁ : P₁.IsReframed Q₁ B₁ a₁ b₁)
    (hB : ∀ x u, imaginaryMap (B₁ x) (A x u) = A x (imaginaryMap (B (φ x)) u)) :
    IsCarriedAlong (a₁.symm.trans (c.trans a)).symm (b₁.symm.trans (d.trans b)).symm φ A C := by
  have h0 : Tendsto φ (ae S₁.volume) (ae S.volume) := by
    rw [hP₁.ae_eq, hP.ae_eq]
    exact h.tendsto_ae
  refine ⟨h0, fun u => ?_, fun f => ?_⟩
  · have h1 := h.jetValue_eq (a.symm u)
    have h2 := hP.jetValue_eq (a.symm u)
    rw [← hP₁.ae_eq] at h1
    rw [a.apply_symm_apply] at h2
    filter_upwards [hP₁.jetValue_eq (c.symm (a.symm u)), h1, h0.eventually h2] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2, hB, h3]
  · have h1 := h.apply_eq (b.symm f)
    have h2 := hP.apply_eq (b.symm f)
    rw [← hP₁.ae_eq] at h1
    rw [b.apply_symm_apply] at h2
    filter_upwards [hP₁.apply_eq (d.symm (b.symm f)), h1, h0.eventually h2] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2, h3]

end Frames

namespace LongNeck

section Signs

variable {ι : Type*} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, TopologicalSpace (Z i)] {D : ∀ i, Z i → E i →L[ℝ] F i} {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
  {l : Filter ι} {P : ∀ i, InstantonKnot.Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → ℤ}
  {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- Glued orientations which are multiplied by signs. -/
private theorem isGlued_smul (h : Orientation.IsGlued l P (fun i _ _ => χ i) o o₁ o₂)
    (e e₁ e₂ : ℤˣ) : Orientation.IsGlued l P (fun i _ _ => e * e₂ * e₁ * χ i) (fun i => e • o i)
      (e₁ • o₁) (e₂ • o₂) := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  obtain ⟨ε, hε, h⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  refine ⟨ε, hε, h.mono fun i hi z hz => ?_⟩
  rw [Orientation.smul_sign, Orientation.smul_sign, Orientation.smul_sign, hi z hz]
  have e1 := Int.units_coe_mul_self e₁
  have e2 := Int.units_coe_mul_self e₂
  calc _ = (e : ℤ) * ((e₁ * e₁ : ℤ) * (e₂ * e₂ : ℤ)) * ((-1) ^ (p₁ * (p₂ + q₂)) * χ i *
        (o₁.sign z₁ S₁ * o₂.sign z₂ S₂)) := by rw [e1, e2]; ring
    _ = _ := by ring

/-- Orientations which correspond do so if they are multiplied by a sign. -/
private theorem isCarried_smul {E F Z E' F' Z' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace Z']
    {D : Z → E →L[ℝ] F} {D' : Z' → E' →L[ℝ] F'} {o : Orientation D} {o' : Orientation D'}
    {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} (h : o.IsCarried o' a b) (e : ℤˣ) :
    (e • o).IsCarried (e • o') a b := fun z => by
  obtain ⟨z', h1, h2⟩ := h z
  exact ⟨z', h1, fun p q S hS hi => congrArg ((e : ℤ) * ·) (h2 hS hi)⟩

end Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I R] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I M₁]
  {L₁ : Type*} [TopologicalSpace L₁] [OrbifoldSpace I L₁] {R₁ : Type*} [TopologicalSpace R₁]
  [OrbifoldSpace I R₁] {T : MetricFrame I M 4} {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4}
  {T₁ : MetricFrame I M₁ 4} {T₁' : MetricFrame I L₁ 4} {T₁'' : MetricFrame I R₁ 4} {s : L → ℝ}
  {s' : R → ℝ} {s₁ : L₁ → ℝ} {s₁' : R₁ → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {F₁ : QuaternionBundle T₁}
  {F₁' : QuaternionBundle T₁'} {F₁'' : QuaternionBundle T₁''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {φ : M₁ → M}
  {φ' : L₁ → L} {φ'' : R₁ → R}

section Half

variable {X : LongNeck T' s T'' s' T r} {X₁ : LongNeck T₁' s₁ T₁'' s₁' T₁ r} {δ : η → ℝ}
  {W : F'.Ends (Sum.elim K N) (Sum.elim δ ε)} {W₁ : F₁'.Ends (Sum.elim K N) (Sum.elim δ ε)}
  {V : Type*} {A : M₁ → V} {A' : L₁ → V} {v : V}

/-- The halves of longer necks correspond. -/
private theorem apply_longerHalf {τ : TimeChange}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s)
    (hs₁ : IsEndTime (fun k => (W₁.toEnd (.inl k)).toEnd) s₁) (hφ : ∀ x, s (φ' x) = s₁ x)
    (hW : ∀ k p, 0 < δ k * p.1 → φ' ((W₁.endAt (.inl k)).map p) = (W.endAt (.inl k)).map p)
    (hl : ∀ x ∈ X₁.left.source, φ (X₁.left x) = X.left (φ' x) ∧ A (X₁.left x) = A' x)
    (hA : ∀ x, 0 < s₁ x → A' x = v) {x : L₁} (hx : s₁ x < τ.toFun (2 * r)) :
    φ (X₁.longerHalf W₁.disjoint_inl hs₁ τ x) = X.longerHalf W.disjoint_inl hs τ (φ' x) ∧
      A (X₁.longerHalf W₁.disjoint_inl hs₁ τ x) = A' x := by
  rw [longerHalf_apply, longerHalf_apply]
  have h1 := apply_moveEnds W₁.disjoint_inl τ.symm hs₁ x
  have h2 : s₁ (moveEnds (fun k => (W₁.toEnd (.inl k)).toEnd) τ.symm x) < 2 * r := by
    rw [h1, ← τ.strictMono.lt_iff_lt]
    exact (τ.right_inv _).trans_lt hx
  obtain ⟨h3, h4⟩ := hl _ (X₁.isNeckHalf_left.source_eq.superset h2)
  rw [h3, h4]
  rcases le_or_gt (s₁ x) 0 with h0 | h0
  · rw [moveEnds_of_neg W₁.disjoint_inl τ.symm hs₁ h0,
      moveEnds_of_neg W.disjoint_inl τ.symm hs ((hφ x).trans_le h0)]
    exact ⟨rfl, rfl⟩
  refine ⟨congrArg X.left ?_, (hA _ (h1 ▸ τ.symm.lt_toFun le_rfl h0)).trans (hA x h0).symm⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (not_imp_comm.1 (hs₁.eq_neg_one x) fun h => by linarith)
  obtain ⟨p, hp, rfl⟩ := (W₁.toEnd (.inl k)).toEnd.map.image_source_eq_target.superset hk
  have hp' := ((W₁.endAt (.inl k)).mem_source_map p).1 hp
  have h5 : p ∈ (W.toEnd (.inl k)).toEnd.map.source := ((W.endAt (.inl k)).mem_source_map p).2 hp'
  rw [moveEnds_map W₁.disjoint_inl τ.symm k hp]
  refine (hW k _ (((W₁.endAt (.inl k)).mem_source_map _).1
    (changeTime_mem_source τ.symm _ hp))).trans ?_
  exact (moveEnds_map W.disjoint_inl τ.symm k h5).symm.trans (congrArg _ (hW k p hp').symm)

/-- The times on necks which correspond. -/
private theorem time_eq_of_lt (hs : ∀ x, s (φ' x) = s₁ x)
    (hl : ∀ x ∈ X₁.left.source, φ (X₁.left x) = X.left (φ' x)) {x : M₁} (hx : X₁.time x < r) :
    X.time (φ x) = X₁.time x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ X₁.left.source, X₁.left y = x :=
    have h1 := (X₁.apply_left_symm hx).1
    ⟨_, X₁.left.map_target h1, X₁.left.right_inv h1⟩
  have h1 : s₁ y < 2 * r := X₁.isNeckHalf_left.source_eq.subset hy
  rw [hl y hy, X.isNeckHalf_left.apply_eq _ ((hs y).trans_lt h1),
    X₁.isNeckHalf_left.apply_eq _ h1, hs]

end Half

variable [I.Boundaryless] {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁' : F₁'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₁'' : F₁''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {A B : M₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
  {A' B' : L₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
  {A'' B'' : R₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}

/-- The necks `X₁` and `X` **correspond** along the maps `φ` of the orbifolds, `φ'` of the left
halves and `φ''` of the right halves.  So do isomorphisms of the fibres, which are the identity on
the necks. -/
structure AreCopies {X : LongNeck T' s T'' s' T r} {X₁ : LongNeck T₁' s₁ T₁'' s₁' T₁ r}
    (hX₁ : X₁.JoinsEnds F₁ W₁' W₁'') (hX : X.JoinsEnds F W' W'') (φ : M₁ → M) (φ' : L₁ → L)
    (φ'' : R₁ → R) (A B : M₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)
    (A' B' : L₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)
    (A'' B'' : R₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) : Prop where
  time_left (x : L₁) : s (φ' x) = s₁ x
  time_right (x : R₁) : s' (φ'' x) = s₁' x
  apply_left {x : L₁} : x ∈ X₁.left.source →
    φ (X₁.left x) = X.left (φ' x) ∧ A (X₁.left x) = A' x ∧ B (X₁.left x) = B' x
  apply_right {x : R₁} : x ∈ X₁.right.source →
    φ (X₁.right x) = X.right (φ'' x) ∧ A (X₁.right x) = A'' x ∧ B (X₁.right x) = B'' x
  map_left (k : η) {p : ℝ × (K k).Slice} : 0 < p.1 →
    φ' ((W₁'.endAt (.inl k)).map p) = (W'.endAt (.inl k)).map p
  map_right (k : η) {p : ℝ × (K k).Slice} : p.1 < 0 →
    φ'' ((W₁''.endAt (.inl k)).map p) = (W''.endAt (.inl k)).map p
  eq_id_left {x : L₁} : 0 < s₁ x → A' x = .id ℝ _ ∧ B' x = .id ℝ _
  eq_id_right {x : R₁} : 0 < s₁' x → A'' x = .id ℝ _ ∧ B'' x = .id ℝ _

/-- The metrics of longer necks correspond. -/
private theorem AreCopies.imaginaryMap_longer {X : LongNeck T' s T'' s' T r}
    {X₁ : LongNeck T₁' s₁ T₁'' s₁' T₁ r} {hX₁ : X₁.JoinsEnds F₁ W₁' W₁''}
    {hX : X.JoinsEnds F W' W''} (h : AreCopies hX₁ hX φ φ' φ'' A B A' B' A'' B'') (S : Slab r)
    {c : ℝ} (hc : 0 ≤ c) (x : M₁) (u : ImaginaryForm 4) :
    imaginaryMap ((X₁.longer S c).toFun x) (A x u) =
      A x (imaginaryMap ((X.longer S c).toFun (φ x)) u) := by
  have h1 : X.time (φ x) = X₁.time x := by
    rcases lt_or_ge (X₁.time x) r with hx | hx
    · exact time_eq_of_lt h.time_left (fun x hx => (h.apply_left hx).1) hx
    · exact neg_injective (time_eq_of_lt (X := X.swap) (X₁ := X₁.swap) h.time_right
        (fun x hx => (h.apply_right hx).1) (show -X₁.time x < r by linarith [X.pos]))
  have h2 : (X.longer S c).toFun (φ x) = (X₁.longer S c).toFun x := by
    rw [hX.longer_eq S hc, hX₁.longer_eq S hc, h1]
  rw [h2]
  by_cases hx : X₁.time x + r ∈ Ioo S.lower S.upper
  · have h3 := (X₁.apply_left_symm (y := x) (by linarith [hx.2, S.le])).1
    have h4 := X₁.left.map_target h3
    have h5 := X₁.isNeckHalf_left.apply_eq _ (X₁.isNeckHalf_left.source_eq.subset h4)
    have h6 := (h.apply_left h4).2.1
    rw [X₁.left.right_inv h3] at h5 h6
    rw [h6, (h.eq_id_left (by linarith [hx.1, S.nonneg])).1]
    rfl
  · rw [X₁.longer_eq_one S hc hx, imaginaryMap_one]
    rfl

variable [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [MeasurableSpace L] [BorelSpace L] [T2Space L] [MeasurableSpace R] [BorelSpace R]
  [T2Space R] [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁] [MeasurableSpace L₁]
  [BorelSpace L₁] [T2Space L₁] [MeasurableSpace R₁] [BorelSpace R₁] [T2Space R₁]

/-- **The cuts of longer necks** correspond. -/
theorem AreCopies.isCarried_longerPieces {X : LongNeck T' s T'' s' T r}
    {X₁ : LongNeck T₁' s₁ T₁'' s₁' T₁ r} {hX₁ : X₁.JoinsEnds F₁ W₁' W₁''}
    {hX : X.JoinsEnds F W' W''} (h : AreCopies hX₁ hX φ φ' φ'' A B A' B' A'' B'') (S : Slab r)
    {c : ℝ} (hc : 0 ≤ c)
    {a : (F₁.stretch (X₁.longer S c)).imaginaryForms.jets ≃L[ℝ]
      (F.stretch (X.longer S c)).imaginaryForms.jets}
    {b : Lp (ImaginaryForm 4) 2 (T₁.stretch (X₁.longer S c)).volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 (T.stretch (X.longer S c)).volume}
    {a' : F₁'.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets}
    {b' : Lp (ImaginaryForm 4) 2 T₁'.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
    {a'' : F₁''.imaginaryForms.jets ≃L[ℝ] F''.imaginaryForms.jets}
    {b'' : Lp (ImaginaryForm 4) 2 T₁''.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume}
    (ha : IsCarriedAlong a.symm b.symm φ A B) (ha' : IsCarriedAlong a'.symm b'.symm φ' A' B')
    (ha'' : IsCarriedAlong a''.symm b''.symm φ'' A'' B'') :
    (hX₁.longerPieces S hc).IsCarried (hX.longerPieces S hc) a b (a'.prodCongr a'')
      (b'.prodCongr b'') := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M₁
  have := OrbifoldSpace.sigmaCompactSpace_quotient I L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I L₁
  have := OrbifoldSpace.sigmaCompactSpace_quotient I R
  have := OrbifoldSpace.sigmaCompactSpace_quotient I R₁
  have hr := X.pos
  refine (LongNeck.isCarried_pieces ha ha' ha'' (fun x => by rw [h.time_left])
    (fun x => by rw [h.time_right]) (fun x hx => ?_) fun x hx => ?_).symm
  · have h1 := apply_longerHalf (X := X) (X₁ := X₁) (A := fun x => (A x, B x))
      (A' := fun x => (A' x, B' x)) (v := (.id ℝ _, .id ℝ _)) (τ := S.left c) hX.isEndTime_left
      hX₁.isEndTime_left h.time_left (fun k p hp => h.map_left k (one_mul p.1 ▸ hp))
      (fun x hx => ⟨(h.apply_left hx).1, Prod.ext (h.apply_left hx).2.1 (h.apply_left hx).2.2⟩)
      (fun x hx => Prod.ext (h.eq_id_left hx).1 (h.eq_id_left hx).2) (x := x) (by
        rw [Slab.left_toFun, S.flow_of_ge hc S.le]
        linarith)
    exact ⟨h1.1, congrArg Prod.fst h1.2, congrArg Prod.snd h1.2⟩
  · have h1 := apply_longerHalf (X := X.swap) (X₁ := X₁.swap) (A := fun x => (A x, B x))
      (A' := fun x => (A'' x, B'' x)) (v := (.id ℝ _, .id ℝ _)) (τ := S.right hc) hX.isEndTime_right
      hX₁.isEndTime_right h.time_right (fun k p hp => h.map_right k (by linarith))
      (fun x hx => ⟨(h.apply_right hx).1, Prod.ext (h.apply_right hx).2.1 (h.apply_right hx).2.2⟩)
      (fun x hx => Prod.ext (h.eq_id_right hx).1 (h.eq_id_right hx).2) (x := x) (by
        rw [Slab.right_toFun, sub_self, S.flow_of_le S.nonneg]
        linarith)
    exact ⟨h1.1, congrArg Prod.fst h1.2, congrArg Prod.snd h1.2⟩

/-- **The signs of necks which correspond** are the same, up to the product of the signs of the
orbifolds and of the halves. -/
theorem AreCopies.eventuallyEq [Finite η] [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice]
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {W₁ : F₁.Ends (Sum.elim N N') (Sum.elim ε ε')}
    {G : T.Stretch} {G₁ : T₁.Stretch} {hG : ∀ x, 0 < W.time x → G.toFun x = 1}
    {hG₁ : ∀ x, 0 < W₁.time x → G₁.toFun x = 1} {X : LongNeck T' s T'' s' (T.stretch G) r}
    {X₁ : LongNeck T₁' s₁ T₁'' s₁' (T₁.stretch G₁) r} {hX : X.JoinsEnds (F.stretch G) W' W''}
    {hXW : X.HasOuterEnds W' W'' (W.inFrames hG)} {hX₁ : X₁.JoinsEnds (F₁.stretch G₁) W₁' W₁''}
    {hXW₁ : X₁.HasOuterEnds W₁' W₁'' (W₁.inFrames hG₁)}
    (hφ : AreCopies hX₁ hX φ φ' φ'' A B A' B' A'' B'') {S : Slab r} {ι : Type*} {l : Filter ι}
    {c : ι → ℝ} {hc : ∀ i, 0 ≤ c i} (hl : Tendsto c l atTop)
    (hφG : ∀ x u, imaginaryMap (G₁.toFun x) (A x u) = A x (imaginaryMap (G.toFun (φ x)) u))
    -- the signs
    {Q : Perturbation F} {Q' : Perturbation F'} {Q'' : Perturbation F''} {Q₁ : Perturbation F₁}
    {Q₁' : Perturbation F₁'} {Q₁'' : Perturbation F₁''} {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ}
    {q'' : η ⊕ κ' → ℕ} {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
    {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
    {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
    {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}
    {σ : W.SignSystem Q q d o} {σ' : W'.SignSystem Q' q' d' o'}
    {σ'' : W''.SignSystem Q'' q'' d'' o''} {σ₁ : W₁.SignSystem Q₁ q d o}
    {σ₁' : W₁'.SignSystem Q₁' q' d' o'} {σ₁'' : W₁''.SignSystem Q₁'' q'' d'' o''}
    {τ : (W.inFrames hG).SignSystem (Q.inFrames W hG) q d o} (hτ : τ.IsInFrames hG σ)
    {τ₁ : (W₁.inFrames hG₁).SignSystem (Q₁.inFrames W₁ hG₁) q d o} (hτ₁ : τ₁.IsInFrames hG₁ σ₁)
    {χ χ₁ : ι → ℤ} (hχ : IsNeckSign hX hXW S l hc τ σ' σ'' χ)
    (hχ₁ : IsNeckSign hX₁ hXW₁ S l hc τ₁ σ₁' σ₁'' χ₁)
    -- the families
    {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
    [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] {P' : Family F' Λ'}
    {P'' : Family F'' Λ''} {P₁' : Family F₁' Λ'} {P₁'' : Family F₁'' Λ''}
    {P : ι → Family F (Λ' × Λ'')} {P₁ : ι → Family F₁ (Λ' × Λ'')} {hP' : P'.IsOver W' Q'}
    {hP'' : P''.IsOver W'' Q''} {hP₁' : P₁'.IsOver W₁' Q₁'} {hP₁'' : P₁''.IsOver W₁'' Q₁''}
    {hP : ∀ i, (P i).IsOver W Q} {hP₁ : ∀ i, (P₁ i).IsOver W₁ Q₁}
    (m' : ∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1)
    (m'' : ∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1)
    (m₁' : ∀ l x, 0 < W₁'.time x → (P₁'.metric l).toFun x = 1)
    (m₁'' : ∀ l x, 0 < W₁''.time x → (P₁''.metric l).toFun x = 1)
    (hPG : ∀ i, ((P i).inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) ∧
      (P i).IsStraightFrom G)
    (hPG₁ : ∀ i, ((P₁ i).inFrames W₁ hG₁).IsOver (W₁.inFrames hG₁) (Q₁.inFrames W₁ hG₁) ∧
      (P₁ i).IsStraightFrom G₁)
    (hj : ∀ᶠ i in l, ∀ l' l'', (hX.lengthened S (hc i)).IsJoinedAt
      (hX.longerFrames hXW S (hc i) ((P i).inFrames W hG)) (l', l'') P' l' P'' l'')
    (hj₁ : ∀ᶠ i in l, ∀ l' l'', (hX₁.lengthened S (hc i)).IsJoinedAt
      (hX₁.longerFrames hXW₁ S (hc i) ((P₁ i).inFrames W₁ hG₁)) (l', l'') P₁' l' P₁'' l'')
    {e e' e'' : ℤˣ} (he : ∀ i, σ₁.AreCarried (hP₁ i) σ (hP i) φ A B e)
    (he' : σ₁'.AreCarried hP₁' σ' hP' φ' A' B' e')
    (he'' : σ₁''.AreCarried hP₁'' σ'' hP'' φ'' A'' B'' e'')
    -- the perturbations
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q₁.support, ρ₀ ≤ W₁.time x)
    (hQl : Q₁.IsLocalOver W₁.time) (hQ₁ : ∀ k, (W₁.toEnd k).IsSliceTermAfter Q₁.toFun ρ₁)
    (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) {C : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {C' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hC : ∀ k, C (.inl k) = C' (.inl k)) :
    χ₁ =ᶠ[l] fun i => e * e' * e'' * χ i := by
  obtain ⟨a', b', k1', k2'⟩ := he'
  obtain ⟨a'', b'', k1'', k2''⟩ := he''
  have ht : (W₁.inFrames hG₁).time = W₁.time := funext fun x => sub_zero _
  have hQ' (x) (hx : x ∈ (Q₁.inFrames W₁ hG₁).support) : ρ₀ ≤ (W₁.inFrames hG₁).time x :=
    ht ▸ hQ x hx
  have hQl' : (Q₁.inFrames W₁ hG₁).IsLocalOver (W₁.inFrames hG₁).time := ht ▸ hQl.stretch _ _
  have hQ₁' := fun k => Perturbation.isSliceTermAfter_inFrames hG₁ (hQ₁ k)
  have key : IsNeckSignFor hX₁ hXW₁ S l hc τ₁ σ₁' σ₁'' hP₁' hP₁'' fun i => e * e' * e'' * χ i := by
    intro R hR hRj l' l'' C C' hC
    obtain ⟨U', hU', U'', hU'', h1⟩ := hχ hP' hP'' m' m'' (fun i => (hPG i).1) hj l' l'' C C' hC
    refine ⟨U', hU', U'', hU'', (isGlued_smul h1 e e'' e').of_isCarried
      (hX₁.isExhausting_longerPieces S hc hl).swap (hX.isExhausting_longerPieces S hc hl).swap
      (k2'' U'' C') (k2' U' C) ?_⟩
    filter_upwards [hRj, hj₁] with i h2 h3
    obtain ⟨a, b, h4, h5⟩ := he i
    have h6 (m) : ((P₁ i).inFrames W₁ hG₁).CoincidesAt m (R i) m := Family.CoincidesAt.of_stretch
      ((h3 m.1 m.2).coincidesAt (hX₁.joinsEnds_lengthened S (hc i)).isIdentification_left
        (hX₁.joinsEnds_lengthened S (hc i)).isIdentification_right (h2 m.1 m.2))
    have h7 := (h4.reframe
      ((P i).isReframed_stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx))
      ((P₁ i).isReframed_stretch (W₁.isEndSystem.isCompact_le 0) fun x hx => hG₁ x (not_le.1 hx))
      hφG).reframe (((P i).inFrames W hG).isReframed_stretch
        ((W.inFrames hG).isEndSystem.isCompact_le 0)
          fun x hx => hX.longer_eq_one_of_time_pos S (hc i) hXW x (not_le.1 hx))
        ((R i).isReframed_stretch ((W₁.inFrames hG₁).isEndSystem.isCompact_le 0)
          fun x hx => hX₁.longer_eq_one_of_time_pos S (hc i) hXW₁ x (not_le.1 hx))
        (hφ.imaginaryMap_longer S (hc i))
    refine ⟨_, _, (hφ.isCarried_longerPieces S (hc i) h7 k1' k1'').swap, ?_⟩
    refine (τ₁.isCarried_stretch_symm (hR i) _ _ _ _ _).trans (Orientation.IsCarried.of_sameAt
      (((hτ₁.isCarried_symm (hP₁ i) (hPG₁ i).1 (hPG₁ i).2 _ _).trans ((h5 _ _).trans
        (isCarried_smul (hτ.isCarried (hP i) (hPG i).1 (hPG i).2 _ _) e))).trans
          (isCarried_smul (τ.isCarried_stretch (hPG i).1 _ _ _ _ _) e)) fun z => ?_)
    obtain ⟨D, hD⟩ := (W₁.inFrames hG₁).isEndSystem.exists_isSobolevPiece_univ
    exact ⟨⟨(z.1.1, z.1.2), z.2⟩, (h6 _).symm.operator_eq ((F₁.stretch G₁).imaginaryForms.isEmbedded
      hD) _, fun _ _ _ hS hi => τ₁.sign_eq_of_coincidesAt (hR i) (hPG₁ i).1 (h6 _).symm
        ((W₁.inFrames hG₁).near_subset _ z.2.2) hS hi⟩
  have h0 : ContDiff ℝ ∞ fun _ : Unit => (0 : Λ') := contDiff_const
  have h0' : ContDiff ℝ ∞ fun _ : Unit => (0 : Λ'') := contDiff_const
  exact IsNeckSignFor.eventuallyEq hl hρ₀ hQ' hQl' hQ₁' hK hN hN' (fun _ => m₁' 0) (fun _ => m₁'' 0)
    (hχ₁ (hP₁'.comp h0) (hP₁''.comp h0') (fun _ => m₁' 0) fun _ => m₁'' 0)
    (key.of_coincidesAt hl hρ₀ hQ' hQl' hQ₁' m₁' m₁'' _ _ h0.continuous
      (fun u => (P₁'.agreesAt_comp h0 u).coincidesAt) h0'.continuous
        fun u => (P₁''.agreesAt_comp h0' u).coincidesAt) hC

end LongNeck

end FurtherProofs.Orbifold
