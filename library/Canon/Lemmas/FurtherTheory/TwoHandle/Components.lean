/-
Triples with any number of components and translates.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.HandlePosition
import Canon.Lemmas.FurtherTheory.TwoHandle.HandleSignature
import Canon.Lemmas.FurtherTheory.TwoHandle.Translate
import Canon.Lemmas.FurtherTheory.TwoHandle.UnitFraming

/-!
# Triples with any number of components

Three circles of a handle next to the basepoint of a triple add a component, and the signatures
add.  With the circles of the unknots framed `1` and `-1` this gives triples of every genus with any
numbers of components and of translates.

## Main definitions

* `FloerAnalysis.HasTriple d n σ`: there is a triple of genus `d` with `n` components and the
  signature `σ`.

## Main results

* `FloerAnalysis.exists_handle`: a component more.
* `FloerAnalysis.hasTriple`: the numbers that occur.
-/

open Set Metric FloerAnalysis.Stab HeegaardFloer Manifold3 FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The diagram of the first two families of a triple. -/
abbrev IsPointedTriple.diagram (h : IsPointedTriple a b c z) (hd : 0 < d) : PointedDiagram where
  genus := d
  k := 1
  d := d
  d_add_one := rfl
  d_pos := hd
  Surface := S
  nonemptySurface := ⟨z⟩
  isOfType := h.1
  lower := a
  upper := b
  w _ := z
  lower_isSmoothEmbedding := h.2.1.1
  upper_isSmoothEmbedding := h.2.2.1.1
  lower_disjoint := h.2.1.2.1
  upper_disjoint := h.2.2.1.2.1
  transverse i j s t e := crossingSign_ne_zero_iff.1 (h.2.2.2.2.1 i j s t e)
  w_injective := Function.injective_of_subsingleton _
  w_notMem _ hz := hz.elim h.2.1.2.2.2 h.2.2.1.2.2.2
  lower_component _ hp := ⟨0, h.2.1.2.2.1.subset_connectedComponentIn hp Subset.rfl h.2.1.2.2.2,
    fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hp := ⟨0, h.2.2.1.2.2.1.subset_connectedComponentIn hp Subset.rfl
    h.2.2.1.2.2.2, fun _ _ => Subsingleton.elim _ _⟩

/-- **A component more**: a triple and three circles of a handle give a triple of the next genus
with one component more, and the signatures add. -/
theorem exists_handle {n : ℕ} {σ τ : ℤ} {δ : Fin 3 → Circle → AngleTorus} (hd : 0 < d)
    (h : IsTwoHandleTriple a b c z n) (hσ : IsTripleSignature a b c z σ) (hδ : IsHandleTriple δ)
    (hτ : IsTripleSignature (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter τ) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (a' b' c' : Fin (d + 1) → Circle → T) (z' : T),
      IsTwoHandleTriple a' b' c' z' (n + 1) ∧ IsTripleSignature a' b' c' z' (σ + τ) := by
  obtain ⟨hT, ρ, L, rfl, hdisj, hL, hnot⟩ := h
  have hcompact := hT.1.compactSpace
  have hloc : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ _
  have hF : ∀ i, ∃ F : unitInterval × Circle → S, Continuous F ∧ (∀ p, F p ≠ z) ∧ (i ∉ L →
      (∀ u, F (0, u) = b i u) ∧ Function.Injective (fun u => F (1, u)) ∧
        range (fun u => F (1, u)) = range (c (ρ i)) ∧
        ∀ p, F p ∉ insert z (otherCircles b ∅ i ∪ otherCircles c ∅ (ρ i))) := fun i => by
    by_cases hi : i ∈ L
    · exact ⟨fun p => b i p.2, (hT.2.2.1.1 i).isEmbedding.continuous.comp continuous_snd,
        fun p hp => hT.2.2.1.2.2.2 (mem_iUnion.2 ⟨i, p.2, hp⟩), fun h => absurd hi h⟩
    · obtain ⟨-, F, hF, h0, h1, h2, h3⟩ := hnot i hi
      exact ⟨F, hF, fun p hp => h3 p (Or.inl hp), fun _ => ⟨h0, h1, h2, h3⟩⟩
  choose F hF hFz hFL using hF
  -- a disc next to the basepoint, off the circles and the homotopies
  set O := connectedComponentIn (offTriple a b c) z ∩ (⋃ i, range (F i))ᶜ
  have hclosed : ∀ {g : Fin d → Circle → S}, IsAttachingFamily g z → IsClosed (circleSet g) :=
    fun hg => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hg.1 i).isEmbedding.continuous).isClosed
  have hO : IsOpen O := by
    refine (IsOpen.connectedComponentIn ?_).inter
      (isClosed_iUnion_of_finite fun i => (isCompact_range (hF i)).isClosed).isOpen_compl
    exact (((hclosed hT.2.1).union (hclosed hT.2.2.1)).union (hclosed hT.2.2.2.1)).isOpen_compl
  have hzO : z ∈ O := by
    refine ⟨mem_connectedComponentIn ?_, fun hz => ?_⟩
    · rintro ((hz | hz) | hz)
      exacts [hT.2.1.2.2.2 hz, hT.2.2.1.2.2.2 hz, hT.2.2.2.1.2.2.2 hz]
    · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hz
      exact hFz i p hp
  obtain ⟨p, hp, hpz⟩ : ∃ p ∈ O, p ≠ z := by
    obtain ⟨C, rfl, hC, hCO⟩ := exists_coordinates hO hzO
    have h1 : (1 : ℂ) ∈ (C.coord 0).target := hC ▸ by norm_num [mem_ball_iff_norm]
    refine ⟨(C.coord 0).symm 1, hCO ((C.coord 0).map_target h1), fun h => one_ne_zero (α := ℂ) ?_⟩
    rw [← (C.coord 0).right_inv h1, h, C.coord_point]
  obtain ⟨C, -, hC, hCO⟩ := exists_coordinates (hO.inter isOpen_compl_singleton) ⟨hp, hpz⟩
  have hs : IsHandleSetting (D := hT.diagram hd) C z a b c δ :=
    ⟨hδ, hT, hC, hCO.trans fun _ h => h.1.1, fun h => (hCO h).2 rfl⟩
  refine ⟨ModelSurface C, inferInstance, inferInstance, inferInstance, _, _, _, _,
    ⟨hs.isPointedTriple, hs.hasSubordinatePosition hdisj hL fun i hi => ?_⟩,
    hs.isTripleSignature hσ hτ⟩
  obtain ⟨h0, h1, h2, h3⟩ := hFL i hi
  exact ⟨(hnot i hi).1, F i, hF i, h0, h1, h2, h3, fun p hp =>
    (hCO hp).1.2 (mem_iUnion.2 ⟨i, p, rfl⟩)⟩

/-- There is a triple of genus `d` with `n` components and the signature `σ`. -/
def HasTriple (d n : ℕ) (σ : ℤ) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
    (a b c : Fin d → Circle → S) (z : S),
    IsTwoHandleTriple a b c z n ∧ IsTripleSignature a b c z σ

/-- A component more with the framing `1` or `-1`. -/
theorem HasTriple.add_isUnit {n : ℕ} {σ m : ℤ} (h : HasTriple d n σ) (hd : 0 < d) (hm : IsUnit m) :
    HasTriple (d + 1) (n + 1) (σ + m) := by
  obtain ⟨S, _, _, _, a, b, c, z, h, hσ⟩ := h
  have hs : m = m.sign := by rcases Int.isUnit_iff.1 hm with rfl | rfl <;> rfl
  exact exists_handle hd h hσ (FramedUnknot.isHandleTriple hm)
    ((FramedUnknot.isTripleSignature_iff m m).2 hs)

/-- Any numbers of components more with the framings `1` and `-1`. -/
theorem HasTriple.add {n : ℕ} {σ : ℤ} (h : HasTriple d n σ) (hd : 0 < d) (p q : ℕ) :
    HasTriple (d + p + q) (n + p + q) (σ + p - q) := by
  induction q with
  | zero =>
    induction p with
    | zero => simpa using h
    | succ p ih => simpa [add_assoc] using ih.add_isUnit (by omega) isUnit_one
  | succ q ih =>
    convert ih.add_isUnit (by omega) isUnit_one.neg using 1 <;> omega

/-- **Triples with any number of components** and translates: `p` framings `1`, `q` framings `-1`
and `s` translates. -/
theorem hasTriple (s p q : ℕ) (h : 0 < s + p + q) : HasTriple (s + p + q) (p + q) (p - q) := by
  have hunit : ∀ m : ℤ, IsUnit m → HasTriple 1 1 m := fun m hm =>
    ⟨_, _, _, _, _, _, _, _, (FramedUnknot.isTwoHandleTriple_iff m 1).2 rfl,
      (FramedUnknot.isTripleSignature_iff m m).2
        (by rcases Int.isUnit_iff.1 hm with rfl | rfl <;> rfl)⟩
  rcases s with _ | s
  · rcases p with _ | p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
      convert (hunit (-1) isUnit_one.neg).add one_pos 0 q using 1 <;> omega
    · convert (hunit 1 isUnit_one).add one_pos p q using 1 <;> omega
  · have h0 : HasTriple (s + 1) 0 0 := by
      obtain ⟨S, _, _, _, a, b, c, z, ⟨⟨hS, ha, hb, -, hab, -⟩, -⟩, -⟩ :=
        (hunit 1 isUnit_one).add one_pos s 0
      obtain ⟨c, hc, hσ⟩ := exists_isTwoHandleTriple_zero hS ha hb hab
      rw [add_comm s 1]
      exact ⟨S, _, _, _, a, b, c, z, hc, (hσ 0).2 rfl⟩
    simpa using h0.add s.succ_pos p q

end FloerAnalysis

end
