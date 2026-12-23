/-
Closed bands of a 3-manifold with a field which frames their middle lines.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PositivePieces
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingBand

/-!
# Closed bands with a field

Closed bands of a manifold together with a field along them give framed middle lines.  Disjoint
families of such bands are put together, every framed link of an oriented 3-manifold is made of
them, and so are the rings round an axis of coordinates.

## Main definitions

* `FurtherNotions.PointAction.IsFramedBands I B Q`: closed bands `B` with framed middle lines `Q`.

## Main results

* `FurtherNotions.PointAction.IsFramedBands.biUnion`
* `FurtherNotions.PointAction.exists_isFramedBands`
* `FurtherNotions.PointAction.isFramedBands_ring`
-/

noncomputable section

open Set Function Filter Module Bundle
open Canon.Skein.BoxAlgebra (IsFieldAlong coreSet pieceVel pieceWidth)
open Canon.Skein.Encircling (meridianAt)
open Canon.Skein.LineKink (Space framed)
open GilmerMasbaum
open scoped Manifold ContDiff Topology

namespace FurtherNotions.PointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The set `B` is a union of closed bands, and a field along the bands frames their middle lines
by the points `Q`. -/
def IsFramedBands (B : Set M) (Q : Set (TangentBundle I M)) : Prop :=
  ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → M) (W : M → E), Skein.IsBandFamily I b ∧ Skein.bandSet b = B ∧
    (∀ j u, IsFieldAlong I (b j) u W) ∧
    (fun x => (⟨x, W x⟩ : TangentBundle I M)) '' coreSet b = Q

/-- No bands. -/
theorem isFramedBands_empty : IsFramedBands I (∅ : Set M) ∅ := by
  refine ⟨0, fun j => j.elim0, fun _ => 0, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0⟩, eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0,
    fun j => j.elim0, ?_⟩
  rw [show coreSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → M)) = ∅ from
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0, image_empty]

variable {B B' : Set M} {Q Q' : Set (TangentBundle I M)}

/-- The framed points lie on the bands. -/
theorem IsFramedBands.proj_mem (h : IsFramedBands I B Q) {z : TangentBundle I M} (hz : z ∈ Q) :
    z.proj ∈ B := by
  obtain ⟨k, b, W, -, rfl, -, rfl⟩ := h
  obtain ⟨_, ⟨j, s, rfl⟩, rfl⟩ := hz
  exact ⟨j, s, 0, by simp, rfl⟩

/-- Two disjoint families of bands. -/
theorem IsFramedBands.union (h : IsFramedBands I B Q) (h' : IsFramedBands I B' Q')
    (hd : Disjoint B B') : IsFramedBands I (B ∪ B') (Q ∪ Q') := by
  classical
  obtain ⟨k, b, W, hb, rfl, hW, rfl⟩ := h
  obtain ⟨k', b', W', hb', rfl, hW', rfl⟩ := h'
  let V : M → E := fun x => if x ∈ Skein.bandSet b then W x else W' x
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : ∀ j s, V (b j (s, 0)) = W (b j (s, 0)) := fun j s => if_pos ⟨j, s, 0, h0, rfl⟩
  have h2 : ∀ j s, V (b' j (s, 0)) = W' (b' j (s, 0)) := fun j s =>
    if_neg (hd.notMem_of_mem_right ⟨j, s, 0, h0, rfl⟩)
  refine ⟨k + k', Fin.append b b', V, hb.append hb' hd, Skein.bandSet_append b b', fun j u => ?_,
    ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      exact (hW j u).congr (Eventually.of_forall fun s => h1 j s)
    · rw [Fin.append_right]
      exact (hW' j u).congr (Eventually.of_forall fun s => h2 j s)
  · ext z
    constructor
    · rintro ⟨_, ⟨j, s, rfl⟩, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [Fin.append_left]
        exact Or.inl ⟨_, ⟨j, s, rfl⟩, TotalSpace.ext rfl (heq_of_eq (h1 j s).symm)⟩
      · rw [Fin.append_right]
        exact Or.inr ⟨_, ⟨j, s, rfl⟩, TotalSpace.ext rfl (heq_of_eq (h2 j s).symm)⟩
    · rintro (⟨_, ⟨j, s, rfl⟩, rfl⟩ | ⟨_, ⟨j, s, rfl⟩, rfl⟩)
      · exact ⟨_, ⟨Fin.castAdd k' j, s, by rw [Fin.append_left]⟩,
          TotalSpace.ext rfl (heq_of_eq (h1 j s))⟩
      · exact ⟨_, ⟨Fin.natAdd k j, s, by rw [Fin.append_right]⟩,
          TotalSpace.ext rfl (heq_of_eq (h2 j s))⟩

/-- Finitely many disjoint families of bands. -/
theorem IsFramedBands.biUnion {ι : Type*} {s : Finset ι} {B : ι → Set M}
    {Q : ι → Set (TangentBundle I M)} (h : ∀ i ∈ s, IsFramedBands I (B i) (Q i))
    (hd : (s : Set ι).PairwiseDisjoint B) : IsFramedBands I (⋃ i ∈ s, B i) (⋃ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFramedBands_empty
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
    refine (h i (Finset.mem_insert_self i s)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        (hd.subset (Finset.coe_subset.2 (Finset.subset_insert i s)))) ?_
    refine disjoint_iUnion₂_right.2 fun j hj => hd (Finset.mem_insert_self i s)
      (Finset.mem_insert_of_mem hj) fun e => hi (e ▸ hj)

/-- Finitely many families of bands, any two of them disjoint. -/
theorem IsFramedBands.iUnion {ι : Type*} [Finite ι] {B : ι → Set M}
    {Q : ι → Set (TangentBundle I M)} (h : ∀ i, IsFramedBands I (B i) (Q i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    IsFramedBands I (⋃ i, B i) (⋃ i, Q i) := by
  cases nonempty_fintype ι
  simpa using IsFramedBands.biUnion (s := Finset.univ) (fun i _ => h i) fun i _ j _ hij => hd hij

/-- **Framed links are made of such bands.** -/
theorem exists_isFramedBands [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (h3 : finrank ℝ E = 3) (o : Canon.ManifoldOrientation I M) (L : Skein.FramedLink I M) :
    ∃ Q, IsFramedBands I (L : Set M) Q := by
  obtain ⟨k, b, hb, hL⟩ := L.exists_bands
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hper : ∀ (i : Fin k) (n : ℤ) (p : ℝ × ℝ), b i (p.1 + n, p.2) = b i p := fun i n p => by
    have := (show Periodic (fun s => b i (s, p.2)) 1 from fun s => hb.2.1 i s p.2).int_mul n p.1
    rwa [mul_one] at this
  have hli : ∀ i σ, LinearIndependent ℝ ![pieceVel I (b i) σ, pieceWidth I (b i) σ] := fun i σ =>
    (Skein.OtherBridge.injective_mfderiv_iff_linearIndependent (I := I) (M := M) b i σ).1
      (hb.2.2.1 i σ 0 h0)
  obtain ⟨W, -, -, hW⟩ := exists_fieldAlong_pieces h3 o (r₀ := b) (D := fun _ => univ)
    (fun i σ _ => ⟨(hb.1 i).contMDiffAt, hli i σ⟩)
    (fun i i' σ _ σ' _ e => by
      obtain ⟨rfl, -, n, rfl⟩ := hb.2.2.2.1 i i' σ 0 σ' 0 h0 h0 e
      refine ⟨1, 1, by norm_num, Eventually.of_forall fun p => (hper i n p).symm.trans ?_⟩
      exact congrArg (b i) (Prod.ext (by simp; ring) (by simp)))
    (r := b) (K := fun _ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)
    (fun i s _ => ⟨i, s, 1, 1, mem_univ _, by norm_num, Eventually.of_forall fun p => by simp⟩)
    (K₀ := ∅) (U₀ := ∅) isClosed_empty isOpen_empty (empty_subset _) (Z := fun _ => 0)
    (by simp) (by simp)
  refine ⟨_, k, b, W, hb, hL.symm, fun i u => hW i u (mem_univ _) ⟨i, Int.fract u,
    ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩, rfl⟩
  have := hper i ⌊u⌋ (Int.fract u, 0)
  rw [Int.fract_add_floor] at this
  exact this.symm

omit [IsManifold I ∞ M] in
/-- Shifted coordinates frame a point like the coordinates at the shifted point. -/
theorem framed_comp_add {ψ : Space → M} (hψ : ContMDiff (𝓡 3) I ∞ ψ) (c : Space)
    (q : Space × Space) : framed I (fun p => ψ (p + c)) q = framed I ψ (q.1 + c, q.2) := by
  have h := mfderiv_comp q.1 (g := ψ) (f := fun p : Space => p + c)
    (hψ.mdifferentiableAt (by simp))
    ((contDiff_id.add contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id] at h
  exact TotalSpace.ext rfl (heq_of_eq (congrArg (fun A : Space →L[ℝ] E => A q.2) h))

/-- **A ring** round the second axis of coordinates, at the level `t` and of the half width `η`. -/
theorem isFramedBands_ring {ψ : Space → M} (hψ : ContMDiff (𝓡 3) I ∞ ψ) (hinj : Injective ψ)
    (himm : ∀ p, Injective (mfderiv (𝓡 3) I ψ p)) (hI : ∀ p, I.IsInteriorPoint (ψ p)) {t η : ℝ}
    (hη : 0 < η) :
    IsFramedBands I (ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1 - t| ≤ η})
      (framed I ψ '' meridianAt t) := by
  set c : Space := !₂[0, t, 0] with hc
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun p : Space => p + c :=
    (contDiff_id.add contDiff_const).contMDiff
  have hψ' : ContMDiff (𝓡 3) I ∞ fun p => ψ (p + c) := hψ.comp hs
  have hinj' : Injective fun p => ψ (p + c) := hinj.comp (add_left_injective c)
  have himm' : ∀ p, Injective (mfderiv (𝓡 3) I (fun p => ψ (p + c)) p) := fun p v w h => by
    have e : ∀ v : Space, (mfderiv (𝓡 3) I (fun p => ψ (p + c)) p v : E) =
        mfderiv (𝓡 3) I ψ (p + c) v := fun v =>
      eq_of_heq (TotalSpace.ext_iff.1 (framed_comp_add hψ c (p, v))).2
    exact himm (p + c) ((e v).symm.trans (h.trans (e w)))
  obtain ⟨W, hW, hcore⟩ := exists_ringField hψ' hinj' himm' hη
  refine ⟨1, _, W, isBandFamily_ringBand hψ' hinj' himm' (fun p => hI _) hη, ?_, hW,
    hcore.trans ?_⟩
  · have hpt : ∀ u w, axialPt 0 η (u, w) + c =
        !₂[3 / 4 * Real.cos (2 * Real.pi * u), t + η * w, -(3 / 4 * Real.sin (2 * Real.pi * u))] :=
      fun u w => by
        ext i
        fin_cases i <;> simp [axialPt, hc, Canon.Skein.Encircling.graphPt,
          Canon.Skein.Encircling.polarPt]
        ring
    ext x
    constructor
    · rintro ⟨j, u, w, hw, rfl⟩
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [hpt]
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
        simp
        linarith
      · rw [hpt]
        simp [abs_mul, abs_of_pos hη]
        exact mul_le_of_le_one_right hη.le hw
    · rintro ⟨q, ⟨hq, ht⟩, rfl⟩
      obtain ⟨u, hu⟩ := Skein.CircleBand.range_curve.ge
        (show ‖(⟨4 / 3 * q 0, -(4 / 3 * q 2)⟩ : ℂ)‖ = 1 by
          rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
          linear_combination 16 / 9 * hq)
      have h0 : Real.cos (2 * Real.pi * u) = 4 / 3 * q 0 := by
        simpa [Skein.CircleBand.curve, Complex.exp_re] using congrArg Complex.re hu
      have h2 : Real.sin (2 * Real.pi * u) = -(4 / 3 * q 2) := by
        simpa [Skein.CircleBand.curve, Complex.exp_im] using congrArg Complex.im hu
      refine ⟨0, u, (q 1 - t) / η, ?_, congrArg ψ ((hpt u _).trans ?_)⟩
      · rw [abs_div, abs_of_pos hη]
        exact (div_le_one hη).2 ht
      · rw [h0, h2, mul_div_cancel₀ _ hη.ne']
        ext i
        fin_cases i <;> simp <;> ring
  · rw [meridianAt, meridianAt, ← range_comp, ← range_comp]
    refine congrArg range (funext fun u => (framed_comp_add hψ c _).trans ?_)
    congr 2
    ext i
    fin_cases i <;> simp [hc]

end FurtherNotions.PointAction

end
