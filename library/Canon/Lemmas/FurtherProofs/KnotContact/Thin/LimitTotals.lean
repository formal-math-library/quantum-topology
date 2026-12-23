/-
The numbers of discs with a direct word, for structures near that of the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DirectCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials

/-!
# Numbers of discs near the model

For regular structures near that of the quadric, with given capping operators, the number of discs
from a chord to a direct word is always the same.

## Main definitions

* `KnotContact.Thin.HasLimitTotal cap c w k`: this number is `k`.

## Main results

* `KnotContact.Thin.exists_hasLimitTotal`: there is such a number.
* `KnotContact.Thin.HasLimitTotal.eventually_associated`: it is the same for all differentials, up
  to sign.
-/

open ComplementaryLemmas (lineWord)
open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

open ContactCurves.ConormalDGA

variable {K : SpaceKnot} (cap : ReebChord K → EndOperator)

/-- The rigid discs for the structure `J` with the chord `c` at infinity sum up to `x`. -/
def IsChordSum (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K)
    (x : FreeAlgebra Coefficient (ReebChord K)) : Prop :=
  ∃ (N : ℝ → Space) (hN : IsSeifertNormal K N) (path : ∀ c, FramedPath K N c)
    (C : ∀ c : ReebChord K, FramedCapping J c), (∀ c, (C c).toEndOperator = cap c) ∧
    IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign C σ ∧ D.HasFramedWeight hN path m) lineWord x

/-- For regular structures near the model there are `k` discs from the chord `c` to the word `w`. -/
def HasLimitTotal (c : ReebChord K) (w : List (ReebChord K)) (k : ℤ) : Prop :=
  ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
    (∀ j, IsStandardRegular K (J j)) →
    ∀ᶠ j in atTop, ∀ x, IsChordSum cap (J j) c x → wordTotal w x = k

variable {cap} {c : ReebChord K} {w : List (ReebChord K)}

/-- The number of discs does not depend on the normal and on the framed paths. -/
private theorem IsChordSum.wordTotal_eq {J : Phase → Phase →L[ℝ] Phase}
    {x y : FreeAlgebra Coefficient (ReebChord K)} (hx : IsChordSum cap J c x)
    (hy : IsChordSum cap J c y) (w : List (ReebChord K)) : wordTotal w x = wordTotal w y := by
  classical
  obtain ⟨N, hN, path, C, hC, n, D, s, m, hD, hinj, hall, rfl⟩ := hx
  obtain ⟨N', hN', path', C', hC', n', D', s', m', hD', hinj', hall', rfl⟩ := hy
  obtain rfl : C = C' := funext fun c =>
    FramedCapping.toEndOperator_injective ((hC c).trans (hC' c).symm)
  have hword (D : ConeDisc K J) :
      lineWord D = ((List.ofFn D.negative).map (FreeAlgebra.ι Coefficient)).prod := by
    rw [lineWord, List.map_ofFn]
    rfl
  simp only [map_sum, hword, wordTotal_single_smul]
  exact sum_classes_eq (V := ℤˣ) (same := ConeDisc.IsSame)
    (value := fun D v => D.HasFramedSign C v) isSame_trans (fun h h' => h.eq h')
    (fun v D => if w = List.ofFn D.negative then (v : ℤ) else 0)
    (fun v h => by
      obtain ⟨_, _, _, _, _, hn, _, hi, _⟩ := h
      rw [List.ofFn_congr hn.symm]
      simp only [(hi _).1])
    (fun i => ⟨(hD i).1, (hD i).2.1⟩) (fun j => (hD' j).1) hinj hinj'
    (fun E hE => (hall E hE).imp fun _ h => ⟨h.1, h.2.1⟩)
    fun E hE => (hall' E hE).imp fun _ h => ⟨h.1, h.2.1⟩

section

variable {p : Space} (hp : HasMorseLinkChords K p)
  (hl : HasSimpleLines (unitConormal K ∪ unitFibre p)) (hR : (∀ s, ‖K 0 s‖ < 3) ∧ ‖p‖ < 3)
  (hcap : ∀ c, ∃ C : FramedCapping modelStructure c, C.toEndOperator = cap c)
  (hw : w.length ≤ 1) (h : IsDirect modelStructure c w)
include hp hl hR hcap

/-- Regular structures near the model, with the sums of all chords. -/
private theorem exists_sums : ∃ (S : LinkCoordinates K p) (path : ∀ c, FramedPath K S.normal c)
    (J : ℕ → Phase → Phase →L[ℝ] Phase) (C : ∀ j (c : ReebChord K), FramedCapping (J j) c)
    (d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)),
    StructureTendsto 3 J modelStructure ∧ (∀ j, IsStandardRegular K (J j)) ∧
    (∀ j c, (C j c).toEndOperator = cap c) ∧
    ∀ j c, IsSumOverClasses (fun D : ConeDisc K (J j) => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign (C j) σ ∧ D.HasFramedWeight S.isSeifertNormal path m)
      lineWord (d j c) := by
  obtain ⟨J, hJ, h⟩ := exists_isRegularStructure (ι := Unit) (fun _ => hp) (fun _ => hl) fun _ => hR
  have h1 (j c) : ∃ C : FramedCapping (J j) c, C.toEndOperator = cap c := by
    obtain ⟨C, hC⟩ := hcap c
    exact hC ▸ (h j ()).2 C
  choose C hC using h1
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, R, hR, hp.notMem⟩
  let path (c : ReebChord K) : FramedPath K N c := (hR.nonempty_framedPath hN c).some
  choose d hd using fun j => exists_isSumOverClasses (h j ()).1 hp S path (C j)
  exact ⟨S, path, J, C, d, hJ, fun j => (h j ()).1, hC, hd⟩

include hw h

/-- **The number of discs** with a direct word. -/
theorem exists_hasLimitTotal : ∃ k, HasLimitTotal cap c w k := by
  obtain ⟨S, path, J₀, C₀, d₀, hJ₀, hreg, hC₀, hd₀⟩ := exists_sums hp hl hR hcap
  have key {J : ℕ → Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto 3 J modelStructure)
      (hJreg : ∀ j, IsStandardRegular K (J j)) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
      {x : ℕ → FreeAlgebra Coefficient (ReebChord K)} (hx : ∀ j, IsChordSum cap (J j) c (x j)) :
      ∀ᶠ j in atTop, wordTotal w (x j) = wordTotal w (d₀ (i j) c) := by
    choose N hN path' C hC hx' using fun j => hx j
    choose d hd using fun j => exists_isSumOverClasses (hJreg j) hp S path (C j)
    have h2 := eventually_wordCoeff_eq hp.pure hJ (hJ₀.comp hi) isAdmissible_modelStructure hJreg
      (fun j => hreg (i j)) S.isSeifertNormal path hC (fun j => hC₀ (i j)) hd
      (fun j => hd₀ (i j)) hw h
    filter_upwards [h2] with j hj
    exact ((hx j).wordTotal_eq ⟨_, _, path, C j, hC j, hd j c⟩ w).trans (congrArg total hj)
  obtain ⟨k, hk⟩ : ∃ k, ∀ᶠ j in atTop, wordTotal w (d₀ j c) = k := by
    refine eventuallyConst_iff_exists_eventuallyEq.1 (eventuallyConst_atTop_nat.2
      (eventually_atTop.1 ?_))
    exact (key hJ₀ hreg (tendsto_add_atTop_nat 1) fun j =>
      ⟨_, _, path, C₀ j, hC₀ j, hd₀ j c⟩).mono fun j hj => hj.symm
  refine ⟨k, fun J hJ hJreg => ?_⟩
  by_contra hcon
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at h2
  choose x hx hxk using h2
  have hφ' := hφ.tendsto_atTop
  obtain ⟨j, h3, h4⟩ :=
    ((key (hJ.comp hφ') (fun j => hJreg _) hφ' hx).and (hφ'.eventually hk)).exists
  exact hxk j (h3.trans h4)

/-- **Other differentials** near the model give the same number up to sign. -/
theorem HasLimitTotal.eventually_associated {k : ℤ} (hk : HasLimitTotal cap c w k)
    {J : ℕ → Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto 3 J modelStructure)
    {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hd : ∀ j, IsFramedDifferential K (J j) (d j)) :
    ∀ᶠ j in atTop, Associated (wordTotal w (d j c)) k := by
  obtain ⟨S, path, J₀, C₀, d₀, hJ₀, hreg, hC₀, hd₀⟩ := exists_sums hp hl hR hcap
  have hconst : KnotTendsto (fun _ => K) K :=
    fun m u hu => .of_forall fun _ _ => refl_mem_uniformity hu
  filter_upwards [hk J₀ hJ₀ hreg, eventually_associated_wordCoeff hp.pure hconst hconst hJ hJ₀
    isAdmissible_modelStructure hd (fun j => ⟨hreg j, _, _, C₀ j, path, hd₀ j⟩) (N₀ := id)
    (N := fun _ => id) (N' := fun _ => id) (fun _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) hw ((List.map_id w).symm ▸ h)] with j h1 h2
  rw [← h1 _ ⟨_, _, path, C₀ j, hC₀ j, hd₀ j c⟩]
  simpa using wordTotal_associated h2

end

end KnotContact.Thin

end
