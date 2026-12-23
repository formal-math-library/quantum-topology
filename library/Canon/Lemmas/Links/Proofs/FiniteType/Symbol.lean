import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.Vassiliev.PositiveFace
import Canon.Lemmas.Vassiliev.SingularCriterion
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.ChordDiagram

/-!
# The two definitions of the symbol of a Vassiliev invariant

A singular link with one component, given by a closed curve of period `2π`, has the same chord
diagram as its form of period one, and its positive resolutions are the resolutions of that form.
So the two definitions of the symbol of a knot invariant agree. In `Vassiliev.IsSymbol` the
invariant is assumed to have order at most `d`; in `Canon.IsSymbol` this is a consequence, as the
alternating sum over a cube of dimension `d + 1` is the difference of those over two opposite
faces, which belong to one chord diagram.

## Main results

* `Published.Links.IsSymbol.hasChordDiagram_iff`: `Canon.SingularKnot.HasChordDiagram` is the
  relation of a singular knot to its chord diagram `Knot.MarkedSingularLink.chordDiagram`.
* `Published.Links.IsSymbol.isSymbol_iff`: a function of knot types has a given symbol in one sense
  exactly when it has it in the other.
* `Published.Links.IsSymbol.isSymbol`: every function of links with one component that has a
  symbol is a function of knot types, so that the two notions agree on all functions.
-/

noncomputable section

open scoped Manifold
open Function Finset Real Knot Vassiliev

namespace Published.Links.IsSymbol

variable {n k d : ℕ} (K : MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k)

/-- A foot of a chord of a singular link with one component and the parameter of the branch that
ends there are parameters of one point of the circle. -/
theorem sameParam_chordEnds (j : Fin k) (b : Bool) :
    SameParam ((0 : Fin 1), (K.chordEnds j b).2) (K.branch j b) := by
  refine ⟨Subsingleton.elim _ _, -toIcoDiv two_pi_pos 0 (K.branch j b).2, ?_⟩
  have h := self_sub_toIcoMod_eq_mul two_pi_pos 0 (K.branch j b).2
  push_cast
  show toIcoMod two_pi_pos 0 (K.branch j b).2 - (K.branch j b).2 = _
  linear_combination -h

/-- The curve of a singular link takes the `j`-th double point as value at both feet of the `j`-th
chord. -/
theorem apply_chordEnds (j : Fin k) (b : Bool) :
    K 0 (K.chordEnds j b).2 = K (K.branch j b).1 (K.branch j b).2 :=
  K.apply_eq_of_sameParam (sameParam_chordEnds K j b)

/-- The parameters in `[0, 1)` of the double points of the period-one form of a singular link are
the coordinates of the feet of its chords, divided by `2π`. -/
theorem exists_chordEnds_eq_iff (s : ℝ) :
    (∃ x : Fin k × Bool, (K.chordEnds x.1 x.2).2 = 2 * π * s) ↔
      s ∈ Set.Ico 0 1 ∧ K.toPeriodOneSingularKnot.toFun s ∈
        K.toPeriodOneSingularKnot.doublePoints := by
  rw [K.mem_doublePoints_toPeriodOne, K.toPeriodOneSingularKnot_toFun]
  have hmem : s ∈ Set.Ico (0 : ℝ) 1 ↔ 2 * π * s ∈ Set.Ico 0 (2 * π) := by
    rw [Set.mem_Ico, Set.mem_Ico, mul_nonneg_iff_of_pos_left two_pi_pos,
      mul_lt_iff_lt_one_right two_pi_pos]
  rw [hmem]
  constructor
  · rintro ⟨⟨j, b⟩, h⟩
    rw [← h]
    exact ⟨toIcoMod_mem_Ico' two_pi_pos _, j, by
      rw [apply_chordEnds, K.apply_branch_eq_iff]⟩
  · rintro ⟨hs, j, hj⟩
    have hfoot : ∀ (j : Fin k) (b : Bool), SameParam ((0 : Fin 1), 2 * π * s) (K.branch j b) →
        (K.chordEnds j b).2 = 2 * π * s := by
      rintro j b ⟨-, m, hm⟩
      refine (toIcoMod_eq_iff two_pi_pos).2 ⟨by rwa [zero_add], -m, ?_⟩
      simp only at hm
      rw [zsmul_eq_mul]
      push_cast
      linear_combination -hm
    by_cases h : SameParam ((0 : Fin 1), 2 * π * s) (K.branch j true)
    · exact ⟨(j, true), hfoot j true h⟩
    · obtain ⟨l, b, hl, -⟩ := K.exists_branch_of_eq hj.symm h
      exact ⟨(l, b), hfoot l b hl⟩

/-- The chord diagram of the period-one form of a singular link with one component is the chord
diagram of the singular link. -/
theorem ofOther_eq_chordDiagram
    {D : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle n}
    (h : K.toPeriodOneSingularKnot.HasChordDiagram D) :
    ChordDiagram.OnCircles.ofOther (k := 1) D = K.chordDiagram := by
  obtain ⟨t, a, w, ht, hr, ha, hw, rfl⟩ := h
  have hq : ∀ i, ∃ x : Fin k × Bool, (K.chordEnds x.1 x.2).2 = 2 * π * t i := fun i =>
    (exists_chordEnds_eq_iff K _).2 ((hr _).1 ⟨i, rfl⟩)
  choose q hq using hq
  have haq : ∀ i j, a i = a j ↔ (q i).1 = (q j).1 := by
    intro i j
    rw [ha, K.toPeriodOneSingularKnot_toFun, K.toPeriodOneSingularKnot_toFun, ← hq, ← hq,
      apply_chordEnds, apply_chordEnds, K.apply_branch_eq_iff]
  have hsurj : Surjective a := by
    intro c
    have h : 0 < ∑ x, (w.word x).count c := by rw [w.count_eq_two]; omega
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    rcases x with x | x
    · rw [Subsingleton.elim x 0, hw] at hx
      exact (List.mem_ofFn' _ _).1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero hx))
    · exact x.elim0
  choose r hr' using hsurj
  have hword : ChordDiagram.endpointWords K.chordEnds 0 =
      (List.ofFn q).map fun x => (x.1 : ℕ) := by
    refine ChordDiagram.endpointWords_eq_map_of_pairwise_lt _ _ (fun x => ?_) ?_
    · refine iff_of_true ((List.mem_ofFn' _ _).2 ?_) (Subsingleton.elim _ _)
      obtain ⟨i, hi⟩ := (hr ((2 * π)⁻¹ * (K.chordEnds x.1 x.2).2)).2
        ((exists_chordEnds_eq_iff K _).1 ⟨x, (mul_inv_cancel_left₀ two_pi_pos.ne' _).symm⟩)
      refine ⟨i, K.chordEnds_injective ?_⟩
      show (K.chordEnds (q i).1 (q i).2).2 = (K.chordEnds x.1 x.2).2
      rw [hq, hi, mul_inv_cancel_left₀ two_pi_pos.ne']
    · rw [List.pairwise_ofFn]
      intro i j hij
      rw [hq, hq]
      exact mul_lt_mul_of_pos_left (ht hij) two_pi_pos
  rw [K.chordDiagram_eq_ofEndpoints_chordEnds, ChordDiagram.ofEndpoints]
  refine ChordDiagram.OnCircles.ofOther_mk_eq _ w (fun c => ((q (r c)).1 : ℕ)) ?_ fun c => ?_
  · intro c c' h
    rw [← hr' c, ← hr' c', haq]
    exact Fin.val_injective h
  · rw [Subsingleton.elim c 0, hword, hw, List.map_ofFn, List.map_ofFn]
    congr 1
    funext i
    exact congrArg Fin.val ((haq _ _).1 (hr' (a i)).symm)

/-- The period-one form of a singular link with one component has the chord diagram `D` exactly
when `D` is the chord diagram of the singular link. -/
theorem hasChordDiagram_iff
    (D : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle k) :
    K.toPeriodOneSingularKnot.HasChordDiagram D ↔
      ChordDiagram.OnCircles.ofOther (k := 1) D = K.chordDiagram := by
  refine ⟨ofOther_eq_chordDiagram K, fun h => ?_⟩
  obtain ⟨D', hD'⟩ : ∃ D' : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle k,
      K.toPeriodOneSingularKnot.HasChordDiagram D' := by
    have key : ∀ m, m = K.toPeriodOneSingularKnot.numDoublePoints →
        ∃ D' : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle m,
          K.toPeriodOneSingularKnot.HasChordDiagram D' := by
      rintro _ rfl
      exact Canon.SingularKnot.exists_hasChordDiagram_numDoublePoints _
    exact key k K.numDoublePoints_toPeriodOne.symm
  rwa [← ChordDiagram.OnCircles.ofOther_injective (k := 1)
    ((ofOther_eq_chordDiagram K hD').trans h.symm)]

/-- An isotopy invariant of links with one component is a function of knot types, in one way. -/
theorem existsUnique_type_eq {B : Type*} {w : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → B}
    (hw : ∀ L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB L' → w L = w L') :
    ∃! v : Canon.KnotType → B,
      w = fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => v L.toPeriodOneKnot.type := by
  have hsurj : ∀ κ : Canon.KnotType, ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot.type = κ := fun κ => by
    obtain ⟨K, rfl⟩ := Quotient.exists_rep κ
    exact Link.exists_toPeriodOneKnot_type_eq K
  refine ⟨fun κ => w (hsurj κ).choose, funext fun L => hw _ _ ?_, fun v hv => funext fun κ => ?_⟩
  · exact (Link.type_toPeriodOneKnot_eq_iff.1 (hsurj L.toPeriodOneKnot.type).choose_spec).symm
  · rw [hv]
    exact congrArg v (hsurj κ).choose_spec.symm

variable {A : Type*} [AddCommGroup A]

variable {K} in
/-- The alternating sum over the resolutions of the period-one form of a singular link is the
alternating sum over any positive resolution of the singular link. -/
theorem resolutionSum_eq_of_isPositiveResolution
    {T : (Fin k → Bool) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (v : Canon.KnotType → A)
    {κ : (K.toPeriodOneSingularKnot.doublePoints → ℤˣ) → Canon.KnotType}
    (hκ : ∀ ε, K.toPeriodOneSingularKnot.IsResolution ε (κ ε)) :
    K.toPeriodOneSingularKnot.resolutionSum κ v = ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card • v (T ε).toPeriodOneKnot.type := by
  obtain ⟨F, hF, hpos, hTF⟩ := hT
  rw [K.resolutionSum_toPeriodOne]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [(hκ _).unique (hF.isResolution_link hpos ε)]
  congr 3
  exact congrArg _ (Link.ext fun i t => (hTF ε i t).symm)

/-- An invariant whose alternating sums over the positive resolutions of the singular knots with
`d` double points depend only on the chord diagram has order at most `d`. -/
theorem isVassilievOfOrderLE_of_forall_sum_eq
    {v : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB L' → v L = v L')
    (h : ∀ (K K' : MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 d)
      (T T' : (Fin d → Bool) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      K.IsPositiveResolution T → K'.IsPositiveResolution T' → K.chordDiagram = K'.chordDiagram →
        ∑ ε, (-1 : ℤ) ^ Cube.numFalse ε • v (T ε) = ∑ ε, (-1 : ℤ) ^ Cube.numFalse ε • v (T' ε)) :
    Link.IsVassilievOfOrderLE d v := by
  refine Link.isVassilievOfOrderLE_of_exists_isPositiveResolution d v hv fun k K hk => ?_
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  refine ⟨T, hT, ?_⟩
  have he : Injective (Fin.castLE hk.le) := Fin.castLE_injective hk.le
  set s : Finset (Fin k) := univ.image (Fin.castLE hk.le) with hs
  have hi : (⟨d, hk⟩ : Fin k) ∉ s := by
    rw [hs, mem_image]
    rintro ⟨i, -, hi⟩
    exact i.isLt.ne (congrArg Fin.val hi)
  have hface : ∀ ε, Cube.faceSum (fun η => v (T η)) s ε =
      ∑ η, (-1 : ℤ) ^ Cube.numFalse η • v (T (extend (Fin.castLE hk.le) η ε)) := by
    intro ε
    have h1 := Cube.faceSum_comp_extend he (fun η => v (T η)) ε univ (ε ∘ Fin.castLE hk.le)
    have h2 : extend (Fin.castLE hk.le) (ε ∘ Fin.castLE hk.le) ε = ε := by
      funext j
      by_cases hj : ∃ l, Fin.castLE hk.le l = j
      · obtain ⟨l, rfl⟩ := hj
        exact he.extend_apply _ _ _
      · exact extend_apply' _ _ _ hj
    rw [Cube.faceSum_univ, h2] at h1
    exact h1.symm
  have hconst : ∀ ε ε', Cube.faceSum (fun η => v (T η)) s ε =
      Cube.faceSum (fun η => v (T η)) s ε' := by
    intro ε ε'
    obtain ⟨K₁, hb₁, h₁⟩ := hT.exists_face he ε
    obtain ⟨K₂, hb₂, h₂⟩ := hT.exists_face he ε'
    rw [hface, hface]
    refine h K₁ K₂ _ _ h₁ h₂ ?_
    simp only [MarkedSingularLink.chordDiagram, hb₁, hb₂]
  have hzero : ∀ ε, Cube.faceSum (fun η => v (T η)) (insert ⟨d, hk⟩ s) ε = 0 := fun ε => by
    rw [Cube.faceSum_insert _ hi, hconst _ (update ε ⟨d, hk⟩ false), sub_self]
  have := Cube.faceSum_eq_zero_of_subset (subset_univ _) hzero fun _ => true
  rwa [Cube.faceSum_univ] at this

variable {K} in
/-- The values of a symbol are the alternating sums over the positive resolutions of the singular
links with one component. -/
theorem sum_eq_of_isSymbol {v : Canon.KnotType → A}
    {f : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle d → A}
    (h : Canon.IsSymbol d v f) {T : (Fin k → Bool) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T)
    {D : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle d}
    (hD : ChordDiagram.OnCircles.ofOther (k := 1) D = K.chordDiagram) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
      v (T ε).toPeriodOneKnot.type = f D := by
  obtain rfl : d = k := by
    rw [← ChordDiagram.OnCircles.order_ofOther (k := 1) D, hD]
    exact ChordDiagram.order_ofEndpoints _
  have hκ : ∀ σ, K.toPeriodOneSingularKnot.IsResolution σ
      (T (K.signsEquiv.symm σ)).toPeriodOneKnot.type := by
    obtain ⟨F, hF, hpos, hTF⟩ := hT
    intro σ
    have h := hF.isResolution_link hpos (K.signsEquiv.symm σ)
    rw [Equiv.apply_symm_apply] at h
    rwa [show T (K.signsEquiv.symm σ) = hF.link _ (MarkedSingularLink.IsUnfolding.corner_ne_zero _)
      from Link.ext fun i t => hTF _ i t]
  rw [← resolutionSum_eq_of_isPositiveResolution hT v hκ]
  exact h _ D ((hasChordDiagram_iff K D).2 hD) _ hκ

/-- `Canon.IsSymbol` is `Vassiliev.IsSymbol` for functions of knot types, the chord diagrams on a
circle of the two definitions being identified by `ChordDiagram.otherEquiv`. -/
theorem isSymbol_iff (d : ℕ) (v : Canon.KnotType → A)
    (f : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle d → A) :
    Vassiliev.IsSymbol d
        (fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => v L.toPeriodOneKnot.type)
        (fun D => f ((ChordDiagram.otherEquiv 1 d).symm D)) ↔
      Canon.IsSymbol d v f := by
  constructor
  · intro h S D hD κ hκ
    obtain ⟨k, K, rfl⟩ := MarkedSingularLink.exists_toPeriodOneSingularKnot_eq S
    obtain ⟨T, hT⟩ := exists_isPositiveResolution K
    rw [resolutionSum_eq_of_isPositiveResolution hT v hκ]
    have := (h (ChordDiagram.otherEquiv 1 d D)).2 k K T (ofOther_eq_chordDiagram K hD).symm hT
    simpa only [Equiv.symm_apply_apply] using this
  · rintro h ⟨D, rfl⟩
    refine ⟨isVassilievOfOrderLE_of_forall_sum_eq
      (fun L L' e => congrArg v (Link.type_toPeriodOneKnot_eq_iff.2 e))
      fun K K' T T' hT hT' hK => ?_, fun k K T hK hT => sum_eq_of_isSymbol h hT ?_⟩
    · obtain ⟨D', hD'⟩ := ChordDiagram.OnCircles.exists_ofOther_eq K.chordDiagram
        (ChordDiagram.order_ofEndpoints K.chordEnds)
      exact (sum_eq_of_isSymbol h hT hD').trans (sum_eq_of_isSymbol h hT' (hD'.trans hK)).symm
    · rw [hK, ← ChordDiagram.coe_otherEquiv, Equiv.apply_symm_apply]

/-- **Symbols of knot invariants.** `Canon.IsSymbol` is `Vassiliev.IsSymbol` for links with one
component: the functions `w` of such links that have a symbol `g` in order `d` in the sense of
`Vassiliev.IsSymbol` are the functions `v` of knot types that have the symbol `g` in the sense of
`Canon.IsSymbol`, each `w` coming from exactly one `v`. The chord diagrams with `d` chords on a
circle of the two definitions are identified by `ChordDiagram.otherEquiv`. -/
theorem isSymbol (d : ℕ) (w : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (g : {D : ChordDiagram.OnCircles 1 // D.order = d} → A) :
    Vassiliev.IsSymbol d w g ↔ ∃! v : Canon.KnotType → A,
      (w = fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => v L.toPeriodOneKnot.type) ∧
        Canon.IsSymbol d v fun D => g (ChordDiagram.otherEquiv 1 d D) := by
  have key : ∀ v : Canon.KnotType → A,
      Vassiliev.IsSymbol d
          (fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => v L.toPeriodOneKnot.type) g ↔
        Canon.IsSymbol d v fun D => g (ChordDiagram.otherEquiv 1 d D) := fun v => by
    rw [← isSymbol_iff]
    simp only [Equiv.apply_symm_apply]
  constructor
  · intro h
    have hD := ChordDiagram.order_ofEndpoints fun (_ : Fin d) (_ : Bool) => ((0 : Fin 1), (0 : ℝ))
    obtain ⟨v, rfl, hv⟩ := existsUnique_type_eq (h ⟨_, hD⟩).1.1
    exact ⟨v, ⟨rfl, (key v).1 h⟩, fun v' h' => hv v' h'.1⟩
  · rintro ⟨v, ⟨rfl, hv⟩, -⟩
    exact (key v).2 hv

end Published.Links.IsSymbol
