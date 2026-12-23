import Canon.Lemmas.Links2.Proofs.Montesinos.DrawnCode
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Planar

/-!
# Every tangle word draws a plane tangle diagram

A word of slices from no ends to four ends draws a planar code. Its crossings are those of the word,
from the bottom, and its edges are the pieces of strand between them.

## Main results

* `Published2.Links.TangleWord.exists_drawsTangle`: every word from no ends to four ends draws the
  code of an official tangle diagram.
-/

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram
open Canon.SlicedTangle (PartialCode)

namespace Published2.Links.TangleWord

variable {t : List (TangleEnd Unit)}

/-- The places below a line with four points as the places of a code with four ends, which are
numbered from the right. -/
def placeEquivFour (c : ℕ) (ht : t.length = 4) :
    (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd Unit)).length ⊕ Fin t.length) ≃
      (Fin c × Fin 4) ⊕ Fin 4 :=
  Equiv.sumCongr (Equiv.refl _)
    ((Equiv.emptySum (Fin 0) _).trans ((finCongr ht).trans Fin.revPerm))

/-- The part of a diagram below a line with four points, as a code with four ends. -/
def codeOf (p : PartialCode ([] : List (TangleEnd Unit)) t) (ht : t.length = 4) :
    UnorientedVirtualTangleDiagram 4 where
  numCrossings := p.1
  numFreeCircles := p.2.2.1
  edge := (placeEquivFour p.1 ht).permCongr p.2.2.2.1
  edge_edge x := by simp [Equiv.permCongr_apply, p.2.2.2.2.1]
  edge_ne x h := by
    have h' := p.2.2.2.2.2 ((placeEquivFour p.1 ht).symm x)
    rw [Equiv.permCongr_apply, ← Equiv.eq_symm_apply] at h
    rw [h] at h'
    simp at h'

/-- The elements of `ZMod 2` as truth values. -/
private def toBool : ZMod 2 ≃ Bool := finTwoEquiv

open scoped Classical in
/-- The labellings of the code are those of the part of the diagram. -/
theorem pinCount_codeOf (p : PartialCode ([] : List (TangleEnd Unit)) t) (ht : t.length = 4)
    (f : (codeOf p ht).Place → ZMod 2) (F : ℕ → Fin 4 → Bool)
    (hF : ∀ x : Fin p.1 × Fin 4, F x.1 x.2 = toBool (f (.inl x))) :
    pinCount (codeOf p ht) f =
      p.weight F fun j => toBool (f (.inr (Fin.rev (finCongr ht j)))) := by
  have hf : ∀ x,
      PartialCode.placeLabels F (fun j => toBool (f (.inr (Fin.rev (finCongr ht j))))) x =
        toBool (f (placeEquivFour p.1 ht x)) := by
    rintro (x | x | x)
    · exact hF x
    · exact x.elim0
    · rfl
  rw [pinCount, PartialCode.weight]
  refine if_congr ⟨fun h x => ?_, fun h y => toBool.injective ?_⟩ rfl rfl
  · have := h (placeEquivFour p.1 ht x)
    rw [hf, hf, ← this]
    exact congrArg (fun y => toBool (f (placeEquivFour p.1 ht (p.2.2.2.1 y))))
      ((placeEquivFour p.1 ht).symm_apply_apply x).symm
  · obtain ⟨x, rfl⟩ := (placeEquivFour p.1 ht).surjective y
    have := h x
    rw [hf, hf] at this
    refine Eq.trans ?_ this
    exact congrArg (fun y => toBool (f (placeEquivFour p.1 ht (p.2.2.2.1 y))))
      ((placeEquivFour p.1 ht).symm_apply_apply x)

/-- The crossings of a word, from the bottom, each with its slot at the lower right corner. -/
def slotList (v : Oriented) (n : ℕ) : List (Fin n × Fin 4) :=
  (List.finRange n).map fun j => (j, -(slots v).getD j 0)

theorem map_fst_slotList (v : Oriented) (n : ℕ) :
    (slotList v n).map Prod.fst = List.finRange n := by
  simp [slotList, Function.comp_def]

theorem flags_eq_slotList {v : Oriented} {n : ℕ} (hn : n = (slots v).length) :
    flags (forget v) = (slotList v n).map fun x => decide (x.2 = 0 ∨ x.2 = 2) := by
  subst hn
  rw [flags_forget, slotList, List.map_map]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < (slots v).length := by simpa using h₁
  rw [List.getElem_map, List.getElem_map]
  refine ((by decide : ∀ s : Fin 4, decide (s = 0 ∨ s = 2) = decide (-s = 0 ∨ -s = 2))
    (slots v)[i]).trans (congrArg (fun s => decide (-s = 0 ∨ -s = 2)) ?_)
  simp [hi]

/-- Labels at all crossings of a word, given by a function on numbers. -/
def numberLabels {n : ℕ} (F : Fin n → Fin 4 → ZMod 2) (i : ℕ) (s : Fin 4) : Bool :=
  if hi : i < n then toBool (F ⟨i, hi⟩ s) else false

theorem numberLabels_val {n : ℕ} (F : Fin n → Fin 4 → ZMod 2) (c : Fin n) (s : Fin 4) :
    numberLabels F c s = toBool (F c s) :=
  dif_pos c.2

theorem corners_eq_slotList {v : Oriented} {n : ℕ} (hn : n = (slots v).length)
    (F : Fin n → Fin 4 → ZMod 2) : corners v 0 (numberLabels F) =
      ((slotList v n).map fun x q => F x.1 (q + x.2)).map (toBool ∘ ·) := by
  subst hn
  rw [corners, ← List.map_coe_finRange_eq_range, slotList, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun j _ => funext fun q => ?_
  simp [numberLabels, sub_eq_add_neg]

/-- **The word of a sliced diagram from no ends to four ends draws the code of the diagram.** -/
theorem drawsTangle_codeOf (v : Oriented) (h : SlicedTangle.IsPath [] v t) (ht : t.length = 4) :
    DrawsTangle (codeOf ((PartialCode.initial []).addWord v h) ht) (forget v) := by
  have hn : (codeOf ((PartialCode.initial []).addWord v h) ht).numCrossings = (slots v).length :=
    numCrossings_addWord v h
  refine ⟨ht ▸ isPath_forget h, slotList v _, List.Perm.of_eq (map_fst_slotList v _),
    flags_eq_slotList hn, fun F e => ?_⟩
  refine (labellingCount_eq_pinCount _ F e).trans
    ((pinCount_codeOf ((PartialCode.initial []).addWord v h) ht _ (numberLabels F)
      fun x => numberLabels_val F x.1 x.2).trans ((weight_eq v h _ _).trans ?_))
  refine (congrArg (fun C => Multiset.count _ (threads (forget v) C []))
    (corners_eq_slotList hn F)).trans ?_
  have := threads_map toBool (forget v) ((slotList v _).map fun x q => F x.1 (q + x.2)) []
  rw [List.map_nil] at this
  rw [this, ← (Multiset.count_map_eq_count' (List.map toBool) _
      (List.map_injective_iff.2 toBool.injective) [e 3, e 2, e 1, e 0])]
  refine congrArg₂ Multiset.count (List.ext_getElem (by simp [ht]) fun i h₁ h₂ => ?_) rfl
  have hi : i < 4 := by simpa using h₂
  simp only [List.getElem_ofFn]
  interval_cases i <;> rfl

/-- A code whose one-cycles have face potentials is planar. -/
theorem isPlanar_of_hasFacePotentials {a b : ℕ} (D : UnorientedVirtualTangleDiagram (a + b))
    (h : CombinatorialMapB.HasFacePotentials D.turn D.edge) : D.IsPlanar := by
  let R := VirtualTangle.toRaw D
  refine (VirtualTangle.isPlanar_toRaw_iff D).1 ((R.isPlanar_iff_euler.trans
    (CombinatorialMapB.hasFacePotentials_iff_euler R.rotPerm R.edgePerm R.edge_edge
      R.edge_ne).symm).2
      (h.of_equiv (VirtualTangle.dartEquiv _ a b) ?_ fun x => ?_))
  · rintro (x | i)
    · exact R.rotPerm_apply_inl x
    · refine congrArg (fun j => Sum.inr ((TangleB.RawPD.boundaryEquiv a b).symm j)) ?_
      refine Eq.trans ?_ (VirtualTangle.finRotate_symm_eq i)
      exact congrArg _ ((TangleB.RawPD.boundaryEquiv a b).apply_symm_apply i)
  · exact congrArg (fun y => VirtualTangle.dartEquiv _ a b (D.edge y))
      ((VirtualTangle.dartEquiv _ a b).symm_apply_apply x)

/-- The number of a place of a code with four ends in the part of a diagram below a line. -/
def placeNumber {c : ℕ} : (Fin c × Fin 4) ⊕ Fin 4 → PartialCode.Place
  | .inl x => .inl (x.1, x.2)
  | .inr i => .inr i.rev

/-- A code has face potentials when the flows on it have potentials on the regions. -/
theorem hasFacePotentials_of_exists (D : UnorientedVirtualTangleDiagram 4)
    (h : ∀ z : PartialCode.Place → ℝ, (∀ d, z (placeNumber (D.edge d)) = -z (placeNumber d)) →
      (∀ c : Fin D.numCrossings, ∑ q, z (.inl (c, q)) = 0) → ∃ ψ : PartialCode.Place → ℝ,
        (∀ d, ψ (placeNumber (D.edge d)) = ψ (placeNumber d) + z (placeNumber d)) ∧
        (∀ (c : Fin D.numCrossings) (q : Fin 4), ψ (.inl (c, q + 1)) = ψ (.inl (c, q)) +
          z (.inl (c, q))) ∧ ∀ j < 4, ψ (.inr (j + 1)) = ψ (.inr j) + z (.inr j)) :
    CombinatorialMapB.HasFacePotentials D.turn D.edge := by
  classical
  rintro z ⟨hz, hcyc⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, r q = q := by
    obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact ⟨r, fun q => LinearMap.congr_fun hr q⟩
  let zp : PartialCode.Place → ℝ := fun
    | .inl (i, q) => if h : i < D.numCrossings then z (.inl (⟨i, h⟩, q)) else 0
    | .inr j => if h : j < 4 then z (.inr (Fin.rev ⟨j, h⟩)) else 0
  have hzp : ∀ d, zp (placeNumber d) = z d := by
    rintro (x | i)
    · exact dif_pos x.1.2
    · exact (dif_pos i.rev.2).trans (congrArg (fun j => ((z (.inr j) : ℚ) : ℝ)) (Fin.rev_rev i))
  have hcross : ∀ c : Fin D.numCrossings, ∑ q : Fin 4, z (.inl (c, q)) = 0 := fun c => by
    have := hcyc (Sum.elim (fun x => if x.1 = c then 1 else 0) fun _ => 0)
      (by rintro (x | i) <;> rfl)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at this
    simpa [Finset.sum_ite_irrel] using this
  have houter : ∑ i : Fin 4, z (.inr i) = 0 := by
    have := hcyc (Sum.elim (fun _ => 0) fun _ => 1) (by rintro (x | i) <;> rfl)
    rw [Fintype.sum_sum_type] at this
    simpa using this
  obtain ⟨ψ, h₁, h₂, h₃⟩ := h zp (fun d => by rw [hzp, hzp, hz, Rat.cast_neg]) fun c => by
    have := congrArg (fun q : ℚ => (q : ℝ)) (hcross c)
    rw [Rat.cast_sum, Rat.cast_zero] at this
    exact (Finset.sum_congr rfl fun q _ => hzp (.inl (c, q))).trans this
  have hturn : ∀ d, ψ (placeNumber (D.turn d)) = ψ (placeNumber d) + z d := by
    rintro (x | i)
    · exact (h₂ x.1 x.2).trans (congrArg (ψ _ + ·) (hzp (.inl x)))
    · have h0 := h₃ 0 (by omega)
      have h1 := h₃ 1 (by omega)
      have h2 := h₃ 2 (by omega)
      have h3 := h₃ 3 (by omega)
      have e0 := hzp (.inr 3)
      have e1 := hzp (.inr 2)
      have e2 := hzp (.inr 1)
      have e3 := hzp (.inr 0)
      have e := congrArg (fun q : ℚ => (q : ℝ)) houter
      simp only [Fin.sum_univ_four, Rat.cast_add, Rat.cast_zero] at e
      fin_cases i <;> simp [turn, placeNumber] at * <;> linarith
  refine ⟨fun d => -r (ψ (placeNumber d)), fun d => ?_, fun d => ?_⟩
  · have := congrArg r (hturn (D.edge d))
    rw [h₁, hzp, hz] at this
    simp only [map_add, hr] at this
    simp only [this]
    ring
  · have := congrArg r (h₁ d)
    rw [hzp] at this
    simp only [map_add, hr] at this
    simp only [this]
    ring

/-- The code of the part of a diagram below a line is planar when its flows have potentials. -/
theorem isPlanar_codeOf {p : PartialCode ([] : List (TangleEnd Unit)) t} (hp : p.HasPotential)
    (ht : t.length = 4) : (codeOf p ht).IsPlanar := by
  refine isPlanar_of_hasFacePotentials (a := 2) (b := 2) _
    (hasFacePotentials_of_exists _ fun z hz hc => ?_)
  have hplace : ∀ d, PartialCode.place ((placeEquivFour p.1 ht).symm d) = placeNumber d := by
    rintro (x | i) <;> rfl
  have hedge : ∀ d, PartialCode.place (p.2.2.2.1 ((placeEquivFour p.1 ht).symm d)) =
      placeNumber ((codeOf p ht).edge d) := fun d =>
    (congrArg PartialCode.place ((placeEquivFour p.1 ht).symm_apply_apply _)).symm.trans (hplace _)
  obtain ⟨ψ, h₁, h₂, h₃⟩ := hp z (by
    rintro _ _ ⟨a, rfl, rfl⟩
    obtain ⟨d, rfl⟩ := (placeEquivFour p.1 ht).symm.surjective a
    exact (congrArg z (hedge d)).trans ((hz d).trans (congrArg (fun y => -z y) (hplace d)).symm))
    fun c h => hc ⟨c, h⟩
  refine ⟨ψ, fun d => ?_, fun c q => h₂ c c.2 q, fun j hj => h₃ j (by omega)⟩
  exact h₁ _ _ ⟨(placeEquivFour p.1 ht).symm d, hplace d, hedge d⟩

/-- **Every tangle word draws a plane tangle diagram**: for a word of slices from no ends to four
ends there is an official tangle diagram whose code the word draws. -/
theorem exists_drawsTangle {A : List UnorientedSlice} (hA : UnorientedSlicedTangle.IsPath 0 A 4) :
    ∃ T : TangleB.PD 2 2, DrawsTangle T.toUnoriented A := by
  obtain ⟨N, -, hN, hlift⟩ := exists_ends A hA
  obtain ⟨v, hv, rfl⟩ := hlift fun _ => false
  have ht : (N.map fun p => (((), xor false p.2) : TangleEnd Unit)).length = 4 := by
    rw [List.length_map, hN]
  have hplanar := isPlanar_codeOf
    (PartialCode.hasPotential_addWord v hv PartialCode.hasPotential_initial) ht
  refine ⟨VirtualTangle.ofUnoriented (a := 2) (b := 2) _ hplanar, ?_⟩
  rw [VirtualTangle.toUnoriented_ofUnoriented (a := 2) (b := 2)]
  exact drawsTangle_codeOf v hv ht

end Published2.Links.TangleWord
