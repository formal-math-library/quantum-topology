/-
Words of chord diagrams, and one open diagram at each of their chords.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Frame
import Canon.Lemmas.ChordDiagram.Code

/-!
# Words of chord diagrams

## Main statements

* `Jacobi.prod_atChord_component_mem`, `Jacobi.recolourHom_prod`: one open diagram at each chord.
* `Jacobi.exists_word_order`: every chord diagram is that of a word in the letters below its order.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram ChordDiagram

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
  (hβ : IsTwoLegged k β) {n : ℕ}

include hβ in
/-- The product of one term for each chord is chordwise of the whole degree. -/
theorem prod_atChord_component_mem {N : ℕ} {d : Fin n → ℕ}
    (hd : d ∈ Finset.Nat.antidiagonalTuple n N) :
    (List.ofFn fun i => atChord k i (GradedCompletion.component _ (d i) β)).prod ∈
      chordwisePart k (fun _ => 1) N :=
  Finset.Nat.mem_antidiagonalTuple.mp hd ▸
    prod_atChord_mem fun i => atChord_component_mem hβ i (d i)

/-- Renaming moves what is put at a colour to the image of the colour. -/
theorem recolourHom_atChord (σ : Equiv.Perm (Colour n)) (i : Colour n) (x : OpenSpace k) :
    GaussianParts.recolourHom (k := k) σ (atChord k i x) = atChord k (σ i) x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hof D =>
    rw [atChord_of, atChord_of, recolourHom_of_perm]
    refine congrArg (of k (colourKinds n)) ?_
    refine TangleDiagram.mk_legs_congr _ (funext fun y => ?_) ..
    change (if σ.symm y = i then D.legs () else []) = if y = σ i then D.legs () else []
    simp only [Equiv.symm_apply_eq]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, map_smul, ha]

/-- Renaming the colours of a product of one factor at each colour. -/
theorem recolourHom_prod (σ : Equiv.Perm (Colour n)) (F : Fin n → OpenSpace k) :
    GaussianParts.recolourHom (k := k) σ (List.ofFn fun i => atChord k i (F (σ i))).prod =
      (List.ofFn fun i => atChord k i (F i)).prod := by
  rw [map_list_prod, List.map_ofFn]
  refine List.Perm.prod_eq' ?_ (List.pairwise_of_forall fun a b =>
    colouredOpenAlgebra.mul_comm k n a b)
  rw [show (GaussianParts.recolourHom (k := k) σ ∘ fun i => atChord k i (F (σ i))) =
      (fun i => atChord k i (F i)) ∘ σ from funext fun i => recolourHom_atChord σ i _,
    List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  exact ((List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
    (List.nodup_finRange n)).mpr fun a =>
      ⟨fun _ => List.mem_finRange a,
        fun _ => List.mem_map.mpr ⟨σ.symm a, List.mem_finRange _, σ.apply_symm_apply a⟩⟩).map _

/-- The chords of a code with `2 n` feet can be named injectively by numbers below `n`. -/
theorem exists_letters {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) (hn : w.length = 2 * n) :
    ∃ f : ℕ → ℕ, (∀ a ∈ w, f a < n) ∧ ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b := by
  refine ⟨fun a => w.toFinset.toList.idxOf a, fun a ha => ?_, fun a ha b _ hab => ?_⟩
  · have hcard : w.toFinset.card = n := by
      have e : ∑ a ∈ w.toFinset, w.count a = w.length := List.sum_toFinset_count_eq_length w
      rw [Finset.sum_congr rfl (fun a ha => h a (List.mem_toFinset.mp ha)), Finset.sum_const,
        hn, smul_eq_mul, mul_comm] at e
      omega
    have := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (List.mem_toFinset.mpr ha))
    rwa [Finset.length_toList, hcard] at this
  · exact (List.idxOf_inj (Finset.mem_toList.mpr (List.mem_toFinset.mpr ha))).mp hab

/-- Every code has a word in `Fin n` with the same diagram. -/
theorem exists_word {w : Fin 1 → List ℕ} (hw : IsCode w) {n : ℕ} (hn : (w 0).length = 2 * n) :
    ∃ (c : Fin (2 * n) → Fin n) (h : IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)),
      OnCircles.mk _ h = OnCircles.mk w hw := by
  obtain ⟨f, hf, hinj⟩ := exists_letters (count_eq_two_of_isCode hw) hn
  set c : Fin (2 * n) → Fin n :=
    fun p => ⟨f ((w 0)[(p : ℕ)]'(by rw [hn]; exact p.2)), hf _ (List.getElem_mem _)⟩ with hc
  have hmap : (fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)) = fun i => (w i).map f := by
    funext i
    rw [Subsingleton.elim i 0]
    exact List.ext_getElem (by simp [hn]) fun q h₁ h₂ => by simp [hc]
  have hflat : ∀ a ∈ flat w, a ∈ w 0 := fun a ha => by
    obtain ⟨i, hi⟩ := mem_flat.mp ha
    rwa [Subsingleton.elim i 0] at hi
  have hinj' : ∀ a ∈ flat w, ∀ b ∈ flat w, f a = f b → a = b :=
    fun a ha b hb => hinj a (hflat a ha) b (hflat b hb)
  refine ⟨c, by rw [hmap]; exact hw.map f hinj', ?_⟩
  refine Eq.trans ?_ (OnCircles.mk_map hw f hinj')
  exact Subtype.ext (congrArg codes hmap)

/-- A code on one circle has as many feet as twice the order of its diagram. -/
theorem length_eq_two_mul_order {w : Fin 1 → List ℕ} (hw : IsCode w) :
    (w 0).length = 2 * (OnCircles.mk w hw).order := by
  have e : ∑ a ∈ (w 0).toFinset, (w 0).count a = (w 0).length :=
    List.sum_toFinset_count_eq_length _
  rw [Finset.sum_congr rfl fun a ha => count_eq_two_of_isCode hw a (List.mem_toFinset.mp ha),
    Finset.sum_const, smul_eq_mul] at e
  rw [OnCircles.order_mk, Fin.sum_univ_one, ← e]
  omega

/-- A word of a chord diagram of order `n` in the letters below `n`. -/
theorem exists_word_order (D : OnCircles 1) :
    ∃ (c : Fin (2 * D.order) → Fin D.order)
      (h : IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)), OnCircles.mk _ h = D := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  exact exists_word hw (length_eq_two_mul_order hw)

end Jacobi

end
