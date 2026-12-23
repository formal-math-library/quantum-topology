/-
Consequences of isotopy for sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.RungAdjunction
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweInverses

/-!
# What follows from isotopy alone

The relations of isotopy of foams have consequences without the local relations.

* `FoamCat.Sl2.pass_exchanged`: a rung passes two others in the same way if these are exchanged
  before and exchanged back afterwards.
* `FoamCat.Sl2.dot_carried`: a rung that is moved past a distant rung and back keeps its dot.
* `FoamCat.Sl2.two_bulges`: of two bulges in a row either can be straightened.
* `FoamCat.Sl2.mergeSplit_round_tube`: a rung labelled `2` that closes and opens slides round a
  double tube.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)} {a b c : Step m}

/-- The combinations of foams that vanish by isotopy alone. -/
abbrev isotopic : Option (Labels m) → List (Rung m) → List (Rung m) → Submodule ℤ (Cell m) :=
  ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod fun x u v => Set.ofPred (IsotopyRelation x u v)

/-- A relation of isotopy with rungs around it. -/
private theorem whisk_isotopic {s t u v u' v' : List (Rung m)} {ρ : Cell m}
    (h : IsotopyRelation (wordAct Rung.act t x) u v ρ)
    (hρ : ρ ∈ foamCells (wordAct Rung.act t x) u v) (hu : s ++ u ++ t = u')
    (hv : s ++ v ++ t = v') : whisk ℤ s t ρ ∈ isotopic x u' v' := by
  subst hu hv
  exact whisk_mem_ideal s t (mem_ideal_of_mem h hρ)

/-- A rung that is moved past a distant rung and back keeps its dot. -/
theorem dot_carried (h : a.2 ≠ b.2) (h' : ¬Adjacent a b)
    (hu : wordAct Rung.act [.single a, .single b] x ≠ none) :
    foamCell x [] (.exchange a b) [] * foamCell x [.single b] (.rungDot a) [] *
        foamCell x [] (.exchange b a) [] - foamCell x [] (.rungDot a) [.single b] ∈
      isotopic x [.single a, .single b] [.single a, .single b] := by
  set E := foamCell x [] (.exchange a b) []
  set F := foamCell x [] (.exchange b a) []
  set D := foamCell x [] (.rungDot a) [.single b]
  set D' := foamCell x [.single b] (.rungDot a) []
  have hE : E ∈ foamCells x [.single a, .single b] [.single b, .single a] :=
    foamCell_mem_of_eq rfl rfl
  have hF : F ∈ foamCells x [.single b, .single a] [.single a, .single b] :=
    foamCell_mem_of_eq rfl rfl
  have hD : D ∈ foamCells x [.single a, .single b] [.single a, .single b] :=
    foamCell_mem_of_eq rfl rfl
  have h₁ : D * E - E * D' ∈ isotopic x [.single a, .single b] [.single b, .single a] :=
    mem_ideal_of_mem (.dot_exchange_left a b h)
      (sub_mem (mul_mem_cells hD hE) (mul_mem_cells hE (foamCell_mem_of_eq rfl rfl)))
  have h₂ : E * F - 1 ∈ isotopic x [.single a, .single b] [.single a, .single b] :=
    mem_ideal_of_mem (.exchange_inverse a b h h' hu)
      (sub_mem (mul_mem_cells hE hF) (one_mem_cells _ _))
  rw [show E * D' * F - D = D * (E * F - 1) - (D * E - E * D') * F by noncomm_ring]
  exact sub_mem (mul_mem_ideal_of_mem_cells' hD h₂) (mul_mem_ideal_of_mem_cells h₁ hF)

/-- A rung passes two others in the same way if these are exchanged before and exchanged back
afterwards. -/
theorem pass_exchanged (hab : a.2 ≠ b.2) (hbc : b.2 ≠ c.2) (hac : a.2 ≠ c.2) (h' : ¬Adjacent b a)
    (hu : wordAct Rung.act [.single b, .single a, .single c] x ≠ none) :
    foamCell x [] (.exchange b a) [.single c] * foamCell x [.single a] (.exchange b c) [] *
          foamCell x [] (.exchange a c) [.single b] * foamCell x [.single c] (.exchange a b) [] -
        foamCell x [.single b] (.exchange a c) [] * foamCell x [] (.exchange b c) [.single a] ∈
      isotopic x [.single b, .single a, .single c] [.single c, .single b, .single a] := by
  set E := foamCell x [] (.exchange b a) [.single c]
  set E₁ := foamCell x [] (.exchange a b) [.single c]
  set E₂ := foamCell x [.single b] (.exchange a c) []
  set E₃ := foamCell x [] (.exchange b c) [.single a]
  set F₁ := foamCell x [.single a] (.exchange b c) []
  set F₂ := foamCell x [] (.exchange a c) [.single b]
  set F₃ := foamCell x [.single c] (.exchange a b) []
  have hE : E ∈ foamCells x [.single b, .single a, .single c] [.single a, .single b, .single c] :=
    foamCell_mem_of_eq rfl rfl
  have hE₁ : E₁ ∈ foamCells x [.single a, .single b, .single c] [.single b, .single a, .single c] :=
    foamCell_mem_of_eq rfl rfl
  have hE₂₃ : E₂ * E₃ ∈
      foamCells x [.single b, .single a, .single c] [.single c, .single b, .single a] :=
    mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  have hp {u v : List (Rung m)} {d e : Step m} (h : d.2 ≠ e.2) :
      pass x u d e v = foamCell x u (.exchange d e) v :=
    if_neg fun e => h (congrArg Prod.snd e)
  have h₁ : E₁ * E₂ * E₃ - F₁ * F₂ * F₃ ∈
      isotopic x [.single a, .single b, .single c] [.single c, .single b, .single a] := by
    have h₀ := IsotopyRelation.pass_triple (x := x) a b c (.inr hab) (.inr hbc) (.inr hac)
      fun e => absurd (congrArg Prod.snd e) hac
    simp only [hp hab, hp hbc, hp hac] at h₀
    refine mem_ideal_of_mem h₀ (sub_mem ?_ (mul_mem_cells (mul_mem_cells
      (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)) (foamCell_mem_of_eq rfl rfl)))
    rw [mul_assoc]
    exact mul_mem_cells hE₁ hE₂₃
  have h₂ : E * E₁ - 1 ∈
      isotopic x [.single b, .single a, .single c] [.single b, .single a, .single c] := by
    have := whisk_isotopic (x := x) (s := []) (t := [.single c])
      (.exchange_inverse (x := wordAct Rung.act [.single c] x) b a hab.symm h' hu)
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
        (one_mem_cells _ _)) rfl rfl
    rwa [map_sub, map_mul, map_one, whisk_foamCell, whisk_foamCell] at this
  rw [show E * F₁ * F₂ * F₃ - E₂ * E₃ = (E * E₁ - 1) * (E₂ * E₃) -
    E * (E₁ * E₂ * E₃ - F₁ * F₂ * F₃) by noncomm_ring]
  exact sub_mem (mul_mem_ideal_of_mem_cells h₂ hE₂₃) (mul_mem_ideal_of_mem_cells' hE h₁)

/-- Where a facet labelled `1` bulges twice in a row over to an empty upright, joining the two
bulges is straightening the upper one. -/
theorem two_bulges (ℓ : Labels m) (hs : ℓ a.source = 0) (ht : ℓ a.target = 1) :
    foamCell (some ℓ) [.single a] (.annihilate a.reverse) [.single a.reverse] -
        foamCell (some ℓ) [] (.annihilate a) [.single a, .single a.reverse] ∈
      isotopic (some ℓ) [.single a, .single a.reverse, .single a, .single a.reverse]
        [.single a, .single a.reverse] := by
  set x : Option (Labels m) := some ℓ
  have hx : wordAct Rung.act [.single a, .single a.reverse] x = x :=
    wordAct_digon (by simp [ht]) (by simp [hs])
  set J := foamCell x [.single a] (.annihilate a.reverse) [.single a.reverse]
  set A := foamCell x [] (.annihilate a) [.single a, .single a.reverse]
  set C := foamCell x [] (.create a) [.single a, .single a.reverse]
  have hA : A ∈ foamCells x [.single a, .single a.reverse, .single a, .single a.reverse]
      [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hJ : J ∈ foamCells x [.single a, .single a.reverse, .single a, .single a.reverse]
      [.single a, .single a.reverse] := foamCell_mem_of_eq (by simp) rfl
  have h₁ : C * J - 1 ∈
      isotopic x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
    have := whisk_isotopic (x := x) (s := []) (t := [.single a.reverse])
      (.zigzag_left (x := wordAct Rung.act [.single a.reverse] x) a fun e =>
        Option.some_ne_none ℓ (hx.symm.trans e))
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq (by simp) rfl))
        (one_mem_cells _ _)) rfl rfl
    rwa [map_sub, map_mul, map_one, whisk_foamCell, whisk_foamCell] at this
  have h₂ : A * C - 1 ∈ isotopic x [.single a, .single a.reverse, .single a, .single a.reverse]
      [.single a, .single a.reverse, .single a, .single a.reverse] := by
    have := whisk_isotopic (x := x) (s := []) (t := [.single a, .single a.reverse])
      (.detour_inverse (x := wordAct Rung.act [.single a, .single a.reverse] x) a ℓ hx hs ht)
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
        (one_mem_cells _ _)) rfl rfl
    rwa [map_sub, map_mul, map_one, whisk_foamCell, whisk_foamCell] at this
  rw [show J - A = A * (C * J - 1) - (A * C - 1) * J by noncomm_ring]
  exact sub_mem (mul_mem_ideal_of_mem_cells' hA h₁) (mul_mem_ideal_of_mem_cells h₂ hJ)

/-- A rung labelled `2` that closes and opens slides round a double tube. -/
theorem mergeSplit_round_tube (ℓ : Labels m) (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    let x : Option (Labels m) := some ℓ
    let K := foamCell x [.single a] (.annihilate a) [.single a.reverse] *
      foamCell x [] (.annihilate a) []
    mergeSplit x [] a [.single a.reverse, .single a.reverse] * K -
        mergeSplit x [.single a, .single a] a.reverse [] * K ∈
      isotopic x [.single a, .single a, .single a.reverse, .single a.reverse] [] := by
  have key (f g K P₁ P₂ M B₁ B₂ L₁ L₂ L P : Cell m) :
      f * K - g * K = (P₁ * (P₂ * (M * (B₁ * B₂))) - g) * K +
        (P₁ * P₂ * M * (L₁ * (L₂ * K) - B₁ * (B₂ * K)) +
          (P₁ * P₂ * (L₁ * (L₂ * f) - M * (L₁ * L₂)) + (P₁ * (L * P - P₂ * L₁) * L₂ -
            (P₁ * L - 1) * (P * L₂) - (P * L₂ - 1)) * f) * K) := by
    noncomm_ring
  intro x K
  set r : Rung m := .single a.reverse
  obtain ⟨X, hX⟩ : ∃ X, [.single a, .single a, r, r] = X := ⟨_, rfl⟩
  have hd : (Rung.single a).act (r.act x) = x := wordAct_digon (by simp [ht]) (by simp [hs])
  obtain ⟨ℓ', h'⟩ : ∃ ℓ', r.act x = some ℓ' := Option.ne_none_iff_exists'.1 fun e => by
    rw [e] at hd
    exact Option.some_ne_none ℓ hd.symm
  have hd' : wordAct Rung.act [.single a, r, r] x = r.act x := by
    obtain ⟨h₁, h₂⟩ := act_single_data h'
    rw [a.source_reverse, ht] at h₁
    rw [a.target_reverse, hs] at h₂
    change (Rung.single a).act (r.act (r.act x)) = _
    rw [h']
    exact wordAct_digon (by simp at h₁; omega) (by simp at h₂; omega)
  have hx : wordAct Rung.act X x = x := by rw [← hX, wordAct_cons, hd', hd]
  have mem {y : Option (Labels m)} {u v s t lo hi : List (Rung m)} {p : Piece m lo hi}
      (h₁ : u ++ lo ++ v = s) (h₂ : u ++ hi ++ v = t) : foamCell y u p v ∈ foamCells y s t :=
    foamCell_mem_of_eq h₁ h₂
  have ms {u v s : List (Rung m)} {b : Step m} (h : u ++ [.single b, .single b] ++ v = s) :
      mergeSplit x u b v ∈ foamCells x s s := by
    subst h
    exact mergeSplit_mem_cells u b v
  have e (s u v) {lo hi : List (Rung m)} (p : Piece m lo hi) :
      whisk ℤ s [] (foamCell x u p v) = foamCell x (s ++ u) p v := by
    simpa using whisk_foamCell (x := x) s [] u p v
  have e' (s u v) (b : Step m) : whisk ℤ s [] (mergeSplit x u b v) = mergeSplit x (s ++ u) b v := by
    rw [mergeSplit, map_mul, e, e, mergeSplit]
  have e'' (u v) {lo hi : List (Rung m)} (p : Piece m lo hi) :
      whisk ℤ [] X (foamCell x u p v) = foamCell x u p (v ++ X) := by
    simpa [hx] using whisk_foamCell (x := x) [] X u p v
  have hK : K ∈ foamCells x X [] := mul_mem_cells (mem hX rfl) (mem rfl rfl)
  have hf : mergeSplit x [] a [r, r] ∈ foamCells x X X := ms hX
  have h₀ := whisk_isotopic (x := x) (s := [.single a, .single a]) (t := [])
    (.mergeSplit_rotate (x := x) a) (sub_mem (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (mul_mem_cells (mem rfl rfl) (mem (by simp) rfl)) (ms (by simp)))
      (mem (t := [r, r, .single a, r]) (by simp) rfl)) (mem rfl rfl)) (ms rfl)) hX hX
  have h₁ := exchange_mem_ideal (R := fun x u v => Set.ofPred (IsotopyRelation x u v)) hK
    (hx.symm ▸ hK)
  have h₂ := exchange_mem_ideal (R := fun x u v => Set.ofPred (IsotopyRelation x u v)) hf
    (hx.symm ▸ hK)
  have h₃ := whisk_isotopic (x := x) (s := [.single a]) (t := [.single a, r, r])
    (.interchange (.annihilate a) (.create a.reverse) []) (sub_mem (mul_mem_cells (mem rfl rfl)
      (mem rfl rfl)) (mul_mem_cells (mem rfl rfl) (mem rfl rfl))) rfl rfl
  have h₄ := whisk_isotopic (x := x) (s := [.single a]) (t := [r, r])
    (.zigzag_right (x := wordAct Rung.act [r, r] x) a fun e =>
      Option.some_ne_none ℓ' (h'.symm.trans (hd'.symm.trans e)))
    (sub_mem (mul_mem_cells (mem rfl rfl) (mem (by simp) rfl)) (one_mem_cells _ _)) hX hX
  have h₅ := whisk_isotopic (x := x) (s := []) (t := [.single a, r, r])
    (.zigzag_right (x := wordAct Rung.act [.single a, r, r] x) a fun e =>
      Option.some_ne_none ℓ (hx.symm.trans (hX ▸ e)))
    (sub_mem (mul_mem_cells (mem rfl rfl) (mem (by simp) rfl)) (one_mem_cells _ _)) hX hX
  simp only [map_sub, map_mul, map_one, whisk_foamCell, e, e', e'', mul_assoc, List.nil_append,
    List.append_nil, List.cons_append, Step.reverse_reverse, K] at h₀ h₁ h₂ h₃ h₄ h₅
  subst hX
  have hP : foamCell x [.single a, .single a] (.create a.reverse) [r, r] *
        foamCell x [.single a, .single a, r] (.create a.reverse) [.single a, r, r] ∈
      foamCells x [.single a, .single a, r, r]
        ([.single a, .single a, r, r] ++ [.single a, .single a, r, r]) :=
    mul_mem_cells (mem rfl rfl) (mem (by simp [r]) (by simp [r]))
  rw [key _ _ K _ _ _ _ _ _ _ _ _]
  exact add_mem (mul_mem_ideal_of_mem_cells h₀ hK) (add_mem (mul_mem_ideal_of_mem_cells'
    (mul_mem_cells hP (ms rfl)) h₁) (mul_mem_ideal_of_mem_cells (add_mem
      (mul_mem_ideal_of_mem_cells' hP h₂) (mul_mem_ideal_of_mem_cells (sub_mem (sub_mem
        (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (mem rfl (by simp [r])) h₃)
          (mem rfl rfl)) (mul_mem_ideal_of_mem_cells h₄ (mul_mem_cells (mem rfl rfl)
            (mem (by simp [r]) rfl)))) h₅) hf)) hK))

end FoamCat.Sl2
