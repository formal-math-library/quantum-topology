/-
Ladders with an inverse.
-/
import Canon.Lemmas.FoamCategories.Sl2.RigidLadders

/-!
# Invertible ladders

When two ladders compose to nothing in both orders by isomorphisms of degree zero, writing one of
them above or below all ladders is fully faithful on foams of each degree, so it moves to the
other side of the foams as the other one.

## Main results

* `FoamCat.Sl2.InversePair`: the notion, with `symm` and `comp`.
* `FoamCat.Sl2.whisk_sub_conj_mem`, `FoamCat.Sl2.whisk_sub_conj_mem'`: a trivial ladder written
  around a foam is a conjugation.
* `FoamCat.Sl2.InversePair.vanishes_whisk_left`, `FoamCat.Sl2.InversePair.vanishes_append_left_iff`,
  and the same below and for cyclicity.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {x y z : Option (Labels m)} {u v P Q Q' R R' : List (Rung m)}
  {c : Cell m} {d : ℤ}

/-- The ladder `Q` from `x` to `y` and the ladder `Q'` back compose to nothing in both orders. -/
structure InversePair (x y : Option (Labels m)) (Q Q' : List (Rung m)) : Prop where
  /-- The end of the first. -/
  act : wordAct Rung.act Q x = y
  /-- The end of the second. -/
  act' : wordAct Rung.act Q' y = x
  /-- The second after the first is nothing. -/
  iso : LadderIso x (Q' ++ Q) []
  /-- The first after the second is nothing. -/
  iso' : LadderIso y (Q ++ Q') []

/-- The ladders swap their roles. -/
theorem InversePair.symm (h : InversePair x y Q Q') : InversePair y x Q' Q :=
  ⟨h.act', h.act, h.iso', h.iso⟩

/-- Nothing is inverse to nothing. -/
theorem InversePair.nil (x : Option (Labels m)) : InversePair x x [] [] :=
  ⟨rfl, rfl, LadderIso.refl _ _, LadderIso.refl _ _⟩

/-- Inverse ladders compose. -/
theorem InversePair.comp (h : InversePair x y Q Q') (h' : InversePair y z R R') :
    InversePair x z (R ++ Q) (Q' ++ R') := by
  refine ⟨wordAct_append_of_eq h.act h'.act, wordAct_append_of_eq h'.act' h.act', ?_, ?_⟩
  · have e := ((h'.iso.whisk_right Q h.act).whisk_left Q')
    simp only [List.nil_append, List.append_assoc] at e ⊢
    exact e.trans h.iso
  · have e := ((h.iso'.whisk_right R' h'.act').whisk_left R)
    simp only [List.nil_append, List.append_assoc] at e ⊢
    exact e.trans h'.iso'

/-- A trivial ladder written on top of a foam conjugates it. -/
theorem whisk_sub_conj_mem (hy : wordAct Rung.act u x = y) {α β : Cell m}
    (hα : α ∈ foamCells y P []) (hβ : β ∈ foamCells y [] P)
    (h1 : α * β - 1 ∈ foamIdeal y P P) (hc : c ∈ foamCells x u v) :
    PresentedBicategory.whisk ℤ P [] c -
        PresentedBicategory.whisk ℤ [] u α * c * PresentedBicategory.whisk ℤ [] v β ∈
      foamIdeal x (P ++ u) (P ++ v) := by
  rcases eq_zero_or_act_eq hc with rfl | huv
  · simp
  have hz : wordAct Rung.act v x = y := huv.symm.trans hy
  have key := exchange_mem_ideal (R := FoamRelations.rel) hc (n := α) (p := P) (q := [])
    (by rw [hy]; exact hα)
  have h1v : PresentedBicategory.whisk ℤ [] v (α * β - 1) ∈ foamIdeal x (P ++ v) (P ++ v) := by
    subst hz
    exact whisk_mem_ideal [] v h1
  rw [map_sub, map_mul, map_one] at h1v
  have hP : PresentedBicategory.whisk ℤ P [] c ∈ foamCells x (P ++ u) (P ++ v) :=
    whisk_left_mem_cells P hc
  have hb : PresentedBicategory.whisk ℤ [] v β ∈ foamCells x ([] ++ v) (P ++ v) :=
    whisk_right_mem_cells v hz hβ
  simp only [whisk_nil, List.nil_append] at key hb
  have e : PresentedBicategory.whisk ℤ P [] c -
      PresentedBicategory.whisk ℤ [] u α * c * PresentedBicategory.whisk ℤ [] v β =
      -((PresentedBicategory.whisk ℤ [] u α * c -
          PresentedBicategory.whisk ℤ P [] c * PresentedBicategory.whisk ℤ [] v α) *
          PresentedBicategory.whisk ℤ [] v β) -
        PresentedBicategory.whisk ℤ P [] c * (PresentedBicategory.whisk ℤ [] v α *
          PresentedBicategory.whisk ℤ [] v β - 1) := by noncomm_ring
  rw [e]
  exact sub_mem (neg_mem (mul_mem_ideal_of_mem_cells key hb))
    (mul_mem_ideal_of_mem_cells' hP h1v)

/-- A trivial ladder written below a foam conjugates it. -/
theorem whisk_sub_conj_mem' (hP' : wordAct Rung.act P x = x) {α β : Cell m}
    (hα : α ∈ foamCells x P []) (hβ : β ∈ foamCells x [] P)
    (h1 : α * β - 1 ∈ foamIdeal x P P) (hc : c ∈ foamCells x u v) :
    PresentedBicategory.whisk ℤ [] P c -
        PresentedBicategory.whisk ℤ u [] α * c * PresentedBicategory.whisk ℤ v [] β ∈
      foamIdeal x (u ++ P) (v ++ P) := by
  have key := exchange_mem_ideal (R := FoamRelations.rel) hα (n := c) (p := u) (q := v)
    (by rw [hP']; exact hc)
  have h1v : PresentedBicategory.whisk ℤ v [] (α * β - 1) ∈
      foamIdeal x (v ++ P ++ []) (v ++ P ++ []) := whisk_mem_ideal v [] h1
  rw [map_sub, map_mul, map_one] at h1v
  simp only [List.append_nil] at h1v
  have hP : PresentedBicategory.whisk ℤ [] P c ∈ foamCells x (u ++ P) (v ++ P) :=
    whisk_right_mem_cells P hP' hc
  have hb : PresentedBicategory.whisk ℤ v [] β ∈ foamCells x (v ++ []) (v ++ P) :=
    whisk_left_mem_cells v hβ
  simp only [whisk_nil, List.append_nil] at key hb
  have e : PresentedBicategory.whisk ℤ [] P c -
      PresentedBicategory.whisk ℤ u [] α * c * PresentedBicategory.whisk ℤ v [] β =
      (PresentedBicategory.whisk ℤ [] P c * PresentedBicategory.whisk ℤ v [] α -
          PresentedBicategory.whisk ℤ u [] α * c) * PresentedBicategory.whisk ℤ v [] β -
        PresentedBicategory.whisk ℤ [] P c * (PresentedBicategory.whisk ℤ v [] α *
          PresentedBicategory.whisk ℤ v [] β - 1) := by noncomm_ring
  rw [e]
  exact sub_mem (mul_mem_ideal_of_mem_cells key hb) (mul_mem_ideal_of_mem_cells' hP h1v)

namespace InversePair

/-- A foam is determined by its copy under an invertible ladder. -/
theorem mem_foamIdeal_of_whisk_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hc : c ∈ foamCells x u v)
    (hQ : PresentedBicategory.whisk ℤ Q [] c ∈ foamIdeal x (Q ++ u) (Q ++ v)) :
    c ∈ foamIdeal x u v := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h.iso
  rcases eq_zero_or_act_eq hc with rfl | huv
  · exact zero_mem _
  have hP := whisk_mem_ideal (R := FoamRelations.rel) (a := x) Q' [] hQ
  rw [whisk_whisk] at hP
  simp only [List.append_nil, ← List.append_assoc] at hP
  have key := sub_mem hP (whisk_sub_conj_mem hu hα.1 hβ.1 h1 hc)
  rw [sub_sub_cancel] at key
  have hvz : wordAct Rung.act v x = y := huv.symm.trans hu
  have i1 : PresentedBicategory.whisk ℤ [] u (β * α - 1) ∈ foamIdeal x u u := by
    subst hu
    have h' := whisk_mem_ideal (R := FoamRelations.rel) (a := x) [] u h2
    exact h'
  have i2 : PresentedBicategory.whisk ℤ [] v (β * α - 1) ∈ foamIdeal x v v := by
    subst hvz
    have h' := whisk_mem_ideal (R := FoamRelations.rel) (a := x) [] v h2
    exact h'
  rw [map_sub, map_mul, map_one] at i1 i2
  have b1 := whisk_right_mem_cells u hu hβ.1
  have a1 := whisk_right_mem_cells u hu hα.1
  have b2 := whisk_right_mem_cells v hvz hβ.1
  have a2 := whisk_right_mem_cells v hvz hα.1
  simp only [List.nil_append] at b1 a1 b2 a2
  generalize PresentedBicategory.whisk ℤ [] u α = A, PresentedBicategory.whisk ℤ [] u β = B,
    PresentedBicategory.whisk ℤ [] v α = A', PresentedBicategory.whisk ℤ [] v β = B' at *
  have e : c = B * (A * c * B') * A' - (B * A - 1) * c * (B' * A') - c * (B' * A' - 1) := by
    noncomm_ring
  rw [e]
  exact sub_mem (sub_mem
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' b1 key) a2)
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells i1 hc) (mul_mem_cells b2 a2)))
    (mul_mem_ideal_of_mem_cells' hc i2)

/-- A foam is determined by its copy over an invertible ladder. -/
theorem mem_foamIdeal_of_whisk_right (h : InversePair z x Q Q') (hc : c ∈ foamCells x u v)
    (hQ : PresentedBicategory.whisk ℤ [] Q c ∈ foamIdeal z (u ++ Q) (v ++ Q)) :
    c ∈ foamIdeal x u v := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h.iso'
  have hP : PresentedBicategory.whisk ℤ [] Q' (PresentedBicategory.whisk ℤ [] Q c) ∈
      foamIdeal x ([] ++ (u ++ Q) ++ Q') ([] ++ (v ++ Q) ++ Q') :=
    whisk_mem_ideal [] Q' (h.act'.symm ▸ hQ)
  rw [whisk_whisk] at hP
  simp only [List.nil_append, List.append_assoc] at hP
  have key := sub_mem hP
    (whisk_sub_conj_mem' (wordAct_append_of_eq h.act' h.act) hα.1 hβ.1 h1 hc)
  rw [sub_sub_cancel] at key
  have i1 : PresentedBicategory.whisk ℤ u [] (β * α - 1) ∈ foamIdeal x (u ++ [] ++ []) (u ++ [] ++ []) :=
    whisk_mem_ideal u [] h2
  have i2 : PresentedBicategory.whisk ℤ v [] (β * α - 1) ∈ foamIdeal x (v ++ [] ++ []) (v ++ [] ++ []) :=
    whisk_mem_ideal v [] h2
  rw [map_sub, map_mul, map_one] at i1 i2
  have b1 := whisk_left_mem_cells u hβ.1
  have a2 := whisk_left_mem_cells v hα.1
  have b2 := whisk_left_mem_cells v hβ.1
  simp only [List.append_nil] at i1 i2 b1 a2 b2
  generalize PresentedBicategory.whisk ℤ u [] α = A, PresentedBicategory.whisk ℤ u [] β = B,
    PresentedBicategory.whisk ℤ v [] α = A', PresentedBicategory.whisk ℤ v [] β = B' at *
  have e : c = B * (A * c * B') * A' - (B * A - 1) * c * (B' * A') - c * (B' * A' - 1) := by
    noncomm_ring
  rw [e]
  exact sub_mem (sub_mem
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' b1 key) a2)
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells i1 hc) (mul_mem_cells b2 a2)))
    (mul_mem_ideal_of_mem_cells' hc i2)

/-- A degree stays absent under an invertible ladder. -/
theorem vanishes_whisk_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hv : wordAct Rung.act v x = y) (hvan : Vanishes x u v d) :
    Vanishes x (Q ++ u) (Q ++ v) d := by
  intro c hc
  refine h.symm.mem_foamIdeal_of_whisk_left (wordAct_append_of_eq hu h.act) hc.1 ?_
  have hiu := h.iso.whisk_right u hu
  have hiv := h.iso.whisk_right v hv
  simp only [List.nil_append, List.append_assoc] at hiu hiv
  have hc' := whisk_mem_cellsDeg (x := x) Q' [] hc
  simp only [List.append_nil] at hc'
  exact hvan.of_iso hiu hiv hc'

/-- A degree stays absent over an invertible ladder. -/
theorem vanishes_whisk_right (h : InversePair z x Q Q') (hvan : Vanishes x u v d) :
    Vanishes z (u ++ Q) (v ++ Q) d := by
  intro c hc
  refine h.symm.mem_foamIdeal_of_whisk_right hc.1 ?_
  have hiu := h.iso'.whisk_left u
  have hiv := h.iso'.whisk_left v
  simp only [List.append_nil, ← List.append_assoc] at hiu hiv
  have hc' := whisk_mem_cellsDeg (x := x) [] Q' (h.act'.symm ▸ hc)
  simp only [List.nil_append] at hc'
  exact hvan.of_iso hiu hiv hc'

/-- Foams stay cyclic under an invertible ladder. -/
theorem cyclic_whisk_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hv : wordAct Rung.act v x = y) (hcy : Cyclic x u v d) :
    Cyclic x (Q ++ u) (Q ++ v) d := by
  obtain ⟨g, hg, hgen⟩ := hcy
  have hg' := whisk_mem_cellsDeg (x := x) Q [] hg
  simp only [List.append_nil] at hg'
  refine ⟨_, hg', fun c hc => ?_⟩
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h.iso
  have hc' := whisk_mem_cellsDeg (x := x) Q' [] hc
  simp only [List.append_nil] at hc'
  have bu := whisk_mem_cellsDeg (x := x) [] u (hu.symm ▸ hβ)
  have au := whisk_mem_cellsDeg (x := x) [] u (hu.symm ▸ hα)
  have bv := whisk_mem_cellsDeg (x := x) [] v (hv.symm ▸ hβ)
  have av := whisk_mem_cellsDeg (x := x) [] v (hv.symm ▸ hα)
  simp only [List.nil_append, List.append_assoc] at bu au bv av
  obtain ⟨n, hn⟩ := hgen _
    (cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg bu hc') av) (by ring))
  refine ⟨n, ?_⟩
  have hmem : c - n • PresentedBicategory.whisk ℤ Q [] g ∈ foamCells x (Q ++ u) (Q ++ v) :=
    sub_mem hc.1 (Submodule.smul_mem _ n hg'.1)
  refine h.symm.mem_foamIdeal_of_whisk_left (wordAct_append_of_eq hu h.act) hmem ?_
  have hconj := whisk_sub_conj_mem hu hα.1 hβ.1 h1 hg.1
  simp only [List.append_assoc] at hconj
  have i1 : PresentedBicategory.whisk ℤ [] u (α * β - 1) ∈
      foamIdeal x (Q' ++ (Q ++ u)) (Q' ++ (Q ++ u)) := by
    subst hu
    have h' := whisk_mem_ideal (R := FoamRelations.rel) [] u h1
    simp only [List.nil_append, List.append_assoc] at h'
    exact h'
  have i2 : PresentedBicategory.whisk ℤ [] v (α * β - 1) ∈
      foamIdeal x (Q' ++ (Q ++ v)) (Q' ++ (Q ++ v)) := by
    subst hv
    have h' := whisk_mem_ideal (R := FoamRelations.rel) [] v h1
    simp only [List.nil_append, List.append_assoc] at h'
    exact h'
  rw [map_sub, map_mul, map_one] at i1 i2
  rw [map_sub, map_zsmul, whisk_whisk]
  simp only [List.append_nil]
  generalize PresentedBicategory.whisk ℤ [] u α = A, PresentedBicategory.whisk ℤ [] u β = B,
    PresentedBicategory.whisk ℤ [] v α = A', PresentedBicategory.whisk ℤ [] v β = B',
    PresentedBicategory.whisk ℤ Q' [] c = C,
    PresentedBicategory.whisk ℤ (Q' ++ Q) [] g = G at *
  have e : C - n • G = A * (B * C * A' - n • g) * B' -
      ((A * B - 1) * C * (A' * B') + C * (A' * B' - 1)) - n • (G - A * g * B') := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      mul_assoc]
    abel
  rw [e]
  exact sub_mem (sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' au.1 hn) bv.1)
    (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells i1 hc'.1)
      (mul_mem_cells av.1 bv.1)) (mul_mem_ideal_of_mem_cells' hc'.1 i2)))
    (Submodule.smul_mem _ n hconj)

/-- Foams stay cyclic over an invertible ladder. -/
theorem cyclic_whisk_right (h : InversePair z x Q Q') (hcy : Cyclic x u v d) :
    Cyclic z (u ++ Q) (v ++ Q) d := by
  obtain ⟨g, hg, hgen⟩ := hcy
  have hg' := whisk_mem_cellsDeg (x := z) [] Q (h.act.symm ▸ hg)
  simp only [List.nil_append] at hg'
  refine ⟨_, hg', fun c hc => ?_⟩
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h.iso'
  have hc' := whisk_mem_cellsDeg (x := x) [] Q' (h.act'.symm ▸ hc)
  simp only [List.nil_append, List.append_assoc] at hc'
  have bu := whisk_mem_cellsDeg (x := x) u [] hβ
  have au := whisk_mem_cellsDeg (x := x) u [] hα
  have bv := whisk_mem_cellsDeg (x := x) v [] hβ
  have av := whisk_mem_cellsDeg (x := x) v [] hα
  simp only [List.append_nil] at bu au bv av
  obtain ⟨n, hn⟩ := hgen _
    (cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg bu hc') av) (by ring))
  refine ⟨n, ?_⟩
  have hmem : c - n • PresentedBicategory.whisk ℤ [] Q g ∈ foamCells z (u ++ Q) (v ++ Q) :=
    sub_mem hc.1 (Submodule.smul_mem _ n hg'.1)
  refine h.symm.mem_foamIdeal_of_whisk_right hmem ?_
  have hconj := whisk_sub_conj_mem' (wordAct_append_of_eq h.act' h.act) hα.1 hβ.1 h1 hg.1
  have i1 : PresentedBicategory.whisk ℤ u [] (α * β - 1) ∈
      foamIdeal x (u ++ (Q ++ Q')) (u ++ (Q ++ Q')) := by
    have h' := whisk_mem_ideal (R := FoamRelations.rel) (a := x) u [] h1
    simp only [List.append_nil] at h'
    exact h'
  have i2 : PresentedBicategory.whisk ℤ v [] (α * β - 1) ∈
      foamIdeal x (v ++ (Q ++ Q')) (v ++ (Q ++ Q')) := by
    have h' := whisk_mem_ideal (R := FoamRelations.rel) (a := x) v [] h1
    simp only [List.append_nil] at h'
    exact h'
  rw [map_sub, map_mul, map_one] at i1 i2
  rw [map_sub, map_zsmul, whisk_whisk]
  simp only [List.nil_append, List.append_assoc] at hconj ⊢
  generalize PresentedBicategory.whisk ℤ u [] α = A, PresentedBicategory.whisk ℤ u [] β = B,
    PresentedBicategory.whisk ℤ v [] α = A', PresentedBicategory.whisk ℤ v [] β = B',
    PresentedBicategory.whisk ℤ [] Q' c = C,
    PresentedBicategory.whisk ℤ [] (Q ++ Q') g = G at *
  have e : C - n • G = A * (B * C * A' - n • g) * B' -
      ((A * B - 1) * C * (A' * B') + C * (A' * B' - 1)) - n • (G - A * g * B') := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      mul_assoc]
    abel
  rw [e]
  exact sub_mem (sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' au.1 hn) bv.1)
    (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells i1 hc'.1)
      (mul_mem_cells av.1 bv.1)) (mul_mem_ideal_of_mem_cells' hc'.1 i2)))
    (Submodule.smul_mem _ n hconj)

/-- An invertible ladder on top of the source moves on top of the target as its inverse. -/
theorem vanishes_append_left_iff (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hv : wordAct Rung.act v x = z) :
    Vanishes x (Q ++ u) v d ↔ Vanishes x u (Q' ++ v) d := by
  constructor
  · intro hvan
    have e := h.symm.vanishes_whisk_left (wordAct_append_of_eq hu h.act) hv hvan
    have hi := (h.iso.whisk_right u hu).symm
    simp only [List.nil_append, List.append_assoc] at hi
    exact e.of_iso hi (LadderIso.refl _ _)
  · intro hvan
    have e := h.vanishes_whisk_left hu (wordAct_append_of_eq hv h.act') hvan
    have hi := (h.iso'.whisk_right v hv).symm
    simp only [List.nil_append, List.append_assoc] at hi
    exact e.of_iso (LadderIso.refl _ _) hi

/-- An invertible ladder below the source moves below the target as its inverse. -/
theorem vanishes_append_right_iff (h : InversePair z x Q Q') :
    Vanishes z (u ++ Q) v d ↔ Vanishes x u (v ++ Q') d := by
  constructor
  · intro hvan
    have e := h.symm.vanishes_whisk_right hvan
    have hi := (h.iso'.whisk_left u).symm
    simp only [List.append_nil, List.append_assoc] at hi e
    exact e.of_iso hi (LadderIso.refl _ _)
  · intro hvan
    have e := h.vanishes_whisk_right hvan
    have hi := (h.iso.whisk_left v).symm
    simp only [List.append_nil, List.append_assoc] at hi e
    exact e.of_iso (LadderIso.refl _ _) hi

/-- Cyclicity moved back to the top of the source. -/
theorem cyclic_append_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hv : wordAct Rung.act v x = z) (hcy : Cyclic x u (Q' ++ v) d) : Cyclic x (Q ++ u) v d := by
  have e := h.cyclic_whisk_left hu (wordAct_append_of_eq hv h.act') hcy
  have hi := (h.iso'.whisk_right v hv).symm
  simp only [List.nil_append, List.append_assoc] at hi
  exact e.of_iso (LadderIso.refl _ _) hi

/-- Cyclicity moved back below the source. -/
theorem cyclic_append_right (h : InversePair z x Q Q') (hcy : Cyclic x u (v ++ Q') d) :
    Cyclic z (u ++ Q) v d := by
  have e := h.cyclic_whisk_right hcy
  have hi := (h.iso.whisk_left v).symm
  simp only [List.append_nil, List.append_assoc] at hi e
  exact e.of_iso (LadderIso.refl _ _) hi

/-- An invertible ladder under a rigid one leaves it rigid. -/
theorem rigid_append_right (h : InversePair z x Q Q') (hu : Rigid x u) : Rigid z (u ++ Q) :=
  ⟨(h.cyclic_whisk_right hu.1.cyclic).endScalar, fun d hd => h.vanishes_whisk_right (hu.2 d hd)⟩

end InversePair

end FoamCat.Sl2
