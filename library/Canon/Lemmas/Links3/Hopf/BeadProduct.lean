/-
Products of beads compared through pure tensors at the crossings.
-/
import Canon.Hopf.UniversalInvariant
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Products of beads compared through pure tensors

The product of beads `Hopf.beadProduct` along the strands of a diagram is additive in the two-tensor
put at a crossing, provided that the crossing has one first and one second leg among the beads.
Hence two expressions in products of beads with the same crossings agree as soon as they agree when
every crossing carries a pure tensor.

* `Published3.Links.BeadProduct.value`: the element of a bead when the crossing `c` carries the pure
  tensor `φ c`.
* `Published3.Links.BeadProduct.map_eq_map`: the comparison of two products of beads.
* `Published3.Links.BeadProduct.mulEquiv_symm_tprod`: a pure tensor cut in two.
-/

open TensorProduct Diagram.Sliced Hopf

namespace Published3.Links.BeadProduct

/-- A pure tensor cut in two. -/
theorem mulEquiv_symm_tprod {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {l m : ℕ}
    (a : Fin l → M) (b : Fin m → M) :
    TensorPower.mulEquiv.symm (PiTensorProduct.tprod k (Fin.append a b)) =
      PiTensorProduct.tprod k a ⊗ₜ[k] PiTensorProduct.tprod k b := by
  rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]

/-- Whether a slot holds the first leg (`second = false`) or the second leg of the crossing `c`. -/
def isLeg (c : ℕ × ℕ) (second : Bool) : ℕ × Bead → Bool
  | (_, Sum.inl (c', s, _, _)) => decide (c' = c ∧ s = second)
  | _ => false

/-- A product whose factors are `1` but at one place. -/
theorem prod_ofFn_eq {M : Type*} [Monoid M] {N : ℕ} (f : Fin N → M) (p₀ : Fin N)
    (h : ∀ p, p ≠ p₀ → f p = 1) : (List.ofFn f).prod = f p₀ := by
  induction N with
  | zero => exact p₀.elim0
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases p₀ using Fin.cases with
    | zero =>
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ (Fin.succ_ne_zero i)
    | succ q =>
      rw [h 0 (Fin.succ_ne_zero q).symm, one_mul]
      exact ih (fun i => f i.succ) q fun p hp => h _ (by simpa using hp)

/-- Two places of a list with entries satisfying a predicate that holds once are equal. -/
theorem index_unique {α : Type*} {P : α → Bool} {l : List α} (h : l.countP P = 1) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hPi : P l[i]) (hPj : P l[j]) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi hPj hPi (Ne.symm hne) (by omega)
  have h1 : 0 < (l.take (i + 1)).countP P := List.countP_pos_iff.2
    ⟨l[i], List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩, hPi⟩
  have h2 : 0 < (l.drop (i + 1)).countP P := List.countP_pos_iff.2
    ⟨l[j], List.mem_drop_iff_getElem.2 ⟨j - (i + 1), by omega, by congr 1; omega⟩, hPj⟩
  have h3 := congrArg (List.countP P) (List.take_append_drop (i + 1) l)
  rw [List.countP_append] at h3
  omega

/-- A leg that is counted once sits in a slot. -/
theorem exists_slot {slots : List (ℕ × Bead)} {c : ℕ × ℕ} {second : Bool}
    (h : slots.countP (isLeg c second) = 1) :
    ∃ (q : Fin slots.length) (i : ℕ) (inv anti : Bool),
      slots[q.val] = (i, Sum.inl (c, second, inv, anti)) := by
  obtain ⟨b, hb, hleg⟩ := List.countP_pos_iff.1 (by rw [h]; exact Nat.one_pos :
    0 < slots.countP (isLeg c second))
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hb
  refine ⟨⟨q, hq⟩, ?_⟩
  rcases hs : slots[q] with ⟨i, ⟨c', s, inv, anti⟩ | x⟩ <;> rw [hs] at hleg
  · obtain ⟨rfl, rfl⟩ : c' = c ∧ s = second := by simpa [isLeg] using hleg
    exact ⟨i, inv, anti, rfl⟩
  · simp [isLeg] at hleg

/-- The place of the second leg of a crossing whose second leg is counted once. -/
theorem secondLegSlot_eq {slots : List (ℕ × Bead)} {c : ℕ × ℕ}
    (h : slots.countP (isLeg c true) = 1) {q : Fin slots.length}
    (hq : isLeg c true slots[q.val] = true) : secondLegSlot slots c = q := by
  have hex : secondLegSlot slots c = slots.findIdx (isLeg c true) := by
    refine congrArg (List.findIdx · slots) (funext fun s => ?_)
    obtain ⟨i, ⟨c', _ | _, x, y⟩ | _⟩ := s <;> simp [isLeg]
  have hlt : slots.findIdx (isLeg c true) < slots.length :=
    List.findIdx_lt_length_of_exists ⟨_, List.getElem_mem q.isLt, hq⟩
  rw [hex]
  exact index_unique h hlt q.isLt List.findIdx_getElem hq

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The crossing of a slot. -/
def keyOf : Option (ℕ × Bead) → ℕ × ℕ
  | some (_, Sum.inl (c, _, _, _)) => c
  | _ => (0, 0)

/-- The content of a slot when every crossing `c` carries the two-tensor `Z c`. -/
noncomputable def content (Z : ℕ × ℕ → A ⊗[k] A) (g ginv : A) (slots : List (ℕ × Bead))
    (p : Fin slots.length) : PiTensorProduct k (fun _ : Fin slots.length => A) :=
  slotElement k (Z (keyOf slots[p.val]?)) (Z (keyOf slots[p.val]?)) g ginv slots.length slots p

/-- The product of beads when every crossing `c` carries the two-tensor `Z c`. -/
noncomputable def total (n : ℕ) (Z : ℕ × ℕ → A ⊗[k] A) (g ginv : A) (slots : List (ℕ × Bead)) :
    PiTensorProduct k (fun _ : Fin n => A) :=
  PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots)
    (List.ofFn (content Z g ginv slots)).prod

/-- The product of beads puts `R` or its inverse at every crossing. -/
theorem beadProduct_eq_total (R : A ⊗[k] A) (g : A) (n : ℕ) (code : List (List Bead))
    (Z : ℕ × ℕ → A ⊗[k] A)
    (hZ : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈ beadSlots code →
      Z c = if inv then Ring.inverse R else R) :
    beadProduct k R g n code = total n Z g (Ring.inverse g) (beadSlots code) := by
  refine congrArg (fun l : List _ => PiTensorProduct.lift _ l.prod)
    (congrArg List.ofFn (funext fun p => ?_))
  simp only [content, slotElement]
  rcases h : (beadSlots code)[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩
  · rfl
  · simp only [keyOf, hZ i c false inv anti (List.mem_of_getElem? h), ite_self]
  · rfl
  · rfl

/-- The product of beads is linear in the two-tensor of a crossing with one leg of each kind. -/
theorem exists_total_update_eq (n : ℕ) (Z : ℕ × ℕ → A ⊗[k] A) (g ginv : A)
    {slots : List (ℕ × Bead)} {c : ℕ × ℕ} (hc : ∀ second, slots.countP (isLeg c second) = 1) :
    ∃ L : A ⊗[k] A →ₗ[k] PiTensorProduct k (fun _ : Fin n => A),
      ∀ z, total n (Function.update Z c z) g ginv slots = L z := by
  classical
  obtain ⟨p₀, i, inv, anti, hp₀⟩ := exists_slot (hc false)
  obtain ⟨q, i', inv', anti', hq⟩ := exists_slot (hc true)
  have hs := secondLegSlot_eq (hc true) (q := q) (by simp [hq, isLeg])
  let L₀ : A ⊗[k] A →ₗ[k] PiTensorProduct k (fun _ : Fin slots.length => A) :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p₀).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap
  refine ⟨PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots) ∘ₗ
    (MultilinearMap.mkPiAlgebraFin k slots.length
      (PiTensorProduct k (fun _ : Fin slots.length => A))).toLinearMap
        (content Z g ginv slots) p₀ ∘ₗ L₀, fun z => ?_⟩
  have hkey : content (Function.update Z c z) g ginv slots =
      Function.update (content Z g ginv slots) p₀ (L₀ z) := by
    funext p
    have hp := List.getElem?_eq_getElem p.isLt
    by_cases h : p = p₀
    · subst h
      rw [Function.update_self]
      simp only [content, slotElement, hp, hp₀, keyOf, Function.update_self, ite_self]
      rw [dif_pos (hs ▸ q.isLt)]
      simp only [hs, L₀, LinearMap.comp_apply]
    · rw [Function.update_of_ne h]
      simp only [content, slotElement, hp]
      rcases hb : slots[p.val] with ⟨i₁, ⟨c₁, _ | _, inv₁, anti₁⟩ | x⟩
      · have : c₁ ≠ c := fun e => h (Fin.ext (index_unique (hc false) p.isLt p₀.isLt
          (by simp [hb, isLeg, e]) (by simp [hp₀, isLeg])))
        simp only [keyOf, Function.update_of_ne this]
      · rfl
      · rfl
  rw [total, hkey]
  simp [MultilinearMap.mkPiAlgebraFin_apply]

/-- The element of a bead before the antipode is applied, when the crossing `c` carries the pure
tensor of the pair `φ c`. -/
def rawValue (g ginv : A) (φ : ℕ × ℕ → A × A) : Bead → A
  | Sum.inl (c, second, _, _) => if second then (φ c).2 else (φ c).1
  | Sum.inr inv => if inv then ginv else g

variable (k) in
/-- The element of a bead when the crossing `c` carries the pure tensor of the pair `φ c`. -/
noncomputable def value (g ginv : A) (φ : ℕ × ℕ → A × A) : Bead → A
  | Sum.inl (c, second, inv, true) =>
    HopfAlgebra.antipode k (rawValue g ginv φ (Sum.inl (c, second, inv, true)))
  | b => rawValue g ginv φ b

/-- When every crossing carries a pure tensor and has one leg of each kind, the contents of the
slots multiply to the pure tensor of the elements of the beads. -/
theorem prod_content (g ginv : A) (φ : ℕ × ℕ → A × A) {slots : List (ℕ × Bead)}
    (hlegs : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈ slots →
      ∀ s, slots.countP (isLeg c s) = 1) :
    (List.ofFn (content (k := k) (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) g ginv slots)).prod =
      PiTensorProduct.tprod k fun r : Fin slots.length => rawValue g ginv φ slots[r.val].2 := by
  classical
  let F : Fin slots.length → Fin slots.length → A := fun p =>
    match slots[p.val] with
    | (_, Sum.inl (c, false, _, _)) =>
      if h : secondLegSlot slots c < slots.length then
        Pi.mulSingle p (φ c).1 * Pi.mulSingle ⟨_, h⟩ (φ c).2
      else 1
    | (_, Sum.inr inv) => Pi.mulSingle p (if inv then ginv else g)
    | _ => 1
  have hF : content (k := k) (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) g ginv slots =
      PiTensorProduct.tprodMonoidHom k ∘ F := by
    funext p
    simp only [content, slotElement, F, List.getElem?_eq_getElem p.isLt, Function.comp_apply]
    rcases slots[p.val] with ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩
    · simp only [keyOf, ite_self]
      split_ifs
      · simp [PiTensorProduct.tprod_mul_tprod]
      · rfl
    · rfl
    · rfl
  rw [hF, ← List.map_ofFn, ← map_list_prod, PiTensorProduct.tprodMonoidHom_apply]
  refine congrArg _ (funext fun r => ?_)
  change Pi.evalMonoidHom (fun _ : Fin slots.length => A) r (List.ofFn F).prod = _
  rw [map_list_prod, List.map_ofFn]
  have hmem : slots[r.val] ∈ slots := List.getElem_mem _
  -- a factor that is not `1` at the place `r` comes from `r` or from the first leg of its crossing
  have hother : ∀ p, p ≠ r → F p r ≠ 1 → ∃ i i' c inv inv' anti anti',
      slots[p.val] = (i, Sum.inl (c, false, inv, anti)) ∧
        slots[r.val] = (i', Sum.inl (c, true, inv', anti')) := by
    intro p hp hne
    simp only [F] at hne
    rcases h : slots[p.val] with ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩ <;> simp only [h] at hne
    · obtain ⟨q, i', inv', anti', hq⟩ :=
        exists_slot (hlegs _ _ _ _ _ (h ▸ List.getElem_mem p.isLt) true)
      have hs := secondLegSlot_eq (hlegs _ _ _ _ _ (h ▸ List.getElem_mem p.isLt) true) (q := q)
        (by simp [hq, isLeg])
      by_cases hqr : q = r
      · exact ⟨i, i', c, inv, inv', anti, anti', rfl, hqr ▸ hq⟩
      · refine absurd ?_ hne
        rw [dif_pos (hs ▸ q.isLt)]
        simp [Pi.mulSingle_eq_of_ne hp.symm, hs, Pi.mulSingle_eq_of_ne (Ne.symm hqr)]
    · exact absurd rfl hne
    · simp [Pi.mulSingle_eq_of_ne hp.symm] at hne
  rcases hb : slots[r.val] with ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩ <;> rw [hb] at hmem
  · rw [prod_ofFn_eq _ r fun p hp => by
      by_contra hne
      obtain ⟨_, _, _, _, _, _, _, -, h⟩ := hother p hp hne
      simp [hb] at h]
    obtain ⟨q, i', inv', anti', hq⟩ := exists_slot (hlegs _ _ _ _ _ hmem true)
    have hs := secondLegSlot_eq (hlegs _ _ _ _ _ hmem true) (q := q) (by simp [hq, isLeg])
    have hqr : q ≠ r := fun e => by rw [e, hb] at hq; simp at hq
    simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hb]
    simp [hs, Pi.mulSingle_eq_of_ne hqr.symm, rawValue]
  · obtain ⟨p₀, i', inv', anti', hp₀⟩ := exists_slot (hlegs _ _ _ _ _ hmem false)
    have hp₀r : p₀ ≠ r := fun e => by rw [e, hb] at hp₀; simp at hp₀
    rw [prod_ofFn_eq _ p₀ fun p hp => by
      by_cases hpr : p = r
      · subst hpr; simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hb]; rfl
      by_contra hne
      obtain ⟨_, _, _, _, _, _, _, h₁, h₂⟩ := hother p hpr hne
      rw [hb] at h₂
      obtain ⟨-, rfl, -⟩ : i = _ ∧ c = _ ∧ inv = _ ∧ anti = _ := by simpa using h₂
      exact hp (Fin.ext (index_unique (hlegs _ _ _ _ _ hmem false) p.isLt p₀.isLt
        (by simp [h₁, isLeg]) (by simp [hp₀, isLeg])))]
    have hs := secondLegSlot_eq (hlegs _ _ _ _ _ hmem true) (q := r) (by simp [hb, isLeg])
    simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hp₀]
    simp [hs, Pi.mulSingle_eq_of_ne hp₀r.symm, rawValue]
  · rw [prod_ofFn_eq _ r fun p hp => by
      by_contra hne
      obtain ⟨_, _, _, _, _, _, _, -, h⟩ := hother p hp hne
      simp [hb] at h]
    simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hb]
    simp [rawValue]

/-- A product of elements, each put in one factor of a tensor power, listed factor after factor. -/
theorem prod_single {n : ℕ} (l : Fin n → List A) :
    (List.ofFn fun i : Fin n =>
      ((l i).map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) i)).prod).prod =
      PiTensorProduct.tprod k fun i => (l i).prod := by
  have h1 : (fun i : Fin n =>
      ((l i).map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) i)).prod) =
      PiTensorProduct.tprodMonoidHom k ∘ fun i => (Pi.mulSingle i (l i).prod : Fin n → A) :=
    funext fun i => (map_list_prod _ _).symm
  rw [h1, ← List.map_ofFn, ← map_list_prod, PiTensorProduct.tprodMonoidHom_apply]
  refine congrArg _ (funext fun r => ?_)
  change Pi.evalMonoidHom (fun _ : Fin n => A) r (List.ofFn _).prod = _
  rw [map_list_prod, List.map_ofFn, prod_ofFn_eq _ r fun p hp => by
    simp [Pi.mulSingle_eq_of_ne hp.symm]]
  simp

/-- When every crossing carries a pure tensor and has one leg of each kind, the product of beads is
the pure tensor of the products along the strands. -/
theorem total_tmul {n : ℕ} (g ginv : A) (φ : ℕ × ℕ → A × A) (code : Fin n → List Bead)
    (hlegs : ∀ i c second inv anti,
      (i, Sum.inl (c, second, inv, anti)) ∈ beadSlots (List.ofFn code) →
        ∀ s, (beadSlots (List.ofFn code)).countP (isLeg c s) = 1) :
    total (k := k) n (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) g ginv (beadSlots (List.ofFn code)) =
      PiTensorProduct.tprod k fun i => ((code i).map (value k g ginv φ)).prod := by
  have hslots : beadSlots (List.ofFn code) =
      (List.ofFn fun i : Fin n => (code i).map fun b => ((i : ℕ), b)).flatten := by
    rw [beadSlots, List.flatMap_def]
    exact congrArg List.flatten (List.ext_getElem (by simp) fun j h₁ h₂ => by simp)
  have hb : ∀ (i : Fin n) (b : Bead),
      slotMap k (HopfAlgebra.antipode k) n (some ((i : ℕ), b)) (rawValue g ginv φ b) =
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) i (value k g ginv φ b) := by
    rintro i (⟨c, s, inv, _ | _⟩ | x) <;> simp [slotMap, value]
  rw [total, prod_content g ginv φ hlegs, PiTensorProduct.lift.tprod, beadMul,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  have h1 : (List.ofFn fun p : Fin (beadSlots (List.ofFn code)).length =>
      slotMap k (HopfAlgebra.antipode k) n (beadSlots (List.ofFn code))[p.val]?
        (rawValue g ginv φ (beadSlots (List.ofFn code))[p.val].2)) =
      (beadSlots (List.ofFn code)).map fun b =>
        slotMap k (HopfAlgebra.antipode k) n (some b) (rawValue g ginv φ b.2) :=
    List.ext_getElem (by simp) fun j h₁ h₂ => by simp
  rw [h1, hslots, List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn, ← prod_single]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ => hb i b)

/-- Two functions of two-tensors, one for each crossing, that are linear at the crossings of a
finite set agree if they agree when every crossing carries a pure tensor. -/
theorem eq_of_pure {M : Type*} [AddCommGroup M] [Module k M] {F F' : (ℕ × ℕ → A ⊗[k] A) → M}
    (K : Finset (ℕ × ℕ))
    (hF : ∀ c ∈ K, ∀ Z, ∃ L : A ⊗[k] A →ₗ[k] M, ∀ z, F (Function.update Z c z) = L z)
    (hF' : ∀ c ∈ K, ∀ Z, ∃ L : A ⊗[k] A →ₗ[k] M, ∀ z, F' (Function.update Z c z) = L z)
    (h : ∀ φ : ℕ × ℕ → A × A,
      F (fun c => (φ c).1 ⊗ₜ (φ c).2) = F' fun c => (φ c).1 ⊗ₜ (φ c).2)
    (Z : ℕ × ℕ → A ⊗[k] A) (hZ : ∀ c ∉ K, ∃ a b, Z c = a ⊗ₜ b) : F Z = F' Z := by
  induction K using Finset.induction_on generalizing Z with
  | empty =>
    choose a b hab using fun c => hZ c (Finset.notMem_empty c)
    obtain rfl : Z = fun c => ((a c, b c) : A × A).1 ⊗ₜ[k] ((a c, b c) : A × A).2 := funext hab
    exact h fun c => (a c, b c)
  | insert c K hc ih =>
    obtain ⟨L, hL⟩ := hF c (Finset.mem_insert_self c K) Z
    obtain ⟨L', hL'⟩ := hF' c (Finset.mem_insert_self c K) Z
    have hlin : L = L' := by
      refine TensorProduct.ext' fun a b => ?_
      rw [← hL, ← hL']
      refine ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
        (fun x hx => hF' x (Finset.mem_insert_of_mem hx)) _ fun x hx => ?_
      by_cases hxc : x = c
      · subst hxc
        exact ⟨a, b, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne hxc]
        exact hZ x (by simp [hxc, hx])
    have h1 := hL (Z c)
    have h2 := hL' (Z c)
    rw [Function.update_eq_self] at h1 h2
    rw [h1, h2, hlin]

/-- The crossings with legs in a list of slots. -/
theorem exists_finset_crossings (slots : List (ℕ × Bead)) :
    ∃ K : Finset (ℕ × ℕ), ∀ c, c ∈ K ↔ ∃ i s inv anti,
      (i, Sum.inl (c, s, inv, anti)) ∈ slots := by
  refine ⟨(slots.filterMap fun b =>
    match b.2 with
    | Sum.inl (c, _) => some c
    | Sum.inr _ => none).toFinset, fun c => ?_⟩
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, ⟨c', s, inv, anti⟩ | x⟩, hb, hc⟩
    · obtain rfl : c' = c := by simpa using hc
      exact ⟨i, s, inv, anti, hb⟩
    · simp at hc
  · rintro ⟨i, s, inv, anti, hb⟩
    exact ⟨_, hb, rfl⟩

/-- Two linear expressions in products of beads agree if they agree when every crossing carries a
pure tensor.  Every crossing `c` that occurs in one of the products has one first and one second leg
in both, and it carries `R⁻¹` exactly if `neg c`. -/
theorem map_eq_map {n n' : ℕ} {M : Type*} [AddCommGroup M] [Module k M] (R : A ⊗[k] A) (g : A)
    (code : Fin n → List Bead) (code' : Fin n' → List Bead) (neg : ℕ × ℕ → Bool)
    (h : ∀ i c s inv anti, (i, Sum.inl (c, s, inv, anti)) ∈
        beadSlots (List.ofFn code) ++ beadSlots (List.ofFn code') →
      inv = neg c ∧ ∀ s', (beadSlots (List.ofFn code)).countP (isLeg c s') = 1 ∧
        (beadSlots (List.ofFn code')).countP (isLeg c s') = 1)
    (L : PiTensorProduct k (fun _ : Fin n => A) →ₗ[k] M)
    (L' : PiTensorProduct k (fun _ : Fin n' => A) →ₗ[k] M)
    (hL : ∀ φ : ℕ × ℕ → A × A,
      L (PiTensorProduct.tprod k fun i => ((code i).map (value k g (Ring.inverse g) φ)).prod) =
        L' (PiTensorProduct.tprod k fun i =>
          ((code' i).map (value k g (Ring.inverse g) φ)).prod)) :
    L (beadProduct k R g n (List.ofFn code)) = L' (beadProduct k R g n' (List.ofFn code')) := by
  classical
  obtain ⟨K, hK⟩ := exists_finset_crossings
    (beadSlots (List.ofFn code) ++ beadSlots (List.ofFn code'))
  have hone : ∀ c ∈ K, ∀ s', (beadSlots (List.ofFn code)).countP (isLeg c s') = 1 ∧
      (beadSlots (List.ofFn code')).countP (isLeg c s') = 1 := fun c hc => by
    obtain ⟨i, s, inv, anti, hb⟩ := (hK c).1 hc
    exact (h i c s inv anti hb).2
  have hmem : ∀ i c s inv anti, (i, Sum.inl (c, s, inv, anti)) ∈ beadSlots (List.ofFn code) →
      c ∈ K ∧ inv = neg c := fun i c s inv anti hb =>
    ⟨(hK c).2 ⟨i, s, inv, anti, List.mem_append_left _ hb⟩,
      (h i c s inv anti (List.mem_append_left _ hb)).1⟩
  have hmem' : ∀ i c s inv anti, (i, Sum.inl (c, s, inv, anti)) ∈ beadSlots (List.ofFn code') →
      c ∈ K ∧ inv = neg c := fun i c s inv anti hb =>
    ⟨(hK c).2 ⟨i, s, inv, anti, List.mem_append_right _ hb⟩,
      (h i c s inv anti (List.mem_append_right _ hb)).1⟩
  have hpure : ∀ c, ∃ Z : A ⊗[k] A,
      (c ∈ K → Z = if neg c then Ring.inverse R else R) ∧ (c ∉ K → Z = 0 ⊗ₜ[k] 0) := fun c => by
    by_cases hc : c ∈ K
    · exact ⟨_, fun _ => rfl, fun h => absurd hc h⟩
    · exact ⟨_, fun h => absurd h hc, fun _ => rfl⟩
  choose Z hZ using hpure
  rw [beadProduct_eq_total R g n _ Z fun i c s inv anti hb => by
      rw [(hZ c).1 (hmem i c s inv anti hb).1, ← (hmem i c s inv anti hb).2],
    beadProduct_eq_total R g n' _ Z fun i c s inv anti hb => by
      rw [(hZ c).1 (hmem' i c s inv anti hb).1, ← (hmem' i c s inv anti hb).2]]
  refine eq_of_pure (F := fun Z => L (total n Z _ _ _)) (F' := fun Z => L' (total n' Z _ _ _)) K
    (fun c hc Z => ?_) (fun c hc Z => ?_) (fun φ => ?_) Z fun c hc => ⟨0, 0, (hZ c).2 hc⟩
  · obtain ⟨F, hF⟩ := exists_total_update_eq n Z g (Ring.inverse g) fun s => (hone c hc s).1
    exact ⟨L ∘ₗ F, fun z => congrArg L (hF z)⟩
  · obtain ⟨F, hF⟩ := exists_total_update_eq n' Z g (Ring.inverse g) fun s => (hone c hc s).2
    exact ⟨L' ∘ₗ F, fun z => congrArg L' (hF z)⟩
  · have h1 := total_tmul (k := k) g (Ring.inverse g) φ code
      fun i c s inv anti hb s' => (hone c (hmem i c s inv anti hb).1 s').1
    have h2 := total_tmul (k := k) g (Ring.inverse g) φ code'
      fun i c s inv anti hb s' => (hone c (hmem' i c s inv anti hb).1 s').2
    exact (congrArg L h1).trans ((hL φ).trans (congrArg L' h2).symm)

end Published3.Links.BeadProduct
