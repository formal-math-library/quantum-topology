/-
Symmetrisation and parallels of a strand.
-/
import Canon.Jacobi.ParallelStrands
import Canon.Jacobi.Symmetrization
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.SymmetrizationAll
import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.StrutWheeling

/-!
# Symmetrisation and parallels of a strand

Two parallels of a symmetrised diagram are the symmetrisation, at two colours, of the diagram
with its colour doubled: `Δ ∘ χ = χ ∘ (x ↦ x + y)`.

## Main results

* `List.inv_factorial_smul_sum_permutations_filter`: the orderings of a list sorted into two
  parts.
* `Jacobi.doubledColours_of`: the doubled colour of a diagram.
* `Jacobi.parallelStrands_symmetrizationAt`: the parallels of a symmetrisation.
-/

noncomputable section

namespace List

variable {α : Type*} [DecidableEq α]

/-- Two orderings of the same nodup list differ by a permutation. -/
theorem Perm.exists_map_perm_eq {q r : List α} (hq : q.Nodup) (h : q.Perm r) :
    ∃ τ : Equiv.Perm α, q.map τ = r ∧ ∀ x, x ∉ q → τ x = x := by
  induction q generalizing r with
  | nil => exact ⟨1, by simp [h.nil_eq], fun x _ => rfl⟩
  | cons a q ih =>
    obtain ⟨hne, hq'⟩ := nodup_cons.1 hq
    obtain ⟨b, r, rfl⟩ : ∃ b r', r = b :: r' := ⟨r.head (by rintro rfl; simpa using h.length_eq), r.tail, (cons_head_tail _).symm⟩
    have hb : b ∈ a :: q := h.mem_iff.2 mem_cons_self
    have hbr : b ∉ r := (nodup_cons.1 (h.nodup_iff.1 hq)).1
    have h' : q.Perm (r.map (Equiv.swap a b)) := by
      have h2 := h.map (Equiv.swap a b)
      have h3 : ((a :: q).map (Equiv.swap a b)).Perm (a :: q) := by
        rw [perm_ext_iff_of_nodup (hq.map (Equiv.injective _)) hq]
        intro x
        rw [mem_map]
        refine ⟨?_, fun hx => ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self _ _ _⟩⟩
        · rintro ⟨y, hy, rfl⟩
          rcases eq_or_ne y a with rfl | hya
          · rwa [Equiv.swap_apply_left]
          rcases eq_or_ne y b with rfl | hyb
          · rw [Equiv.swap_apply_right]; exact mem_cons_self
          · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
        · rcases eq_or_ne x a with rfl | hya
          · rwa [Equiv.swap_apply_left]
          rcases eq_or_ne x b with rfl | hyb
          · rw [Equiv.swap_apply_right]; exact mem_cons_self
          · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
      have h4 := h3.symm.trans h2
      rw [map_cons, Equiv.swap_apply_right] at h4
      exact perm_cons a |>.1 h4
    obtain ⟨τ, hτ, hfix⟩ := ih hq' h'
    refine ⟨Equiv.swap a b * τ, ?_, fun x hx => ?_⟩
    · rw [map_cons, Equiv.Perm.mul_apply, hfix a hne, Equiv.swap_apply_left,
        show q.map (Equiv.swap a b * τ) = (q.map τ).map (Equiv.swap a b) by
          rw [map_map, Equiv.Perm.coe_mul], hτ, map_map]
      congr 1
      refine (map_congr_left fun y _ => ?_).trans (map_id r)
      simp
    · rw [Equiv.Perm.mul_apply, hfix x fun hm => hx (mem_cons_of_mem _ hm)]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ mem_cons_self))
        (fun e => hx (e ▸ hb))

/-- The orderings of a list, sorted by a predicate into two parts, run through all pairs of
orderings of the parts equally often. -/
theorem inv_factorial_smul_sum_permutations_filter {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] {l₀ : List α} (h : l₀.Nodup) (p : α → Bool)
    (G : List α → List α → M) :
    (l₀.length.factorial : K)⁻¹ •
        (l₀.permutations.map fun l => G (l.filter p) (l.filter fun x => !p x)).sum =
      (((l₀.filter p).length.factorial : K)⁻¹ *
          ((l₀.filter fun x => !p x).length.factorial : K)⁻¹) •
        ((l₀.filter p).permutations.map fun a =>
          ((l₀.filter fun x => !p x).permutations.map fun b => G a b).sum).sum := by
  set q : α → Bool := fun x => !p x with hq
  set P := l₀.permutations.toFinset with hP
  set A := (l₀.filter p).permutations.toFinset with hA
  set B := (l₀.filter q).permutations.toFinset with hB
  set F : List α → List α × List α := fun l => (l.filter p, l.filter q) with hF
  have hnA := h.filter p
  have hnB := h.filter q
  have hmaps : ∀ l ∈ P, F l ∈ A ×ˢ B := fun l hl => by
    rw [hP, mem_toFinset, mem_permutations] at hl
    simp only [Finset.mem_product, hA, hB, mem_toFinset, mem_permutations, hF]
    exact ⟨hl.filter p, hl.filter q⟩
  have hle : ∀ x ∈ A ×ˢ B, ∀ y ∈ A ×ˢ B,
      (P.filter fun l => F l = x).card ≤ (P.filter fun l => F l = y).card := by
    rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
    simp only [Finset.mem_product, hA, hB, mem_toFinset, mem_permutations] at hx hy
    have hnd : (a ++ b).Nodup := by
      refine Nodup.append (hx.1.nodup_iff.2 hnA) (hx.2.nodup_iff.2 hnB) fun z hz hz' => ?_
      have h1 := (mem_filter.1 (hx.1.mem_iff.1 hz)).2
      have h2 := (mem_filter.1 (hx.2.mem_iff.1 hz')).2
      simp [hq, h1] at h2
    obtain ⟨τ, hτ, -⟩ := Perm.exists_map_perm_eq hnd
      ((hx.1.trans hy.1.symm).append (hx.2.trans hy.2.symm))
    rw [map_append] at hτ
    obtain ⟨hc, hd⟩ := append_inj hτ (by rw [length_map, (hx.1.trans hy.1.symm).length_eq])
    have hpres : ∀ z ∈ l₀, p (τ z) = p z ∧ τ z ∈ l₀ := fun z hz => by
      cases hpz : p z
      · have hm : τ z ∈ d := hd ▸ mem_map_of_mem
          (hx.2.mem_iff.2 (mem_filter.2 ⟨hz, by simp [hq, hpz]⟩))
        have := mem_filter.1 (hy.2.mem_iff.1 hm)
        exact ⟨by simpa [hq] using this.2, this.1⟩
      · have hm : τ z ∈ c := hc ▸ mem_map_of_mem (hx.1.mem_iff.2 (mem_filter.2 ⟨hz, hpz⟩))
        have := mem_filter.1 (hy.1.mem_iff.1 hm)
        exact ⟨this.2, this.1⟩
    have hperm : (l₀.map τ).Perm l₀ := by
      refine (subperm_of_subset (h.map τ.injective) fun z hz => ?_).perm_of_length_le (by simp)
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
      exact (hpres w hw).2
    refine Finset.card_le_card_of_injOn (map τ) (fun l hl => ?_)
      ((map_injective_iff.2 τ.injective).injOn)
    rw [Finset.mem_coe, Finset.mem_filter, hP, mem_toFinset, mem_permutations] at hl
    obtain ⟨hl, hFl⟩ := hl
    rw [Finset.mem_coe, Finset.mem_filter, hP, mem_toFinset, mem_permutations]
    refine ⟨(hl.map τ).trans hperm, ?_⟩
    simp only [hF, Prod.mk.injEq] at hFl ⊢
    rw [filter_map, filter_map]
    constructor
    · rw [← hc, ← hFl.1]
      refine congrArg _ (filter_congr fun z hz => ?_)
      simp [(hpres z (hl.mem_iff.1 hz)).1]
    · rw [← hd, ← hFl.2]
      refine congrArg _ (filter_congr fun z hz => ?_)
      simp [hq, (hpres z (hl.mem_iff.1 hz)).1]
  have hx₀ : (l₀.filter p, l₀.filter q) ∈ A ×ˢ B :=
    hmaps l₀ (by rw [hP, mem_toFinset, mem_permutations])
  set c := (P.filter fun l => F l = (l₀.filter p, l₀.filter q)).card with hc
  have hcard : ∀ x ∈ A ×ˢ B, (P.filter fun l => F l = x).card = c := fun x hx =>
    le_antisymm (hle x hx _ hx₀) (hle _ hx₀ x hx)
  have hlen : ∀ l : List α, l.Nodup → l.permutations.toFinset.card = l.length.factorial :=
    fun l hl => by rw [toFinset_card_of_nodup (nodup_permutations l hl), length_permutations]
  have htot : l₀.length.factorial =
      c * ((l₀.filter p).length.factorial * (l₀.filter q).length.factorial) := by
    rw [← hlen l₀ h, Finset.card_eq_sum_card_fiberwise (f := F) (t := A ×ˢ B) hmaps,
      Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_product, hA, hB,
      hlen _ hnA, hlen _ hnB, smul_eq_mul, mul_comm]
  have hsum : (l₀.permutations.map fun l => G (l.filter p) (l.filter q)).sum =
      (c : K) • ((l₀.filter p).permutations.map fun a =>
          ((l₀.filter q).permutations.map fun b => G a b).sum).sum := by
    rw [← sum_toFinset _ (nodup_permutations l₀ h),
      ← Finset.sum_fiberwise_of_maps_to (g := F) (t := A ×ˢ B) hmaps,
      Finset.sum_congr rfl fun x hx => (Finset.sum_congr rfl fun l hl => (show
        G (l.filter p) (l.filter q) = G x.1 x.2 by rw [← (Finset.mem_filter.1 hl).2])).trans
          ((Finset.sum_const _).trans (by rw [hcard x hx])),
      ← Finset.smul_sum, Nat.cast_smul_eq_nsmul, Finset.sum_product,
      sum_toFinset _ (nodup_permutations _ hnA)]
    exact congrArg _ (congrArg List.sum (map_congr_left fun a _ =>
      sum_toFinset _ (nodup_permutations _ hnB)))
  rw [hsum, smul_smul, htot]
  congr 1
  have hc0 : (c : K) ≠ 0 := Nat.cast_ne_zero.2 fun h0 =>
    Nat.factorial_ne_zero l₀.length (by rw [htot, h0, zero_mul])
  push_cast
  field_simp

end List

namespace Jacobi

open TangleSpace TangleDiagram

variable (K : Type*) [Field K] [CharZero K]

/-- Open diagrams with their colour doubled into two colours. -/
def doubledColours : OpenSpace K →ₗ[K] TangleSpace K (colourKinds 2) :=
  doubling (colourKinds 2) 0 1 rfl rfl ∘ₗ
    embedSites K (fun _ : Unit => SiteKind.asterisk) (colourKinds 2)
      (isPartialInv_const_unit (0 : Colour 2)) (fun _ => rfl)

variable {K}

/-- Doubling the colour of a diagram: the sum over the colours of its legs. -/
theorem doubledColours_of (D : TangleDiagram Unit) :
    doubledColours K (of K _ D) =
      ∑ f : D.L → Fin 2, of K (colourKinds 2) (D.liftLegs f) := by
  have hE : embedSites K (fun _ : Unit => SiteKind.asterisk) (colourKinds 2)
      (isPartialInv_const_unit (0 : Colour 2)) (fun _ => rfl) (of K _ D) =
      of K _ (D.embedSites (isPartialInv_const_unit (0 : Colour 2))) := embedSites_of ..
  set E := D.embedSites (isPartialInv_const_unit (0 : Colour 2)) with hEdef
  let e : (D.L → Fin 2) ≃ Finset D.L :=
    { toFun := fun f => Finset.univ.filter fun l => f l = 1
      invFun := fun T l => if l ∈ T then 1 else 0
      left_inv := fun f => funext fun l => by
        rcases Fin.exists_fin_two.1 ⟨f l, rfl⟩ with h | h <;> simp [h]
      right_inv := fun T => by ext l; by_cases h : l ∈ T <;> simp [h] }
  have hrec : ∀ f : D.L → Fin 2,
      E.recolour (0 : Colour 2) 1 (e f) = D.liftLegs f := by
    intro f
    have hmem : ∀ l : D.L, l ∈ e f ↔ f l = 1 := fun l => by simp [e]
    refine mk_legs_congr _ (funext fun s => ?_) ..
    change movedLegs (s = 0) (s = 1) _ (E.legs s) (E.legs 0) = _
    fin_cases s <;> simp [movedLegs] <;>
      refine List.filter_congr fun (l : D.L) _ => ?_ <;>
      rcases Fin.exists_fin_two.1 ⟨f l, rfl⟩ with h | h <;>
      simp [h] <;>
      first
        | exact (hmem l).2 h
        | exact fun hm => absurd ((hmem l).1 hm) (by simp [h])
  have hall : (E.legs 0).toFinset.powerset = (Finset.univ : Finset (Finset D.L)) :=
    Finset.eq_univ_of_forall fun T => Finset.mem_powerset.2 fun l _ =>
      List.mem_toFinset.2 (D.mem_legs_unit l)
  rw [doubledColours, LinearMap.comp_apply, hE]
  refine (doubling_of (k := K) (colourKinds 2) 0 1 rfl rfl E).trans ?_
  change ∑ T ∈ (E.legs 0).toFinset.powerset, _ = _
  rw [hall]
  exact (Fintype.sum_equiv e (fun f => of K (colourKinds 2) (D.liftLegs f))
    (fun T => of K (colourKinds 2) (E.recolour (0 : Colour 2) 1 T))
    fun f => congrArg (of K (colourKinds 2)) (hrec f).symm).symm

/-- **Parallels of a symmetrisation.** -/
theorem parallelStrands_symmetrizationAt (u : OpenSpace K) :
    parallelStrands K 2
        (symmetrizationAt K () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) u) =
      symmetrization K (List.finRange 2) (colourKinds 2) (fun _ => SiteKind.interval)
        (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) (doubledColours K u) := by
  induction u using induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [doubledColours_of, map_sum]
    erw [lift_of]
    rw [map_smul, map_list_sum, List.map_map]
    have hpar : ∀ l : List D.L, parallelStrands K 2 (of K _ (D.setLegs () l)) =
        ∑ f : D.L → Fin 2,
          of K (fun _ : Fin 2 => SiteKind.interval) ((D.setLegs () l).liftLegs f) :=
      fun l => lift_of _ _ _ _ _ _ _
    simp only [Function.comp_def]
    rw [List.map_congr_left (g := fun l => ∑ f : D.L → Fin 2,
          of K (fun _ : Fin 2 => SiteKind.interval) ((D.setLegs () l).liftLegs f))
          fun l _ => hpar l, ← List.sum_toFinset _
      (List.nodup_permutations _ (D.legs_nodup ())), Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [List.sum_toFinset _ (List.nodup_permutations _ (D.legs_nodup ()))]
    set R := D.liftLegs f with hR
    let G : List D.L → List D.L → TangleSpace K (fun _ : Fin 2 => SiteKind.interval) :=
      fun a b => of K _ ((R.setLegs 1 a).setLegs 0 b)
    set p : D.L → Bool := fun x => decide (f x = 1) with hp
    have hnot : ∀ l : List D.L, (l.filter fun x => !p x) = l.filter fun x => f x = 0 := fun l =>
      List.filter_congr fun x _ => by
        rcases Fin.exists_fin_two.1 ⟨f x, rfl⟩ with h | h <;> simp [hp, h]
    have hlift : ∀ l ∈ (D.legs ()).permutations,
        of K (fun _ : Fin 2 => SiteKind.interval) ((D.setLegs () l).liftLegs f) =
          G (l.filter p) (l.filter fun x => !p x) := fun l hl => by
      have hl' := List.mem_permutations.1 hl
      have h1 : (l.filter p).Perm (R.legs 1) := hl'.filter p
      have h0 : (l.filter fun x => !p x).Perm (R.legs 0) := by
        rw [hnot]
        exact hl'.filter _
      refine congrArg (of K _) (mk_legs_congr _ (funext fun s => ?_) ..)
      change ((Function.update D.legs () (D.reorder () l) ()).filter fun x => f x = s) =
        Function.update (Function.update R.legs 1 (R.reorder 1 (l.filter p))) 0
          ((R.setLegs 1 (l.filter p)).reorder 0 (l.filter fun x => !p x)) s
      rw [Function.update_self, D.reorder_of_perm hl']
      revert s
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · have h0' : (l.filter fun x => !p x).Perm ((R.setLegs 1 (l.filter p)).legs 0) :=
          (setLegs_legs_of_ne R (l.filter p) (by decide : (0 : Fin 2) ≠ 1)).symm ▸ h0
        refine (hnot l).symm.trans (((R.setLegs 1 (l.filter p)).reorder_of_perm h0').symm.trans
          (Eq.symm ?_))
        exact Function.update_self (0 : Fin 2) _ _
      · exact (R.reorder_of_perm h1).symm.trans
          ((Function.update_self (1 : Fin 2) _ R.legs).symm.trans
            (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _).symm)
    rw [List.map_congr_left hlift]
    change ((D.legs ()).length.factorial : K)⁻¹ • _ = _
    rw [List.inv_factorial_smul_sum_permutations_filter (D.legs_nodup ()) p G, hnot,
      symmetrization]
    refine Eq.trans ?_ (lift_of _ _ _ _ _ _ R).symm
    change _ = (([0, 1] : List (Fin 2)).map fun s => ((R.numLegs s).factorial : K)⁻¹).prod •
      ((R.reorderings [0, 1]).map (of K _)).sum
    rw [reorderings_cons, reorderings_cons, reorderings_nil, List.flatMap_singleton,
      List.flatMap_def, List.map_map, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_map]
    congr 1
    · simp [TangleDiagram.numLegs, hp, mul_comm]
      rfl
    · refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      change _ = ((((R.setLegs 1 a).legs 0).permutations.map
        fun q => (R.setLegs 1 a).setLegs 0 q).map (of K _)).sum
      have e0 : (R.setLegs 1 a).legs 0 = R.legs 0 :=
        setLegs_legs_of_ne R a (by decide : (0 : Fin 2) ≠ 1)
      rw [e0, List.map_map]
      rfl

end Jacobi

end
