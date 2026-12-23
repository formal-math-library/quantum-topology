/-
The braid words of four strands that two minima absorb.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SixPlat
import Canon.Lemmas.Links3.Proofs.Braid.HildenSubgroup

/-!
# The braid words of four strands that two minima absorb

The proofs on plats of six strands use braid words of four strands that carry two minima side by
side to two minima side by side, up to isotopy.  These are the words of the elements of Hilden's
subgroup.

## Main results

* `Published3.Links.CupWord.isCupWord_iff`
* `Published3.Links.CupWord.map_hildenSubgroup_le_sixStabiliser`: on six strands, Hilden's subgroup
  keeps every plat.
-/

open Canon Canon.BraidGroup Canon.SlicedTangle

namespace Published3.Links.CupWord

variable {v w : BraidWord 4}

/-- Different lines stay different above a braid word. -/
theorem braidEnds_injective (v : BraidWord 4) :
    Function.Injective fun s : List (TangleEnd Unit) => braidEnds s v := by
  induction v with
  | nil => exact fun _ _ h => h
  | cons l v ih =>
    refine fun s t h => ih ?_
    have := congrArg (swapAt · l.1) h
    simpa [braidEnds] using this

/-- Every pair of minima side by side comes out above a word that two minima absorb. -/
theorem exists_braidEnds_eq (h : IsCupWord v) (a b : TangleEnd Unit) :
    ∃ a' b', braidEnds (platEnds false a' b') v = platEnds false a b := by
  choose f g hf _ using h
  have hinj : Function.Injective fun x : TangleEnd Unit × TangleEnd Unit =>
      (f x.1 x.2, g x.1 x.2) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    have e' := braidEnds_injective v ((hf x y).trans ((congrArg₂ (platEnds false)
      (congrArg Prod.fst e) (congrArg Prod.snd e)).trans (hf x' y').symm))
    simp only [platEnds, List.cons.injEq] at e'
    exact Prod.ext e'.1 e'.2.2.1
  obtain ⟨⟨x, y⟩, e⟩ := Finite.injective_iff_surjective.1 hinj (a, b)
  exact ⟨x, y, (hf x y).trans (congrArg₂ (platEnds false) (congrArg Prod.fst e)
    (congrArg Prod.snd e))⟩

/-- Whether two minima absorb a word depends only on its braid. -/
theorem isCupWord_congr (h : IsCupWord v) (e : ofWord v = ofWord w) : IsCupWord w := fun a b => by
  obtain ⟨a', b', he, hi⟩ := h a b
  have hs := length_platEnds false a b
  refine ⟨a', b', (braidEnds_congr hs e).symm.trans he, .trans ?_ hi⟩
  exact (PlainIsotopic.refl (isPath_platCups false a b)).append
    ((wordIsotopic_braidSlices (Coupon := NoCoupon Unit) hs e).plain.cast rfl he).symm

/-- Two minima absorb one word after the other. -/
theorem isCupWord_append (hv : IsCupWord v) (hw : IsCupWord w) : IsCupWord (v ++ w) :=
  fun a b => by
  obtain ⟨a₁, b₁, e₁, i₁⟩ := hw a b
  obtain ⟨a₂, b₂, e₂, i₂⟩ := hv a₁ b₁
  refine ⟨a₂, b₂, by rw [braidEnds_append, e₁, e₂], ?_⟩
  rw [braidSlices_append, ← List.append_assoc, e₁]
  exact (i₁.append (PlainIsotopic.refl (e₂ ▸ isPath_braidSlices _ v))).trans i₂

/-- Two minima absorb the words of the trivial braid. -/
theorem isCupWord_of_eq_one (h : ofWord v = 1) : IsCupWord v :=
  isCupWord_congr (v := []) (fun a b => ⟨a, b, rfl, by
    simpa [braidSlices] using PlainIsotopic.refl (isPath_platCups false a b)⟩)
    (ofWord_nil.trans h.symm)

/-- The braids whose words two minima absorb. -/
def cupGroup : Subgroup (Canon.BraidGroup 4) where
  carrier := {β | ∀ v, ofWord v = β → IsCupWord v}
  one_mem' _ h := isCupWord_of_eq_one h
  mul_mem' {x y} hx hy v h := by
    obtain ⟨u, rfl⟩ := ofWord_surjective x
    obtain ⟨w, rfl⟩ := ofWord_surjective y
    exact isCupWord_congr (isCupWord_append (hx u rfl) (hy w rfl)) (by rw [ofWord_append, h])
  inv_mem' {x} hx v h a b := by
    obtain ⟨u, rfl⟩ := ofWord_surjective x
    obtain ⟨a₁, b₁, e₁⟩ := exists_braidEnds_eq (hx u rfl) a b
    obtain ⟨a₂, b₂, e₂, i₂⟩ := hx u rfl a₁ b₁
    obtain ⟨a₃, b₃, e₃, i₃⟩ := isCupWord_of_eq_one (v := v ++ u)
      (by rw [ofWord_append, h, inv_mul_cancel]) a₁ b₁
    rw [braidEnds_append, e₁] at e₃
    rw [braidSlices_append, ← List.append_assoc, e₁] at i₃
    refine ⟨a₃, b₃, e₃, .trans ?_ i₃⟩
    have h₂ := e₂.symm.trans e₁
    simp only [platEnds, List.cons.injEq] at h₂
    obtain ⟨rfl, -, rfl, -⟩ := h₂
    exact i₂.symm.append (PlainIsotopic.refl (e₃ ▸ isPath_braidSlices _ v))

/-- The words absorbed by two minima are those of the products of the moves of the minima. -/
theorem moveGroup_le_cupGroup : Hilden.moveGroup ≤ cupGroup := by
  have h₀ : σ 0 ∈ cupGroup := fun v h =>
    isCupWord_congr (isCupWord_kink true) (by rw [h]; simp [ofWord])
  have h₁ : σ 1 * σ 0 * σ 2 * σ 1 ∈ cupGroup := fun v h =>
    isCupWord_congr (isCupWord_exchange true) (by rw [h]; simp [ofWord, mul_assoc])
  have h₂ : σ 1 * σ 2 * σ 2 * σ 1 ∈ cupGroup := fun v h =>
    isCupWord_congr (isCupWord_loop true) (by rw [h]; simp [ofWord, mul_assoc])
  rw [Hilden.moveGroup, Subgroup.closure_le]
  rintro x (rfl | rfl | rfl)
  · exact h₀
  · have hc : (σ 0 : Canon.BraidGroup 4) * (σ 2)⁻¹ = (σ 2)⁻¹ * σ 0 :=
      ((commute_σ (i := 0) (j := 2) (Or.inl (by decide))).inv_right).eq
    have e : (σ 1 * σ 0 ^ 2 * σ 1 : Canon.BraidGroup 4) =
        σ 1 * σ 0 * σ 2 * σ 1 * (σ 1 * σ 2 * σ 2 * σ 1)⁻¹ * (σ 1 * σ 0 * σ 2 * σ 1) := by
      calc _ = σ 1 * σ 0 * ((σ 2)⁻¹ * σ 0) * σ 2 * σ 1 := by rw [← hc, sq]; group
        _ = _ := by group
    rw [e]
    exact mul_mem (mul_mem h₁ (inv_mem h₂)) h₁
  · exact h₁

/-- **The words absorbed by two minima side by side** are the words of the elements of Hilden's
subgroup on four strands. -/
theorem isCupWord_iff : IsCupWord v ↔
    (Bridge.Braid.groupEquiv 4).symm (ofWord v) ∈ Published3.Braid.hildenSubgroup 2 := by
  have h : (Bridge.Braid.groupEquiv 4).symm (ofWord v) ∈ Published3.Braid.hildenSubgroup 2 ↔
      ofWord v ∈ BridgePlat.sideStabiliser := by
    rw [← Hilden.map_hildenSubgroup_eq]
    exact ((Published3.Braid.hildenSubgroup 2).mem_map_equiv).symm
  rw [h]
  refine ⟨fun hv K γ => ⟨fun hK => ?_, fun hK => ?_⟩, fun hv => ?_⟩
  · have := IsPlatOf.of_bottom (v' := []) (fun a b => by
      obtain ⟨a₁, b₁, e, i⟩ := hv a b
      exact ⟨a₁, b₁, e, by simpa [braidSlices, braidEnds, e] using i⟩) hK
    rwa [ofWord_nil, mul_one] at this
  · refine IsPlatOf.of_bottom (v := []) (fun a b => ?_) (by rwa [ofWord_nil, mul_one])
    obtain ⟨a₁, b₁, e₁⟩ := exists_braidEnds_eq hv a b
    obtain ⟨a₂, b₂, e₂, i₂⟩ := hv a₁ b₁
    have h₂ := e₂.symm.trans e₁
    simp only [platEnds, List.cons.injEq] at h₂
    obtain ⟨rfl, -, rfl, -⟩ := h₂
    exact ⟨a₁, b₁, e₁.symm, by simpa [braidSlices, braidEnds] using i₂.symm⟩
  · exact moveGroup_le_cupGroup (Hilden.sideStabiliser_eq_moveGroup ▸ hv) v rfl

/-- Hilden's subgroup on six strands keeps the knots of the plats of six strands. -/
theorem map_hildenSubgroup_le_sixStabiliser : (Published3.Braid.hildenSubgroup 3).map
    (Bridge.Braid.groupEquiv 6).toMonoidHom ≤ sixStabiliser := by
  let s : Fin (6 - 1) → _root_.Braid.BraidGroup 6 := _root_.Braid.BraidGroup.σ
  have h : ∀ i, Bridge.Braid.groupEquiv 6 (s i) = σ i := Bridge.Braid.groupEquiv_σ
  have h₀ {β : Canon.BraidGroup 4} (hβ : β ∈ Hilden.moveGroup) :
      shift 0 (by norm_num : 0 + 4 ≤ 6) β ∈ sixStabiliser := by
    obtain ⟨v, rfl⟩ := ofWord_surjective β
    have hv := moveGroup_le_cupGroup hβ v rfl
    exact hv.shift_zero_mem (exists_braidEnds_eq hv)
  have h₁ := h₀ (Subgroup.subset_closure (.inl rfl))
  have h₂ := h₀ (Subgroup.subset_closure (.inr (.inl rfl)))
  have h₃ := h₀ (Subgroup.subset_closure (.inr (.inr rfl)))
  have h₄ := (isCupWord_exchange true).shift_two_mem (exists_braidEnds_eq (isCupWord_exchange true))
  simp only [ofWord_cons, ofWord_nil, cond_true, mul_one, map_mul, map_pow, shift_σ] at h₁ h₂ h₃ h₄
  rw [Subgroup.map_le_iff_le_comap, Published3.Braid.hildenSubgroup, Subgroup.closure_le]
  rintro g ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨i, hi, rfl⟩)
  · show Bridge.Braid.groupEquiv 6 (s 0) ∈ sixStabiliser
    exact (h 0).symm ▸ h₁
  · show Bridge.Braid.groupEquiv 6 (s 1 * s 0 ^ 2 * s 1) ∈ sixStabiliser
    rw [map_mul, map_mul, map_pow, h, h]
    exact h₂
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · show Bridge.Braid.groupEquiv 6 (s 1 * s 0 * s 2 * s 1) ∈ sixStabiliser
      rw [map_mul, map_mul, map_mul, h, h, h]
      exact h₃
    · show Bridge.Braid.groupEquiv 6 (s 3 * s 2 * s 4 * s 3) ∈ sixStabiliser
      rw [map_mul, map_mul, map_mul, h, h, h, mul_assoc, mul_assoc]
      exact h₄

end Published3.Links.CupWord
