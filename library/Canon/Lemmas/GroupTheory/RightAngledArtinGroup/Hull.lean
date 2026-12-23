/-
Hulls of quasiconvex subgroups of right-angled Artin groups.
-/
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.CanonicalCompletion
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Median

/-!
# The hull of a quasiconvex subgroup

The least set of elements of a finitely generated right-angled Artin group that contains a
subgroup `H` and is closed under geodesics is invariant under `H`, connected and closed under
completing squares. When geodesics between members of `H` stay near `H`, Haglund's lemma gives
it finitely many orbits, and canonical completion makes `H` a virtual retract.
-/

namespace SimpleGraph.RightAngledArtinGroup

variable {V : Type*} {G : SimpleGraph V}

/-- Two letters at adjacent vertices have a product of length two. -/
theorem length_letterVal_mul_of_adj {x y : V × Bool} (h : G.Adj x.1 y.1) :
    length (letterVal G x * letterVal G y) = 2 := by
  have hne : y ≠ letterInv x := fun e => h.ne (by rw [e, letterInv_fst])
  have hr : Reduced G [x, y] := ⟨⟨trivial, rfl⟩, by simp [takeLetter, hne, h.symm]⟩
  simpa [wordProd] using hr.length_eq

/-- A subgroup of a finitely generated right-angled Artin group is a virtual retract if every
element between two of its members is within `κ` of it. -/
theorem isVirtualRetract_of_near [Finite V]
    (H : Subgroup G.RightAngledArtinGroup) {κ : ℕ}
    (near : ∀ a ∈ H, ∀ b ∈ H, ∀ m, Between a m b → ∃ c ∈ H, length (c⁻¹ * m) ≤ κ) :
    H.IsVirtualRetract := by
  classical
  let Closed (T : Set G.RightAngledArtinGroup) : Prop := ∀ a ∈ T, ∀ b ∈ T, ∀ m,
    Between a m b → m ∈ T
  -- the hull: the least geodesically closed set containing `H`
  let C : Set G.RightAngledArtinGroup := {v | ∀ T, (H : Set _) ⊆ T → Closed T → v ∈ T}
  have hsub : ∀ h ∈ H, h ∈ C := fun h hh T hT _ => hT hh
  have hclosed : Closed C := fun a ha b hb m hm T hT hc =>
    hc a (ha T hT hc) b (hb T hT hc) m hm
  -- a geodesic between two members of the hull stays in it
  have path : ∀ n, ∀ a ∈ C, ∀ b ∈ C, length (a⁻¹ * b) = n → Relation.ReflTransGen
      (fun a b => a ∈ C ∧ b ∈ C ∧ ∃ v, b = a * G.artinGenerator v ∨ b = a * (G.artinGenerator v)⁻¹)
      a b := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih
    intro a ha b hb hn
    by_cases hab : a⁻¹ * b = 1
    · rw [inv_mul_eq_one.mp hab]
    · obtain ⟨x, hx⟩ := exists_isFirstLetter hab
      have hx' := hx.length_eq
      have e₁ : a⁻¹ * (a * letterVal G x) = letterVal G x := inv_mul_cancel_left _ _
      have e₂ : (a * letterVal G x)⁻¹ * b = (letterVal G x)⁻¹ * (a⁻¹ * b) := by group
      have ha' : a * letterVal G x ∈ C :=
        hclosed a ha b hb _ (by rw [Between, e₁, e₂, length_letterVal]; omega)
      refine Relation.ReflTransGen.head ⟨ha, ha', x.1, ?_⟩
        (ih _ (by rw [e₂]; omega) _ ha' _ hb rfl)
      rcases x with ⟨v, _ | _⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
  refine isVirtualRetract_of_square_closed H C (hsub 1 H.one_mem) ?_ ?_ ?_ ?_
  · intro h hh g hg T hT hc
    refine hg {x | h * x ∈ T} (fun x hx => hT (H.mul_mem hh hx)) fun a ha b hb m hm => ?_
    exact hc _ ha _ hb _ ((between_mul_left_iff h).mpr hm)
  · obtain ⟨R, hR⟩ := exists_bound_of_forall_mem_sep (G := G) κ
    refine ⟨_, finite_setOf_length_le R, fun g hg => ?_⟩
    have hqc : ∀ a ∈ (H : Set _), ∀ b ∈ (H : Set _), ∀ m, Between a m b →
        ∃ c ∈ (H : Set _), length (m⁻¹ * c) ≤ κ := fun a ha b hb m hm =>
      let ⟨c, hc, hcm⟩ := near a ha b hb m hm
      ⟨c, hc, length_inv_mul_comm c m ▸ hcm⟩
    -- a halfspace containing `H` contains the hull
    have hwall : ∀ y ∈ (H : Set _), ∀ W ∈ sep y g, ∃ z ∈ (H : Set _), W ∈ sep y z := by
      intro y _ W hW
      by_contra hno
      refine hg {x | W ∉ sep y x} (fun z hz hWz => hno ⟨z, hz, hWz⟩)
        (fun a ha b hb m hm hWm => ?_) hW
      simp only [Set.mem_ofPred_eq] at ha hb
      have h₁ := mem_sep_trans y a m W
      have h₂ := mem_sep_trans y a b W
      have h₃ : W ∈ sep a m → W ∈ sep a b := fun h => hm.sep_subset h
      tauto
    obtain ⟨y, hy, hle⟩ := hR (H : Set _) ⟨1, H.one_mem⟩ hqc g hwall
    exact ⟨y, hy, _, hle, (mul_inv_cancel_left y g).symm⟩
  · intro u v huv x y hx hy g _ hgx hgy
    obtain ⟨s, rfl⟩ : ∃ s, x = letterVal G (u, s) :=
      hx.elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
    obtain ⟨t, rfl⟩ : ∃ t, y = letterVal G (v, t) :=
      hy.elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
    have hc := commute_letterVal (x := (u, s)) (y := (v, t)) huv
    refine hclosed _ hgx _ hgy _ ?_
    have e₁ : (g * letterVal G (u, s))⁻¹ * (g * letterVal G (u, s) * letterVal G (v, t)) =
        letterVal G (v, t) := by group
    have e₂ : (g * letterVal G (u, s) * letterVal G (v, t))⁻¹ * (g * letterVal G (v, t)) =
        letterVal G (letterInv (u, s)) := by
      rw [mul_assoc g, hc.eq, letterVal_letterInv]; group
    have e₃ : (g * letterVal G (u, s))⁻¹ * (g * letterVal G (v, t)) =
        letterVal G (letterInv (u, s)) * letterVal G (v, t) := by
      rw [letterVal_letterInv]; group
    rw [Between, e₁, e₂, e₃, length_letterVal, length_letterVal,
      length_letterVal_mul_of_adj (show G.Adj (letterInv (u, s)).1 (v, t).1 from huv)]
  · exact fun g hg => path _ 1 (hsub 1 H.one_mem) g hg rfl

end SimpleGraph.RightAngledArtinGroup
