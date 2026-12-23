/-
Later surfaces glued beside the rims.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.StripsDiscs
import Canon.Lemmas.FurtherNotions.CircleCap.Renumbered
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Summand

/-!
# Surfaces glued beside the rims

Gluing later surfaces to boundaries that are no rims keeps the rims.

## Main results

* `FurtherNotions.CircleCap.IsRims.strips`: strips at the rims.
* `FurtherNotions.CircleCap.rimsProj_glueChain_beside`: the chains of surfaces with rims.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList List Equiv Perm
open MulAction
open scoped Pointwise

/-- **Strips at the rims** keep them, whatever is joined to the other boundaries. -/
theorem IsRims.strips {σ τ σ' τ' : Perm ℕ} {A B : Set ℕ} {e : ℕ → ℕ} (h : IsRims σ τ A)
    (he : Function.Injective e) (hσ : ∀ x, σ' (e x) = e (σ x))
    (hτ : ∀ x, τ x ≠ x → τ' (e x) = e (τ x)) (hA : ∀ s ∈ A, τ s = s)
    (hB : ∀ t ∈ B, ∃ s ∈ A, ∃ p, (∀ x, e x ≠ p ∧ e x ≠ t) ∧ σ' t = p ∧ σ' p = t ∧ τ' t = t ∧
      τ' p = e s ∧ τ' (e s) = p) : IsRims σ' τ' B := by
  -- the circle with the strip
  have key : ∀ t ∈ B, ∃ s ∈ A, e s ∈ rim σ' τ' t ∧ (∀ x, e x ∈ rim σ' τ' t → x ∈ rim σ τ s) ∧
      ∀ y ∈ rim σ' τ' t, τ' y = y → y = t := by
    intro t ht
    obtain ⟨s, hs, p, hp, h₁, h₂, h₃, h₄, h₅⟩ := hB t ht
    have f₁ : (σ' * τ') t = p := by rw [Perm.mul_apply, h₃, h₁]
    have f₂ : (σ' * τ') p = e (σ s) := by rw [Perm.mul_apply, h₄, hσ]
    have f₃ : (σ' * τ') (e s) = t := by rw [Perm.mul_apply, h₅, h₂]
    have f₄ {x : ℕ} (hx : x ∈ rim σ τ s) (hxs : x ≠ s) : (σ' * τ') (e x) = e (σ (τ x)) := by
      rw [Perm.mul_apply, hτ x fun h' => hxs (h.eq_of_opposite s hs x hx h'), hσ]
    have hσs : σ s ∈ rim σ τ s := by
      simpa [hA s hs] using next_mem_rim_iff.2 (self_mem_rim (σ := σ) (τ := τ) (s := s))
    have hU : σ' * τ' ∈ stabilizer (Perm ℕ) ({t, p} ∪ e '' rim σ τ s) := by
      refine mem_stabilizer_set.2 fun y => ⟨?_, ?_⟩
      · rintro ((hy | hy) | ⟨x, hx, hy⟩)
        · exact .inr ⟨s, self_mem_rim, (σ' * τ').injective (f₃.trans hy.symm)⟩
        · exact .inl (.inl ((σ' * τ').injective (hy.trans f₁.symm)))
        · obtain ⟨x, rfl⟩ := (σ * τ).surjective x
          have hx' : x ∈ rim σ τ s := next_mem_rim_iff.1 hx
          by_cases hxs : x = s
          · rw [hxs, Perm.mul_apply, hA s hs] at hy
            exact .inl (.inr ((σ' * τ').injective (hy.symm.trans f₂.symm)))
          · exact .inr ⟨x, hx', (σ' * τ').injective ((f₄ hx' hxs).trans hy)⟩
      · rintro ((rfl | rfl) | ⟨x, hx, rfl⟩)
        · exact .inl (.inr f₁)
        · exact .inr ⟨_, hσs, f₂.symm⟩
        · by_cases hxs : x = s
          · exact .inl (.inl (hxs ▸ f₃))
          · exact .inr ⟨_, next_mem_rim_iff.2 hx, (f₄ hx hxs).symm⟩
    have hU' {y : ℕ} (hy : y ∈ rim σ' τ' t) : y ∈ {t, p} ∪ e '' rim σ τ s :=
      (mem_iff_of_sameCycle hU hy).1 (.inl (.inl rfl))
    refine ⟨s, hs, ?_, fun x hx => ?_, fun y hy hy' => ?_⟩
    · exact SameCycle.symm ⟨1, by rw [zpow_one, f₃]⟩
    · obtain (h | h) | ⟨x', hx', h⟩ := hU' hx
      · exact absurd h (hp x).2
      · exact absurd h (hp x).1
      · exact he h ▸ hx'
    · obtain (h' | rfl) | ⟨x, hx, rfl⟩ := hU' hy
      · exact h'
      · exact absurd (h₄.symm.trans hy') (hp s).1
      · by_cases hxs : x = s
        · rw [hxs, h₅] at hy'
          exact absurd hy'.symm (hp s).1
        · have h' : τ x ≠ x := fun h' => hxs (h.eq_of_opposite s hs x hx h')
          exact absurd (he ((hτ x h').symm.trans hy')) h'
  refine .mk' (fun t ht => ?_) fun S hS h₁ h₂ => ?_
  · obtain ⟨s, -, -, -, h⟩ := key t ht
    exact h
  · by_contra! hall
    have hS' {x : ℕ} (hx : e x ∈ S) : ∃ s ∈ A, x ∈ rim σ τ s := by
      obtain ⟨t, ht, hxt⟩ := hall _ hx
      obtain ⟨s, hs, -, h, -⟩ := key t ht
      exact ⟨s, hs, h x hxt⟩
    have hτS {x : ℕ} : e (τ x) ∈ S ↔ e x ∈ S := by
      by_cases hx : τ x = x
      · rw [hx]
      · rw [← hτ x hx]
        exact mem_stabilizer_set.1 h₂ (e x)
    obtain ⟨x, hx, hx'⟩ := h.exists_notMem (S := e ⁻¹' S) (by
        obtain ⟨y, hy⟩ := hS
        obtain ⟨t, ht, hyt⟩ := hall y hy
        obtain ⟨s, -, hs, -⟩ := key t ht
        exact ⟨s, (mem_iff_of_sameCycle (mul_mem h₁ h₂) (hyt.symm.trans hs)).1 hy⟩)
      (mem_stabilizer_set.2 fun x => by
        rw [Perm.smul_def, Set.mem_preimage, ← hσ]
        exact mem_stabilizer_set.1 h₁ (e x)) (mem_stabilizer_set.2 fun x => hτS)
    obtain ⟨s, hs, h⟩ := hS' hx
    exact hx' s hs h

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α Y t t' : OpenClosedBoundary L}

/-- **Surfaces glued beside the rims** keep the rims. -/
theorem HasRims.openGlue_beside (hY : Y.numClosed = 0) (ht : t.numClosed = 0)
    {J : Set (Fin Y.numOpen)} {l : CellList α (Y.union t)} {r : CellList t t'} (hl : l.IsNodal)
    (hr : r.IsNodal) (h : HasRims l (unionMarks J ∅)) : HasRims (CellList.openGlue l
      ((relabelling Y Y (Equiv.refl _) (Equiv.refl _)).disjointUnion r)) (unionMarks J ∅) := by
  have hβ : (Y.union t).numClosed = 0 := by
    rw [show (Y.union t).numClosed = Y.numClosed + t.numClosed from rfl, hY, ht]
  set I := relabelling Y Y (Equiv.refl _) (Equiv.refl _)
  have hI : I.IsNodal := isNodal_relabelling_refl Y
  have hR := hI.disjointUnion hr
  have hs := hl.openGlue hβ hR
  refine IsRims.strips h two_mul_injective (next_openGlue_even hβ) (fun x hx => ?_)
    (fun s hs => opposite_outSlots hl hs) ?_
  · rcases opposite_cases hl x with h' | h' | h'
    · exact absurd h' hx
    · exact (hs.opposite_edge (mem_openGlue.2 (.inr ⟨_, h', rfl⟩))).1
    · exact (hs.opposite_edge (mem_openGlue.2 (.inr ⟨_, h', rfl⟩))).2
  · rintro u ⟨_, ⟨k, hk, rfl⟩ | ⟨k, hk, -⟩, hu⟩
    · -- the strip
      obtain ⟨h₁, h₂, h₃⟩ : disc [(2 * (2 * k.val), some (Y.tgt k)), (2 * (2 * k.val + 1),
          some (Y.src k))] ∈ I ∧ openOut k (2 * (2 * k.val + 1)) ∈ I ∧
            openIn k (2 * (2 * k.val)) ∈ I := by
        refine ⟨?_, ?_, ?_⟩ <;>
          exact mem_append_left _ (mem_flatMap.2 ⟨k, mem_finRange k, by simp⟩)
      have mem {x} (hx : x ∈ I) : leftItem Y Y t t' x ∈ I.disjointUnion r := by
        rw [disjointUnion_eq]
        exact mem_append_left _ (mem_map_of_mem hx)
      obtain rfl := hs.hasEnd_unique (e := .inr _) hu (mem_openGlue.2 (.inl ⟨_, mem h₂, rfl⟩))
      -- the slot of the rim
      obtain ⟨s, hs'⟩ : ∃ s, openOut (Fin.castAdd t.numOpen k) s ∈ l := by
        obtain ⟨⟨o, s⟩, hp, rfl : o = _⟩ := mem_map.1 (hl.openOut_perm.mem_iff.2 (mem_finRange
          (Fin.castAdd t.numOpen k)))
        obtain ⟨y, hy, e⟩ := mem_filterMap.1 hp
        cases y <;> simp [openOutIndex] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨_, hy⟩
      have h₄ : edge (2 * (2 * (2 * (2 * k.val))) + 1) (2 * s) ∈
          CellList.openGlue l (I.disjointUnion r) := mem_openGlue.2 (.inr ⟨_, hs',
        congrArg (Option.map fun a => edge (2 * a + 1) (2 * s)) (hR.inSlot_eq (mem h₃))⟩)
      have h₅ {a b : ℕ} (h : I.next a = b) : (CellList.openGlue l (I.disjointUnion r)).next
          (2 * (2 * a) + 1) = 2 * (2 * b) + 1 := by
        rw [next_openGlue_odd hβ, ← h]
        exact congrArg (2 * · + 1) (intertwines_next_left I r a)
      refine ⟨s, ⟨_, .inl ⟨k, hk, rfl⟩, hs'⟩, _, fun x => ⟨?_, ?_⟩, h₅ ?_, h₅ ?_,
        hs.opposite_eq_self hu rfl, hs.opposite_edge h₄⟩
      · omega
      · simp
        omega
      · refine (next_apply_of_mem_word hI.nodup_slots h₁ (by simp [word])).trans ?_
        simp [word]
      · refine (next_apply_of_mem_word hI.nodup_slots h₁ (by simp [word])).trans ?_
        simp [word]
    · exact absurd hk (Set.notMem_empty k)

/-- **Surfaces glued beside the rims** keep the rims. -/
theorem rimsProj_glueChain_beside (hY : Y.numClosed = 0) (ht : t.numClosed = 0)
    (J : Set (Fin Y.numOpen)) (z : SurfaceChains K d α (Y.union t)) (φ : SurfaceChains K d t t') :
    rimsProj K d α (unionMarks J ∅) (glueChain K d α (Y.union t) (Y.union t')
        (rimsProj K d α (unionMarks J ∅) z) (unionChains K d Y Y t t' (surfaceId K d Y) φ)) =
      glueChain K d α (Y.union t) (Y.union t') (rimsProj K d α (unionMarks J ∅) z)
        (unionChains K d Y Y t t' (surfaceId K d Y) φ) := by
  have hβ : (Y.union t).numClosed = 0 := by
    rw [show (Y.union t).numClosed = Y.numClosed + t.numClosed from rfl, hY, ht]
  let f := (glueChain K d α (Y.union t) (Y.union t')).compl₁₂ (rimsProj K d α (unionMarks J ∅))
    (unionChains K d Y Y t t' (surfaceId K d Y))
  refine LinearMap.congr_fun₂ (f := f.compr₂ (rimsProj K d α (unionMarks J ∅))) (g := f)
    (surfaceChains_ext fun l hl => surfaceChains_ext fun r hr => ?_) z φ
  have hR := (isNodal_relabelling_refl Y).disjointUnion hr
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, surfaceId, unionChains_chainClass]
  by_cases h : HasRims l (unionMarks J ∅)
  · rw [rimsProj_chainClass hl h, glueChain_chainClass hl hR, glueSum_eq_chainClass K d hβ]
    exact rimsProj_chainClass (hl.openGlue hβ hR) (h.openGlue_beside hY ht hl hr)
  · rw [rimsProj_chainClass_of_not hl h, map_zero, LinearMap.zero_apply, map_zero]

end FurtherNotions.CircleCap

end
