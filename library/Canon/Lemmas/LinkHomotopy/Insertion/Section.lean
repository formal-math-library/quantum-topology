/-
Straight insertion along an escape arc is a section of deleting the string.
-/
import Canon.Lemmas.Jordan.ArcAccess
import Canon.Lemmas.LinkHomotopy.Insertion.Motion
import Canon.Lemmas.LinkHomotopy.Insertion.Uniqueness
import Canon.Lemmas.LinkHomotopy.LastString

/-!
# The section by straight insertion

The open disc less an escape arc of `p i` is open and connected and contains the other points.
So every class of string links over the other points has a representative off the arc, and the
straight string may be put in at `p i`.  The result is unique, so it defines a homomorphism
`H(n) → H(n + 1)`, a right inverse of deleting the `i`-th string.

## Main results

* `LinkHomotopy.exists_isStraightInsertion`: every class has a straight insertion.
* `LinkHomotopy.exists_insertionHom`: straight insertion is a section of deletion.
-/

open Set Function
open scoped unitInterval ContDiff
open DiscStringLink (openDisc centres IsEscapeArc HomotopyClass)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}

/-- An escape arc does not separate the open disc. -/
theorem isPreconnected_ball_diff_range (hα : IsEscapeArc p i α) :
    IsPreconnected (Metric.ball (0 : ℂ) 1 \ range α) := by
  obtain ⟨-, -, hlt, hinj, -⟩ := hα
  refine Jordan.IsArc.isPreconnected_ball_diff (p := α 0) (q := α 1)
    ⟨fun t => α (projIcc 0 1 zero_le_one t), by fun_prop,
      fun s hs t ht e => ?_, ?_, ?_, ?_⟩ ?_
  · simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using hinj e
  · refine Subset.antisymm (image_subset_iff.2 fun t _ => ⟨_, rfl⟩) ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨t, t.2, by simp⟩
  · simp
  · simp
  · rintro _ ⟨⟨s, rfl⟩, hs⟩ _ ⟨⟨t, rfl⟩, ht⟩
    have key : ∀ u, α u ∈ Metric.sphere (0 : ℂ) 1 → u = 1 := fun u hu => by
      by_contra h
      exact (hlt u h).ne (mem_sphere_zero_iff_norm.1 hu)
    rw [key s hs, key t ht]

/-- Every class of string links over the other points has a straight insertion along a given
escape arc. -/
theorem exists_isStraightInsertion (hα : IsEscapeArc p i α)
    (τ : HomotopyClass (i.succAboveEmb.trans p)) :
    ∃ u, HomotopyClass.IsStraightInsertion i α τ u := by
  obtain ⟨δ, rfl⟩ := τ.exists_mk_eq
  let q := i.succAboveEmb.trans p
  let W : Set ℂ := Metric.ball 0 1 \ range α
  have hW : IsOpen W := Metric.isOpen_ball.sdiff (isCompact_range α.continuous).isClosed
  have hq : ∀ j, centres q j ∈ W := fun j =>
    ⟨(q j).2, fun ⟨t, ht⟩ => hα.2.2.2.2 _ (Fin.succAbove_ne i j) t ht⟩
  obtain ⟨x, h0, h1, hm, hne, hx, hhom⟩ := Config.exists_ofPlanar_mem hW
    (isPreconnected_ball_diff_range hα) sdiff_subset hq
    (Subtype.val_injective.comp q.injective) (Config.ofDisc δ)
  obtain ⟨g, hg, hgr, hgW, hgne, hgd⟩ :=
    Config.exists_smooth_planar hW sdiff_subset x h0 h1 hm hne hx
  let G : Fin (n + 1) → ℝ → openDisc :=
    Fin.insertNth (α := fun _ => ℝ → openDisc) i (fun _ => p i) fun j t => ⟨g j t, (hgW j t).1⟩
  have hGi : G i = fun _ => p i := Fin.insertNth_apply_same ..
  have hGj : ∀ j, G (i.succAbove j) = fun t => ⟨g j t, (hgW j t).1⟩ := fun j =>
    Fin.insertNth_apply_succAbove ..
  have hpi : ∀ j t, (p i : openDisc) ≠ ⟨g j t, (hgW j t).1⟩ := fun j t e =>
    (hgW j t).2 ⟨0, hα.1.trans (congrArg Subtype.val e)⟩
  let γ : DiscStringLink p := DiscStringLink.ofHorizontal p G
    (Fin.forall_iff_succAbove i |>.2
      ⟨by rw [hGi]; exact contDiff_const, fun j => by rw [hGj]; exact hg j⟩)
    (Fin.forall_iff_succAbove i |>.2
      ⟨fun t _ => by rw [hGi], fun j t ht => by rw [hGj]; exact Subtype.ext (hgr j t ht)⟩)
    (Fin.forall_iff_succAbove i |>.2
      ⟨Fin.forall_iff_succAbove i |>.2
          ⟨fun _ _ => rfl, fun k t e => absurd (by simpa [hGi, hGj] using e) (hpi k t)⟩,
        fun j => Fin.forall_iff_succAbove i |>.2
          ⟨fun t e => absurd (by simpa [hGi, hGj] using e.symm) (hpi j t),
            fun k t e => congrArg _ (by
              by_contra h
              exact hgne j k h t (by simpa [hGj] using congrArg Subtype.val e))⟩⟩)
  refine ⟨HomotopyClass.mk γ, hα, γ, fun s => congrArg Subtype.val (congrFun hGi s), ?_, rfl, ?_⟩
  · intro j hj s t e
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    have e' : g j s = α t := (congrArg Subtype.val (congrFun (hGj j) s)).symm.trans e
    exact (hgW j s).2 ⟨t, e'.symm⟩
  · exact HomotopyClass.mk_eq_mk_iff.2 <| Config.homotopic_ofDisc_iff.1 <| Config.Homotopic.symm <|
      hhom.trans <| hgd (Config.ofDisc (γ.sublink i.succAboveEmb)) fun j t =>
        Prod.ext (congrArg Subtype.val (congrFun (hGj j) (t : ℝ))) rfl

/-- Straight insertion along an escape arc is a homomorphism and a right inverse of deleting the
string. -/
theorem exists_insertionHom (hα : IsEscapeArc p i α) :
    ∃ s : HomotopyClass (i.succAboveEmb.trans p) →* HomotopyClass p,
      (∀ τ u, HomotopyClass.IsStraightInsertion i α τ u ↔ s τ = u) ∧
      ∀ τ, HomotopyClass.sublinkHom i.succAboveEmb (s τ) = τ := by
  choose f hf using exists_isStraightInsertion hα
  have hiff : ∀ τ u, HomotopyClass.IsStraightInsertion i α τ u ↔ f τ = u := fun τ u =>
    ⟨eq_of_isStraightInsertion hα (hf τ), fun h => h ▸ hf τ⟩
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := fun a b => ?_ }, hiff, fun τ => ?_⟩
  · exact (hiff 1 1).1 ⟨hα, DiscStringLink.trivial p, fun _ => rfl,
      fun j hj _ t e => hα.2.2.2.2 j hj t e.symm, rfl, rfl⟩
  · obtain ⟨-, γ, hs, hK, hu, rfl⟩ := hf a
    obtain ⟨-, γ', hs', hK', hu', rfl⟩ := hf b
    rw [← hu, ← hu']
    refine (hiff _ _).1 ⟨hα, γ.stack γ', isStraight_stack hs hs', fun j hj s t e => ?_, rfl, ?_⟩
    · have := congrArg Prod.fst (DiscStringLink.curve_stack γ γ' j s)
      split_ifs at this
      exacts [hK j hj _ t (this.symm.trans e), hK' j hj _ t (this.symm.trans e)]
    · rw [← HomotopyClass.sublinkHom_mk, ← HomotopyClass.mk_mul_mk, map_mul]
      rfl
  · obtain ⟨-, γ, -, -, hu, hτ⟩ := hf τ
    show HomotopyClass.sublinkHom _ (f τ) = τ
    rw [← hu, HomotopyClass.sublinkHom_mk, hτ]

end LinkHomotopy

end
