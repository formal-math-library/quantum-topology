/-
The layers of the picture of a relative handlebody whose bands follow the legs of the standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.StackedRow
import Canon.Lemmas.FurtherNotions.KirbyStack.PluggedRow
import Canon.Lemmas.FurtherNotions.KirbyStack.RowFrames

/-!
# Layers

When the cores of the bands follow the legs of the standard form, the picture consists of a row of
feet, a tangle and another row of feet.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.isLayered`: the layers of the value.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB Kirby
open FurtherNotions.KirbyPlug

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

namespace OneHandlebody

variable {s t n N : ℕ} {V : OneHandlebody s t} {b : Fin n → ℝ × ℝ → V.region.Front}
  {ι : Fin N → AttachingMap} {u : AttachingMap → Bool → Arrow (KirbyFeet N)} {m : ℕ} {k : ℕ → ℕ}
  {w : ℝ}

/-- **The layers of a standard form**: the value of the picture, before the handles are put in,
consists of a row of plugs, the tangle `f` between the rows and another row of plugs. -/
theorem HasLegs.isLayered (h : V.HasLegs m k w b)
    (hu : V.IsPlugged (cutRadius fun _ => 1) b ι u) {D : FeetDiagram N s t}
    (hD : V.IsDrawn (cutRadius fun _ => 1) b (KirbyPlug.strands 1) u D) {A B : KirbyTangleCat}
    {f : A ⟶ B} (hf : ∀ {P Q : Boundary (KirbyFeet N)} (hP : P.IsCentred) (hQ : Q.IsCentred)
      (E : Diagram P Q), E.figure = slabFigure 1 (V.height - 2)
        (V.IsPicturePoint (cutRadius fun _ => 1) b) (KirbyPlug.strands 1) ∅ →
      Arrow.mk (E.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hP hQ) =
        Arrow.mk (Enlargement.incl f : (⟨A⟩ : KirbyFeet N) ⟶ ⟨B⟩)) :
    IsLayered s (List.ofFn fun i : Fin m => k i) t f
      (eqToHom (evalObj_footBoundary s).symm ≫
        D.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
          (isCentred_footBoundary _ s) (isCentred_footBoundary _ t) ≫
        eqToHom (evalObj_footBoundary t)) := by
  have hfeet : V.region.feet = rowFeet s m 0 ∪ rowFeet t 0 V.height := by
    simp [h.region_feet, rowFeet]
  have hh := h.four_le_height
  rw [IsDrawn, picture_eq_slabFigure] at hD
  have hcp : ∀ x ∈ V.couponMaps u, ∀ q ∈ unitSquare, x.1 q 2 ∈ Icc (-1 / 8 : ℝ) (5 / 8) ∨
      x.1 q 2 ∈ Icc (V.height - 1 / 8) (V.height + 5 / 8) := by
    rintro _ ⟨φ, hφ, e, rfl⟩ q hq
    rw [hfeet] at hφ
    obtain hφ | hφ := hφ
    · have h1 := couponSquare_two_of_mem_rowFeet hφ e hq
      exact Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exact Or.inr (couponSquare_two_of_mem_rowFeet hφ e hq)
  obtain ⟨Y₁, hY₁, D₁, D', h₁, h', e₁⟩ := exists_slab_cut
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) D hD (c := 1)
    ⟨by norm_num, by linarith⟩ h.isVerticalAt.1 (fun x hx q hq e => by
      rcases hcp x hx q hq with h1 | h1 <;> linarith [h1.1, h1.2])
    (isCentred_footBoundary _ s) (isCentred_footBoundary _ t)
  obtain ⟨Y₂, hY₂, E, D₂, h₂, h₃, e₂⟩ := exists_slab_cut
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) D' h' (c := V.height - 1)
    ⟨by linarith, by linarith⟩ h.isVerticalAt.2 (fun x hx q hq e => by
      rcases hcp x hx q hq with h1 | h1 <;> linarith [h1.1, h1.2])
    hY₁ (isCentred_footBoundary _ t)
  have hι : range ι = V.region.feet := hu.range_eq
  have hsub : rowFeet s m 0 ⊆ V.region.feet := hfeet ▸ subset_union_left
  have hsub' : rowFeet t 0 V.height ⊆ V.region.feet := hfeet ▸ subset_union_right
  obtain ⟨l, hl⟩ := hu.exists_map_eq (l := rowHandles s m 0) fun φ hφ =>
    hsub (mem_rowHandles_iff.1 hφ)
  obtain ⟨c, hc⟩ := hu.exists_map_eq (l := rowHandles t 0 V.height) fun φ hφ =>
    hsub' (mem_rowHandles_iff.1 hφ)
  obtain ⟨a, a', rfl, ha, ha'⟩ := List.map_eq_append_iff.1 hl
  have hmap : (a ++ a' ++ c).map ι = rowHandles s m 0 ++ rowHandles t 0 V.height := by
    rw [List.map_append, hl, hc]
  refine ⟨a, a', c, by simpa using congrArg List.length ha, by simpa using congrArg List.length ha',
    by simpa [rowHandles] using congrArg List.length hc, List.Nodup.of_map ι ?_, fun j => ?_, _, _,
    _, _, D₁.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      (isCentred_footBoundary _ s) hY₁,
    E.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hY₁ hY₂,
    D₂.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hY₂
      (isCentred_footBoundary _ t), ?_, ?_, ?_, ?_⟩
  · rw [hmap]
    exact List.nodup_append'.2 ⟨nodup_rowHandles _ _ _, nodup_rowHandles _ _ _,
      disjoint_rowHandles (by linarith)⟩
  · have h1 : ι j ∈ (a ++ a' ++ c).map ι := by
      rw [hmap, List.mem_append, mem_rowHandles_iff, mem_rowHandles_iff]
      exact hfeet.le (hι.le (mem_range_self j))
    obtain ⟨j', hj', e⟩ := List.mem_map.1 h1
    rwa [← hu.injective e]
  · have hk : (List.ofFn fun i : Fin m => k i) = (List.range m).map k :=
      List.ext_getElem (by simp) (by simp)
    rw [hk]
    refine hu.arrow_presentedVal_row h.followsRow_floor hsub (fun φ hφ => ?_) _ hY₁ ?_ ha ha'
    · refine (hfeet.le hφ).imp_right fun h1 e q hq h2 => ?_
      have h3 := couponSquare_two_of_mem_rowFeet h1 e hq
      linarith [h2.2, h3.1]
    · rw [h₁]
      norm_num
  · refine hf hY₁ hY₂ E ?_
    rw [h₂, sub_sub, one_add_one_eq_two]
    refine slabFigure_eq_empty fun x hx q hq h1 => ?_
    rcases hcp x hx q hq with h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := hu.arrow_presentedVal_row (h.followsRow_ceiling k) hsub'
      (fun φ hφ => ?_) hY₂ (isCentred_footBoundary _ t) (T := D₂) ?_ (a := c) (a' := [])
      (by simpa [rowHandles] using hc) rfl
    · simpa using h1
    · refine (hfeet.le hφ).symm.imp_right fun h1 e q hq h2 => ?_
      have h3 := couponSquare_two_of_mem_rowFeet h1 e hq
      linarith [h2.1, h3.2]
    · rw [h₃]
      ring_nf
  · refine (Arrow.arrow_mk_eqToHom_comp _ _).trans ((Arrow.arrow_mk_comp_eqToHom _ _).trans ?_)
    rw [e₁, e₂]

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
