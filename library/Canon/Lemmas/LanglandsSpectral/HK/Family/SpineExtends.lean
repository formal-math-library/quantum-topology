import Canon.Lemmas.LanglandsSpectral.HK.Family.CoCartesianEdgeCriterion
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtends

/-!
# Sections over a chain extend from its spine

By induction on the length of the chain: they extend from the spine to the levels from the first
inner level on, and from there by the extension from the parts split at that level.

## Main results

* `LanglandsSpectral.extendsFromSpines_of_leftFibration`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]

/-- **Sections over every chain extend from its spine**, for points forming a left fibration over
operations and base and a family with extensions from the parts of partitions. -/
theorem extendsFromSpines_of_leftFibration (hW : leftFibrations (lift ω β))
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p) :
    ExtendsFromSpines ω β p := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro σ _
    let L := partLevels ω σ
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have he : L.spine Finset.univ = ⊤ := by
        rw [← partLevels_univ]
        refine le_antisymm (L.spine_le_part _) ?_
        refine (L.part_mono (B := {0, 1}) fun c _ => ?_).trans (L.part_le_spine
          (Finset.mem_univ _) (Finset.mem_univ _) Fin.zero_lt_one fun c _ hc => ?_)
        · fin_cases c <;> simp
        · omega
      rw [he]
      exact ⟨bot_le, le_rfl, fun T T' f hf _ =>
        ⟨Subcomplex.homOfLE (fun _ _ hx => mem_rim.2 ⟨hx, Or.inr hx⟩) ≫ f, hf.of_le _,
          fun _ _ _ => rfl⟩⟩
    have h1 : ∀ {c : Fin (m + 2)}, 1 ≤ c ↔ c ≠ 0 := fun {c} =>
      ⟨fun h => (Fin.zero_lt_one.trans_le h).ne', Fin.one_le_of_ne_zero⟩
    let θ : Fin (m + 1) →o Fin (m + 2) := ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩
    have hθ : Function.Injective θ := Fin.succ_injective _
    let R : Finset (Fin (m + 2)) := Finset.univ.image θ
    have hR : ∀ {c}, c ∈ R ↔ 1 ≤ c := fun {c} => by
      simp only [R, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨a, rfl⟩; exact Fin.one_le_of_ne_zero (Fin.succ_ne_zero a),
        fun h => Fin.exists_succ_eq.2 (h1.1 h)⟩
    have hcard : 2 ≤ R.card := by
      rw [Finset.card_image_of_injective _ hθ, Finset.card_univ, Fintype.card_fin]
      omega
    -- from the spine to the levels from `1` on
    have he : L.spine Finset.univ ⊓ L.part R = L.spine R := by
      refine le_antisymm (L.spine_inf_le fun x _ y _ hxy h => ?_)
        (L.spine_le fun x hx y hy hxy h =>
          le_inf ?_ (L.part_mono (by simp [Finset.insert_subset_iff, hx, hy])))
      · rw [← L.part_inter]
        exact L.part_inter_pair_le_spine hcard hxy fun _ _ c _ => h c (Finset.mem_univ c)
      · exact L.part_le_spine (Finset.mem_univ _) (Finset.mem_univ _) hxy fun c _ hc =>
          h c (hR.2 ((hR.1 hx).trans hc.1.le)) hc
    have h₁ : ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ)
        (SSet.Subcomplex.isInitialBot.to E) (L.spine Finset.univ)
        (L.spine Finset.univ ⊔ L.part R) := by
      refine ExtendsFixing.sup ?_
      rw [he]
      change ExtendsFixing _ _ _ _ ((partLevels ω σ).spine (Finset.univ.image θ))
        ((partLevels ω σ).part (Finset.univ.image θ))
      rw [← image_spine σ hθ, ← image_partPoints_restrict ω σ hθ, partLevels_univ]
      refine ExtendsFixing.of_restrict ω β σ hθ bot_le ?_ (ih _ hm)
      exact fun _ _ hx => False.elim hx
    refine h₁.trans ?_
    -- from the levels split at `1` to everything
    let 𝒮 : LowerSet (Finset (Fin (m + 2))) :=
      LowerSet.Iic (Finset.Iic 1) ⊔ LowerSet.Iic R
    have h𝒮 : IsSplitAt 1 𝒮 :=
      { iic := LowerSet.mem_sup_iff.2 (Or.inl (LowerSet.mem_Iic_iff.2 le_rfl))
        ici := LowerSet.mem_sup_iff.2 (Or.inr fun c hc => hR.2 (Finset.mem_Ici.1 hc))
        insert_mem := fun S hS => LowerSet.mem_sup_iff.2 ((LowerSet.mem_sup_iff.1 hS).imp
          (fun h => Finset.insert_subset (Finset.mem_Iic.2 le_rfl) h)
          fun h => Finset.insert_subset (hR.2 le_rfl) h) }
    have hsplit : (levelsIn σ 𝒮 ⊔ partsIn σ ∅).preimage (pullback.fst _ ω) =
        L.spine Finset.univ ⊔ L.part R := by
      refine le_antisymm (fun Δ x hx => ?_) (sup_le (L.spine_le fun a _ b _ hab h => ?_) ?_)
      · rcases hx with hx | hx
        · rcases LowerSet.mem_sup_iff.1 hx with h | h
          · refine Or.inl (L.part_le_spine (Finset.mem_univ 0) (Finset.mem_univ 1)
              Fin.zero_lt_one (fun c _ hc => ?_) Δ (fun l hl => ?_))
            · exact (h1.2 hc.1.ne').not_gt hc.2
            · have hl1 : l ≤ 1 := Finset.mem_Iic.1 (h hl)
              rcases eq_or_ne l 0 with rfl | hl0
              · simp
              · simp [le_antisymm hl1 (h1.2 hl0)]
          · exact Or.inr h
        · exact (hx 0).elim
      · intro Δ x hx
        refine Or.inl (LowerSet.mem_sup_iff.2 ?_)
        rcases eq_or_ne a 0 with rfl | ha
        · obtain rfl : b = 1 := le_antisymm (not_lt.1 fun hlt => h 1 (Finset.mem_univ _)
            ⟨Fin.zero_lt_one, hlt⟩) (h1.2 hab.ne')
          refine Or.inl (LowerSet.mem_Iic_iff.2 (subset_trans hx fun l hl => ?_))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl <;> simp
        · refine Or.inr (LowerSet.mem_Iic_iff.2 (subset_trans hx fun l hl => ?_))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact hR.2 (h1.2 ha)
          · exact hR.2 ((h1.2 ha).trans hab.le)
      · exact fun Δ x hx => Or.inl (LowerSet.mem_sup_iff.2 (Or.inr hx))
    exact hsplit ▸ extendsFixing_split ω β σ hW hp hpart h𝒮 (K := ∅)
      (fun _ _ _ h => h.elim) (SSet.Subcomplex.isInitialBot.to E) bot_le

end LanglandsSpectral
