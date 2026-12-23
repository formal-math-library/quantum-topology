/-
The foams that vanish when n dots on a 1-facet are set to zero.
-/
import Canon.FoamCategories.BulletHomology
import Canon.Lemmas.FoamCategories.BulletClosed.SheetRing
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# `nFoam•` as a quotient of `nFoam`

* `FoamCat.bulletFoam_surjective`: every foam of `nFoam•` comes from one of `nFoam`.
* `FoamCat.bulletFoam_eq_zero_iff`: a foam of `nFoam` becomes zero exactly when it is a sum of foams
  that have `n` dots on a facet labelled `1`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace FoamCat

open FoamTwoCategory

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A vertex makes no label above `n`. -/
theorem WebStep.le_of_apply_eq_some {s : WebStep} {l l' : List ℕ} (h : s.apply n l = some l')
    (hl : ∀ x ∈ l, x ≤ n) : ∀ x ∈ l', x ≤ n := by
  cases s with
  | merge p =>
    rw [WebStep.apply] at h
    fun_induction WebStep.mergeLabels n p l generalizing l' <;>
      grind [Option.map_eq_some_iff, List.mem_cons_self]
  | split p a =>
    rw [WebStep.apply] at h
    fun_induction WebStep.splitLabels a p l generalizing l' <;>
      grind [Option.map_eq_some_iff, List.mem_cons_self]

/-- A web that starts at an object has no label above `n`. -/
theorem le_of_wordAct_eq_some (a : NFoamDiagrams k n) :
    ∀ {w : List WebStep} {l : List ℕ}, wordAct (webAct n) w (eraseObject (label a)) = some l →
      ∀ x ∈ l, x ≤ n
  | [], _, h, _, hx => NFoamDiagrams.le_of_mem_eraseObject h hx
  | _ :: _, _, h, x, hx =>
    let ⟨_, hm, hs⟩ := Option.bind_eq_some_iff.1 h
    WebStep.le_of_apply_eq_some hs (le_of_wordAct_eq_some a hm) x hx

/-- A sequence of labels at which a web arrives is an object. -/
theorem exists_eraseObject_eq (a : NFoamDiagrams k n) {w : List WebStep} {l : List ℕ}
    (h : wordAct (webAct n) w (eraseObject (label a)) = some (eraseZeros l)) :
    ∃ c : NFoamDiagrams k n, eraseObject (label c) = some (eraseZeros l) := by
  have hl := le_of_wordAct_eq_some a h
  lift l to List (Fin (n + 1)) using fun x hx => by
    by_cases h0 : x = 0
    · omega
    · exact Nat.lt_succ_iff.2 (hl x (by simpa [eraseZeros, h0] using hx))
  exact ⟨obj (some l), rfl⟩

variable {a b c : NFoamDiagrams k n} {f g : a ⟶ b}

/-- A composite of foams with a whiskered one in the middle, as a product. -/
theorem foam_comp_whisker_comp {V : a ⟶ c} {U : c ⟶ b} {e h : c ⟶ c} {α β ρ : FoamCell k}
    (hV : wordAct (webAct n) (word V) (eraseObject (label a)) = eraseObject (label c))
    (hα : α ∈ cellsBetween f (V ≫ e ≫ U)) (hρ : ρ ∈ cellsBetween e h)
    (hβ : β ∈ cellsBetween (V ≫ h ≫ U) g) :
    foam f (V ≫ e ≫ U) α ≫ V ◁ foam e h ρ ▷ U ≫ foam (V ≫ h ≫ U) g β =
      foam f g (α * whisk k (word U) (word V) ρ * β) := by
  have h₁ : whisk k (word U) [] ρ ∈ cellsBetween (e ≫ U) (h ≫ U) :=
    Hom₂.whisk_mem_cells_of_eq (word U) [] rfl (List.append_nil _) (List.append_nil _) hρ
  have h₂ : whisk k [] (word V) (whisk k (word U) [] ρ) ∈
      cellsBetween (V ≫ e ≫ U) (V ≫ h ≫ U) :=
    Hom₂.whisk_mem_cells_of_eq [] (word V) hV rfl rfl h₁
  rw [foam_whiskerRight U hρ, whiskerLeft_foam V h₁, foam_comp h₂ hβ,
    foam_comp hα (mul_mem_cells h₂ hβ), whisk_whisk, mul_assoc]
  rfl

/-- Every foam of `nFoam•` is the class of a foam of `nFoam`. -/
theorem bulletFoam_surjective (f g : a ⟶ b) :
    Function.Surjective (bulletFoam : (f ⟶ g) → (bulletWeb f ⟶ bulletWeb g)) := fun θ => by
  obtain ⟨ρ, hρ, rfl⟩ := Hom₂.exists_mk θ
  exact ⟨Hom₂.mk _ ρ hρ, rfl⟩

/-- **The relation of `nFoam•`.** A foam of `nFoam` is zero in `nFoam•` exactly when it is a sum of
foams that have `n` dots on a facet labelled `1`. -/
theorem bulletFoam_eq_zero_iff (η : f ⟶ g) :
    bulletFoam η = 0 ↔ η ∈ Submodule.span k {θ | ∃ (c : NFoamDiagrams k n) (L R : List ℕ)
      (V : a ⟶ c) (U : c ⟶ b) (α : f ⟶ V ≫ 𝟙 c ≫ U) (β : V ≫ 𝟙 c ≫ U ⟶ g),
        eraseObject (label c) = some (eraseZeros (L ++ [1] ++ R)) ∧
          θ = α ≫ V ◁ foam (𝟙 c) (𝟙 c) (pieceCell k L (.dot 1 0) R ^ n) ▷ U ≫ β} := by
  have hdot {c : NFoamDiagrams k n} {L R : List ℕ}
      (hc : eraseObject (label c) = some (eraseZeros (L ++ [1] ++ R))) :
      pieceCell k L (.dot 1 0) R ^ n ∈ cellsBetween (𝟙 c) (𝟙 c) := by
    rw [cellsBetween, hc]
    exact pow_mem_cells (pieceCell_dot_mem L 1 0 R) n
  refine ⟨fun h => Submodule.mem_span.2 fun S hS => ?_, fun h => ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := Hom₂.exists_mk η
    suffices ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
        (eraseObject (label a)) (word f) (word g) ≤
          (S.comap (Submodule.mkQ _)).map (cellsBetween f g).subtype by
      obtain ⟨⟨_, _⟩, hS, rfl⟩ := this (Hom₂.mk_eq_zero_iff.1 h)
      exact hS
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, v, x, y, r, α, β, hr, hrc, hα, hβ, rfl⟩
    have hm := mul_mem_cells (mul_mem_cells hα (whisk_mem_cells u v hrc)) hβ
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    change Hom₂.mk (variantRel k n false) _ hm ∈ S
    have hrel (h : r ∈ foamRel k n (wordAct (webAct n) v (eraseObject (label a))) x y ∨
        r ∈ exch k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
          (wordAct (webAct n) v (eraseObject (label a))) x y) :
        Hom₂.mk (variantRel k n false) _ hm ∈ S := by
      rw [Hom₂.mk_eq_zero_iff.2 (Submodule.subset_span
        ⟨u, v, x, y, r, α, β, h, hrc, hα, hβ, rfl⟩)]
      exact zero_mem S
    obtain (h | ⟨L, R, hv, rfl, rfl, e⟩) | h := hr
    · exact hrel (.inl h)
    · by_cases hu : wordAct (webAct n) (u ++ [] ++ v) (eraseObject (label a)) =
          wordAct (webAct n) (word g) (eraseObject (label a))
      · obtain ⟨c, hc⟩ := exists_eraseObject_eq a hv
        obtain ⟨V, rfl⟩ : ∃ V : a ⟶ c, word V = v := exists_word_eq v (.inl (hv.trans hc.symm))
        obtain ⟨U, rfl⟩ : ∃ U : c ⟶ b, word U = u := exists_word_eq u (by
          rw [hc, ← hv, ← wordAct_append, ← List.append_nil u, hu]
          exact wordAct_word g)
        have hd := hdot hc
        rw [← e] at hd
        exact hS ⟨c, L, R, V, U, foam f (V ≫ 𝟙 c ≫ U) α, foam (V ≫ 𝟙 c ≫ U) g β, hc, by
          rw [← e, foam_comp_whisker_comp (e := 𝟙 c) (h := 𝟙 c) (hv.trans hc.symm) hα hd hβ,
            foam_eq_mk hm]⟩
      · obtain rfl := eq_zero_of_mem_cells_of_wordAct_ne hβ hu
        rw [Hom₂.mk_eq_zero_iff.2 (by rw [mul_zero]; exact zero_mem _)]
        exact zero_mem S
    · exact hrel (.inr h)
  · refine (Submodule.span_le
      (p := LinearMap.ker (coarsenClass foamRel_le_bulletFoamRel _ _ _))).2 ?_ h
    rintro _ ⟨c, L, R, V, U, α, β, hc, rfl⟩
    by_cases hV : wordAct (webAct n) (word V) (eraseObject (label a)) = eraseObject (label c)
    · have hd := hdot hc
      have h0 := dot_pow_mem_bulletIdeal (k := k) (n := n) L R le_rfl
      rw [← hc, ← hV] at h0
      generalize pieceCell k L (.dot 1 0) R ^ n = r at hd h0 ⊢
      obtain ⟨α, hα, rfl⟩ := exists_foam α
      obtain ⟨β, hβ, rfl⟩ := exists_foam β
      have h1 := mul_mem_ideal_of_mem_cells
        (mul_mem_ideal_of_mem_cells' hα (whisk_mem_ideal (word U) (word V) h0)) hβ
      rw [foam_comp_whisker_comp hV hα hd hβ, foam_eq_mk (ideal_le_cells _ _ _ h1)]
      exact Hom₂.mk_eq_zero_iff.2 h1
    · have hz : Limits.IsZero (V ≫ 𝟙 c ≫ U) := isZero_of_wordAct (by
        rw [word_comp, wordAct_append, (wordAct_word V).resolve_left hV]
        exact (isZeroRegion_none k n false).wordAct_eq _)
      rw [hz.eq_of_tgt α 0, Limits.zero_comp]
      exact zero_mem _

end FoamCat
