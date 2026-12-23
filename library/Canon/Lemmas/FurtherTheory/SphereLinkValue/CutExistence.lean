import Canon.Lemmas.Lyubashenko.CTangleCap
import Canon.Lemmas.Tangle.Coloured.NoCircles
import Canon.Lemmas.Tangle.WordExamples

/-!
# Every tangle of the right shape is cut out of a framed link

A framed tangle without closed components whose strings join the two ends of each of `m` pairs
is closed by `m` little arcs to a link with `m` components, so it is a tangle of that link.

## Main results

* `FurtherTheory.exists_isCutTangle_of_admits`
-/

open Set Lyubashenko CategoryTheory MonoidalCategory

namespace FurtherTheory

open TangleB

/-- Two classes without closed components have none side by side. -/
theorem noCircles_tensor {u v w z : List Bool} {f : FramedHom u v} {g : FramedHom w z}
    (hf : f.NoCircles) (hg : g.NoCircles) : (FramedHom.stacking.tensor f g).NoCircles := by
  obtain ⟨a, S, hS⟩ := hf
  obtain ⟨b, T, hT⟩ := hg
  obtain ⟨S', iS, -, hS1, -⟩ := S.exists_isotopic_height_eq_one
  obtain ⟨T', iT, -, hT1, -⟩ := T.exists_isotopic_height_eq_one
  exact ⟨_, _, FramedHom.stacking.isClassOf_tensor (hS.of_freeEndIsotopic iS.freeEndIsotopic)
    (hT.of_freeEndIsotopic iT.freeEndIsotopic)
    (FramedTangleB.isTensor_tensor S' T' (hS1.trans hT1.symm))⟩

/-- The little arcs have no closed component. -/
theorem noCircles_cutCups : ∀ m, FramedHom.NoCircles (cutCups m)
  | 0 => ⟨_, FramedTangleB.strands [], FramedHom.isClassOf_mk _ _⟩
  | m + 1 => by
    have h : FramedHom.NoCircles (FramedHom.stacking.tensor (FramedHom.cup false) (cutCups m)) :=
      noCircles_tensor ⟨_, FramedTangleB.cup false, FramedHom.isClassOf_mk _ _⟩
        (noCircles_cutCups m)
    have e : cutCups (m + 1) = FramedHom.stacking.tensor (FramedHom.cup false) (cutCups m) :=
      Category.id_comp _
    rw [e]
    exact h

/-- The colours that the little arcs admit are equal in pairs. -/
theorem exists_of_admits_cutCups {S : Type} [Nonempty S] : ∀ (m : ℕ) {α : List S},
    FramedHom.Admits (cutCups m) ([] : List S) α → ∃ x : Fin m → S, α = (endLabels m).map x
  | 0, α, h => by
    obtain ⟨h1, h2⟩ := (FramedHom.admits_strands_iff []).1 h
    exact ⟨Fin.elim0, h1 ▸ rfl⟩
  | m + 1, α, h => by
    have e : cutCups (m + 1) = FramedHom.stacking.tensor (FramedHom.cup false) (cutCups m) :=
      Category.id_comp _
    rw [e] at h
    obtain ⟨β₁, β₂, α₁, α₂, hβ, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hβ.symm
    obtain ⟨y, -, rfl⟩ := (admits_cup_iff false).1
      ((FramedHom.isClassOf_mk (FramedTangleB.cup false) _).admits_iff.1 h₁)
    obtain ⟨x, rfl⟩ := exists_of_admits_cutCups m h₂
    exact ⟨Fin.cons y x, by
      simp [endLabels, List.finRange_succ, List.flatMap_map, List.map_flatMap]⟩

/-- **A tangle of the right shape is cut out of a framed link.** -/
theorem exists_isCutTangle_of_admits {m : ℕ} {f : FT.of (cutWord m) ⟶ FT.of []}
    (hn : FramedHom.NoCircles f)
    (hA : FramedHom.Admits f ((endLabels m).map Fin.val) ([] : List ℕ)) :
    ∃ L, IsCutTangle f L := by
  classical
  obtain ⟨a, b, c, d, a', c', S, T, P, hS, hT, hP', hP⟩ :=
    (FramedHom.isComp_iff (cutCups m) f (cutCups m ≫ f)).2 rfl
  obtain ⟨_, S', hS'⟩ := noCircles_cutCups m
  obtain ⟨_, T', hT'⟩ := hn
  obtain ⟨rfl, rfl⟩ := hS.components hS'
  obtain ⟨rfl, rfl⟩ := hT.components hT'
  obtain rfl : a' = 0 := by
    have h := length_topWord_add_length_botWord P.toTangleB
    rw [hP'.1.1, hP'.1.2] at h
    simpa using h.symm
  have hnil : ∀ {a : ℕ} (R : TangleB a 0) (κ : ℝ × ℝ × ℝ → Bool) (top : Bool),
      R.faceWord top = [] → (R.ptWord κ top).map Prod.fst = [] := by
    intro a R κ top h
    rw [← R.ptWord_map_snd κ top, List.map_eq_nil_iff] at h
    rw [h, List.map_nil]
  -- a curve of the product passes through the line of the cuts
  have hmeet : ∀ j : Fin c', ∃ e ∈ S.toTangleB.faceEnds true,
      S.toTangleB.endPoint e ∈ range (P.circle j) := by
    intro j
    by_contra hne
    have hκ := P.toTangleB.isColouring_decide_mem_range_circle j
    have hfalse : ∀ {a : ℕ} (R : TangleB a 0), R.IsColouring fun _ => false :=
      fun _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    have hS₁ : (S.ptWord (fun p => decide (p ∈ range (P.circle j))) true).map Prod.fst =
        (S.ptWord (fun _ => false) true).map Prod.fst := by
      rw [map_fst_ptWord_eq_iff]
      exact fun e he => decide_eq_false fun h => hne ⟨e, he, h⟩
    have hT₁ := congrArg (List.map Prod.fst)
      (hP.1.ptWord_mid fun p => decide (p ∈ range (P.circle j)))
    have hT₂ := congrArg (List.map Prod.fst) (hP.1.ptWord_mid fun _ => false)
    have hlow := (hP.1.isColouring_lower hκ).eq_of_ptWord_eq (hfalse _) (fun top => by
      cases top
      · rw [hnil _ _ _ hS.1.1, hnil _ _ _ hS.1.1]
      · exact hS₁)
    have hup := (hP.1.isColouring_upper hκ).eq_of_ptWord_eq (hfalse _) (fun top => by
      cases top
      · exact hT₁.trans (hS₁.trans hT₂.symm)
      · rw [hnil _ _ _ hT.1.2, hnil _ _ _ hT.1.2])
    have hp := P.circle_mem_carrier j 0
    rw [hP.1.carrier_eq] at hp
    have hj : decide (P.circle j 0 ∈ range (P.circle j)) = true := decide_eq_true (mem_range_self 0)
    rcases hp with hp | ⟨q, hq, e⟩
    · exact Bool.noConfusion (hj.symm.trans (hlow _ hp))
    · exact Bool.noConfusion (hj.symm.trans ((congrArg (fun p => decide (p ∈ range (P.circle j)))
        e.symm).trans (hup _ hq)))
  -- the curves are numbered by the labels
  obtain ⟨lab, hlab⟩ : ∃ lab : Fin c' → Fin m, Function.Bijective lab := by
    rcases m with _ | n
    · have hc : c' = 0 := by
        by_contra hc
        obtain ⟨e, he, -⟩ := hmeet ⟨0, Nat.pos_of_ne_zero hc⟩
        have h : S.toTangleB.faceWord true = [] := hS.1.2
        rw [← S.ptWord_map_snd (fun _ => ()) true, List.map_eq_nil_iff, TangleB.ptWord,
          List.map_eq_nil_iff] at h
        rw [h] at he
        exact List.not_mem_nil he
      subst hc
      exact ⟨id, Function.bijective_id⟩
    have hSA : S.Admits [] (endLabels (n + 1)) :=
      hS.admits_iff.1 (by simpa using admits_cutCups (n + 1) id)
    have hTA : T.Admits (endLabels (n + 1)) [] := hT.admits_iff.1 (by
      have h := hA.map (Fin.ofNat (n + 1))
      simpa [List.map_map, Function.comp_def] using h)
    obtain ⟨κ₂, hc₂, -, hκ₂⟩ := hSA
    obtain ⟨κ₁, hc₁, hmid, -⟩ := hTA
    obtain ⟨κ, hκ, hk, -⟩ := hP.1.exists_isColouring hc₁ hc₂ (hmid.trans hκ₂.symm)
    have key : ∀ e j, S.toTangleB.endPoint e ∈ range (P.circle j) →
        κ₂ (S.toTangleB.endPoint e) = κ (P.circle j 0) := by
      rintro e j ⟨t, ht⟩
      rw [← hk _ (S.endPoint_mem_carrier' e), ← ht]
      exact hκ.2 j t
    refine ⟨fun j => κ (P.circle j 0), fun j j' hj => ?_, fun i => ?_⟩
    · obtain ⟨e, he, hej⟩ := hmeet j
      obtain ⟨e', he', hej'⟩ := hmeet j'
      have hμ := hP.1.isColouring_lower (P.toTangleB.isColouring_decide_mem_range_circle j)
      obtain ⟨x, hx⟩ := exists_of_admits_cutCups (n + 1)
        (hS.admits_iff.2 ⟨_, hμ, hnil _ _ _ hS.1.1, rfl⟩)
      have hx' : (S.ptWord (fun p => decide (p ∈ range (P.circle j))) true).map Prod.fst =
          (S.ptWord (x ∘ κ₂) true).map Prod.fst := by
        rw [TangleB.ptWord_comp, List.map_map, hx, ← hκ₂, List.map_map]
        rfl
      rw [map_fst_ptWord_eq_iff] at hx'
      have h₁ := hx' e he
      have h₂ := hx' e' he'
      simp only [Function.comp_apply, key e j hej, key e' j' hej'] at h₁ h₂
      have h₃ := of_decide_eq_true (h₂.trans ((congrArg x hj.symm).trans
        (h₁.symm.trans (decide_eq_true hej))))
      obtain ⟨s, hs⟩ := h₃
      obtain ⟨s', hs'⟩ := hej'
      have h := hs.trans hs'.symm
      rw [← P.circle_fract j s, ← P.circle_fract j' s'] at h
      exact (P.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h).1
    · have hi : i ∈ (S.ptWord κ₂ true).map Prod.fst := hκ₂ ▸ by simp [endLabels]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hq
      obtain ⟨j, hj⟩ := hP.1.exists_endPoint_mem_circle e
      exact ⟨j, (key e j hj).symm⟩
  obtain rfl : c' = m := by simpa using Fintype.card_of_bijective hlab
  exact exists_isCutTangle ⟨_, T', hT'⟩ hA hP'

end FurtherTheory
