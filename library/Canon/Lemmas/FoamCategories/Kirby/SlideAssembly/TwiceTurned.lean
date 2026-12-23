/-
Annuli seen from a mark turned twice.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkBase
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkCups
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.EndMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains

/-!
# Annuli seen from a mark turned twice

A mark that goes along two segments takes the states of a turn from one marking to those of the
other by two changes of states in the windows of these segments.  The slides pass them up to
units, and so a cup from the later mark is a multiple of its birth, the changes, the slides seen
from the earlier mark and the shift back; a cap is the same backwards.

## Main results

* `FoamCat.IsStageMove.inv_windowIso`: invertible moves backwards.
* `FoamCat.TangleMarking.IsMarkTurn.exists_changePair`: the changes.
* `FoamCat.TangleMarking.IsMarkTurn.eqUpToUnit_slides_twice`: **the slides pass them**.
* `FoamCat.TangleMarking.IsMarkTurn.exists_smul_cupMap_twice`,
  `FoamCat.TangleMarking.IsMarkTurn.exists_smul_capMap_twice`: **cups and caps**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

/-- **An invertible move of three stages backwards** is a move. -/
theorem IsStageMove.inv_windowIso {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} [IsIso f]
    (hf : IsWindowIso pos 3 3 f) (hm : IsStageMove pos S S' hS hS' f) :
    IsStageMove pos S' S hS' hS
      (inv f : towerArrow k n S' hS' ⟶ towerArrow k n S hS) := by
  obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := hf
  obtain ⟨x, y, z, x', y', z', m₁, c₁, hD, hD', g, hg, hlift'⟩ := hm.exists_isLift
  obtain ⟨P, Q, hP, -, eS, eS', hlP, -⟩ := id hlift
  obtain ⟨P₁, Q₁, hP₁, -, eS₁, eS₁', hlP₁, -⟩ := id hlift'
  obtain ⟨rfl, e⟩ := List.append_inj (eS.symm.trans eS₁) (hlP.trans hlP₁.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hl.trans (by rfl))
  obtain rfl : B' = [x', y', z'] :=
    List.append_cancel_right (List.append_cancel_left (eS'.symm.trans eS₁'))
  obtain rfl : m = m₁ := hP.symm.trans hP₁
  obtain rfl : c = c₁ := hB.symm.trans hD
  refine hlift.inv.isStageMove fun e₀ => hg ?_
  rw [← Category.id_comp g, ← IsIso.hom_inv_id G, e₀, Limits.comp_zero, Limits.zero_comp]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M M' M'' : TangleMarking T}
  {c : Fin r} {m : Fin r → ℕ} {a : ℕ}

namespace IsMarkTurn

variable (h : IsMarkTurn M M' c) (h' : IsMarkTurn M' M'' c) (ha : a ≤ m c) (τ : Fin r → ℤ)

include h h'

/-- **The changes of states of two turns.** -/
theorem exists_changePair :
    ∃ (V : ∀ p, M'.soloObj k ha (p + 1) τ ⟶ M.soloObj k ha (p + 2) τ)
      (V' : ∀ p, M''.soloObj k ha (p + 1) τ ⟶ M'.soloObj k ha (p + 2) τ),
      ∀ p, p + 2 ≤ (M.path c).length →
        (IsWindowIso (2 * M.stepLevel c 0) 3 3 (V p) ∧ IsStageMove (2 * M.stepLevel c 0) _ _
          (M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha (p + 1)).1
            (M'.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
          (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (p + 2)).1
            (M.isTurnOn_soloPairs ha ha (p + 2)).2 τ) (V p)) ∧
        IsWindowIso (2 * M'.stepLevel c 0) 3 3 (V' p) ∧ IsStageMove (2 * M'.stepLevel c 0) _ _
          (M''.towerAfter_turnTower (M''.isTurnOn_soloPairs ha ha (p + 1)).1
            (M''.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
          (M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha (p + 2)).1
            (M'.isTurnOn_soloPairs ha ha (p + 2)).2 τ) (V' p) := by
  have ex : ∀ {N N' : TangleMarking T}, IsMarkTurn N N' c → ∀ p,
      ∃ V : N'.soloObj k ha (p + 1) τ ⟶ N.soloObj k ha (p + 2) τ,
      p + 2 ≤ (N.path c).length → IsWindowIso (2 * N.stepLevel c 0) 3 3 V ∧
        IsStageMove (2 * N.stepLevel c 0) _ _ (N'.towerAfter_turnTower
            (N'.isTurnOn_soloPairs ha ha (p + 1)).1 (N'.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
          (N.towerAfter_turnTower (N.isTurnOn_soloPairs ha ha (p + 2)).1
            (N.isTurnOn_soloPairs ha ha (p + 2)).2 τ) V := fun {N N'} hN p => by
    by_cases hp : p + 2 ≤ (N.path c).length
    · obtain ⟨V, hV, hV', -⟩ :=
        hN.exists_stateIso (k := k) ha (n := p + 1) (by omega) (by omega) τ
      exact ⟨V, fun _ => ⟨hV, hV'⟩⟩
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose V hV using ex h
  choose V' hV' using ex h'
  exact ⟨V, V', fun p hp => ⟨hV p hp, hV' p (by rwa [h.length_path])⟩⟩

variable (S : M.SoloMoves k m c a ha) (S' : M'.SoloMoves k m c a ha)
  (S'' : M''.SoloMoves k m c a ha)
  {V : ∀ p, M'.soloObj k ha (p + 1) τ ⟶ M.soloObj k ha (p + 2) τ}
  {V' : ∀ p, M''.soloObj k ha (p + 1) τ ⟶ M'.soloObj k ha (p + 2) τ}
  (hV : ∀ p, p + 2 ≤ (M.path c).length →
    (IsWindowIso (2 * M.stepLevel c 0) 3 3 (V p) ∧ IsStageMove (2 * M.stepLevel c 0) _ _
      (M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha (p + 1)).1
        (M'.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (p + 2)).1
        (M.isTurnOn_soloPairs ha ha (p + 2)).2 τ) (V p)) ∧
    IsWindowIso (2 * M'.stepLevel c 0) 3 3 (V' p) ∧ IsStageMove (2 * M'.stepLevel c 0) _ _
      (M''.towerAfter_turnTower (M''.isTurnOn_soloPairs ha ha (p + 1)).1
        (M''.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
      (M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha (p + 2)).1
        (M'.isTurnOn_soloPairs ha ha (p + 2)).2 τ) (V' p))

include S' hV

/-- **The slides pass the two changes.** -/
theorem eqUpToUnit_slides_twice (p : ℕ) : ∀ q, p + q + 3 ≤ (M.path c).length →
    EqUpToUnit k
      ((V' p ≫ V (p + 1)) ≫ seqComp (X := fun n => M.soloObj k ha (p + n + 3) τ)
        (fun n => S.run.slide (p + n + 2) τ) q)
      (seqComp (X := fun n => M''.soloObj k ha (p + n + 1) τ)
        (fun n => S''.run.slide (p + n) τ) q ≫ V' (p + q) ≫ V (p + q + 1))
  | 0, _ => .of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)
  | q + 1, hq => by
    have L' := h.length_path
    have h₁ := (eqUpToUnit_slides_twice p q (by omega)).comp_right
      (S.run.slide (p + q + 2) τ)
    have h₂ := ((h.eqUpToUnit_middle ha S S' (p := p + q + 1) (by omega) τ
      (hV _ (by omega)).1.2 (hV _ (by omega)).1.2).comp_left (V' (p + q))).comp_left
        (seqComp (X := fun n => M''.soloObj k ha (p + n + 1) τ)
          (fun n => S''.run.slide (p + n) τ) q)
    have h₃ := ((h'.eqUpToUnit_middle ha S' S'' (p := p + q) (by omega) τ
      (hV _ (by omega)).2.2 (hV _ (by omega)).2.2).comp_right (V (p + q + 2))).comp_left
        (seqComp (X := fun n => M''.soloObj k ha (p + n + 1) τ)
          (fun n => S''.run.slide (p + n) τ) q)
    simp only [seqComp, Category.assoc] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)

variable [CharZero k] {R : ℕ} (hR : 2 + R = (M.path c).length - 1)

include hR

/-- **The cup from the later mark** is a multiple of its birth, the changes, the slides and the
saddle from the earlier mark and the shift forth. -/
theorem exists_smul_cupMap_twice
    {E : M.colourArrow k (τ - Pi.single c 1) (addTwo m c) ⟶
      M'.colourArrow k (τ - Pi.single c 1) (addTwo m c)}
    (hE : IsWindowIso (2 * M.stepLevel c 0) 3 3 E)
    {E' : M'.colourArrow k (τ - Pi.single c 1) (addTwo m c) ⟶
      M''.colourArrow k (τ - Pi.single c 1) (addTwo m c)}
    (hE' : IsWindowIso (2 * M'.stepLevel c 0) 3 3 E') :
    ∃ x : k, S''.cupMap τ = x •
      (eqToHom (M''.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫ S''.run.birth τ ≫
        (V' 0 ≫ V 1) ≫ seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
          (fun n => S.run.slide (2 + n) τ) R ≫
        eqToHom (congrArg (M.soloObj k ha · τ)
          (show 2 + R + 1 = M.lastStep c by rw [hR])) ≫ S.up τ ≫ E ≫ E') := by
  have L' := h.length_path
  obtain ⟨_, e, he, -⟩ := h.exists_shiftIso (k := k) m
  obtain ⟨_, e', he', -⟩ := h'.exists_shiftIso (k := k) m
  obtain ⟨E₀, hE₀⟩ : ∃ f : M.colourArrow k (τ - Pi.single c 1) m ⟶
      M'.colourArrow k (τ - Pi.single c 1) m, IsWindowIso (2 * M.stepLevel c 0) 3 3 f :=
    ⟨_, he (τ - Pi.single c 1)⟩
  obtain ⟨E₀', hE₀'⟩ : ∃ f : M'.colourArrow k (τ - Pi.single c 1) m ⟶
      M''.colourArrow k (τ - Pi.single c 1) m, IsWindowIso (2 * M'.stepLevel c 0) 3 3 f :=
    ⟨_, he' (τ - Pi.single c 1)⟩
  have := hE₀.isIso
  have := hE₀'.isIso
  obtain ⟨N, hN⟩ : ∃ N, (M.path c).length = N + 2 := ⟨(M.path c).length - 2, by omega⟩
  obtain ⟨x, hx⟩ := h.exists_smul_birth ha S S' τ hE₀ (hV 0 (by omega)).1.1
  obtain ⟨y, hy⟩ := h'.exists_smul_birth ha S' S'' τ hE₀' (hV 0 (by omega)).2.1
  obtain ⟨ε, hε⟩ := h.eqUpToUnit_middle ha S S' (p := 0) (by omega) τ
    (hV 0 (by omega)).1.2 (hV 1 (by omega)).1.2
  -- the cup of the earlier mark begins as that of the later one
  obtain ⟨z, hz⟩ : ∃ z : k, eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫
      S.run.birth τ ≫ S.run.slide 0 τ ≫ S.run.slide 1 τ = z • (E₀ ≫ E₀' ≫
        eqToHom (M''.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫ S''.run.birth τ ≫
          V' 0 ≫ V 1) :=
    ⟨x * ε * y, by
      rw [reassoc_of% hx]
      simp only [Linear.smul_comp, Category.assoc]
      erw [hε]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hy, smul_smul,
        mul_assoc]⟩
  obtain ⟨w, hw⟩ := h.exists_smul_cupMap ha S S' τ hN hE
    fun V₀ hV₀ => h.exists_smul_birth ha S S' τ hE₀ hV₀
  obtain ⟨w', hw'⟩ := h'.exists_smul_cupMap ha S' S'' τ (h.length_path.trans hN) hE'
    fun V₀ hV₀ => h'.exists_smul_birth ha S' S'' τ hE₀' hV₀
  have := hE.isIso
  have := hE'.isIso
  -- the agreement is essential
  have all : S.cupMap τ ≫ E ≫ E' = (w * w') • (E₀ ≫ E₀' ≫ S''.cupMap τ) := by
    rw [reassoc_of% hw]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hw', smul_smul]
  obtain ⟨g, hg⟩ := M.exists_retraction_of_isBirthMovie ha
    ⟨by simp [addTwo], fun l hl => by simp [addTwo, hl]⟩ (S.isBirthMovie_cupMap τ)
  obtain ⟨ω, hω⟩ := exists_unit_of_exists_smul (i := asIso E₀ ≪≫ asIso E₀')
    (j := asIso E ≪≫ asIso E')
    (f := S.cupMap τ) (f' := S''.cupMap τ)
    (fun h₀ => Or.inl (by rw [← hg, h₀, Limits.zero_comp]))
    ⟨w * w', by simpa only [asIso_hom, Iso.trans_hom, Category.assoc] using all⟩
  simp only [asIso_hom, Iso.trans_hom, Category.assoc] at hω
  refine ⟨((ω⁻¹ : kˣ) : k) * z, ?_⟩
  rw [← cancel_epi E₀', ← cancel_epi E₀, mul_smul]
  simp only [Linear.comp_smul]
  rw [eq_comm, ← Units.smul_def, inv_smul_eq_iff, Units.smul_def, ← hω]
  simp only [SoloMoves.cupMap, TurnRun.cupPart, TurnRun.carry, Category.assoc]
  rw [← seqComp_eqToHom (X := fun n => M.soloObj k ha (n + 1) τ) (fun n => S.run.slide n τ) hR,
    seqComp_add (X := fun n => M.soloObj k ha (n + 1) τ) (fun n => S.run.slide n τ)]
  simp only [seqComp, Category.id_comp, Category.assoc, reassoc_of% hz, Linear.smul_comp]

/-- **The cap from the later mark** is a multiple of the shift back, the saddle and the slides
seen from the earlier mark backwards, the changes back and its death. -/
theorem exists_smul_capMap_twice
    {E : M.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
      M'.colourArrow k (τ + Pi.single c 1) (addTwo m c)}
    (hE : IsWindowIso (2 * M.stepLevel c 0) 3 3 E)
    {E' : M'.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
      M''.colourArrow k (τ + Pi.single c 1) (addTwo m c)}
    (hE' : IsWindowIso (2 * M'.stepLevel c 0) 3 3 E')
    {Ei : M''.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
      M.colourArrow k (τ + Pi.single c 1) (addTwo m c)} (hEi : (E ≫ E') ≫ Ei = 𝟙 _)
    {Y : M.soloObj k ha (2 + R + 1) τ ⟶ M''.soloObj k ha 1 τ}
    (hY : ((V' 0 ≫ V 1) ≫ seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
      (fun n => S.run.slide (2 + n) τ) R) ≫ Y = 𝟙 _) :
    ∃ x : k, S''.capMap τ = x • (Ei ≫ S.down τ ≫
      eqToHom (congrArg (M.soloObj k ha · τ) (show M.lastStep c = 2 + R + 1 by rw [hR])) ≫ Y ≫
        S''.run.death τ ≫ eqToHom (M''.turnObj_soloPairs_zero ha (τ + Pi.single c 1))) := by
  have L' := h.length_path
  obtain ⟨_, e, he, -⟩ := h.exists_shiftIso (k := k) m
  obtain ⟨_, e', he', -⟩ := h'.exists_shiftIso (k := k) m
  obtain ⟨E₀, hE₀⟩ : ∃ f : M.colourArrow k (τ + Pi.single c 1) m ⟶
      M'.colourArrow k (τ + Pi.single c 1) m, IsWindowIso (2 * M.stepLevel c 0) 3 3 f :=
    ⟨_, he (τ + Pi.single c 1)⟩
  obtain ⟨E₀', hE₀'⟩ : ∃ f : M'.colourArrow k (τ + Pi.single c 1) m ⟶
      M''.colourArrow k (τ + Pi.single c 1) m, IsWindowIso (2 * M'.stepLevel c 0) 3 3 f :=
    ⟨_, he' (τ + Pi.single c 1)⟩
  have := hE₀.isIso
  have := hE₀'.isIso
  obtain ⟨N, hN⟩ : ∃ N, (M.path c).length = N + 2 := ⟨(M.path c).length - 2, by omega⟩
  have := S.isRun.isIso_slide 0 τ (by omega)
  have := S.isRun.isIso_slide 1 τ (by omega)
  have := S'.isRun.isIso_slide 0 τ (by omega)
  obtain ⟨x, hx⟩ := h.exists_smul_death ha S S' τ hE₀ (hV 0 (by omega)).1.1
    (IsIso.hom_inv_id (S.run.slide 0 τ))
  obtain ⟨y, hy⟩ := h'.exists_smul_death ha S' S'' τ hE₀' (hV 0 (by omega)).2.1
    (IsIso.hom_inv_id (S'.run.slide 0 τ))
  obtain ⟨ε, hε⟩ := h.eqUpToUnit_middle ha S S' (p := 0) (by omega) τ
    (hV 0 (by omega)).1.2 (hV 1 (by omega)).1.2
  have hε' : inv (S'.run.slide 0 τ) ≫ V 0 = (ε : k) • (V 1 ≫ inv (S.run.slide 1 τ)) := by
    rw [← cancel_epi (S'.run.slide 0 τ), IsIso.hom_inv_id_assoc, Linear.comp_smul, ← Category.assoc,
      ← Linear.smul_comp, IsIso.eq_comp_inv]
    exact hε
  -- the cap of the earlier mark ends as that of the later one
  have hz : (x * y) • (S''.run.death τ ≫
      eqToHom (M''.turnObj_soloPairs_zero ha (τ + Pi.single c 1))) = (ε : k) • (V' 0 ≫ V 1 ≫
        inv (S.run.slide 1 τ) ≫ inv (S.run.slide 0 τ) ≫ S.run.death τ ≫
        eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫ E₀ ≫ E₀') := by
    have a := congrArg (fun g => V' 0 ≫ inv (S'.run.slide 0 τ) ≫ g ≫ E₀') hx
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul] at a
    erw [reassoc_of% hε'] at a
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, hy, smul_smul] at a
    exact a.symm
  obtain ⟨w, hw⟩ := h.exists_smul_capMap ha S S' τ hN hE
    fun V₀ hV₀ G hG => h.exists_smul_death ha S S' τ hE₀ hV₀ hG
  obtain ⟨w', hw'⟩ := h'.exists_smul_capMap ha S' S'' τ (h.length_path.trans hN) hE'
    fun V₀ hV₀ G hG => h'.exists_smul_death ha S' S'' τ hE₀' hV₀ hG
  have := hE.isIso
  have := hE'.isIso
  -- the agreement is essential
  have all : S.capMap τ ≫ E₀ ≫ E₀' = (w * w') • (E ≫ E' ≫ S''.capMap τ) := by
    rw [reassoc_of% hw]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hw', smul_smul]
  obtain ⟨g, hg⟩ := M.exists_section_of_isDeathMovie ha
    ⟨by simp [addTwo], fun l hl => by simp [addTwo, hl]⟩ (S.isDeathMovie_capMap τ)
  obtain ⟨ω, hω⟩ := exists_unit_of_exists_smul (i := asIso E ≪≫ asIso E')
    (j := asIso E₀ ≪≫ asIso E₀') (f := S.capMap τ) (f' := S''.capMap τ)
    (fun h₀ => Or.inr (by rw [← hg, h₀, Limits.comp_zero]))
    ⟨w * w', by simpa only [asIso_hom, Iso.trans_hom, Category.assoc] using all⟩
  simp only [asIso_hom, Iso.trans_hom, Category.assoc] at hω
  -- the changes are invertible
  have : IsIso (seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
      (fun n => S.run.slide (2 + n) τ) R) :=
    isIso_seqComp R fun n hn => S.isRun.isIso_slide (2 + n) τ (by omega)
  have := (hV 0 (by omega)).2.1.isIso
  have := (hV 1 (by omega)).1.1.isIso
  obtain rfl : Y = inv ((V' 0 ≫ V 1) ≫ seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
      (fun n => S.run.slide (2 + n) τ) R) := IsIso.eq_inv_of_hom_inv_id hY
  obtain rfl : Ei = inv (E ≫ E') := IsIso.eq_inv_of_hom_inv_id hEi
  refine ⟨((ω⁻¹ : kˣ) : k) * ((ε⁻¹ : kˣ) : k) * (x * y), ?_⟩
  rw [mul_smul]
  simp only [← Linear.comp_smul, hz]
  simp only [IsIso.inv_comp, Category.assoc, Linear.comp_smul, smul_smul, IsIso.inv_hom_id_assoc]
  rw [Units.inv_mul_cancel_right, ← Units.smul_def, eq_inv_smul_iff, Units.smul_def,
    ← cancel_epi E', ← cancel_epi E, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc,
    Linear.comp_smul, Linear.comp_smul, ← hω]
  simp only [SoloMoves.capMap, TurnRun.capPart, TurnRun.carry, Category.assoc,
    ← seqComp_eqToHom (X := fun n => M.soloObj k ha (n + 1) τ) (fun n => S.run.slide n τ) hR,
    seqComp_add (X := fun n => M.soloObj k ha (n + 1) τ) (fun n => S.run.slide n τ), seqComp,
    Category.id_comp, IsIso.inv_comp, inv_eqToHom]

end IsMarkTurn

end TangleMarking

end FoamCat

end
