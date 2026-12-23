/-
An annulus born on a component run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkBase
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkCups
import Canon.Lemmas.FoamCategories.Kirby.Invariance.WindowSpans
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedCarries

/-!
# Cups of a component run the other way

The birth from the mark and the slides forwards are, mark by mark along the component, the
births further on followed by slides backwards.  Carried to the diagram with the component run
the other way these are the birth and the slides there, so the cup at the place `a` is a multiple
of the cup at the place `m - a` there.

## Main results

* `FoamCat.TangleMarking.IsTurnedBy.exists_smul_carriedBirth`: births and slides from a moved
  mark.
* `FoamCat.TangleMarking.exists_smul_cupMap_reverseComponent`: the cups.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A map of a window into an equal tower. -/
theorem IsWindowMap.comp_eqToHom {k : Type} [CommRing k] {n b pos : ℕ}
    {S S' U : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsWindowMap pos f) (e : S' = U)
    (hU : towerAfter n U = b) :
    IsWindowMap pos (f ≫ eqToHom (towerArrow_congr e hS' hU)) := by
  subst e
  simpa using h

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {c : Fin r} {m : Fin r → ℕ} {a a' : ℕ}

/-- **Births and slides from a moved mark, carried**, are multiples of the birth and the slides of
the turn run the other way. -/
theorem IsTurnedBy.exists_smul_carriedBirth (ha : a ≤ m c) (ha' : a' = m c - a)
    (S' : (M.reverseComponent c).SoloMoves k m c a' (by omega)) (τ : Fin r → ℤ) :
    ∀ (x : ℕ) {N : TangleMarking T} {p : ℕ} (h : IsTurnedBy M N c p)
      (hx : x + 1 < (M.path c).length) (hp : p + (x + 1) = (M.path c).length)
      (S : N.SoloMoves k m c a ha), ∃ s : k,
      eqToHom (N.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫ S.run.birth τ ≫
          seqComp (X := fun n => N.soloObj k ha (n + 1) τ) (fun n => S.run.slide n τ) x ≫
            (h.carriedState ha ha' hx hp τ).hom =
        s • ((h.carriedCable (τ - Pi.single c 1)).hom ≫
          eqToHom ((M.reverseComponent c).turnObj_soloPairs_zero (show a' ≤ m c by omega)
            (τ - Pi.single c 1)).symm ≫ S'.run.birth τ ≫
          seqComp
            (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
            (fun n => S'.run.slide n τ) x)
  | 0, N, p, h, hx, hp, S => by
    obtain ⟨N', hN', -⟩ := N.exists_isMarkTurn c
    have hp' : N'.point c = M.point c := by
      have e : N'.path c = M.path c := by
        rw [(h.turn hN').path_eq, show p + 1 = (M.path c).length by omega, List.rotate_length]
      simp [point, e]
    obtain ⟨-, -, l, hl, -, -, -, -, -, hj₀, hj₁⟩ := hN'.exists_segment
    rw [hp'] at hj₁
    have hj := (List.getElem?_eq_some_iff.1 hl).1
    have hC := h.isWindowIso_carriedCable (k := k) (m := m) (τ - Pi.single c 1) hj hj₀ hj₁
    have hK := h.isWindowIso_carriedState (k := k) ha ha' hx hp τ hj hj₀ hj₁
    have hb : IsWindowMap (2 * N.stepLevel c 0)
        (eqToHom (N.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫ S.run.birth τ) :=
      ((S.isRun.birth_move τ).eqToHom_comp
        (N.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm
        (N.towerAfter_colourTower _ _)).isWindowMap
    have hz : IsWindowIso (2 * N.stepLevel c 0) 3 3
        (eqToHom ((M.reverseComponent c).turnObj_soloPairs_zero (show a' ≤ m c by omega)
          (τ - Pi.single c 1)) ≫ inv (h.carriedCable (k := k) (τ - Pi.single c 1)).hom ≫
          𝟙 _ : (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) 0
            (τ - Pi.single c 1) ⟶ N.colourArrow k (τ - Pi.single c 1) m) :=
      hC.inv.conj_eqToHom ((M.reverseComponent c).turnTower_colour
        (by simp [leftPairs, runTurn]) rfl _) rfl _ _
    obtain ⟨t, σ, e₀, -, -, -, hch, hW⟩ :=
      (M.reverseComponent c).exists_turnStart (m := m) (show a' ≤ m c by omega)
    obtain ⟨s, hs⟩ := ((M.reverseComponent c).exists_smul_start (k := k) (show a' ≤ m c by omega)
      e₀ (hch ((M.reverseComponent c).levelShift fun i => -(τ - Pi.single c 1 : Fin r → ℤ) i)
        ((M.reverseComponent c).levelShift fun i => -τ i)
        fun _ => (M.reverseComponent c).levelShift_start_off c τ) hW).1
      ((M.reverseComponent c).levelShift_start c τ) (S'.run.birth τ) _
      (Or.inl (S'.isRun.birth_move τ))
      ((h.stepLevel_reverseComponent hp).symm ▸
        (hz.isWindowMap.comp hb).comp hK.isWindowMap)
    refine ⟨s, ?_⟩
    simp only [seqComp, Category.comp_id, Category.id_comp]
    rw [← Linear.comp_smul, ← Linear.comp_smul]
    refine Eq.trans ?_ (congrArg (fun y => _ ≫ _ ≫ y) hs)
    simp
  | x + 1, N, p, h, hx, hp, S => by
    obtain ⟨N', hN', -⟩ := N.exists_isMarkTurn c
    obtain ⟨S₁⟩ := N'.nonempty_soloMoves k (m := m) ha
    obtain ⟨δ, E', hE', -⟩ := hN'.exists_shiftIso (k := k) m
    obtain ⟨E, hE⟩ : ∃ E : N.colourArrow k (τ - Pi.single c 1) m ⟶
        N'.colourArrow k (τ - Pi.single c 1) m, IsWindowIso (2 * N.stepLevel c 0) 3 3 E :=
      ⟨(E' _).hom, hE' _⟩
    obtain ⟨W, hW, hchain⟩ := hN'.exists_stateChanges ha S S₁ τ
      (N := (M.path c).length - 2) (by rw [h.length_path]; omega)
    obtain ⟨s₁, hs₁⟩ := hN'.exists_smul_birth ha S S₁ τ hE
      (hW 0 (Nat.zero_le _)).1
    obtain ⟨y₁, hy₁⟩ := hchain x (by omega)
    obtain ⟨y₂, hy₂⟩ := h.eqUpToUnit_step hN' ha ha' (n := x + 1) (Nat.le_add_left 1 x) hx hp τ
      (hW x (by omega)).2 (S'.isRun.slide_move x τ (by simp [path_reverseComponent]; omega))
    obtain ⟨s, hs⟩ := IsTurnedBy.exists_smul_carriedBirth ha ha' S' τ x (h.turn hN') (by omega)
      (by omega) S₁
    obtain ⟨y₃, hy₃⟩ := h.eqUpToUnit_cableStep hN' (τ - Pi.single c 1) hE
    refine ⟨s₁ * (y₁ : k) * (y₂ : k) * s * (y₃ : k), ?_⟩
    rw [seqComp_succ' (X := fun n => N.soloObj k ha (n + 1) τ)]
    simp only [Category.assoc]
    rw [reassoc_of% hs₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [reassoc_of% hy₁]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hy₂, reassoc_of% hs, smul_smul]
    rw [reassoc_of% hy₃]
    simp only [Linear.smul_comp, smul_smul, seqComp]
    congr 1
    ring

/-- **The cup is a multiple of the cup of the component run the other way**, at the place counted
from the other side. -/
theorem exists_smul_cupMap_reverseComponent (ha : a ≤ m c) (ha' : a' = m c - a)
    (S : M.SoloMoves k m c a ha) (S' : (M.reverseComponent c).SoloMoves k m c a' (by omega))
    (τ : Fin r → ℤ) : ∃ x : k,
      S.cupMap τ ≫ eqToHom (towerArrow_congr (colourTower_reverseComponent c M
          (τ - Pi.single c 1) (addTwo m c)).symm _ _) =
        x • (eqToHom (towerArrow_congr (colourTower_reverseComponent c M
          (τ - Pi.single c 1) m).symm _ _) ≫ S'.cupMap τ) := by
  obtain ⟨N, hN⟩ : ∃ N, (M.path c).length = N + 2 :=
    ⟨(M.path c).length - 2, by have := M.one_lt_length_path c; omega⟩
  have hNR : ((M.reverseComponent c).path c).length = N + 2 := by
    simp [path_reverseComponent, hN]
  obtain ⟨M₁, hM₁, -⟩ := M.exists_isMarkTurn c
  obtain ⟨S₁⟩ := M₁.nonempty_soloMoves k (m := m) ha
  obtain ⟨δ, E', hE', -⟩ := hM₁.exists_shiftIso (k := k) m
  obtain ⟨E, hE⟩ : ∃ E : M.colourArrow k (τ - Pi.single c 1) m ⟶
      M₁.colourArrow k (τ - Pi.single c 1) m, IsWindowIso (2 * M.stepLevel c 0) 3 3 E :=
    ⟨(E' _).hom, hE' _⟩
  obtain ⟨V₀, V₁, hV₀, hV₁, -, y, hy⟩ := hM₁.exists_middle ha S S₁ τ hN
  obtain ⟨x₁, hx₁⟩ := hM₁.exists_smul_birth ha S S₁ τ hE hV₀
  have h₁ : IsTurnedBy M M₁ c (0 + 1) := (IsTurnedBy.refl M c).turn hM₁
  have hx : N + 1 < (M.path c).length := by omega
  have hp : 0 + 1 + (N + 1) = (M.path c).length := by omega
  obtain ⟨s, hs⟩ := IsTurnedBy.exists_smul_carriedBirth ha ha' S' τ N h₁ hx hp S₁
  obtain ⟨y₃, hy₃⟩ := (IsTurnedBy.refl M c).eqUpToUnit_cableStep hM₁ (τ - Pi.single c 1) hE
  rw [IsTurnedBy.carriedCable_refl] at hy₃
  obtain ⟨-, -, l, hl, -, -, -, -, -, hj₀, hj₁⟩ := hM₁.exists_segment
  have hK := (h₁.isWindowIso_carriedState (k := k) ha ha' hx hp τ
    (List.getElem?_eq_some_iff.1 hl).1 hj₁ hj₀).inv
  have e' : N + 2 = (M.reverseComponent c).lastStep c := by
    rw [(M.reverseComponent c).lastStep_eq, hNR]
  obtain ⟨z, hz⟩ := ((M.reverseComponent c).exists_smul_lastSlide (k := k)
    (show a' ≤ m c by omega) (n := N + 1) hNR.symm (by omega) τ).1 (S'.run.slide N τ)
    (eqToHom (congrArg (fun y => (M.reverseComponent c).turnObj k
      ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).1
      ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).2 τ) e') ≫
        S'.up τ)
    (inv (h₁.carriedState (k := k) ha ha' hx hp τ).hom ≫ V₁ ≫ S.up τ ≫
      eqToHom (towerArrow_congr (colourTower_reverseComponent c M
        (τ - Pi.single c 1) (addTwo m c)).symm _ _))
    (S'.isRun.slide_move N τ (by omega))
    ((S'.isTopMove_up τ).eqToHom_comp
      (U := fun y => (M.reverseComponent c).turnTower
        ((M.reverseComponent c).soloPairs m c a' a' y).1
        ((M.reverseComponent c).soloPairs m c a' a' y).2 m τ)
      (hU := fun y => (M.reverseComponent c).towerAfter_turnTower
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).1
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).2 τ) e')
    (((IsTurnedBy.refl M c).stepLevel_reverseComponent
      (n := N + 1) (show 0 + (N + 1 + 1) = (M.path c).length by omega)).symm ▸
      hK.isWindowMap.comp (hV₁.isWindowMap.comp
        ((hM₁.isWindowMap_topMove rfl (S.isTopMove_up τ)).comp_eqToHom
          (colourTower_reverseComponent c M _ _).symm _)))
  refine ⟨x₁ * (y : k) * s * (y₃ : k) * z, ?_⟩
  have hz' := congrArg ((h₁.carriedState (k := k) ha ha' hx hp τ).hom ≫ ·) hz
  simp only [Linear.comp_smul, IsIso.hom_inv_id_assoc] at hz'
  have carry' : S'.run.carry τ =
      seqComp (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
          (fun n => S'.run.slide n τ) N ≫ S'.run.slide N τ ≫
        eqToHom (congrArg ((M.reverseComponent c).soloObj k (show a' ≤ m c by omega) · τ) e') := by
    rw [TurnRun.carry, ← seqComp_eqToHom
      (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
      (fun n => S'.run.slide n τ)
      (show N + 1 = ((M.reverseComponent c).path c).length - 1 by omega), seqComp, Category.assoc]
  simp only [SoloMoves.cupMap, TurnRun.cupPart, IsMarkTurn.carry_eq ha S τ hN, carry',
    Category.assoc]
  rw [reassoc_of% hx₁]
  simp only [Linear.smul_comp, Category.assoc]
  rw [reassoc_of% hy]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hz', reassoc_of% hs,
    reassoc_of% hy₃, smul_smul]
  congr 1
  ring

end TangleMarking

end FoamCat

end
