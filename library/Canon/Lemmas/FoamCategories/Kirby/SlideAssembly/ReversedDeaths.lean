/-
An annulus dying on a component run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedBirths

/-!
# Caps of a component run the other way

The slides back to the mark and the death there are, mark by mark along the component, slides
forwards followed by deaths further on.  Carried to the diagram with the component run the other
way these are the slides back and the death there, so the cap at the place `a` is a multiple of
the cap at the place `m - a` there.

## Main results

* `FoamCat.TangleMarking.IsTurnedBy.exists_smul_carriedDeath`: slides back and deaths.
* `FoamCat.TangleMarking.exists_smul_capMap_reverseComponent`: the caps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A map of a window out of an equal tower. -/
theorem IsWindowMap.eqToHom_comp {k : Type} [CommRing k] {n b pos : ℕ}
    {S S' U : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsWindowMap pos f) (e : U = S)
    (hU : towerAfter n U = b) :
    IsWindowMap pos (eqToHom (towerArrow_congr e hU hS) ≫ f) := by
  subst e
  simpa using h

/-- The inverse of one side of a square of isomorphisms that commutes up to a scalar. -/
theorem inv_comp_inv_of_square {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {A B D A' B' : C} {W : A ⟶ B} {P : B ⟶ D} {D' : C} {K : D ≅ D'} {Q : A ⟶ A'}
    {K' : A' ≅ B'} {g : B' ⟶ D'} [IsIso P] [IsIso Q] [IsIso g] {z : k} (hz : z ≠ 0)
    (h : W ≫ P ≫ K.hom = z • (Q ≫ K'.hom ≫ g)) :
    K.inv ≫ inv P = z⁻¹ • (inv g ≫ K'.inv ≫ inv Q ≫ W) := by
  have : W = z • (Q ≫ K'.hom ≫ g ≫ K.inv ≫ inv P) := by
    rw [← cancel_mono (P ≫ K.hom), h]
    simp
  rw [this]
  simp [smul_smul, hz]

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {c : Fin r} {m : Fin r → ℕ} {a a' : ℕ}

/-- **Slides back to a moved mark and the death there, carried**, are multiples of the slides back
and the death of the turn run the other way. -/
theorem IsTurnedBy.exists_smul_carriedDeath (ha : a ≤ m c) (ha' : a' = m c - a)
    (S' : (M.reverseComponent c).SoloMoves k m c a' (by omega)) (τ : Fin r → ℤ) :
    ∀ (x : ℕ) {N : TangleMarking T} {p : ℕ} (h : IsTurnedBy M N c p)
      (hx : x + 1 < (M.path c).length) (hp : p + (x + 1) = (M.path c).length)
      (S : N.SoloMoves k m c a ha) (G : N.soloObj k ha (x + 1) τ ⟶ N.soloObj k ha 1 τ)
      (G' : (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (x + 1) τ ⟶
        (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) 1 τ),
      seqComp (X := fun n => N.soloObj k ha (n + 1) τ) (fun n => S.run.slide n τ) x ≫ G = 𝟙 _ →
      seqComp (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
        (fun n => S'.run.slide n τ) x ≫ G' = 𝟙 _ → ∃ s : k,
      (h.carriedState ha ha' hx hp τ).inv ≫ G ≫ S.run.death τ ≫
          eqToHom (N.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫
            (h.carriedCable (τ + Pi.single c 1)).hom =
        s • (G' ≫ S'.run.death τ ≫ eqToHom ((M.reverseComponent c).turnObj_soloPairs_zero
          (show a' ≤ m c by omega) (τ + Pi.single c 1))) := by
  intro x
  induction x with
  | zero =>
    intro N p h hx hp S G G' hG hG'
    simp only [seqComp, Category.id_comp] at hG hG'
    subst hG hG'
    obtain ⟨N', hN', -⟩ := N.exists_isMarkTurn c
    have hp' : N'.point c = M.point c := by
      have e : N'.path c = M.path c := by
        rw [(h.turn hN').path_eq, show p + 1 = (M.path c).length by omega, List.rotate_length]
      simp [point, e]
    obtain ⟨-, -, l, hl, -, -, -, -, -, hj₀, hj₁⟩ := hN'.exists_segment
    rw [hp'] at hj₁
    have hj := (List.getElem?_eq_some_iff.1 hl).1
    have hC := h.isWindowIso_carriedCable (k := k) (m := m) (τ + Pi.single c 1) hj hj₀ hj₁
    have hK : IsWindowIso (2 * N.stepLevel c 0) 3 3
        (h.carriedState (k := k) ha ha' hx hp τ).inv := by
      simpa using (h.isWindowIso_carriedState (k := k) ha ha' hx hp τ hj hj₀ hj₁).inv
    have hd : IsWindowMap (2 * N.stepLevel c 0)
        (S.run.death τ ≫ eqToHom (N.turnObj_soloPairs_zero ha (τ + Pi.single c 1))) :=
      ((S.isRun.death_move τ).comp_eqToHom
        (N.turnTower_colour (by simp [leftPairs, runTurn]) rfl _)
        (N.towerAfter_colourTower _ _)).isWindowMap
    have hz : IsWindowMap (2 * N.stepLevel c 0)
        (((h.carriedState (k := k) ha ha' hx hp τ).inv ≫ S.run.death τ ≫
          eqToHom (N.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫
            (h.carriedCable (τ + Pi.single c 1)).hom) ≫
          eqToHom ((M.reverseComponent c).turnObj_soloPairs_zero (show a' ≤ m c by omega)
            (τ + Pi.single c 1)).symm) := by
      have := (hK.isWindowMap.comp (hd.comp hC.isWindowMap)).comp_eqToHom
        ((M.reverseComponent c).turnTower_colour (α := ((M.reverseComponent c).soloPairs
          m c a' a' 0).1) (β := ((M.reverseComponent c).soloPairs m c a' a' 0).2)
            (by simp [leftPairs, runTurn]) rfl _).symm
        ((M.reverseComponent c).towerAfter_turnTower
          ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) 0).1
          ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) 0).2 _)
      simpa only [Category.assoc] using this
    obtain ⟨t, σ, e₀, -, -, -, hch, hW⟩ :=
      (M.reverseComponent c).exists_turnStart (m := m) (show a' ≤ m c by omega)
    have hsub : τ + Pi.single c 1 - Pi.single c 1 = τ := add_sub_cancel_right _ _
    obtain ⟨s, hs⟩ := ((M.reverseComponent c).exists_smul_start (k := k) (show a' ≤ m c by omega)
      e₀ (hch ((M.reverseComponent c).levelShift fun i => -(τ + Pi.single c 1 : Fin r → ℤ) i)
        ((M.reverseComponent c).levelShift fun i => -τ i)
        fun _ hy hy' => by
          have := (M.reverseComponent c).levelShift_start_off c (τ + Pi.single c 1) hy hy'
          rw [hsub] at this
          exact this.symm) hW).2
      (by
        have := (M.reverseComponent c).levelShift_start c (τ + Pi.single c 1)
        rwa [hsub] at this)
      (S'.run.death τ) _ (Or.inl (S'.isRun.death_move τ))
      ((h.stepLevel_reverseComponent hp).symm ▸ hz)
    refine ⟨s, ?_⟩
    rw [Category.id_comp, Category.id_comp, ← Linear.smul_comp]
    refine Eq.trans ?_ (congrArg (fun y => y ≫ _) hs)
    simp
  | succ x ih =>
    intro N p h hx hp S G G' hG hG'
    have hR : ((M.reverseComponent c).path c).length = (M.path c).length := by
      simp [path_reverseComponent]
    have hlen := h.length_path
    have isS : ∀ n, n + 1 < (M.path c).length → IsIso (S.run.slide n τ) := fun n hn =>
      S.isRun.isIso_slide n τ (by omega)
    have isS' : ∀ n, n + 1 < (M.path c).length → IsIso (S'.run.slide n τ) := fun n hn =>
      S'.isRun.isIso_slide n τ (by omega)
    have := isS 0 (by omega)
    have := isS' x (by omega)
    have := isIso_seqComp (X := fun n => N.soloObj k ha (n + 2) τ)
      (f := fun n => S.run.slide (n + 1) τ) x fun n hn => isS (n + 1) (by omega)
    have := isIso_seqComp
      (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
      (f := fun n => S'.run.slide n τ) x fun n hn => isS' n (by omega)
    obtain ⟨N', hN', -⟩ := N.exists_isMarkTurn c
    obtain ⟨S₁⟩ := N'.nonempty_soloMoves k (m := m) ha
    have := isIso_seqComp (X := fun n => N'.soloObj k ha (n + 1) τ)
      (f := fun n => S₁.run.slide n τ) x fun n hn => S₁.isRun.isIso_slide n τ
        (by rw [(h.turn hN').length_path]; omega)
    obtain ⟨δ, E', hE', -⟩ := hN'.exists_shiftIso (k := k) m
    obtain ⟨E, hE⟩ : ∃ E : N.colourArrow k (τ + Pi.single c 1) m ⟶
        N'.colourArrow k (τ + Pi.single c 1) m, IsWindowIso (2 * N.stepLevel c 0) 3 3 E :=
      ⟨(E' _).hom, hE' _⟩
    have := hE.isIso
    obtain ⟨W, hW, hchain⟩ := hN'.exists_stateChanges ha S S₁ τ
      (N := (M.path c).length - 2) (by omega)
    have := (hW 0 (Nat.zero_le _)).1.isIso
    have := (hW x (by omega)).1.isIso
    obtain ⟨s₁, hs₁⟩ := hN'.exists_smul_death ha S S₁ τ hE (hW 0 (Nat.zero_le _)).1
      (IsIso.hom_inv_id (S.run.slide 0 τ))
    obtain ⟨y₁, hy₁⟩ := hchain x (by omega)
    obtain ⟨y₂, hy₂⟩ := h.eqUpToUnit_step hN' ha ha' (n := x + 1) (Nat.le_add_left 1 x) hx hp τ
      (hW x (by omega)).2 (S'.isRun.slide_move x τ (by omega))
    obtain ⟨s, hs⟩ := ih (h.turn hN') (by omega)
      (by omega) S₁ _ _ (IsIso.hom_inv_id _) (IsIso.hom_inv_id
        (seqComp (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
          (fun n => S'.run.slide n τ) x))
    obtain ⟨y₃, hy₃⟩ := h.eqUpToUnit_cableStep hN' (τ + Pi.single c 1) hE
    have eG : G = inv (seqComp (X := fun n => N.soloObj k ha (n + 2) τ)
        (fun n => S.run.slide (n + 1) τ) x) ≫ inv (S.run.slide 0 τ) := by
      rw [seqComp_succ' (X := fun n => N.soloObj k ha (n + 1) τ), Category.assoc] at hG
      rw [IsIso.eq_inv_comp]
      exact IsIso.eq_inv_of_hom_inv_id hG
    have eG' : G' = inv (S'.run.slide x τ) ≫
        inv (seqComp (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega)
          (n + 1) τ) (fun n => S'.run.slide n τ) x) := by
      rw [seqComp, Category.assoc] at hG'
      rw [IsIso.eq_inv_comp]
      exact IsIso.eq_inv_of_hom_inv_id hG'
    have hA := congrArg (· ≫ (h.carriedState (k := k) ha ha' hx hp τ).hom) hy₁
    simp only [Category.assoc, Linear.smul_comp] at hA
    rw [hy₂, Linear.comp_smul, smul_smul] at hA
    have hinv : (h.carriedState (k := k) ha ha' hx hp τ).inv ≫
        inv (seqComp (X := fun n => N.soloObj k ha (n + 2) τ)
          (fun n => S.run.slide (n + 1) τ) x) =
        ((y₁ : k) * (y₂ : k))⁻¹ • (inv (S'.run.slide x τ) ≫
          ((h.turn hN').carriedState (k := k) ha ha' (show x + 1 < _ by omega)
            (show p + 1 + (x + 1) = _ by omega) τ).inv ≫
          inv (seqComp (X := fun n => N'.soloObj k ha (n + 1) τ)
            (fun n => S₁.run.slide n τ) x) ≫ W 0) :=
      inv_comp_inv_of_square (mul_ne_zero y₁.ne_zero y₂.ne_zero) hA
    refine ⟨((y₁ : k) * (y₂ : k))⁻¹ * ((y₃⁻¹ : kˣ) : k) * s₁ * s, ?_⟩
    rw [eG, eG']
    simp only [Category.assoc]
    rw [reassoc_of% hinv]
    have hc : (h.carriedCable (k := k) (m := m) (τ + Pi.single c 1)).hom =
        ((y₃⁻¹ : kˣ) : k) • (E ≫ ((h.turn hN').carriedCable (τ + Pi.single c 1)).hom) := by
      rw [hy₃, smul_smul, Units.inv_mul, one_smul]
    rw [hc]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hs₁, hs, smul_smul]
    congr 1
    ring

/-- **The cap is a multiple of the cap of the component run the other way**, at the place counted
from the other side. -/
theorem exists_smul_capMap_reverseComponent (ha : a ≤ m c) (ha' : a' = m c - a)
    (S : M.SoloMoves k m c a ha) (S' : (M.reverseComponent c).SoloMoves k m c a' (by omega))
    (τ : Fin r → ℤ) : ∃ x : k,
      S.capMap τ ≫ eqToHom (towerArrow_congr (colourTower_reverseComponent c M
          (τ + Pi.single c 1) m).symm _ _) =
        x • (eqToHom (towerArrow_congr (colourTower_reverseComponent c M
          (τ + Pi.single c 1) (addTwo m c)).symm _ _) ≫ S'.capMap τ) := by
  obtain ⟨N, hN⟩ : ∃ N, (M.path c).length = N + 2 :=
    ⟨(M.path c).length - 2, by have := M.one_lt_length_path c; omega⟩
  have hNR : ((M.reverseComponent c).path c).length = N + 2 := by
    simp [path_reverseComponent, hN]
  obtain ⟨M₁, hM₁, -⟩ := M.exists_isMarkTurn c
  have hL₁ := hM₁.length_path
  obtain ⟨S₁⟩ := M₁.nonempty_soloMoves k (m := m) ha
  obtain ⟨δ, E', hE', -⟩ := hM₁.exists_shiftIso (k := k) m
  obtain ⟨E, hE⟩ : ∃ E : M.colourArrow k (τ + Pi.single c 1) m ⟶
      M₁.colourArrow k (τ + Pi.single c 1) m, IsWindowIso (2 * M.stepLevel c 0) 3 3 E :=
    ⟨(E' _).hom, hE' _⟩
  obtain ⟨V₀, V₁, hV₀, hV₁, -, y, hy⟩ := hM₁.exists_middle ha S S₁ τ hN
  have := hV₀.isIso
  have := hV₁.isIso
  have := S.isRun.isIso_slide 0 τ (by omega)
  have := isIso_seqComp (X := fun n => M.soloObj k ha (n + 2) τ)
    (f := fun n => S.run.slide (n + 1) τ) N fun n hn => S.isRun.isIso_slide (n + 1) τ (by omega)
  have := isIso_seqComp (X := fun n => M₁.soloObj k ha (n + 1) τ)
    (f := fun n => S₁.run.slide n τ) N fun n hn => S₁.isRun.isIso_slide n τ (by omega)
  have := S'.isRun.isIso_slide N τ (by omega)
  have := isIso_seqComp
    (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
    (f := fun n => S'.run.slide n τ) N fun n hn => S'.isRun.isIso_slide n τ (by omega)
  obtain ⟨x₁, hx₁⟩ := hM₁.exists_smul_death ha S S₁ τ hE hV₀
    (IsIso.hom_inv_id (S.run.slide 0 τ))
  have h₁ : IsTurnedBy M M₁ c (0 + 1) := (IsTurnedBy.refl M c).turn hM₁
  have hx : N + 1 < (M.path c).length := by omega
  have hp : 0 + 1 + (N + 1) = (M.path c).length := by omega
  obtain ⟨s, hs⟩ := IsTurnedBy.exists_smul_carriedDeath ha ha' S' τ N h₁ hx hp S₁ _ _
    (IsIso.hom_inv_id _) (IsIso.hom_inv_id (seqComp
      (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
      (fun n => S'.run.slide n τ) N))
  obtain ⟨y₃, hy₃⟩ := (IsTurnedBy.refl M c).eqUpToUnit_cableStep hM₁ (τ + Pi.single c 1) hE
  rw [IsTurnedBy.carriedCable_refl] at hy₃
  obtain ⟨-, -, l, hl, -, -, -, -, -, hj₀, hj₁⟩ := hM₁.exists_segment
  have hK := h₁.isWindowIso_carriedState (k := k) ha ha' hx hp τ
    (List.getElem?_eq_some_iff.1 hl).1 hj₁ hj₀
  have e' : (M.reverseComponent c).lastStep c = N + 2 := by
    rw [(M.reverseComponent c).lastStep_eq, hNR]
  obtain ⟨z, hz⟩ := ((M.reverseComponent c).exists_smul_lastSlide (k := k)
    (show a' ≤ m c by omega) (n := N + 1) hNR.symm (by omega) τ).2 (inv (S'.run.slide N τ))
    (S'.down τ ≫ eqToHom (congrArg (fun y => (M.reverseComponent c).turnObj k
      ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).1
      ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).2 τ) e'))
    (eqToHom (towerArrow_congr (colourTower_reverseComponent c M
        (τ + Pi.single c 1) (addTwo m c)) _ _) ≫ S.down τ ≫ inv V₁ ≫
      (h₁.carriedState (k := k) ha ha' hx hp τ).hom)
    (S'.slide_inv_move τ (by omega))
    ((S'.isTopMove_down τ).comp_eqToHom
      (U := fun y => (M.reverseComponent c).turnTower
        ((M.reverseComponent c).soloPairs m c a' a' y).1
        ((M.reverseComponent c).soloPairs m c a' a' y).2 m τ)
      (hU := fun y => (M.reverseComponent c).towerAfter_turnTower
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).1
        ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).2 τ) e')
    (((IsTurnedBy.refl M c).stepLevel_reverseComponent
      (n := N + 1) (show 0 + (N + 1 + 1) = (M.path c).length by omega)).symm ▸
      ((hM₁.isWindowMap_topMove
          (M.turnTower_colour (α := absentTurn c m) (β := absentTurn c m) rfl rfl _).symm
          (S.isTopMove_down τ)).comp (hV₁.inv.isWindowMap.comp hK.isWindowMap)).eqToHom_comp
        (colourTower_reverseComponent c M _ _) _)
  have carry' : S'.run.carry τ =
      seqComp (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
          (fun n => S'.run.slide n τ) N ≫ S'.run.slide N τ ≫
        eqToHom (congrArg ((M.reverseComponent c).soloObj k (show a' ≤ m c by omega) · τ)
          e'.symm) := by
    rw [TurnRun.carry, ← seqComp_eqToHom
      (X := fun n => (M.reverseComponent c).soloObj k (show a' ≤ m c by omega) (n + 1) τ)
      (fun n => S'.run.slide n τ)
      (show N + 1 = ((M.reverseComponent c).path c).length - 1 by omega), seqComp, Category.assoc]
  have hinv : inv (seqComp (X := fun n => M.soloObj k ha (n + 2) τ)
        (fun n => S.run.slide (n + 1) τ) N ≫ eqToHom (congrArg (M.soloObj k ha · τ)
          (show N + 2 = M.lastStep c by rw [M.lastStep_eq, hN]))) =
      ((y⁻¹ : kˣ) : k) • (inv V₁ ≫
        inv (seqComp (X := fun n => M₁.soloObj k ha (n + 1) τ) (fun n => S₁.run.slide n τ) N) ≫
          V₀) := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [← cancel_epi V₀, ← Category.assoc V₀, hy]
    simp [smul_smul]
  have hz' : S.down τ ≫ inv V₁ = eqToHom (towerArrow_congr (colourTower_reverseComponent c M
      (τ + Pi.single c 1) (addTwo m c)).symm _ _) ≫ (z • ((S'.down τ ≫
        eqToHom (congrArg (fun y => (M.reverseComponent c).turnObj k
          ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).1
          ((M.reverseComponent c).isTurnOn_soloPairs (show a' ≤ m c by omega) (by omega) y).2 τ)
            e')) ≫ inv (S'.run.slide N τ))) ≫
        (h₁.carriedState (k := k) ha ha' hx hp τ).inv := by
    rw [← hz]
    simp
  have hc : eqToHom (towerArrow_congr (colourTower_reverseComponent c M
      (τ + Pi.single c 1) m).symm (M.towerAfter_colourTower _ _)
        ((M.reverseComponent c).towerAfter_colourTower _ _)) =
      ((y₃⁻¹ : kˣ) : k) • (E ≫ (h₁.carriedCable (τ + Pi.single c 1)).hom) := by
    rw [hy₃, smul_smul, Units.inv_mul, one_smul]
  refine ⟨((y⁻¹ : kˣ) : k) * ((y₃⁻¹ : kˣ) : k) * x₁ * z * s, ?_⟩
  simp only [SoloMoves.capMap, TurnRun.capPart, IsMarkTurn.carry_eq ha S τ hN, carry',
    IsIso.inv_comp, inv_eqToHom, hc]
  simp only [IsIso.inv_comp, inv_eqToHom] at hinv
  simp only [Category.assoc]
  rw [reassoc_of% hinv]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hx₁, smul_smul]
  rw [reassoc_of% hz']
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hs, smul_smul]
  congr 1
  ring

end TangleMarking

end FoamCat

end
