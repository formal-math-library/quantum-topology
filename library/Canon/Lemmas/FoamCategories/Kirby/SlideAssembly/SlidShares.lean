/-
The ring of a band sum at other shifts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ShiftedWays
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidGen

/-!
# The ring of a band sum at other shifts

The shift at the cut may be shared out anew between the two junctions and the middle stage.  The
slides of a way keep off the middle stage and are free, and the steps across the cut absorb the
isomorphisms of the three stages.  So a way is one at the new shifts up to a unit between two such
isomorphisms, and so is the ring of a band sum between isomorphisms of its bands.

## Main results

* `FoamCat.TangleMarking.IsBandSite.isFreeLift_passSlide`: slides of a way are free.
* `FoamCat.TangleMarking.IsBandSite.IsWayChain.exists_reshift`: **ways at other shifts**.
* `FoamCat.TangleMarking.IsBandSite.IsBandSumRing.exists_reshift`: **the ring of a band sum at
  other shifts**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}

variable (h : M.IsBandSite m i a P₀) {q q' p p' : ℕ → ℤ} {g g' : ℤ} {β : List PlanarPiece}

/-- **A slide of a way is free**: only the turnback is at its window. -/
theorem isFreeLift_passSlide {hβ : IsPlanarWord h.siteWidth h.siteWidth' β} {x : ℕ}
    {hst : IsPassState (M.path i).length x true} {S : List TowerStage}
    {hS : towerAfter u.length S = v.length} (hx : x < (M.path i).length)
    {φ : h.passArrow k hst q q' g hβ ⟶ towerArrow k u.length S hS}
    (hφ : IsWindowIso (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 3 φ) :
    IsFreeLift (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 φ := by
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment i hx
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  rw [M.stepLevel_eq hx] at hφ ⊢
  set i₀ := ((M.path i)[x]).1
  set j := (M.point i).1
  have hil : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  have hc := h.isCutConfig hst
  have hmid := hc.isMiddle rfl T.isPath (γ := (0, g, (M.passRows m i a P₀ x true).middle β))
    (h.planar_passMiddle hst hβ).after
  rcases Nat.lt_or_ge i₀ j with hij | hij
  · rw [if_pos hij] at hφ ⊢
    obtain ⟨post, e, -⟩ := middleTower_surgery_below
      (μ := M.reachedMultiplicity m i x) (μ' := M.reachedMultiplicity m i x)
      (base := cableBase m) (P := M.passLower m i a x true)
      (Q := M.passLower m i a x true) (q := q) (s := q)
      (P' := M.passUpper m i a x true) (q' := q')
      (γ := (0, g, (M.passRows m i a P₀ x true).middle β)) h.lt.le hij (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    exact hφ.isFreeLift e (length_flatMap_stateLevel hil.le) rfl
      (hmid.towerAfter_below hij.le) rfl
      (hc.hasFreeHom_lower T.isPath hij hil (fun τ _ => ⟨_, [], (List.append_nil _).symm,
        fun p hp => by
          simp only [turnBelow, List.mem_append] at hp
          split_ifs at hp <;> simp at hp <;> exact ⟨a, hp⟩,
        by simp⟩) rfl rfl)
  · rw [if_neg hij.not_gt] at hφ ⊢
    obtain ⟨post, e, -⟩ := middleTower_surgery_above
      (μ := M.reachedMultiplicity m i x) (μ' := M.reachedMultiplicity m i x)
      (base := cableBase m) (P := M.passLower m i a x true) (q := q)
      (P' := M.passUpper m i a x true) (Q' := M.passUpper m i a x true)
      (q' := q') (s' := q')
      (γ := (0, g, (M.passRows m i a P₀ x true).middle β)) hij hil (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    have h₁ : ((List.range' j (i₀ - j)).flatMap (stateLevel T.layers (cableBase m)
        (M.reachedMultiplicity m i x) (M.passUpper m i a x true) q')).length =
        2 * (i₀ - j) := by
      have := length_flatMap_stateLevel (μ := M.reachedMultiplicity m i x) (base := cableBase m)
        (P := M.passUpper m i a x true) (q := q') hil.le
      rw [List.range_eq_range', show i₀ = j + (i₀ - j) by omega, ← List.range'_append_1,
        List.flatMap_append, List.length_append, ← List.range_eq_range',
        length_flatMap_stateLevel h.lt.le, Nat.zero_add] at this
      omega
    exact hφ.isFreeLift e
      (by simp only [List.length_append, List.length_cons, List.length_nil, h₁,
        length_flatMap_stateLevel (show j ≤ T.layers.length from h.lt.le)]; omega) rfl
      (hmid.towerAfter_above hij hil.le) rfl
      (hc.hasFreeHom_upper T.isPath hij hil (fun τ _ => ⟨_, [], (List.append_nil _).symm,
        fun p hp => by
          simp only [turnAbove, List.mem_append] at hp
          split_ifs at hp <;> simp at hp <;> exact ⟨a, hp⟩,
        by simp⟩) rfl rfl)

variable (hq : ∀ l < (M.point i).1, p l = q l) (hq' : ∀ l, (M.point i).1 < l → p' l = q' l)
  (hd : q (M.point i).1 + g + q' (M.point i).1 = p (M.point i).1 + g' + p' (M.point i).1)

include h hq hq' hd

/-- **A slide of a way at other shifts.** -/
theorem exists_passSlideReshift {hβ : IsPlanarWord h.siteWidth h.siteWidth' β} {x : ℕ}
    (hx : x < (M.path i).length) {hst : IsPassState (M.path i).length x true}
    {hst' : IsPassState (M.path i).length (x + 1) false}
    {w : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst' q q' g hβ}
    {w' : h.passArrow k hst p p' g' hβ ⟶ h.passArrow k hst' p p' g' hβ}
    (hw : IsWindowIso (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 3 w)
    (hw' : IsWindowIso (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 3 w') :
    ∃ (S : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst p p' g' hβ)
      (S' : h.passArrow k hst' q q' g hβ ⟶ h.passArrow k hst' p p' g' hβ),
      IsWindowIso (2 * (M.point i).1) 3 3 S ∧ IsWindowIso (2 * (M.point i).1) 3 3 S' ∧
        EqUpToUnit k (w ≫ S') (S ≫ w') := by
  obtain ⟨pre, post, hl, e₁, e₂⟩ := middleTower_reshift (base := cableBase m)
    (μ := M.reachedMultiplicity m i x) (P := M.passLower m i a x true)
    (P' := M.passUpper m i a x true) (0, g, (M.passRows m i a P₀ x true).middle β)
    (0, g', (M.passRows m i a P₀ x true).middle β) h.lt.le hq hq'
  obtain ⟨pre', post', hl', e₁', e₂'⟩ := middleTower_reshift (base := cableBase m)
    (μ := M.reachedMultiplicity m i (x + 1)) (P := M.passLower m i a (x + 1) false)
    (P' := M.passUpper m i a (x + 1) false) (0, g, (M.passRows m i a P₀ (x + 1) false).middle β)
    (0, g', (M.passRows m i a P₀ (x + 1) false).middle β) h.lt.le hq hq'
  obtain ⟨S, S', f, hS, hS', hf, e⟩ := (h.isFreeLift_passSlide hx hw).exists_reshift
    (α := p (M.point i).1 - q (M.point i).1) (β := g' - g)
    (γ := p' (M.point i).1 - q' (M.point i).1)
    (hR := h.towerAfter_passTower hst hβ p p' g')
    (hR' := h.towerAfter_passTower hst' hβ p p' g') (by omega) e₁ e₁' hl hl'
    (e₂.trans (by simp [TowerStage.addShift])) (e₂'.trans (by simp [TowerStage.addShift]))
    (by split <;> omega)
  exact ⟨S, S', hS, hS',
    (EqUpToUnit.of_eq e).trans ((hf.eqUpToUnit (h.isFreeLift_passSlide hx hw')).comp_left S)⟩

/-- **A way at other shifts**: between isomorphisms of the three stages at the cut it is a way at
the new shifts, up to a unit. -/
theorem IsWayChain.exists_reshift {hβ : IsPlanarWord h.siteWidth h.siteWidth' β}
    (hc : IsCapsCups h.siteWidth β) {hst : IsPassState (M.path i).length 0 true} :
    ∀ {y : ℕ} (_ : y ≤ (M.path i).length) {hst' : IsPassState (M.path i).length y false}
      {φ : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst' q q' g hβ}
      {φ' : h.passArrow k hst p p' g' hβ ⟶ h.passArrow k hst' p p' g' hβ},
      h.IsWayChain q q' hβ y φ → h.IsWayChain p p' hβ y φ' →
      ∃ (S : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst p p' g' hβ)
        (S' : h.passArrow k hst' q q' g hβ ⟶ h.passArrow k hst' p p' g' hβ),
        IsWindowIso (2 * (M.point i).1) 3 3 S ∧ IsWindowIso (2 * (M.point i).1) 3 3 S' ∧
          EqUpToUnit k (φ ≫ S') (S ≫ φ')
  | 0, _, _, _, _, hφ, _ => hφ.elim
  | 1, hy, _, _, _, hφ, hφ' => h.exists_passSlideReshift hq hq' hd (x := 0) hy hφ hφ'
  | y + 2, hy, _, _, _, ⟨_, _, ψ, t, w, hψ, ht, hw, rfl⟩,
      ⟨_, _, ψ', t', w', hψ', ht', hw', rfl⟩ => by
    have hlt : y + 1 < (M.path i).length := hy
    obtain ⟨S, S₁, hS, hS₁, e₁⟩ := exists_reshift hc (y := y + 1) hlt.le hψ hψ'
    obtain ⟨S₂, S₃, hS₂, hS₃, e₂⟩ := h.exists_passSlideReshift hq hq' hd hlt hw hw'
    have := hS₁.isIso
    have et : EqUpToUnit k (inv S₁ ≫ t ≫ S₂) t' :=
      ((h.isFreeLift_passTransfer hc (by omega) hlt ht).comp_iso hS₂ |>.iso_comp
        hS₁.inv).eqUpToUnit (h.isFreeLift_passTransfer hc (by omega) hlt ht')
    refine ⟨S, S₃, hS, hS₃, ?_⟩
    have h₁ : EqUpToUnit k ((ψ ≫ t ≫ w) ≫ S₃) (ψ ≫ t ≫ S₂ ≫ w') := by
      simpa using (e₂.comp_left t).comp_left ψ
    have h₂ : EqUpToUnit k (ψ ≫ t ≫ S₂ ≫ w') ((ψ ≫ S₁) ≫ t' ≫ w') := by
      simpa using (et.comp_right w').comp_left (ψ ≫ S₁)
    exact h₁.trans (h₂.trans (by simpa using e₁.comp_right (t' ≫ w')))

omit hq hq' hd

/-- A band with the cup at the mark is caps followed by cups. -/
theorem isCapsCups_ringWord_levelBand {i' : Fin r} {N w j : ℕ}
    (hp : IsPlanarWord h.siteWidth h.siteWidth'
      (M.ringWord m i a P₀ (M.levelBand i' P₀ N w j))) :
    IsCapsCups h.siteWidth (M.ringWord m i a P₀ (M.levelBand i' P₀ N w j)) := by
  obtain ⟨x, y, hx, hy, e⟩ : ∃ x y, (∀ p ∈ x, ∃ t, p = PlanarPiece.cap t) ∧
      (∀ p ∈ y, ∃ t, p = PlanarPiece.cup t) ∧ M.levelBand i' P₀ N w j = x ++ y := by
    rw [levelBand]
    split_ifs
    · exact ⟨_, _, forall_cap_map_move (forall_cap_nestedCaps j) _,
        forall_cup_map_move (forall_cup_nestedCups j) _, by rw [bandWord, List.map_append]⟩
    · exact ⟨[], [], by simp, by simp, rfl⟩
  have hf := hp.fits
  rw [e, ringWord] at hf ⊢
  split_ifs at hf ⊢
  · rw [List.append_assoc] at hf ⊢
    exact isCapsCups_of_forall hx
      (fun p hp => (List.mem_append.1 hp).elim (hy p) fun hp => ⟨_, List.mem_singleton.1 hp⟩) hf
  · rw [← List.cons_append] at hf ⊢
    exact isCapsCups_of_forall
      (fun p hp => (List.mem_cons.1 hp).elim (fun hp => ⟨_, hp⟩) (hx p)) hy hf

/-- The band continued by the turnback is caps followed by cups. -/
theorem isCapsCups_slidContinued {left up : Bool} {N w j : ℕ}
    (hp : IsPlanarWord h.siteWidth h.siteWidth' (slidContinued left up N w j)) :
    IsCapsCups h.siteWidth (slidContinued left up N w j) := by
  have hf := hp.fits
  cases up <;> simp only [slidContinued, List.map_append, Bool.false_eq_true, if_false, if_true]
    at hf ⊢
  · rw [List.append_assoc] at hf ⊢
    exact isCapsCups_of_forall (forall_cap_map_move (forall_cap_nestedCaps _) _)
      (fun p hp => (List.mem_append.1 hp).elim (forall_cup_map_move (forall_cup_nestedCups _) _ p)
        fun hp => ⟨_, List.mem_singleton.1 hp⟩) hf
  · rw [← List.cons_append] at hf ⊢
    exact isCapsCups_of_forall (fun p hp => (List.mem_cons.1 hp).elim (fun hp => ⟨_, hp⟩)
        (forall_cap_map_move (forall_cap_nestedCaps _) _ p))
      (forall_cup_map_move (forall_cup_nestedCups _) _) hf

variable {m' : Fin r → ℕ} {c : Fin r} {a₁ w j N : ℕ}
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2))

include hw hc h₁ hw₁ hq hq' hd

/-- **The ring of a band sum at other shifts**: through isomorphisms of the three stages at the
cut of its bands it is one at the new shifts, up to a unit. -/
theorem IsBandSumRing.exists_reshift
    {F : h.bandArrow hw k q q' N w g ⟶ h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g}
    (hF : h.IsBandSumRing k hw h₁ hw₁ (c := c) q q' j N F)
    {Φ : h.bandArrow hw k q q' N w g ⟶ h.bandArrow hw k p p' N w g'}
    (hΦ : IsWindowIso (2 * (M.point i).1) 3 3 Φ)
    {Φ₁ : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g ⟶
      h₁.bandArrow hw₁ k p p' (N + 2) (w + 2) g'}
    (hΦ₁ : IsWindowIso (2 * (M.point i).1) 3 3 Φ₁) :
    ∃ F' : h.bandArrow hw k p p' N w g' ⟶ h₁.bandArrow hw₁ k p p' (N + 2) (w + 2) g',
      h.IsBandSumRing k hw h₁ hw₁ (c := c) p p' j N F' ∧
        EqUpToUnit k (F ≫ Φ₁) (Φ ≫ F') := by
  obtain ⟨hJ, h', hW, hμ, hβ, hBp, e, e', B, θ, E, hB, hθ, hE, rfl⟩ := hF
  have hlev : (M.point c).1 = (M.point i).1 := by rw [hc]
  rw [hlev] at hB hθ
  -- the ways
  obtain ⟨S, S₁, hS, hS₁, eJ⟩ := IsWayChain.exists_reshift hJ (fun l hl => hq l (hlev ▸ hl))
    (fun l hl => hq' l (hlev ▸ hl)) (g := g - 1) (g' := g' - 1) (by rw [hlev]; omega)
    (hJ.isCapsCups_ringWord_levelBand hμ) le_rfl (hJ.isWayChain_wayFamily k q q' _ _ hμ)
    (hJ.isWayChain_wayFamily k p p' _ _ hμ)
  obtain ⟨R, R₁, hR, hR₁, eI⟩ := IsWayChain.exists_reshift h' hq hq' (g := g - 1) (g' := g' - 1)
    (by omega) (h'.isCapsCups_slidContinued hβ) le_rfl (h'.isWayChain_wayFamily k q q' _ _ hβ)
    (h'.isWayChain_wayFamily k p p' _ _ hβ)
  rw [hlev] at hS hS₁
  -- the bands at the new shifts
  have t : ∀ s s' x, M.siteTower (Function.update m i N) c P₀ s s' x (M.levelBand i P₀ N w w) =
      M.siteTower (Function.update m i N) i P₀ s s' x (M.levelBand i P₀ N w w) :=
    fun s s' x => (siteTower_beside hc _ x _).1
  have t' : ∀ s s' x, M.siteTower (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ s s' x (M.levelBand i P₀ (N + 2) (w + 2) (w + 2)) =
      M.siteTower (Function.update m' i (N + 2)) i P₀ s s' x
        (M.levelBand i P₀ (N + 2) (w + 2) (w + 2)) :=
    fun s s' x => by rw [Function.update_idem, Function.update_self]
  have e₂ : h.bandArrow hw k p p' N w g' = hJ.siteArrow k p p' g' hW :=
    towerArrow_congr (t p p' g').symm _ _
  have e₂' : h'.update.siteArrow k p p' g' hBp =
      h₁.bandArrow hw₁ k p p' (N + 2) (w + 2) g' := towerArrow_congr (t' p p' g') _ _
  have hΦe := hΦ.conj_eqToHom (t q q' g) (t p p' g').symm (hJ.towerAfter_siteTower q q' g hW)
    (hJ.towerAfter_siteTower p p' g' hW)
  have hΦe₁ := hΦ₁.conj_eqToHom (t' q q' g) (t' p p' g').symm
    (h'.update.towerAfter_siteTower q q' g hBp) (h'.update.towerAfter_siteTower p p' g' hBp)
  have := hΦe.isIso
  have := hS₁.isIso
  have := hR₁.isIso
  refine ⟨eqToHom e₂ ≫ ((inv (eqToHom e.symm ≫ Φ ≫ eqToHom e₂) ≫ B ≫ S) ≫
      hJ.wayFamily k p p' (g' - 1) _ hμ ≫ (inv S₁ ≫ θ ≫ R) ≫
      h'.wayFamily k p p' (g' - 1) _ hβ ≫ (inv R₁ ≫ E ≫ eqToHom e' ≫ Φ₁ ≫ eqToHom e₂'.symm)) ≫
      eqToHom e₂', ⟨hJ, h', hW, hμ, hβ, hBp, e₂, e₂', _, _, _, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rw [hlev]
    exact (((IsNonzeroLift.of_isStageMove hB).comp_iso hS).iso_comp hΦe.inv).isStageMove
  · rw [hlev]
    exact (((IsNonzeroLift.of_isStageMove hθ).comp_iso hR).iso_comp hS₁.inv).isStageMove
  · exact (((IsNonzeroLift.of_isStageMove hE).comp_iso hΦe₁).iso_comp hR₁.inv).isStageMove
  · have s₁ := (eI.comp_right (inv R₁ ≫ E ≫ eqToHom e' ≫ Φ₁)).comp_left
      (eqToHom e ≫ B ≫ hJ.wayFamily k q q' (g - 1) _ hμ ≫ θ)
    have s₂ := (eJ.comp_right (inv S₁ ≫ θ ≫ R ≫ h'.wayFamily k p p' (g' - 1) _ hβ ≫
      inv R₁ ≫ E ≫ eqToHom e' ≫ Φ₁)).comp_left (eqToHom e ≫ B)
    simp only [Category.assoc, IsIso.hom_inv_id_assoc] at s₁ s₂ ⊢
    refine (s₁.trans s₂).trans (EqUpToUnit.of_eq ?_)
    have := hΦ.isIso
    simp

end FoamCat.TangleMarking.IsBandSite

end
