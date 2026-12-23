/-
The counts of a sweep see the class of the copy read at `z` when there are many labels.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SquareClass
import Canon.Lemmas.KnotFloer.SurgeryFormula.SweepCounts

/-!
# The class at `z` is seen

On labels whose image under the second map is the only thing counted into its copy, a sweep whose
counts between the copies lose the class of the copy at `z` leaves the copies unreached on hat
homology.  There are at most as many unreached copies as generators of the surgery, so with more
labels the class is seen.

## Main results

* `KnotFloer.SurgeryFormula.ne_boundary_of_card_lt`: with many labels the class at `z` is seen.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
  FloerAnalysis.Surgery

namespace KnotFloer.SurgeryFormula

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R : Type*) [CommRing R] (G : Type*) (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

/-- The part of hat chains along an injection. -/
private def hatPart {X X' : Type*} {ι : X' → X} (hι : Function.Injective ι) :
    (X × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] (X' × Flavour.hat.levels →₀ ZMod 2) :=
  lcomapDomain (Prod.map ι id) (hι.prodMap Function.injective_id)

/-- Counts whose multiplicity zero leads into a class only from it act on the parts in it. -/
private theorem hatPart_levelMap {X X' Y Y' : Type*} [Finite Y] [Finite Y'] {ι : X' → X}
    {κ : Y' → Y} (hι : Function.Injective ι) (hκ : Function.Injective κ)
    {c : X → Y → ℤ → ZMod 2} (hc : ∀ x y, c x (κ y) 0 ≠ 0 → x ∈ Set.range ι)
    (v : X × Flavour.hat.levels →₀ ZMod 2) :
    hatPart hκ (levelMap c Flavour.hat.levels v) =
      levelMap (comapCoeff ι κ c) Flavour.hat.levels (hatPart hι v) := by
  refine LinearMap.congr_fun (f := hatPart hκ ∘ₗ levelMap c _)
    (g := levelMap (comapCoeff ι κ c) _ ∘ₗ hatPart hι) (lhom_ext_one fun ⟨x, i⟩ => ?_) v
  refine Finsupp.ext fun ⟨y, l⟩ => ?_
  have hil : (i : ℤ) - l = 0 := by
    rw [show (i : ℤ) = 0 from i.2, show (l : ℤ) = 0 from l.2, sub_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  refine Eq.trans (b := c x (κ y) 0) ?_ ?_
  · show levelMap c Flavour.hat.levels (single (x, i) 1) (κ y, l) = _
    rw [levelMap_single_apply (isSummable_hat c), one_mul, hil]
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      rw [show hatPart hι (single (ι x, i) 1) = single (x, i) 1 from
        comapDomain_single (f := Prod.map ι id) (a := (x, i)) (m := (1 : ZMod 2)) _,
        levelMap_single_apply (isSummable_hat _), one_mul, hil]
      rfl
    · rw [show hatPart hι (single (x, i) 1) = 0 from Finsupp.ext fun p =>
        single_eq_of_ne fun e => hx ⟨p.1, (congrArg Prod.fst e : _)⟩, map_zero, Finsupp.zero_apply]
      by_contra h
      exact hx (hc x y h)

variable {G G₀ G₁ X₂ XQ X : Type*} [Finite G₀] [Finite G₁] [Finite X₂] [Finite XQ] [Finite X]
  {C : KnotComplex G} {m : ℕ} [NeZero m] {step : ℤ}

/-- **With many labels the class at `z` is seen.**  A twisted triangle and a square to the split
counts, and on more labels than the surgery has generators, alone in their copies under the
second map, homotopies below `N` from the counts between the copies after the coefficients at `z`
to the second map: then these counts carry the class of the copy at `z` to no boundary. -/
theorem ne_boundary_of_card_lt {D : Set ℤ} (h0 : (0 : ℤ) ∈ D) {g : G₁ ⊕ XQ ≃ X₂}
    {c₁ : G₁ → G₁ → ℤ → ZMod 2} {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2}
    {f₁ : G₁ → X₂ → ℤ → ZMod 2} {f₂ : X₂ → XQ → ℤ → ZMod 2} {Hn : G₁ → XQ → ℤ → ZMod 2}
    {P : Type*} [LinearOrder P] {A : X₂ → P}
    (T : IsTwistedTriangle D g c₁ b₂ bQ f₁ f₂ Hn A)
    {b : X → X → ℤ → ZMod 2} {c₀ c₀' : G₀ → G₀ → ℤ → ZMod 2} {lab : X → ℤ}
    {ev eh : X → G₀ → ℤ → ZMod 2} {gm : X₂ → X → ℤ → ZMod 2}
    {km : XQ → G₀ × ZMod m → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2}
    (Sq : IsNaturalitySquare D b₂ bQ f₂ b (copiesCoeff c₀ m) (splitCoeff lab ev eh m step)
      gm km Hs)
    (hgm : IsHatBijective b₂ b gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ m) km)
    {gr : X → ℤ} (hbgr : IsGradedBy b gr) (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y)
    (e₀ : G₀ ≃ G) (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (hneg₀' : ∀ x y j, j < 0 → c₀' x y j = 0)
    (hc₀' : ∀ x y j, c₀' x y j = coeffCounts C.differential e₀
      (fun v => C.alexander v - C.alexander (e₀ x)) (e₀ x) y j)
    {N : ℕ} (hN0 : 0 < N) {kz : G₀ → G₀ → ℤ → ZMod 2} (hnegz : ∀ x y n, n < 0 → kz x y n = 0)
    (hkz : ∀ x y, ∀ n < (N : ℤ), convolve c₀' kz x y n = convolve kz c₀ x y n)
    (neh : ∀ x y j, j < 0 → eh x y j = 0) (S : Finset ℤ)
    (hS : Set.InjOn (fun t : ℤ => ((t + step : ℤ) : ZMod m)) S)
    (hev : ∀ t ∈ S, ∀ x y, (lab x : ZMod m) = ((t + step : ℤ) : ZMod m) → ev x y 0 = 0)
    (heh : ∀ t ∈ S, ∀ x y, ((lab x + step : ℤ) : ZMod m) = ((t + step : ℤ) : ZMod m) →
      eh x y 0 ≠ 0 → lab x = t)
    {Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (G →₀ FU)}
    {δ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)} {s : ℤ → ℤ}
    (hlev : ∀ t ∈ S, HasLevelLE (Ψ t) C.alexander (s t))
    (hδ : ∀ t ∈ S, ∀ (x y : {x // lab x = t}) (j : ℕ),
      b x y j = (δ t (single x 1) y).coeff (single 0 j))
    (hfd : ∀ t ∈ S, Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t)
    (hnull : ∀ t ∈ S, ∃ K : {x // lab x = t} → G₀ → ℤ → ZMod 2,
      (∀ x y n, n < 0 → K x y n = 0) ∧ ∀ x y, ∀ n < (N : ℤ),
        convolve (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) kz x y n + eh x y n =
          convolve (fun x y : {x // lab x = t} => b x y) K x y n + convolve K c₀ x y n)
    {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl')
    (hcard : Nat.card G₁ < S.card) :
    ∀ v, levelDifferential c₀ plusLevels v ≠ copyMap C e₀ kz
      ((copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl') := by
  classical
  intro v hv
  set Φc := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦc
  obtain ⟨φ, hφc, hφd, hφ⟩ := hcl.exists_functional
  obtain ⟨z, hz⟩ := exists_inclusion_of_lowerLevel_eq_zero (v := Φc.symm cl) (Φc.injective
    ((copyModel_lowerLevel e₀ _).trans
      (((congrArg _ (Φc.apply_symm_apply cl)).trans hcl.U_eq).trans (map_zero Φc).symm)))
  set incl := levelShift (ZMod 2) G₀ 0 Flavour.hat.levels Flavour.plus.levels
  replace hz : incl z = Φc.symm cl := hz
  have hincl : ∀ u, incl (levelMap c₀ Flavour.hat.levels u) =
      levelMap c₀ Flavour.plus.levels (incl u) := fun u => (levelMap_inclusion hneg₀ u).symm
  set ψ := φ ∘ₗ Φc.toLinearMap ∘ₗ incl
  have hψd : ∀ u, ψ (levelMap c₀ Flavour.hat.levels u) = 0 := fun u => by
    change φ (Φc (incl (levelMap c₀ Flavour.hat.levels u))) = 0
    rw [hincl]
    exact (congrArg φ (copyModel_levelDifferential e₀ hneg₀ hc₀ (incl u))).trans (hφd _)
  have hzd : levelMap c₀ Flavour.hat.levels z = 0 := by
    refine injective_inclusion (((hincl z).trans (Φc.injective
      (Eq.trans ?_ (map_zero Φc).symm))).trans (map_zero incl).symm)
    exact (copyModel_levelDifferential e₀ hneg₀ hc₀ _).trans
      ((congrArg _ ((congrArg Φc hz).trans (Φc.apply_symm_apply cl))).trans hcl.d_eq)
  have hψz : ψ z = 1 := ((congrArg φ ((congrArg Φc hz).trans (Φc.apply_symm_apply cl)))).trans hφc
  refine absurd (card_le_card_of_copies h0 T Sq hgm hkm ψ hψd hzd hψz
    (S.image fun t : ℤ => ((t + step : ℤ) : ZMod m)) fun u hu r hr => ?_) ?_
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    set r : ZMod m := ((t + step : ℤ) : ZMod m)
    have hι : Function.Injective (Subtype.val : {x // lab x = t} → X) := Subtype.val_injective
    have hκ : Function.Injective fun y : G₀ => (y, r) := fun _ _ h => congrArg Prod.fst h
    have hsplit : ∀ x y, splitCoeff lab ev eh m step x (y, r) 0 =
        if lab x = t then eh x y 0 else 0 := by
      intro x y
      simp only [splitCoeff]
      rw [show (if r = ((lab x : ℤ) : ZMod m) then ev x y 0 else 0) = 0 by
        split_ifs with h
        exacts [hev t ht x y h.symm, rfl], zero_add]
      by_cases hx : lab x = t
      · rw [if_pos hx, if_pos (by rw [hx])]
      · rw [if_neg hx]
        split_ifs with h
        · by_contra hne
          exact hx (heh t ht x y h.symm hne)
        · rfl
    have hu' : levelMap (fun x y : {x // lab x = t} => b x y) Flavour.hat.levels
        (hatPart hι u) = 0 := by
      refine (hatPart_levelMap hι hι (fun x y h => ⟨⟨x, (hb _ _ _ h).trans y.2⟩, rfl⟩) u).symm.trans
        ?_
      rw [hu, map_zero]
    have hpart : copyPart Flavour.hat.levels r
        (levelMap (splitCoeff lab ev eh m step) Flavour.hat.levels u) =
          levelMap (fun x : {x // lab x = t} => eh x) Flavour.hat.levels (hatPart hι u) := by
      refine (hatPart_levelMap hι hκ (fun x y h => ?_) u).trans (LinearMap.congr_fun
        (levelMap_congr (D := ({0} : Set ℤ)) (sub_mem_of_hat rfl) fun x y n hn => ?_) _)
      · rw [hsplit] at h
        split_ifs at h with hx
        exacts [⟨⟨x, hx⟩, rfl⟩, absurd rfl h]
      · obtain rfl : n = 0 := hn
        exact (hsplit x y).trans (if_pos x.2)
    obtain ⟨K, nK, hK⟩ := hnull t ht
    have hgr : IsGradedBy (fun x y : {x // lab x = t} => b x y) fun x => gr x.1 :=
      ⟨fun x y j => hbgr.eq_zero_of_neg x.1 y.1 j, fun x y j => hbgr.degree_eq x.1 y.1 j⟩
    rw [hpart]
    exact functional_eq_zero_of_boundary (fh := fun x : {x // lab x = t} => eh x) hneg₀ hc₀
      hneg₀' hc₀' hgr (hδ t ht) (hlev t ht) (hfd t ht) hnegz nK (fun x y n => neh x.1 y n) hN0 hkz
      hK hφd hφ hcl' ⟨v, hv⟩ hu'
  · rw [Finset.card_image_of_injOn hS]
    omega

end KnotFloer.SurgeryFormula

end
