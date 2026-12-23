/-
The descent along the seam: ranks from the moves backwards and the induction over the steps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SeamBijective

/-!
# The descent along the seam

A chain map that keeps the labels and reflects boundaries does so on each class, so the homology
of a class of its source has at most the rank of that of its target.  For the map of a move
backwards this is the inequality of ranks of one step of the seam, and the steps from a profile
with bijective hook reach the seam.

## Main results

* `KnotFloer.SurgeryFormula.finrank_constantPart_le_of_reflects`: the ranks of a class.
* `KnotFloer.SurgeryFormula.MiddleMoveInputs.bijective_homologyMap_hookPart_of_reflects`: one
  step, the ranks from the move backwards.
* `KnotFloer.SurgeryFormula.bijective_homologyMap_hookPart_of_descent`: the induction.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Set HeegaardFloer HeegaardFloer.CurveFamily KnotFloer FloerAnalysis
  FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.FlavourLevels
open Finsupp hiding weight
open FloerAnalysis.Degeneration (Gen exponent)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

section Ranks

variable {X Y : Type*} {L : Type*} {lab : X → L} {lab' : Y → L} {l : L}
  {F : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)}
  {φ : ({x // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2]
    ({y // lab' y ∈ ({l} : Set L)} →₀ ZMod 2)}

/-- A map that keeps the labels commutes with the inclusion of a class. -/
private theorem apply_mapDomain (hlab : ∀ x y, F (single x 1) y ≠ 0 → lab' y = lab x)
    (hφ : ∀ x y, φ (single x 1) y = F (single x.1 1) y.1)
    (u : {x // lab x ∈ ({l} : Set L)} →₀ ZMod 2) :
    F (mapDomain Subtype.val u) = mapDomain Subtype.val (φ u) := by
  refine LinearMap.congr_fun (f := F ∘ₗ lmapDomain (ZMod 2) (ZMod 2)
      (Subtype.val : {x // lab x ∈ ({l} : Set L)} → X))
    (g := lmapDomain (ZMod 2) (ZMod 2) (Subtype.val : {y // lab' y ∈ ({l} : Set L)} → Y) ∘ₗ φ)
    (lhom_ext_one fun x => Finsupp.ext fun y => ?_) u
  simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  by_cases hy : lab' y ∈ ({l} : Set L)
  · exact (hφ x ⟨y, hy⟩).symm.trans
      (mapDomain_apply Subtype.val_injective (φ (single x 1)) ⟨y, hy⟩).symm
  · rw [mapDomain_of_notMem_range _ _ fun ⟨v, hv⟩ => hy (hv ▸ v.2)]
    by_contra hne
    exact hy ((hlab _ _ hne).trans x.2)

/-- A map that keeps the labels commutes with the projection to a class. -/
private theorem comapDomain_apply_eq (hlab : ∀ x y, F (single x 1) y ≠ 0 → lab' y = lab x)
    (hφ : ∀ x y, φ (single x 1) y = F (single x.1 1) y.1) (v : X →₀ ZMod 2) :
    lcomapDomain (R := ZMod 2) Subtype.val Subtype.val_injective (F v) =
      φ (lcomapDomain (R := ZMod 2) Subtype.val Subtype.val_injective v) := by
  classical
  refine LinearMap.congr_fun
    (f := lcomapDomain (R := ZMod 2) (Subtype.val : {y // lab' y ∈ ({l} : Set L)} → Y)
      Subtype.val_injective ∘ₗ F)
    (g := φ ∘ₗ lcomapDomain (R := ZMod 2) (Subtype.val : {x // lab x ∈ ({l} : Set L)} → X)
      Subtype.val_injective)
    (lhom_ext_one fun x => Finsupp.ext fun y => ?_) v
  simp only [LinearMap.comp_apply]
  by_cases hx : lab x ∈ ({l} : Set L)
  · rw [show lcomapDomain (R := ZMod 2) Subtype.val Subtype.val_injective (single x (1 : ZMod 2)) =
        single ⟨x, hx⟩ 1 from comapDomain_single Subtype.val ⟨x, hx⟩ 1 _, hφ]
    rfl
  · rw [show lcomapDomain (R := ZMod 2) Subtype.val Subtype.val_injective (single x (1 : ZMod 2)) =
      0 from
        Finsupp.ext fun z : {x // lab x ∈ ({l} : Set L)} =>
          show single x (1 : ZMod 2) z.1 = 0 from single_eq_of_ne fun e : z.1 = x => hx (e ▸ z.2),
      map_zero, Finsupp.zero_apply]
    show F (single x 1) y.1 = 0
    by_contra hne
    exact hx ((hlab _ _ hne).symm.trans y.2)

end Ranks

section Counts

variable {X Y L : Type*} [Finite X] [Finite Y] {c : X → X → ℤ → ZMod 2}
  {c' : Y → Y → ℤ → ZMod 2} {g : X → Y → ℤ → ZMod 2} {lab : X → L} {lab' : Y → L} {l : L}

/-- The map of the counts at multiplicity zero. -/
private def zeroMap {X Y : Type*} [Finite Y] (g : X → Y → ℤ → ZMod 2) :
    (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun x => equivFunOnFinite.symm fun y => g x y 0

private theorem zeroMap_single {X Y : Type*} [Finite Y] (g : X → Y → ℤ → ZMod 2) (x : X) (y : Y) :
    zeroMap g (single x 1) y = g x y 0 := by
  rw [zeroMap, linearCombination_single, one_smul, equivFunOnFinite_symm_apply_apply]

/-- **The ranks of a class.**  If counts commute with two differentials on the hat levels and
reflect boundaries there, and all three keep the labels at multiplicity zero, the homology of a
class of the source has at most the rank of that of the class in the target. -/
theorem finrank_constantPart_le_of_reflects (nc : ∀ x y n, n < 0 → c x y n = 0)
    (nc' : ∀ x y n, n < 0 → c' x y n = 0) (ng : ∀ x y n, n < 0 → g x y n = 0)
    (hcomm : levelMap g Flavour.hat.levels ∘ₗ levelMap c Flavour.hat.levels =
      levelMap c' Flavour.hat.levels ∘ₗ levelMap g Flavour.hat.levels)
    (hrefl : ∀ v, levelMap c Flavour.hat.levels v = 0 →
      levelMap g Flavour.hat.levels v ∈ LinearMap.range (levelMap c' Flavour.hat.levels) →
        v ∈ LinearMap.range (levelMap c Flavour.hat.levels))
    (hc : ∀ x y, c x y 0 ≠ 0 → lab y = lab x) (hc' : ∀ x y, c' x y 0 ≠ 0 → lab' y = lab' x)
    (hg : ∀ x y, g x y 0 ≠ 0 → lab' y = lab x)
    {δU : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({x // lab x ∈ ({l} : Set L)} →₀ FU)}
    {δV : ({y // lab' y ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({y // lab' y ∈ ({l} : Set L)} →₀ FU)}
    (hδU : ∀ x y, (δU (single x 1) y).coeff (single 0 0) = c x.1 y.1 0)
    (hδV : ∀ x y, (δV (single x 1) y).coeff (single 0 0) = c' x.1 y.1 0) :
    Module.finrank (ZMod 2) (differentialHomology (constantPart δU)) ≤
      Module.finrank (ZMod 2) (differentialHomology (constantPart δV)) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let E : ({x // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2]
      ({y // lab' y ∈ ({l} : Set L)} →₀ ZMod 2) :=
    zeroMap fun (x : {x // lab x ∈ ({l} : Set L)}) (y : {y // lab' y ∈ ({l} : Set L)}) => g x.1 y.1
  have hU : ∀ x y, constantPart δU (single x 1) y = zeroMap c (single x.1 1) y.1 := fun x y => by
    rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply, mapRange_apply,
      zeroMap_single, ← hδU, single_zero]
    rfl
  have hV : ∀ x y, constantPart δV (single x 1) y = zeroMap c' (single x.1 1) y.1 := fun x y => by
    rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply, mapRange_apply,
      zeroMap_single, ← hδV, single_zero]
    rfl
  have hE : ∀ x y, E (single x 1) y = zeroMap g (single x.1 1) y.1 := fun x y => by
    rw [zeroMap_single, zeroMap_single]
  have kc : ∀ x y, zeroMap c (single x 1) y ≠ 0 → lab y = lab x := fun x y h =>
    hc x y (zeroMap_single c x y ▸ h)
  have kc' : ∀ x y, zeroMap c' (single x 1) y ≠ 0 → lab' y = lab' x := fun x y h =>
    hc' x y (zeroMap_single c' x y ▸ h)
  have kg : ∀ x y, zeroMap g (single x 1) y ≠ 0 → lab' y = lab x := fun x y h =>
    hg x y (zeroMap_single g x y ▸ h)
  -- the hat levels
  set eX := hatLevelEquiv (ZMod 2) (Equiv.refl X)
  set eY := hatLevelEquiv (ZMod 2) (Equiv.refl Y)
  have ec : ∀ v, levelMap c Flavour.hat.levels (eX v) = eX (zeroMap c v) :=
    levelMap_hatLevelEquiv nc _ _ fun x y => zeroMap_single c x y
  have ec' : ∀ v, levelMap c' Flavour.hat.levels (eY v) = eY (zeroMap c' v) :=
    levelMap_hatLevelEquiv nc' _ _ fun x y => zeroMap_single c' x y
  have eg : ∀ v, levelMap g Flavour.hat.levels (eX v) = eY (zeroMap g v) :=
    levelMap_hatLevelEquiv ng _ _ fun x y => zeroMap_single g x y
  have comm : E ∘ₗ constantPart δU = constantPart δV ∘ₗ E := LinearMap.ext fun u => by
    refine mapDomain_injective Subtype.val_injective ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← apply_mapDomain kg hE,
      ← apply_mapDomain kc hU, ← apply_mapDomain kc' hV, ← apply_mapDomain kg hE]
    refine eY.injective ?_
    rw [← eg, ← ec, ← ec', ← eg]
    exact LinearMap.congr_fun hcomm _
  have inj : Injective (homologyMap E comm) := (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := homologyMk_surjective _ a
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
    obtain ⟨w, hw⟩ := ha
    obtain ⟨t, ht⟩ := hrefl (eX (mapDomain Subtype.val u))
      (by rw [ec, apply_mapDomain kc hU, LinearMap.mem_ker.1 hu, mapDomain_zero, map_zero])
      ⟨eY (mapDomain Subtype.val w), by
        rw [ec', eg, apply_mapDomain kc' hV, apply_mapDomain kg hE, hw]⟩
    obtain ⟨t, rfl⟩ := eX.surjective t
    rw [ec] at ht
    refine homologyMk_eq_zero_iff.2 ⟨lcomapDomain (R := ZMod 2) (Subtype.val :
      {x // lab x ∈ ({l} : Set L)} → X)
      Subtype.val_injective t, ?_⟩
    rw [← comapDomain_apply_eq kc hU, eX.injective ht]
    exact comapDomain_mapDomain _ Subtype.val_injective u
  have := finite_differentialHomology (constantPart δV)
  exact LinearMap.finrank_le_finrank_of_injective inj

end Counts

variable {N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {α δ δ' β : Fin d → Circle → S} {w z : S}
  {Jαδ Jδδ' Jδ'δ Jδ'β Jαδ' Jδβ Jαβ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K₁ K₂ K₃ K₄ Kr : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {κ κ' ι : Type*} [Fintype κ] [Fintype κ'] [DecidableEq ι] [Fintype ι]
  [Fintype (Gen α δ)] [Fintype (Gen δ δ')] [Fintype (Gen δ' β)] [Fintype (Gen α δ')]
  [Fintype (Gen δ β)] [Fintype (Gen α β)] [DecidableEq (Gen δ β)] [DecidableEq (Gen α β)]
  {θ : κ → Gen δ δ'} {θr : κ' → Gen δ' δ} {θ' : ι → Gen δ β} {θ'' : ι → Gen δ' β}
  {ℓ : ι → ZMod 0} {e : ι → Gen δ β → TwistedRing N 0}

omit [DecidableEq ι] [Fintype ι] [DecidableEq (Gen α β)] in
/-- **One step of the seam, the ranks from the move backwards.**  In the setting of the step, if
the map of a move from the new family back to the old one keeps the class and, as a translate
shows, reflects boundaries on the hat levels, the new class has no more homology. -/
theorem MiddleMoveInputs.bijective_homologyMap_hookPart_of_reflects
    (h : MiddleMoveInputs N 0 α δ δ' β ![w, w, z] Jαδ Jδδ' Jδ'β Jαδ' Jδβ Jαβ K₁ K₂ K₃ K₄ Jr
      θ θ' θ'' ℓ e)
    {k : ι} (hℓ : ℓ k = 0) (he : ∀ y, IsEffective (e k y)) {A : SymmetricProductSpace S d → ℤ}
    {s : ℤ} (hN : ∀ v : Gen α β, ((A v.1 - s).toNat : ℤ) < N)
    (hlevel : ∀ (v' v : Gen α β) (t : Degeneration.Disc α β Jαβ v' v) (r u : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) w t.1.1 r →
        IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 u → u - r = A v'.1 - A v.1)
    (hN0 : 0 < N) {C : KnotComplex (Gen α β)} (hA : ∀ v : Gen α β, C.alexander v = A v.1)
    (hC : ∀ v' v (j : ℕ), (C.differential (single v' 1) v).coeff (single 0 j) =
      DiscLevels.count α β w Jαβ v' v j)
    {L : Type*} {l : L} {lab : Gen α δ → L} {lab' : Gen α δ' → L}
    (hlab : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
      IsClassMultiplicity (range ∘ α) (range ∘ δ) w t.1.1 0 → lab y = lab x)
    (hlab' : ∀ x y (t : Degeneration.Disc α δ' Jαδ' x y),
      IsClassMultiplicity (range ∘ α) (range ∘ δ') w t.1.1 0 → lab' y = lab' x)
    (hmove : ∀ i x p (t : Triangle α δ δ' K₁ x (θ i) p),
      IsTriangleMultiplicity w t.1.1 0 → lab' p = lab x)
    (hback : TriangleEnds (baseValue N) α δ' δ ![w, w, z] Jαδ' Jδ'δ Jαδ Kr)
    (hmove' : ∀ i x p (t : Triangle α δ' δ Kr x (θr i) p),
      IsTriangleMultiplicity w t.1.1 0 → lab p = lab' x)
    (hrefl : levelMap (coefficientsAt (middleMoveMap N 0 α δ' δ ![w, w, z] Kr θr))
            Flavour.hat.levels ∘ₗ
          levelMap (coefficientsAt (middleDifferential N 0 α δ' ![w, w, z] Jαδ'))
            Flavour.hat.levels =
        levelMap (coefficientsAt (middleDifferential N 0 α δ ![w, w, z] Jαδ)) Flavour.hat.levels ∘ₗ
          levelMap (coefficientsAt (middleMoveMap N 0 α δ' δ ![w, w, z] Kr θr)) Flavour.hat.levels ∧
      ∀ v, levelMap (coefficientsAt (middleDifferential N 0 α δ' ![w, w, z] Jαδ'))
          Flavour.hat.levels v = 0 →
        levelMap (coefficientsAt (middleMoveMap N 0 α δ' δ ![w, w, z] Kr θr)) Flavour.hat.levels v ∈
          LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 α δ ![w, w, z] Jαδ))
            Flavour.hat.levels) →
        v ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 α δ' ![w, w, z] Jαδ'))
          Flavour.hat.levels))
    {δU : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({x // lab x ∈ ({l} : Set L)} →₀ FU)}
    {δV : ({x // lab' x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({x // lab' x ∈ ({l} : Set L)} →₀ FU)}
    (hδU : ∀ x y, (δU (single x 1) y).coeff (single 0 0) =
      DiscLevels.count α δ w Jαδ x.1 y.1 0)
    (hδV : ∀ x y, (δV (single x 1) y).coeff (single 0 0) =
      DiscLevels.count α δ' w Jαδ' x.1 y.1 0)
    {f : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU)}
    {f' : ({x // lab' x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU)}
    (hlev : HasLevelLE f C.alexander s) (hlev' : HasLevelLE f' C.alexander s)
    (hf : ∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ) (range ∘ β) K₄
          (LevelTriangles.selection (range ∘ α) (range ∘ δ) (range ∘ β) w z A s)
          x.1.1 (θ' k).1 v.1 //
        IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2))
    (hf' : ∀ x v (j : ℕ), (f' (single x 1) v).coeff (single 0 j) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ') (range ∘ β) K₂
          (LevelTriangles.selection (range ∘ α) (range ∘ δ') (range ∘ β) w z A s)
          x.1.1 (θ'' k).1 v.1 //
        IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2))
    (hfd : f ∘ₗ δU = C.differential ∘ₗ f) (hfd' : f' ∘ₗ δV = C.differential ∘ₗ f')
    (hb : Bijective (homologyMap (hookPart f C.alexander s) (hookPart_comm hlev hfd))) :
    Bijective (homologyMap (hookPart f' C.alexander s) (hookPart_comm hlev' hfd')) := by
  have hN0' : (0 : ℤ) < N := by exact_mod_cast hN0
  have hneg : ∀ {X Y : Type} (M : Matrix X Y (TwistedRing N 0)) x y n,
      n < 0 → coefficientsAt M x y n = 0 := fun M x y n hn => twistedCoeff_of_neg hn _ _
  -- the constant coefficients of the differentials count the discs avoiding `w`
  have discs : ∀ {δ₁ : Fin d → Circle → S} {J} [Finite (Gen α δ₁)] (hc : IsCurveFamily δ₁)
      (hx : Crosses α δ₁) (hoff : ∀ i, ![w, w, z] i ∈ offCurves (range ∘ α) (range ∘ δ₁))
      (hfin : ∀ x y,
        (support (discWeight (baseValue N) α δ₁ ![w, w, z] J (x := x) (y := y))).Finite)
      (hnn : ∀ x y (t : Degeneration.Disc α δ₁ J x y) i n,
        IsClassMultiplicity (range ∘ α) (range ∘ δ₁) (![w, w, z] i) t.1.1 n → 0 ≤ n)
      (hl : ∀ x y (t : Degeneration.Disc α δ₁ J x y),
        exponent α δ₁ ![w, w, z] t.1.1 1 = exponent α δ₁ ![w, w, z] t.1.1 2)
      {lab₁ : Gen α δ₁ → L} (hlab₁ : ∀ x y (t : Degeneration.Disc α δ₁ J x y),
        IsClassMultiplicity (range ∘ α) (range ∘ δ₁) w t.1.1 0 → lab₁ y = lab₁ x)
      (x y : Gen α δ₁),
      DiscLevels.count α δ₁ w J x y 0 =
          coefficientsAt (middleDifferential N 0 α δ₁ ![w, w, z] J) x y 0 ∧
        (coefficientsAt (middleDifferential N 0 α δ₁ ![w, w, z] J) x y 0 ≠ 0 →
          lab₁ y = lab₁ x) := by
    intro δ₁ J _ hc hx hoff hfin hnn hl lab₁ hlab₁ x y
    have e : coefficientsAt (middleDifferential N 0 α δ₁ ![w, w, z] J) x y 0 =
        DiscLevels.count α δ₁ w J x y 0 :=
      TwistedInputs.twistedCoeff_discSum h.family₀ hc hx hoff (hfin x y) (hnn x y)
        (fun t => by rw [hl x y t, sub_self]) hN0'
    refine ⟨e.symm, fun hne => by_contra fun hlab₂ => hne ?_⟩
    have : IsEmpty (DiscLevels.LevelDisc α δ₁ w J x y 0) :=
      ⟨fun t => hlab₂ (hlab₁ x y t.1 t.2)⟩
    rw [e, DiscLevels.levelCount_eq_natCard h.family₀ hc hx (show w ∈ _ from hoff 0) le_rfl
      inferInstance, Nat.card_of_isEmpty, Nat.cast_zero]
  have hold := discs h.family₁ h.crosses₀₁
    (fun i => mem_offCurves_of_notMem (fun j => (h.triangles₁.off i j).1)
      fun j => (h.triangles₁.off i j).2.1) h.triangles₁.finite_ab h.triangles₁.nonneg_ab h.label_old
    hlab
  have hnew := discs h.family₂ h.crosses₀₂
    (fun i => mem_offCurves_of_notMem (fun j => (h.triangles₂.off i j).1)
      fun j => (h.triangles₂.off i j).2.1) h.triangles₂.finite_ab h.triangles₂.nonneg_ab h.label_new
    hlab'
  refine h.bijective_homologyMap_hookPart hℓ he hN hlevel hN0 hA hC hlab hmove hδU hδV hlev hlev'
    hf hf' hfd hfd' hb ?_
  refine finrank_constantPart_le_of_reflects (hneg _) (hneg _) (hneg _) hrefl.1 hrefl.2
    (fun x y => (hnew x y).2) (fun x y => (hold x y).2) (fun x p hne => ?_)
    (fun x y => (hδV x y).trans (hnew x.1 y.1).1) fun x y => (hδU x y).trans (hold x.1 y.1).1
  obtain ⟨i, t, ht⟩ := exists_of_middleMoveMap hback hN0 hne
  exact hmove' i x p t ht

/-- **The descent.**  Along families with maps onto the hook, if each step passes bijectivity on
the homology of the hook down and the top has it, so has the seam. -/
theorem bijective_homologyMap_hookPart_of_descent {G L : Type*} {C : KnotComplex G} {s : ℤ}
    {X : ℕ → Type*} {lab : ∀ p, X p → L} {l : L}
    {δX : ∀ p, ({x // lab p x = l} →₀ FU) →ₗ[FU] ({x // lab p x = l} →₀ FU)}
    {f : ∀ p, ({x // lab p x = l} →₀ FU) →ₗ[FU] (G →₀ FU)} {P : ℕ}
    (hlev : ∀ p ≤ P, HasLevelLE (f p) C.alexander s)
    (hfd : ∀ p ≤ P, f p ∘ₗ δX p = C.differential ∘ₗ f p)
    (step : ∀ p (hp : p < P),
      Bijective (homologyMap (hookPart (f (p + 1)) C.alexander s)
        (hookPart_comm (hlev (p + 1) hp) (hfd (p + 1) hp))) →
      Bijective (homologyMap (hookPart (f p) C.alexander s)
        (hookPart_comm (hlev p hp.le) (hfd p hp.le))))
    (top : Bijective (homologyMap (hookPart (f P) C.alexander s)
      (hookPart_comm (hlev P le_rfl) (hfd P le_rfl)))) :
    Bijective (homologyMap (hookPart (f 0) C.alexander s)
      (hookPart_comm (hlev 0 P.zero_le) (hfd 0 P.zero_le))) :=
  Nat.decreasingInduction (motive := fun p hp => Bijective (homologyMap
      (hookPart (f p) C.alexander s) (hookPart_comm (hlev p hp) (hfd p hp))))
    (fun p hp ih => step p hp ih) top P.zero_le

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
