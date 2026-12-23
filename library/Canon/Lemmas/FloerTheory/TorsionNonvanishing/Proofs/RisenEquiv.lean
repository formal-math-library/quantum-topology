/-
The risen generators of a torsion part are a torsion part with one index less.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Part
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RiseIndex

/-!
# Risen generators and generators of one index less

Straightening the crossing on the rising piece of `j` carries indices of the winding of `A` to
indices of the winding of `A - j`.  When this matches the risen torsion generators with all torsion
generators and parts with parts, the risen generators of a torsion part with one of them are in
bijection with a torsion part of the winding of `A - j`, for any two translates.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.HasRisenLifts`: straightening matches generators and
  parts.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.exists_liftMap`: the map of the step.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.exists_risenEquiv`: the bijection.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- A member of a torsion part has torsion. -/
theorem isTorsionAt_of_mem_part {D : PointedDiagram} {x y : D.Generator} (hx : IsTorsionAt D x)
    (hy : y ∈ part D x) : IsTorsionAt D y := fun m hm => by
  obtain ⟨l, hl⟩ := hy
  have := hx _ ((hl.trans hm).trans hl.symm)
  omega

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h h' : Fin d → ℝ → ℝ}

/-- The rule of straightening the crossing on the rising piece of `j` matches the risen torsion
generators of the winding of `A` by `h` with the torsion generators of that of `A - j` by `h'`, and
parts with parts. -/
def HasRisenLifts (hw : F.IsWinding n h) (hw' : F.IsWinding n h') (hd : 0 < d) (A : Finset (Fin k))
    (j : Fin k) : Prop :=
  (∀ c' : F.GeneratorIndex (A.erase j) n,
      IsTorsionAt (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
          (hw'.z_notMem _)) (hw'.isSmallTranslate.generatorEquiv hd _ (hw'.isPreconnected _) F.z
            (hw'.z_notMem _) c') →
      ∃ c : F.GeneratorIndex A n, c'.1.1 = c.1.1 ∧ (∀ q ≠ F.idx j, c'.1.2 q = c.1.2 q) ∧
        (∃ s l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise s l ∧
          c'.1.2 (F.idx j) = Crossing.straight s) ∧
        IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
          (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c)) ∧
  (∀ (c : F.GeneratorIndex A n) (s : ℝ) (l : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise s l →
      IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c) →
      ∃ c' : F.GeneratorIndex (A.erase j) n, c'.1.1 = c.1.1 ∧
        (∀ q ≠ F.idx j, c'.1.2 q = c.1.2 q) ∧ c'.1.2 (F.idx j) = Crossing.straight s ∧
        IsTorsionAt (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
          (hw'.z_notMem _)) (hw'.isSmallTranslate.generatorEquiv hd _ (hw'.isPreconnected _) F.z
            (hw'.z_notMem _) c')) ∧
  (∀ (c c₁ : F.GeneratorIndex A n) (c' c₁' : F.GeneratorIndex (A.erase j) n)
      (s s₁ : ℝ) (l l₁ : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise s l → c'.1.1 = c.1.1 →
      (∀ q ≠ F.idx j, c'.1.2 q = c.1.2 q) → c'.1.2 (F.idx j) = Crossing.straight s →
      c₁.1.2 (F.idx j) = Crossing.wound j Piece.rise s₁ l₁ → c₁'.1.1 = c₁.1.1 →
      (∀ q ≠ F.idx j, c₁'.1.2 q = c₁.1.2 q) → c₁'.1.2 (F.idx j) = Crossing.straight s₁ →
      IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c) →
      IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c₁) →
      (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c₁ ∈
        part _ (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z
          (hw.z_notMem A) c) ↔
        hw'.isSmallTranslate.generatorEquiv hd _ (hw'.isPreconnected _) F.z (hw'.z_notMem _) c₁' ∈
          part _ (hw'.isSmallTranslate.generatorEquiv hd _ (hw'.isPreconnected _) F.z
            (hw'.z_notMem _) c'))) ∧
  (∀ (c c₁ : F.GeneratorIndex A n) (s : ℝ) (l l₁ : ℤ),
      c.1.1 = c₁.1.1 → (∀ q ≠ F.idx j, c.1.2 q = c₁.1.2 q) →
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise s l →
      c₁.1.2 (F.idx j) = Crossing.wound j Piece.rise s l₁ →
      IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c) →
      IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c₁) →
      l = l₁)

/-- **The map of the step**: the rule of straightening, read backwards, carries torsion generators
to risen torsion generators and different parts to different parts. -/
theorem IsWinding.exists_liftMap (hw : F.IsWinding n h) (hw' : F.IsWinding n h') (hd : 0 < d)
    (hj : j ∈ A) (hn : n ≠ 0)
    (hlifts : HasRisenLifts hw hw' hd A j) :
    ∃ f : (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
        (hw'.z_notMem _)).Generator →
      (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator,
      ∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧ F.IsRisenAt n h j (f x).1 ∧
        ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x := by
  classical
  obtain ⟨hlift, -, hparts, -⟩ := hlifts
  let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let D' := hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z (hw'.z_notMem _)
  let e : F.GeneratorIndex A n ≃ D.Generator :=
    hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let e' : F.GeneratorIndex (A.erase j) n ≃ D'.Generator :=
    hw'.isSmallTranslate.generatorEquiv hd _ (hw'.isPreconnected _) F.z (hw'.z_notMem _)
  have h0 : (0 : ℤ) ∈ Piece.rise.levels n := by
    simp only [Piece.levels, Piece.first, Piece.last, Finset.mem_Ico]
    omega
  choose c₀ _ _ using fun c' => F.exists_isRiseOf hj c' h0
  have hex : ∀ c', ∃ c : F.GeneratorIndex A n, IsTorsionAt D' (e' c') →
      c'.1.1 = c.1.1 ∧ (∀ q ≠ F.idx j, c'.1.2 q = c.1.2 q) ∧
        (∃ s l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise s l ∧
          c'.1.2 (F.idx j) = Crossing.straight s) ∧ IsTorsionAt D (e c) := fun c' => by
    by_cases ht : IsTorsionAt D' (e' c')
    · exact (hlift c' ht).imp fun _ h _ => h
    · exact ⟨c₀ c', fun h => absurd h ht⟩
  choose lift hspec using hex
  refine ⟨fun x => e (lift (e'.symm x)), fun x hx => ?_⟩
  have htor : ∀ x : D'.Generator, IsTorsionAt D' x → IsTorsionAt D' (e' (e'.symm x)) :=
    fun x hx => (e'.apply_symm_apply x).symm ▸ hx
  obtain ⟨hp, ho, ⟨s, l, hc, hc'⟩, ht⟩ := hspec _ (htor x hx)
  refine ⟨ht, (hw.isSmallTranslate.isRisenAt_iff_exists_isRiseOf hj _).2
    ⟨_, s, l, hp.symm, fun q hq => (ho q hq).symm, hc, hc'⟩, fun y hy hxy => ?_⟩
  obtain ⟨hp₁, ho₁, ⟨s₁, l₁, hc₁, hc₁'⟩, ht₁⟩ := hspec _ (htor y hy)
  have key : e' (e'.symm y) ∈ part D' (e' (e'.symm x)) :=
    (hparts _ _ _ _ s s₁ l l₁ hc hp ho hc' hc₁ hp₁ ho₁ hc₁' ht ht₁).1 hxy
  rwa [e'.apply_symm_apply, e'.apply_symm_apply] at key

open scoped Classical in
/-- **The bijection of the risen generators of a torsion part with a torsion part of one index
less**, from a rule of straightening that matches generators and parts. -/
theorem IsWinding.exists_risenEquiv (hw : F.IsWinding n h) (hw' : F.IsWinding n h') (hd : 0 < d)
    (hj : j ∈ A) {x : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
      (hw.z_notMem A)).Generator}
    (hx : IsTorsionAt _ x) (hrisen : ∃ y ∈ part _ x, F.IsRisenAt n h j y.1)
    (hlifts : HasRisenLifts hw hw' hd A j) :
    let G : Set (Gen F.lower (F.family A n h)) :=
      part (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) x
    ∃ g' : (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
        (hw'.z_notMem _)).Generator,
      IsTorsionAt _ g' ∧
      let G' : Set (Gen F.lower (F.family (A.erase j) n h')) :=
        part (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
          (hw'.z_notMem _)) g'
      ∃ r : {y : G // F.IsRisenAt n h j y.1.1} ≃ G', ∀ y, ∃ (c : F.GeneratorIndex A n) (s : ℝ)
        (l : ℤ), c.1.2 (F.idx j) = Crossing.wound j Piece.rise s l ∧
          y.1.1.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) ∧
          (r y).1.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint (A.erase j) n h' q
            (if q = F.idx j then Crossing.straight s else c.1.2 q)) := by
  intro G
  obtain ⟨hlift, hstraight, hparts, hunique⟩ := hlifts
  let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let D' := hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z (hw'.z_notMem _)
  let e : F.GeneratorIndex A n ≃ D.Generator :=
    hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let e' : F.GeneratorIndex (A.erase j) n ≃ D'.Generator :=
    hw'.isSmallTranslate.generatorEquiv hd _ (hw'.isPreconnected _) F.z (hw'.z_notMem _)
  have hext : ∀ {B : Finset (Fin k)} (c c₁ : F.GeneratorIndex B n), c.1.1 = c₁.1.1 →
      (∀ q ≠ F.idx j, c.1.2 q = c₁.1.2 q) → c.1.2 (F.idx j) = c₁.1.2 (F.idx j) → c = c₁ :=
    fun c c₁ h₁ h₂ h₃ => Subtype.ext (Prod.ext h₁ (funext fun q => by
      rcases eq_or_ne q (F.idx j) with rfl | hq
      exacts [h₃, h₂ q hq]))
  have htor : ∀ y ∈ part D x, IsTorsionAt D y := fun y hy => isTorsionAt_of_mem_part hx hy
  -- the indices of the risen members
  have hidx : ∀ y : {y : G // F.IsRisenAt n h j y.1.1}, ∃ s l,
      (e.symm y.1.1).1.2 (F.idx j) = Crossing.wound j Piece.rise s l := fun y => by
    obtain ⟨-, s, l, -, -, hsl, -⟩ :=
      (hw.isSmallTranslate.isRisenAt_iff_exists_isRiseOf hj (e.symm y.1.1)).1 (by
        have := y.2
        rwa [← e.apply_symm_apply y.1.1] at this)
    exact ⟨s, l, hsl⟩
  choose sr lr hsr using hidx
  have hey : ∀ y : {y : G // F.IsRisenAt n h j y.1.1}, e (e.symm y.1.1) = y.1.1 := fun y =>
    e.apply_symm_apply _
  have hcy : ∀ y : {y : G // F.IsRisenAt n h j y.1.1}, IsTorsionAt D (e (e.symm y.1.1)) :=
    fun y => by rw [hey y]; exact htor _ y.1.2
  choose c' hperm hoff hj' htor' using fun y => hstraight _ _ _ (hsr y) (hcy y)
  obtain ⟨y₀, hy₀, hy₀r⟩ := hrisen
  let o : {y : G // F.IsRisenAt n h j y.1.1} := ⟨⟨y₀, hy₀⟩, hy₀r⟩
  refine ⟨e' (c' o), htor' o, ?_⟩
  intro G'
  have hpy : ∀ y : {y : G // F.IsRisenAt n h j y.1.1},
      e (e.symm y.1.1) ∈ part D (e (e.symm o.1.1)) := fun y => by
    rw [hey y, hey o]
    obtain ⟨a, ha⟩ := o.1.2
    obtain ⟨b, hb⟩ := y.1.2
    exact ⟨-a + b, ha.symm.trans hb⟩
  have hmem : ∀ y, e' (c' y) ∈ part D' (e' (c' o)) := fun y =>
    (hparts _ _ _ _ _ _ _ _ (hsr o) (hperm o) (hoff o) (hj' o) (hsr y) (hperm y) (hoff y) (hj' y)
      (hcy o) (hcy y)).1 (hpy y)
  have hbij : Bijective fun y => (⟨e' (c' y), hmem y⟩ : G') := by
    refine ⟨fun y y₁ he => ?_, fun g => ?_⟩
    · have hc : c' y = c' y₁ := e'.injective (congrArg Subtype.val he)
      have h₁ : (e.symm y.1.1).1.1 = (e.symm y₁.1.1).1.1 := by rw [← hperm, ← hperm, hc]
      have h₂ : ∀ q ≠ F.idx j, (e.symm y.1.1).1.2 q = (e.symm y₁.1.1).1.2 q := fun q hq => by
        rw [← hoff y q hq, ← hoff y₁ q hq, hc]
      have hs : sr y = sr y₁ := by
        have := (hj' y).symm.trans ((congrArg (fun c => c.1.2 (F.idx j)) hc).trans (hj' y₁))
        simpa using this
      have hl := hunique _ _ _ _ _ h₁ h₂ (hsr y) (hs ▸ hsr y₁) (hcy y) (hcy y₁)
      exact Subtype.ext (Subtype.ext (e.symm.injective (hext _ _ h₁ h₂
        (by rw [hsr y, hsr y₁, hs, hl]))))
    · have heg : e' (e'.symm g.1) = g.1 := e'.apply_symm_apply _
      have hgt : IsTorsionAt D' (e' (e'.symm g.1)) := by
        rw [heg]
        exact isTorsionAt_of_mem_part (htor' o) g.2
      obtain ⟨c, hp, ho, ⟨s, l, hcs, hgs⟩, hct⟩ := hlift _ hgt
      have hg' : e' (e'.symm g.1) ∈ part D' (e' (c' o)) := by
        rw [heg]
        exact g.2
      have hin := (hparts _ _ _ _ _ _ _ _ (hsr o) (hperm o) (hoff o) (hj' o) hcs hp ho hgs
        (hcy o) hct).2 hg'
      rw [hey o] at hin
      have hcx : e c ∈ part D x := by
        obtain ⟨a, ha⟩ := o.1.2
        obtain ⟨b, hb⟩ := hin
        exact ⟨a + b, ha.trans hb⟩
      let y : {y : G // F.IsRisenAt n h j y.1.1} :=
        ⟨⟨e c, hcx⟩, (hw.isSmallTranslate.isRisenAt_iff_exists_isRiseOf hj c).2
          ⟨_, s, l, hp.symm, fun q hq => (ho q hq).symm, hcs, hgs⟩⟩
      have hyc : e.symm y.1.1 = c := e.symm_apply_apply c
      refine ⟨y, Subtype.ext (e'.symm.injective ?_)⟩
      show e'.symm (e' (c' y)) = e'.symm g.1
      rw [e'.symm_apply_apply]
      refine hext _ _ (by rw [hperm, hyc, hp]) (fun q hq => by rw [hoff y q hq, hyc, ho q hq]) ?_
      have := hyc ▸ hsr y
      have hs : s = sr y := ((by simpa using hcs.symm.trans this : s = sr y ∧ l = lr y)).1
      rw [hj', hgs, hs]
  refine ⟨Equiv.ofBijective _ hbij, fun y => ⟨e.symm y.1.1, sr y, lr y, hsr y,
    congrArg Subtype.val (hey y).symm, ?_⟩⟩
  refine congrArg SymmetricProductSpace.mk (funext fun q => ?_)
  rcases eq_or_ne q (F.idx j) with rfl | hq
  · rw [if_pos rfl, hj']
  · rw [if_neg hq, hoff y q hq]

end WindFrame

end FloerTheory.TorsionNonvanishing

end
