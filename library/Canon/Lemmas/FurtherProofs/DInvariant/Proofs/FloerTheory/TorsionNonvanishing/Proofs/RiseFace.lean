import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RiseSpiral
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.ClassBounds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RiseTransfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenFace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenLifts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.ThetaPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TorsionParts

/-!
# The risen face

With the first `s + 1` circles wound many times, a small sine takes the last index out.  At paths
near the complex structure the triangle map at the distinguished point is zero off the risen
generators of a torsion part and invertible on them, so the two twisted classes of the winding of
`s` circles are two classes of the risen face (Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_steps`: the steps of
  the induction.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_riseFace`: the risen
  face. -/

open scoped Manifold ContDiff Topology Real ENNReal

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k s : ℕ}

omit [Nonempty X] in
/-- **The steps of the induction**: for many turns torsion generators with one index less, at a
translate as flat as wanted, go to risen torsion generators, different parts to different parts. -/
theorem exists_steps (F : WindFrame X d k) (hd : 0 < d) :
    ∀ t < k, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ δ' : ℝ, 0 < δ' → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∃ h', IsFlatTranslate δ' h' ∧ ∃ (hw' : F.IsWinding (-(N : ℤ)) h')
          (f : (hw'.isSmallTranslate.diagram hd (firstIndices k t)
              (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
            (hw.isSmallTranslate.diagram hd (firstIndices k (t + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
          ∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
            ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x := by
  intro t ht
  have := F.isOfType.t2Space
  obtain ⟨N₀, hlifts⟩ := F.exists_risenLifts hd
  refine ⟨N₀ + 1, fun N hN δ' hδ' => ?_⟩
  obtain ⟨δ₁, hδ₁, hlifts⟩ := hlifts N (by omega)
  obtain ⟨δw, hδw, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  set δ₂ := min δ' δw with hδ₂
  have hδ₂0 : 0 < δ₂ := lt_min hδ' hδw
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂0), fun h hf hw => ?_⟩
  set j : Fin k := ⟨t, ht⟩
  have hj : j ∈ firstIndices k (t + 1) := mem_firstIndices.2 (Nat.lt_succ_self t)
  obtain ⟨ψ, hψ⟩ := hw.isSmallTranslate.exists_phase (firstIndices k (t + 1))
  obtain ⟨η, ⟨-, hflat⟩, hη⟩ := ((eventually_isThetaShift (δ := δ₂) (δ' := δ₂ / 2)
    (fun g hg => hwind g (hg.mono (min_le_right _ _))) (half_lt_self hδ₂0)
    (hf.mono (min_le_right _ _)) hj hψ).and
    (hlifts h (hf.mono (min_le_left _ _)) hw _ j hj ψ hψ)).exists
  refine ⟨_, hflat.mono (min_le_left _ _), hwind _ (hflat.mono (min_le_right _ _)), ?_⟩
  obtain ⟨f, hf'⟩ := hw.exists_liftMap (hwind _ (hflat.mono (min_le_right _ _))) hd hj (by omega)
    (hη (hwind _ (hflat.mono (min_le_right _ _))))
  suffices key : ∀ A', A' = (firstIndices k (t + 1)).erase j →
      ∃ f : ((hwind _ (hflat.mono (min_le_right _ _))).isSmallTranslate.diagram hd A'
          ((hwind _ (hflat.mono (min_le_right _ _))).isPreconnected _) F.z
          ((hwind _ (hflat.mono (min_le_right _ _))).z_notMem _)).Generator →
        (hw.isSmallTranslate.diagram hd (firstIndices k (t + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator,
        ∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
          ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x from
    key _ (firstIndices_succ_erase ht).symm
  rintro A' rfl
  exact ⟨f, fun x hx => ⟨(hf' x hx).1, (hf' x hx).2.2⟩⟩

/-- **The face at a small amplitude**: where straightening matches the generators, every risen
piece of a torsion part near the complex structure has two classes if the winding with one index
less has. -/
theorem IsWinding.eventually_nearFace {A : Finset (Fin k)} {j : Fin k} {n : ℤ}
    {h : Fin d → ℝ → ℝ} {F : WindFrame X d k} (hw : F.IsWinding n h) (hd : 0 < d) (hj : j ∈ A)
    {ψ : ℝ} (hψ : ∀ q, ∀ m : ℤ, F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower)
    {B : ℕ} {C l : ℤ} (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n) (hlC : C + 3 * F.tipBound j B < l)
    (hBn : (B : ℤ) + 5 ≤ -n)
    (hneg : ∀ t ∈ Icc Piece.rise.lo Piece.rise.hi, |turns n t| ≤ -n - 1 →
      deriv (F.windAngle n h j) t < 0)
    (hbound : ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
        (hw.z_notMem A)) x →
      (∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
        ∀ t ∈ outerHeights, ∀ i, v i = F.dual j (F.windAngle n h j t, t) → |turns n t| ≤ B) ∧
      ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
        (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
          (hw.z_notMem A)).HasDegreeDifference y z m → |m| ≤ C)
    {h₀ : Fin d → ℝ → ℝ} {hw₀ : F.IsWinding n h₀} (hlifts₀ : HasRisenLifts hw hw₀ hd A j)
    (hk : s ≤ k) (hsA : ∀ i : Fin s, Fin.castLE hk i ∈ A) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), F.IsThetaShift A j n h η ψ → 0 < η →
      (∀ q r, |h q r| + 2 * |η| < 1) →
      ∀ hw' : F.IsWinding n (F.shiftHeights j h η ψ), HasRisenLifts hw hw' hd A j →
      (∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
          (hw.z_notMem A)) x → ∃ y ∈ part _ x, F.IsRisenAt n h j y.1) →
      (∀ Δ' : AnalyticData (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
        (hw'.z_notMem _)),
        HoldsNearComplexStructure Δ' fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
        ∀ g, IsTorsionAt (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
            (hw'.z_notMem _)) g →
          let G' : Set (Gen F.lower (F.family (A.erase j) n (F.shiftHeights j h η ψ))) :=
            part (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
              (hw'.z_notMem _)) g
          ∀ [Fintype G'], HasTwoClasses (twistedMatrix (S := X) F.lower
            (F.family (A.erase j) n (F.shiftHeights j h η ψ)) (F.twistPoints hk) J (turnUnits s)
              G')) →
      ∀ Δ : AnalyticData (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
        (hw.z_notMem A)),
      HoldsNearComplexStructure Δ fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
        ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
            (hw.z_notMem A)) x →
          let G : Set (Gen F.lower (F.family A n h)) :=
            part (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) x
          ∀ [Fintype G] [DecidablePred fun y : G => F.IsRisenAt n h j y.1.1],
            HasTwoClasses ((twistedMatrix (S := X) F.lower (F.family A n h) (F.twistPoints hk) J
              (turnUnits s) G).submatrix
              (Subtype.val : {y : G // F.IsRisenAt n h j y.1.1} → G) Subtype.val) := by
  have := F.isOfType.t2Space
  have := F.isOfType.compactSpace
  have hh := hw.isSmallTranslate
  let D := hh.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let e : F.GeneratorIndex A n ≃ D.Generator :=
    hh.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  have : Finite D.Generator :=
    (finite_generators F.isCurveFamily_lower (hh.isCurveFamily A)
      (hh.crosses_lower_family A)).to_subtype
  have : Finite (F.GeneratorIndex A n) := Finite.of_equiv _ e.symm
  have hn : n ≠ 0 := by omega
  obtain ⟨-, -, -, hU⟩ := hlifts₀
  have hlev : ∀ (c : F.GeneratorIndex A n) (y : ℝ) (i : ℤ), IsTorsionAt D (e c) →
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i →
      |turns n (F.crossingHeight n h j Piece.rise y i)| ≤ B := fun c y i hct hci =>
    hh.abs_turns_crossingHeight_le c hci ((hbound (e c) hct).1 (e c) ((mem_part_iff rfl).2
      ⟨(WhitneyPath.classEquiv (e c).2 (e c).2).symm (Path.Homotopic.Quotient.refl _)⟩))
  have hmono : ∀ (c : F.GeneratorIndex A n) (y : ℝ) (i : ℤ), IsTorsionAt D (e c) →
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i →
      ∀ u ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise y i),
        deriv (F.windAngle n h j) u < 0 := by
    intro c y i hct hci u hu
    have hmem := hci ▸ c.2 (F.idx j)
    exact hh.deriv_neg_of_mem_uIcc_crossingHeight hneg hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
      (by linarith [hh.abs_level_le hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2 (hlev c y i hct hci)]) hu
  let κ := {c : F.GeneratorIndex A n //
    IsTorsionAt D (e c) ∧ ∃ y i, c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i}
  choose ky ki hki using fun c : κ => c.2.2
  filter_upwards [eventually_all.2 fun x : {x : D.Generator // IsTorsionAt D x} =>
      hw.eventually_risenFace hn hd hj hψ x.2
        (fun c y i hci hc => hmono c y i (isTorsionAt_of_mem_part x.2 hc) hci)
        (fun c c₁ y i i₁ hci hci₁ hc hc₁ hperm hoff => hU c c₁ y i i₁ hperm hoff hci hci₁
          (isTorsionAt_of_mem_part x.2 hc) (isTorsionAt_of_mem_part x.2 hc₁)),
    eventually_all.2 fun c : κ => hw.eventually_spiralTips hd hj hψ c.1 (hki c)
      (hlev _ _ _ c.2.1 (hki c)) (hmono _ _ _ c.2.1 (hki c)) (l := l) (by omega) hln]
    with η hface hspiral hsh hη hb hw' hlifts hrisen hprev Δ P hP O hO
  have hT : (hsh.triple hd (hw.isPreconnected A) (hw'.isPreconnected (A.erase j))).IsAdmissible :=
    hsh.isAdmissible hη hw hw' hn fun q r => (hb q r).le
  let T := hsh.triple hd (hw.isPreconnected A) (hw'.isPreconnected (A.erase j))
  let θ : Gen (F.family A n h) (F.family (A.erase j) n (F.shiftHeights j h η ψ)) :=
    ⟨_, hsh.thetaPoint_mem⟩
  choose Ds hDodd hdet using fun x hx => hface ⟨x, hx⟩ hsh (hw.isPreconnected A)
    (hw'.isPreconnected _) hT ⟨θ.1, θ.2⟩ rfl
  let ι := Σ x : {x : D.Generator // IsTorsionAt D x},
    {c : F.GeneratorIndex A n // e c ∈ part D x.1 ∧
      ∃ y i, c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i}
  choose ay ai hay using fun a : ι => a.2.2.2
  let gv : ι → SymmetricProductSpace T.Surface T.d := fun a =>
    SymmetricProductSpace.mk fun p : Fin d =>
      F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) p
        (if p = F.idx j then Crossing.straight (ay a) else a.2.1.1.2 p)
  have hodd₀ : ∀ (Δm : MultiAnalyticData T) (a : ι), Surgery.HasOddCountAt (M := T) Δm 0 1 2
      (e a.2.1).1 θ.1 (gv a) (Ds a.1.1 a.1.2 a.2.1) := fun Δm a => by
    obtain ⟨c', hperm, hoff, hst, -⟩ := hlifts.2.1 a.2.1 (ay a) (ai a) (hay a)
      (isTorsionAt_of_mem_part a.1.2 a.2.2.1)
    have hv : (hw'.isSmallTranslate.generatorEquiv hd (A.erase j) (hw'.isPreconnected _) F.z
        (hw'.z_notMem _) c').1 = gv a := by
      refine congrArg SymmetricProductSpace.mk (funext fun p => ?_)
      rcases eq_or_ne p (F.idx j) with rfl | hp
      · rw [if_pos rfl, hst]
      · rw [if_neg hp, hoff p hp]
    exact hDodd a.1.1 a.1.2 a.2.1 (ay a) (ai a) (hay a) a.2.2.1 ⟨(e a.2.1).1, (e a.2.1).2⟩
      ⟨gv a, hv ▸ (hw'.isSmallTranslate.generatorEquiv hd (A.erase j) (hw'.isPreconnected _) F.z
        (hw'.z_notMem _) c').2⟩ rfl rfl Δm
  obtain ⟨J, Jbc, Jac, K, hJO, hJ, hPJ, hline, hodd, hpos, hinputs, hsum⟩ :=
    hsh.exists_thetaPaths hd (hw.isPreconnected A) (hw'.isPreconnected _) hb hη hw hw' hn
      hT (ι := ι) (fun a => (e a.2.1).1) (fun _ => θ.1) gv
      (fun a => Ds a.1.1 a.1.2 a.2.1) hodd₀ (θ := ⟨θ.1, θ.2⟩) rfl Δ hP hprev hO hk hsA
  classical
  refine ⟨J, hJO, hJ, hPJ, fun x hx => ?_⟩
  intro G _ _
  obtain ⟨g₀, hg₀, r, hr⟩ := hw.exists_risenEquiv hw' hd hj hx (hrisen x hx) hlifts
  choose c xc lc hci hyv hrv using hr
  have : Finite (Gen F.lower (F.family (A.erase j) n (F.shiftHeights j h η ψ))) :=
    (finite_generators F.isCurveFamily_lower (hw'.isSmallTranslate.isCurveFamily (A.erase j))
      (hw'.isSmallTranslate.crosses_lower_family (A.erase j))).to_subtype
  let G' : Set (Gen F.lower (F.family (A.erase j) n (F.shiftHeights j h η ψ))) :=
    part (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
      (hw'.z_notMem _)) g₀
  have iG : Fintype G' := Fintype.ofFinite _
  obtain ⟨hlevel, hdeg⟩ := hbound x hx
  have hec : ∀ y, e (c y) = y.1.1 := fun y => Subtype.ext (hyv y).symm
  have hlabs : |l| ≤ |n| := by rw [abs_of_neg (show n < 0 by omega), abs_of_pos (by omega)]; omega
  refine hsh.hasTwoClasses_risenFace hd hw hw' hb (B := B) (C := C) (l := l) hl hln hlC
    hlevel hdeg (θ := θ) rfl (q := F.twistPoints hk) (Jab := J)
    (Jbc := Jbc) (Jac := Jac) (K := K) (G' := G') (P := fun _ _ _ _ => True) r (fun y => ?_)
    (fun a c t p hp m hm' => ?_) (hinputs x hx g₀ hg₀) (hsum _ (turnUnits s)) ?_
    (@hline g₀ hg₀ iG)
  · have hyκ : IsTorsionAt D (e (c y)) := by rw [hec]; exact isTorsionAt_of_mem_part hx y.1.2
    have hky : ky ⟨c y, hyκ, _, _, hci y⟩ = xc y := by
      have h := (hki ⟨c y, hyκ, _, _, hci y⟩).symm.trans (hci y)
      simp only [Crossing.wound.injEq] at h
      exact h.2.2.1
    obtain ⟨t, ht, hz⟩ := hspiral ⟨c y, hyκ, _, _, hci y⟩ hsh _ _ hT
      ⟨y.1.1.1, y.1.1.2⟩ ⟨θ.1, θ.2⟩ ⟨(r y).1.1, (r y).1.2⟩ (hyv y) rfl (hky.symm ▸ hrv y)
    exact ⟨t, ht, hz⟩
  · refine hpos ⟨a.1.1, a.1.2⟩ ⟨θ.1, θ.2⟩ ⟨c.1.1, c.1.2⟩ t.1 p ?_ m hm'
    have hp3 : p ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧
        p ∉ circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)) := by
      rcases hp with rfl | rfl | rfl
      exacts [⟨hw.z_notMem A, fun hp => hw'.z_notMem _ (Or.inr hp)⟩,
        ⟨hw.tipPoint_notMem A j l hlabs (Or.inl hj),
          fun hp => hw'.tipPoint_notMem _ j l hlabs (Or.inr (by omega)) (Or.inr hp)⟩,
        ⟨hw.tipPoint_notMem A j (-l) (by rwa [abs_neg]) (Or.inl hj),
          fun hp => hw'.tipPoint_notMem _ j (-l) (by rwa [abs_neg]) (Or.inr (by omega))
            (Or.inr hp)⟩]
    intro hp'
    obtain ⟨b, hb'⟩ := mem_iUnion.1 hp'
    fin_cases b
    exacts [hp3.1 (Or.inl hb'), hp3.1 (Or.inr hb'), hp3.2 hb']
  · refine hdet x hx K (fun g g' t => hpos g ⟨θ.1, θ.2⟩ g' t)
      (fun c' y i hci' hc' g g' hg hg' => ?_)
      (fun _ _ _ _ => True) (fun _ _ _ _ => trivial) (F.twistPoints hk)
      (fun i => ?_) (turnUnits s) c
      (fun y y' hyy => Subtype.ext (Subtype.ext (by rw [← hec, ← hec, hyy]))) xc lc hci
      (fun y => by rw [hec]; exact y.1.2) (fun y => ⟨y.1.1.1, y.1.1.2⟩)
      (fun y => ⟨(r y).1.1, (r y).1.2⟩) hyv hrv
    · have ha := hodd ⟨⟨x, hx⟩, ⟨c', hc', y, i, hci'⟩⟩
      have hy : ay ⟨⟨x, hx⟩, ⟨c', hc', y, i, hci'⟩⟩ = y := by
        have h := (hay ⟨⟨x, hx⟩, ⟨c', hc', y, i, hci'⟩⟩).symm.trans hci'
        simp only [Crossing.wound.injEq] at h
        exact h.2.2.1
      simp only [gv, hy] at ha
      rw [hg, hg']
      exact ha
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [twistPoints, Fin.append_left]
        exact Or.inl ⟨_, rfl⟩
      · rw [twistPoints, Fin.append_right]
        exact Or.inr ⟨_, rfl⟩

/-- **The risen face has two classes** near the complex structure. -/
theorem exists_riseFace (F : WindFrame X d k) (hd : 0 < d) (hs : s + 1 ≤ k)
    (hprev : F.HasTwistedLines hd (Nat.le_of_succ_le hs)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∀ Δ : AnalyticData (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)),
        HoldsNearComplexStructure Δ fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
            let G : Set (Gen F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)) :=
              part (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
                (hw.isPreconnected _) F.z (hw.z_notMem _)) x
            ∀ [Fintype G] [DecidablePred fun y : G => F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1],
              HasTwoClasses ((twistedMatrix (S := X) F.lower
                (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)
                (F.twistPoints (Nat.le_of_succ_le hs)) J (turnUnits s) G).submatrix
                (Subtype.val : {y : G // F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1} → G)
                Subtype.val) := by
  classical
  set j : Fin k := ⟨s, hs⟩ with hjdef
  set A : Finset (Fin k) := firstIndices k (s + 1) with hA
  have hj : j ∈ A := mem_firstIndices.2 (Nat.lt_succ_self s)
  have hAe : A.erase j = firstIndices k s := firstIndices_succ_erase hs
  obtain ⟨Np, hprev⟩ := hprev
  obtain ⟨B, C, Nc, hclass⟩ := F.exists_class_bounds hd hs
  obtain ⟨Nm, hmember⟩ := F.exists_mem_part_of_steps hd (s := s)
    fun t ht => F.exists_steps hd t (by omega)
  obtain ⟨Nl, hlifts⟩ := F.exists_risenLifts hd
  refine ⟨Np + Nc + Nm + Nl + (B + 8) + (C + 3 * F.tipBound j B + 2).toNat, fun N hN => ?_⟩
  obtain ⟨δp, hδp, hp⟩ := hprev N (by omega)
  obtain ⟨δc, hδc, hc⟩ := hclass N (by omega)
  obtain ⟨δw, hδw, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  obtain ⟨δm, hδm, hm⟩ := hmember N (by omega)
  obtain ⟨δl, hδl, hlifts⟩ := hlifts N (by omega)
  obtain ⟨δn, hneg, hδn⟩ := ((F.eventually_deriv_windAngle_neg
    (show -(N : ℤ) < 0 by omega)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hle, hδ⟩ := ((eventually_all.2 fun i : Fin 7 => (Ioc_mem_nhdsGT
    (show (0 : ℝ) < ![δp, δc, δw, δm, δl, δn, 1 / 2] i by
      fin_cases i <;> [exact hδp; exact hδc; exact hδw; exact hδm; exact hδl; exact hδn;
        exact one_half_pos]) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (![δp, δc, δw, δm, δl, δn, 1 / 2] i))).and
    self_mem_nhdsWithin).exists
  refine ⟨δ / 2, half_pos hδ, fun h hf hw Δ => ?_⟩
  have hf' : IsFlatTranslate δ h := hf.mono (half_le_self (le_of_lt hδ))
  obtain ⟨ψ, hψ⟩ := hw.isSmallTranslate.exists_phase A
  have hwind' : ∀ g, IsFlatTranslate δ g → F.IsWinding (-(N : ℤ)) g := fun g hg =>
    hwind g (hg.mono (hle 2).2)
  have hshift := eventually_isThetaShift (δ := δ) (δ' := δ / 2) hwind' (half_lt_self hδ) hf hj hψ
  have hl' := hlifts h (hf'.mono (hle 4).2) hw A j hj ψ hψ
  obtain ⟨η₀, ⟨-, hflat₀⟩, hη₀⟩ := (hshift.and hl').exists
  have hnear := hw.eventually_nearFace hd hj hψ (l := (N : ℤ) - 1) (B := B) (C := C) (by omega)
    (by omega) (by omega) (by omega)
    (fun t ht => hneg h (fun q => (hf' q).1) (fun q => (hf' q).2.1)
      (fun q r => ((hf' q).2.2 r).1.trans (hle 5).2) (fun q r => ((hf' q).2.2 r).2.trans (hle 5).2)
      j t ht)
    (hc h (hf'.mono (hle 1).2) hw).2 (hη₀ (hwind' _ hflat₀)) (s := s) (Nat.le_of_succ_le hs)
    (fun i => mem_firstIndices.2 (i.isLt.trans (Nat.lt_succ_self s)))
  obtain ⟨η, ⟨⟨⟨hsh, hflat⟩, hηb⟩, hlη⟩, hη⟩ := (((hshift.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).and hl').and hnear).exists
  have hw' : F.IsWinding (-(N : ℤ)) (F.shiftHeights j h η ψ) := hwind' _ hflat
  have hb : ∀ q r, |h q r| + 2 * |η| < 1 := fun q r => by
    have : |h q r| ≤ 1 / 2 := ((hf' q).2.2 r).1.trans (hle 6).2
    rw [abs_of_pos hηb.1]
    linarith [hηb.2]
  refine hη hsh hηb.1 hb hw' (hlη hw') (fun x hx => ?_) ?_ Δ
  · obtain ⟨f, hf₀⟩ := hw.exists_liftMap hw' hd hj (by omega) (hlη hw')
    suffices key : ∀ A', A' = firstIndices k s → ∀ (f : (hw'.isSmallTranslate.diagram hd A'
        (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
        (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator),
        (∀ y, IsTorsionAt _ y → IsTorsionAt _ (f y) ∧
          ∀ y', IsTorsionAt _ y' → f y' ∈ part _ (f y) → y' ∈ part _ y) →
        ∃ y, IsTorsionAt _ y ∧ f y ∈ part _ x by
      obtain ⟨y, hy, hfy⟩ := key _ hAe f fun y hy => ⟨(hf₀ y hy).1, (hf₀ y hy).2.2⟩
      exact ⟨f y, hfy, (hf₀ y hy).2.1⟩
    rintro A' rfl f hf₁
    exact hm _ (hflat.mono (hle 3).2) hw' h hw f hf₁ x hx
  · -- the twisted lines of one index less
    have hp' := hp _ (hflat.mono (hle 0).2) hw'.isSmallTranslate
    suffices key : ∀ A', A' = firstIndices k s →
        ∀ (hA' : IsPreconnected
            (circleSet (F.family A' (-(N : ℤ)) (F.shiftHeights j h η ψ)))ᶜ)
          (hz : F.z ∉ circleSet F.lower ∪
            circleSet (F.family A' (-(N : ℤ)) (F.shiftHeights j h η ψ)))
          (Δ' : AnalyticData (hw'.isSmallTranslate.diagram hd A' hA' F.z hz)),
        HoldsNearComplexStructure Δ' fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ g, IsTorsionAt (hw'.isSmallTranslate.diagram hd A' hA' F.z hz) g →
            let G' : Set (Gen F.lower (F.family A' (-(N : ℤ)) (F.shiftHeights j h η ψ))) :=
              part (hw'.isSmallTranslate.diagram hd A' hA' F.z hz) g
            ∀ [Fintype G'], HasTwoClasses (twistedMatrix (S := X) F.lower
              (F.family A' (-(N : ℤ)) (F.shiftHeights j h η ψ))
              (F.twistPoints (Nat.le_of_succ_le hs)) J (turnUnits s) G') from key _ hAe _ _
    rintro A' rfl hA' hz Δ'
    exact hp' hA' hz Δ'

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
