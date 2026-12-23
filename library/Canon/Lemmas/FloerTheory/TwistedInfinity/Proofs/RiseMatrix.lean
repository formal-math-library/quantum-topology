/-
The signed triangle map from a winding to that with one index less is invertible on the risen face.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenEquiv
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenOrder
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RiseSpiral
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaAdmissible
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TriangleRisen
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.UnitBlock
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.UnitEntry
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Windings

/-!
# The triangle map on the risen face

A small sine takes one index out of a winding.  On a torsion part with bounded levels and degrees no
rigid triangle at the distinguished point starts at a generator that is not risen, and the triangles
between the risen generators and the generators near them follow an order, with one small triangle
on the diagonal.  So for every choice of signs the twisted triangle map is zero off the risen
generators and invertible on them (Ozsváth and Szabó, *Holomorphic disks and three-manifold
invariants: properties and applications*, Section 10).

## Main definitions

* `FloerTheory.TwistedInfinity.HasRiseMatrix hd hw hs hw'`: the triangle map is invertible there.

## Main results

* `FloerTheory.TwistedInfinity.eventually_hasRiseMatrix`: for small shifts it is.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing FloerTheory.TorsionNonvanishing.WindFrame
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.Surgery (trianglesVanishingAt)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

/-- The triangle map of taking the index `j` out by a small shift is invertible on the risen face:
there are finitely many small triangles such that, at every family with exactly one of each and
without negative ones, the signed twisted triangle map from each torsion part to some torsion part
with one index less is zero off the risen generators and invertible on them. -/
def HasRiseMatrix (hd : 0 < d) (hw : F.IsWinding n h) (hs : F.IsThetaShift A j n h η ψ)
    (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) : Prop :=
  let M := hs.triple hd (hw.isPreconnected A) (hw'.isPreconnected (A.erase j))
  let θ : Gen (F.family A n h) (F.family (A.erase j) n (F.shiftHeights j h η ψ)) :=
    ⟨F.thetaPoint A j n h ψ, hs.thetaPoint_mem⟩
  ∃ (ι : Type) (_ : Finite ι) (a b : ι → SymmetricProductSpace X d) (D : ι → Set X),
    (∀ (Δ : MultiAnalyticData M) i, HasOneTriangleAt (M := M) Δ 0 1 2 (a i) θ.1 (b i) (D i)) ∧
    ∀ K : ℂ → ∀ y : SymmetricProductSpace X d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y,
      (∀ i, (trianglesVanishingAt M 0 1 2 K (a i) θ.1 (b i) (D i)).ncard = 1) →
      (∀ g g' (t : Weighted.Triangle (S := X) F.lower (F.family A n h)
          (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K g θ g') (p : X),
        p ∉ ⋃ i, familySet M.curve i → ∀ m, IsTriangleMultiplicity p t.1.1 m → 0 ≤ m) →
      ∀ x, IsTorsionAt (windDiagram hd A hw) x →
        ∃ g₀, IsTorsionAt (windDiagram hd (A.erase j) hw') g₀ ∧
          let G : Set (Gen F.lower (F.family A n h)) := part (windDiagram hd A hw) x
          let G' : Set (Gen F.lower (F.family (A.erase j) n (F.shiftHeights j h η ψ))) :=
            part (windDiagram hd (A.erase j) hw') g₀
          ∀ [Fintype {y : G // F.IsRisenAt n h j y.1.1}]
            [DecidableEq {y : G // F.IsRisenAt n h j y.1.1}] [Fintype G'] [DecidableEq G']
            {s : ℕ} (e : Fin s ↪ Fin k) {R : Type} [CommRing R] (u : Fin (s + s) → R)
            (σ : ∀ g g', Weighted.Triangle (S := X) F.lower (F.family A n h)
              (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K g θ g' → ℤˣ),
            let T : Matrix G' G R := signedTriangleMatrix (S := X) F.lower (F.family A n h)
              (F.family (A.erase j) n (F.shiftHeights j h η ψ)) (windPoints F e) K u G θ G' σ
            let P := T.submatrix id (Subtype.val : {y : G // F.IsRisenAt n h j y.1.1} → G)
            (∀ c y, ¬F.IsRisenAt n h j y.1.1 → T c y = 0) ∧
            ∃ Q : Matrix {y : G // F.IsRisenAt n h j y.1.1} G' R, Q * P = 1 ∧ P * Q = 1

/-- **Small shifts are invertible on the risen face** of a winding whose torsion parts have bounded
levels and degrees. -/
theorem eventually_hasRiseMatrix (hw : F.IsWinding n h) (hd : 0 < d) (hj : j ∈ A)
    {ψ : ℝ} (hψ : ∀ q, ∀ m : ℤ, F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower)
    {B : ℕ} {C l : ℤ} (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n) (hlC : C + 3 * F.tipBound j B < l)
    (hBn : (B : ℤ) + 5 ≤ -n)
    (hneg : ∀ t ∈ Icc Piece.rise.lo Piece.rise.hi, |turns n t| ≤ -n - 1 →
      deriv (F.windAngle n h j) t < 0)
    (hbound : ∀ x, IsTorsionAt (windDiagram hd A hw) x →
      (∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
        ∀ t ∈ outerHeights, ∀ i, v i = F.dual j (F.windAngle n h j t, t) → |turns n t| ≤ B) ∧
      ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
        (windDiagram hd A hw).HasDegreeDifference y z m → |m| ≤ C)
    {h₀ : Fin d → ℝ → ℝ} {hw₀ : F.IsWinding n h₀} (hlifts₀ : HasRisenLifts hw hw₀ hd A j) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hs : F.IsThetaShift A j n h η ψ, 0 < η →
      (∀ q r, |h q r| + 2 * |η| < 1) →
      ∀ hw' : F.IsWinding n (F.shiftHeights j h η ψ), HasRisenLifts hw hw' hd A j →
      (∀ x, IsTorsionAt (windDiagram hd A hw) x → ∃ y ∈ part _ x, F.IsRisenAt n h j y.1) →
      HasRiseMatrix hd hw hs hw' := by
  have := F.isOfType.t2Space
  have := F.isOfType.compactSpace
  have hh := hw.isSmallTranslate
  let P := windDiagram hd A hw
  let e : F.GeneratorIndex A n ≃ P.Generator :=
    hh.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  have : Finite P.Generator :=
    (finite_generators F.isCurveFamily_lower (hh.isCurveFamily A)
      (hh.crosses_lower_family A)).to_subtype
  have : Finite (F.GeneratorIndex A n) := Finite.of_equiv _ e.symm
  have hn : n ≠ 0 := by omega
  obtain ⟨-, -, -, hU⟩ := hlifts₀
  have hlev : ∀ (c : F.GeneratorIndex A n) (y : ℝ) (i : ℤ), IsTorsionAt P (e c) →
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i →
      |turns n (F.crossingHeight n h j Piece.rise y i)| ≤ B := fun c y i hct hci =>
    hh.abs_turns_crossingHeight_le c hci ((hbound (e c) hct).1 (e c) ((mem_part_iff rfl).2
      ⟨(WhitneyPath.classEquiv (e c).2 (e c).2).symm (Path.Homotopic.Quotient.refl _)⟩))
  have hmono : ∀ (c : F.GeneratorIndex A n) (y : ℝ) (i : ℤ), IsTorsionAt P (e c) →
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i →
      ∀ u ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise y i),
        deriv (F.windAngle n h j) u < 0 := by
    intro c y i hct hci u hu
    have hmem := hci ▸ c.2 (F.idx j)
    exact hh.deriv_neg_of_mem_uIcc_crossingHeight hneg hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
      (by linarith [hh.abs_level_le hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2 (hlev c y i hct hci)]) hu
  let κ := {c : F.GeneratorIndex A n //
    IsTorsionAt P (e c) ∧ ∃ y i, c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i}
  choose ky ki hki using fun c : κ => c.2.2
  filter_upwards [eventually_all.2 fun x : {x : P.Generator // IsTorsionAt P x} =>
      hw.eventually_risenOrder hn hd hj hψ x.2
        (fun c y i hci hc => hmono c y i (isTorsionAt_of_mem_part x.2 hc) hci)
        (fun c c₁ y i i₁ hci hci₁ hc hc₁ hperm hoff => hU c c₁ y i i₁ hperm hoff hci hci₁
          (isTorsionAt_of_mem_part x.2 hc) (isTorsionAt_of_mem_part x.2 hc₁)),
    eventually_all.2 fun c : κ => hw.eventually_spiralTips hd hj hψ c.1 (hki c)
      (hlev _ _ _ c.2.1 (hki c)) (hmono _ _ _ c.2.1 (hki c)) (l := l) (by omega) hln]
    with η horder hspiral hs hη hb hw' hlifts hrisen
  unfold HasRiseMatrix
  intro M θ
  have hM : M.IsAdmissible := hs.isAdmissible hη hw hw' hn fun q r => (hb q r).le
  choose Ds hDs hord using fun x hx => horder ⟨x, hx⟩ hs (hw.isPreconnected A)
    (hw'.isPreconnected _) hM θ rfl
  let ι := Σ x : {x : P.Generator // IsTorsionAt P x},
    {c : F.GeneratorIndex A n // e c ∈ part P x.1 ∧
      ∃ y i, c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i}
  choose ay ai hay using fun a : ι => a.2.2.2
  let gv : ι → SymmetricProductSpace X d := fun a =>
    SymmetricProductSpace.mk fun p : Fin d =>
      F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) p
        (if p = F.idx j then Crossing.straight (ay a) else a.2.1.1.2 p)
  refine ⟨ι, inferInstance, fun a => (e a.2.1).1, gv, fun a => Ds a.1.1 a.1.2 a.2.1,
    fun Δ a => ?_, fun K hone hpos x hx => ?_⟩
  · obtain ⟨c', hperm, hoff, hst, -⟩ := hlifts.2.1 a.2.1 (ay a) (ai a) (hay a)
      (isTorsionAt_of_mem_part a.1.2 a.2.2.1)
    have hv : (hw'.isSmallTranslate.generatorEquiv hd (A.erase j) (hw'.isPreconnected _) F.z
        (hw'.z_notMem _) c').1 = gv a := by
      refine congrArg SymmetricProductSpace.mk (funext fun p => ?_)
      rcases eq_or_ne p (F.idx j) with rfl | hp
      · rw [if_pos rfl, hst]
      · rw [if_neg hp, hoff p hp]
    exact (hDs a.1.1 a.1.2 a.2.1 (ay a) (ai a) (hay a) a.2.2.1 ⟨(e a.2.1).1, (e a.2.1).2⟩
      ⟨gv a, hv ▸ (hw'.isSmallTranslate.generatorEquiv hd (A.erase j) (hw'.isPreconnected _) F.z
        (hw'.z_notMem _) c').2⟩ rfl rfl).1 Δ
  obtain ⟨g₀, hg₀, r, hr⟩ := hw.exists_risenEquiv hw' hd hj hx (hrisen x hx) hlifts
  choose c xc lc hci hyv hrv using hr
  refine ⟨g₀, hg₀, ?_⟩
  intro G G' _ _ _ _ s w R _ u σ T P'
  have hec : ∀ y, e (c y) = y.1.1 := fun y => Subtype.ext (hyv y).symm
  -- the small triangles of the risen generators
  have hone' : ∀ (c : F.GeneratorIndex A n) (y : ℝ) (i : ℤ),
      c.1.2 (F.idx j) = Crossing.wound j Piece.rise y i → e c ∈ part P x →
      ∀ (g : M.Generator 0 1) (g' : M.Generator 0 2),
        g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
        g'.1 = SymmetricProductSpace.mk (fun q =>
          F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
            (if q = F.idx j then Crossing.straight y else c.1.2 q)) →
        (trianglesVanishingAt M 0 1 2 K g.1 θ.1 g'.1
          (Ds x hx c)).ncard = 1 := by
    intro c y i hci hc g g' hg hg'
    have ha := hone ⟨⟨x, hx⟩, ⟨c, hc, y, i, hci⟩⟩
    have hy : ay ⟨⟨x, hx⟩, ⟨c, hc, y, i, hci⟩⟩ = y := by
      have h := (hay ⟨⟨x, hx⟩, ⟨c, hc, y, i, hci⟩⟩).symm.trans hci
      simp only [Crossing.wound.injEq] at h
      exact h.2.2.1
    simp only [gv, hy] at ha
    rw [hg, hg']
    exact ha
  obtain ⟨hdiag, lt, htrans, hirr, hempty⟩ := hord x hx K (fun g g' t => hpos g g' t)
    (fun c y i hci hc g g' hg hg' => nonempty_of_ncard_ne_zero
      ((hone' c y i hci hc g g' hg hg').trans_ne one_ne_zero)) c
    (fun y y' hyy => Subtype.ext (Subtype.ext (by rw [← hec, ← hec, hyy]))) xc lc hci
    (fun y => by rw [hec]; exact y.1.2) (fun y => ⟨y.1.1.1, y.1.1.2⟩)
    (fun y => ⟨(r y).1.1, (r y).1.2⟩) hyv hrv
  have hdet : IsUnit (T.submatrix r Subtype.val).det := by
    refine isUnit_det_of_strictOrder (fun y => ?_) htrans hirr fun y y' hyy hlt => ?_
    · obtain ⟨-, hoff, hturn⟩ := hDs x hx (c y) (xc y) (lc y) (hci y) (by rw [hec]; exact y.1.2)
        ⟨y.1.1.1, y.1.1.2⟩ ⟨(r y).1.1, (r y).1.2⟩ (hyv y) (hrv y)
      have hp : ∀ i, windPoints F w i ∈ range F.turnLeft ∪ range F.turnRight := fun i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [windPoints, Fin.append_left]
          exact Or.inl ⟨_, rfl⟩
        · rw [windPoints, Fin.append_right]
          exact Or.inr ⟨_, rfl⟩
      exact isUnit_finsum_triangleWeight (M := M) (i := 0) (j := 1) (l := 2) (by decide)
        (by decide) (by decide) (hdiag y) (hone' (c y) (xc y) (lc y) (hci y)
          (by rw [hec]; exact y.1.2) ⟨y.1.1.1, y.1.1.2⟩ ⟨(r y).1.1, (r y).1.2⟩ (hyv y) (hrv y))
        (fun i => hturn (hp i)) (fun i => hoff _ (hturn (hp i))) u _
    · have : IsEmpty (Weighted.Triangle (S := X) F.lower (F.family A n h)
          (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K y'.1.1 θ (r y)) := hempty y y' hyy hlt
      exact finsum_of_isEmpty _
  have hP' : P' = (T.submatrix r Subtype.val).submatrix r.symm id := Matrix.ext fun v y =>
    congrArg (fun v => T v y.1) (r.apply_symm_apply v).symm
  refine ⟨fun v y hy => ?_, ((T.submatrix r Subtype.val)⁻¹).submatrix id r.symm, ?_, ?_⟩
  · -- no triangle starts at a generator that is not risen
    obtain ⟨g, rfl⟩ := r.surjective v
    have hlabs : |l| ≤ |n| := by
      rw [abs_of_neg (show n < 0 by omega), abs_of_pos (by omega)]
      omega
    have hgκ : IsTorsionAt P (e (c g)) := by
      rw [hec]
      exact isTorsionAt_of_mem_part hx g.1.2
    have hkg : ky ⟨c g, hgκ, _, _, hci g⟩ = xc g := by
      have h := (hki ⟨c g, hgκ, _, _, hci g⟩).symm.trans (hci g)
      simp only [Crossing.wound.injEq] at h
      exact h.2.2.1
    obtain ⟨t₀, hμ₀, hzero⟩ := hspiral ⟨c g, hgκ, _, _, hci g⟩ hs _ _ hM
      ⟨g.1.1.1, g.1.1.2⟩ θ ⟨(r g).1.1, (r g).1.2⟩ (hyv g) rfl (hkg.symm ▸ hrv g)
    have hyx : ∀ b : P.Generator, b ∈ part P y.1 → b ∈ part P x := fun b ⟨m, hm⟩ => by
      obtain ⟨m', hm'⟩ := y.2
      exact ⟨m' + m, hm'.trans hm⟩
    have hgy : (g.1.1 : P.Generator) ∈ part P y.1 := by
      obtain ⟨m, hm⟩ := y.2
      obtain ⟨m', hm'⟩ := g.1.2
      exact ⟨-m + m', hm.symm.trans hm'⟩
    obtain ⟨hlevel, hdeg⟩ := hbound x hx
    have : IsEmpty (Weighted.Triangle (S := X) F.lower (F.family A n h)
        (F.family (A.erase j) n (F.shiftHeights j h η ψ)) K y.1 θ (r g).1) := by
      refine ⟨fun t => hy (hs.isRisenAt_of_triangles hd hw hw' hb hl hln hlC (x := y.1)
        (g := g.1.1) hgy (fun b hb' => hlevel b (hyx b hb'))
        (fun b hb' b' hb'' => hdeg b (hyx b hb') b' (hyx b' hb''))
        g.2 (r g).1.2.1 (r g).1.2.2 t.1.2 hμ₀ (fun p hp m => hpos _ _ t p ?_ m) hzero)⟩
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
    exact finsum_of_isEmpty _
  · rw [hP', Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hdet]
    exact Matrix.submatrix_id_id 1
  · rw [hP', ← Matrix.submatrix_mul _ _ _ id _ bijective_id, Matrix.mul_nonsing_inv _ hdet]
    exact Matrix.submatrix_one_equiv r.symm

end FloerTheory.TwistedInfinity

end
