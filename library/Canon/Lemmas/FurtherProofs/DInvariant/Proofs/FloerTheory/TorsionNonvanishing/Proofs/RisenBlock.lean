import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.UnitriangularBlock
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenVanishing

/-!
# The block between ordered generators

Suppose generators of the first pair are joined by classes, have classes of triangles of index
zero to generators of the third pair that vanish on test points and count odd, and the classes of
discs of index zero that are not negative at the test points order them.  Then the twisted
triangle map between them has determinant one.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.det_eq_one_of_vanishing`:
  the block. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

/-- **The block is unitriangular.** -/
theorem det_eq_one_of_vanishing (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
    (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
    (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)
    (hθmem : F.thetaPoint A j n h ψ ∈ torus (range ∘ (hs.triple hd hA hA').curve 1) ∩
      torus (range ∘ (hs.triple hd hA hA').curve 2))
    {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → (hs.triple hd hA hA').Generator 0 1)
    (g' : ι → (hs.triple hd hA hA').Generator 0 2)
    (hconn : ∀ a b, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.family A n h)) ((g a).1 : SymmetricProductSpace X d) (g b).1))
    {Z W : Set X} (hZW : Z ⊆ W) (hW : ∀ w ∈ W, (∀ i, w ∉ range (F.lower i)) ∧
      (∀ i, w ∉ range (F.family A n h i)) ∧
      (∀ i, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i)) ∧
      ∀ q, q ≠ F.idx j → ∀ s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ w)
    (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1) {δ ρ : Fin d → ℝ}
    (hbox : ∀ q, (0 < δ q ∧ δ q < 1 ∧ 0 < ρ q ∧ ∀ s, |h q s| + ρ q < 1) ∧
      (∀ s ∈ Icc (F.thetaAngle A n ψ q + π - δ q) (F.thetaAngle A n ψ q + π + δ q),
        ∀ r ∈ Icc (-1 : ℝ) 1, F.windBand A n q (s, h q s + ρ q * r) ∉ circleSet F.lower) ∧
      (q ≠ F.idx j → ∀ s r,
        (s = F.thetaAngle A n ψ q + π - δ q ∨ s = F.thetaAngle A n ψ q + π + δ q) →
        (r = -1 ∨ r = 1) → F.windBand A n q (s, h q s + ρ q * r) ∈ Z))
    (hη : ∀ q, |η| < ρ q)
    (hself : ∀ a (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
        ((g a).1 : SymmetricProductSpace X d) (g a).1) (H : X → ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0 →
      IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ H → (∀ w ∈ Z, 0 ≤ H w) →
      ∀ w ∉ circleSet F.lower ∪ circleSet (F.family A n h), H w = 0)
    (hanti : ∀ a b (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
        ((g a).1 : SymmetricProductSpace X d) (g b).1) (H : X → ℤ)
      (φ' : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
        ((g b).1 : SymmetricProductSpace X d) (g a).1) (H' : X → ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0 →
      IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ H → (∀ w ∈ Z, 0 ≤ H w) →
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ' 0 →
      IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ' H' → (∀ w ∈ Z, 0 ≤ H' w) → a = b)
    {D : ι → Set X} (hD : ∀ a, W ⊆ D a)
    (he₀ : ∀ a, ∃ e₀ : (hs.triple hd hA hA').TriClass (g a) ⟨_, hθmem⟩ (g' a),
      IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
        (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e₀ 0 ∧
      ∀ w ∈ D a, (∀ i, w ∉ range (F.lower i)) ∧ (∀ i, w ∉ range (F.family A n h i)) ∧
        (∀ i, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i)) ∧
        IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) w e₀ 0)
    {K : ℂ → ∀ y : SymmetricProductSpace (hs.triple hd hA hA').Surface
        (hs.triple hd hA hA').d,
      TangentSpace 𝓘(ℝ, Fin (hs.triple hd hA hA').d → ℂ) y →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (hs.triple hd hA hA').d → ℂ) y}
    (hpos : ∀ a b (t : MinusTriangle.RigidTriangles (range ∘ (hs.triple hd hA hA').curve 0)
        (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) K
        (g a).1 (F.thetaPoint A j n h ψ) (g' b).1),
      ∀ w ∉ ⋃ b, familySet (hs.triple hd hA hA').curve b, ∀ m : ℤ,
        IsTriangleMultiplicity w t.1.1 m → 0 ≤ m)
    (hodd : ∀ a, Odd (trianglesVanishingAt (hs.triple hd hA hA') 0 1 2 K (g a).1
      (F.thetaPoint A j n h ψ) (g' a).1 (D a)).ncard)
    {P : ∀ x y v, TriangleClass (torus (range ∘ (hs.triple hd hA hA').curve 0))
      (torus (range ∘ (hs.triple hd hA hA').curve 1))
      (torus (range ∘ (hs.triple hd hA hA').curve 2)) x y v → Prop}
    (hP : ∀ x v (e : TriangleClass (torus (range ∘ (hs.triple hd hA hA').curve 0))
        (torus (range ∘ (hs.triple hd hA hA').curve 1))
        (torus (range ∘ (hs.triple hd hA hA').curve 2)) x (F.thetaPoint A j n h ψ) v),
      IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
        (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e 0 →
      P x (F.thetaPoint A j n h ψ) v e)
    {L : ℕ} {p : Fin L → (hs.triple hd hA hA').Surface} (hp : ∀ i, p i ∈ W)
    {R : Type} [CommRing R] [CharP R 2] (u : Fin L → R) :
    (Matrix.of fun i i' => ∑ᶠ t : Selected ((hs.triple hd hA hA').curve 0)
        ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) K P (g i') ⟨_, hθmem⟩
        (g' i),
      Weighted.triangleWeight u ((hs.triple hd hA hA').curve 0)
        ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) p K t.1).det = 1 := by
  have ha := F.isCurveFamily_lower
  have hB := hs.small.isCurveFamily A
  have hab := hs.small.crosses_lower_family A
  -- the order
  set Le : ι → ι → Prop := fun a b => ∃ (φ : WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.family A n h)) ((g a).1 : SymmetricProductSpace X d) (g b).1)
      (H : X → ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0 ∧
      IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ H ∧ ∀ w ∈ Z, 0 ≤ H w with hLe
  have hcomp : ∀ a b e, Le a b → Le b e → Le a e := by
    rintro a b e ⟨φ, H, hφ, hH, hH0⟩ ⟨φ', H', hφ', hH', hH0'⟩
    exact ⟨_, _, (isMaslovIndex_juxtapose ha hB hab (g a).2 (g b).2 (g e).2 hφ hφ'
      0).2 (by simp), isDomain_juxtapose (g a).2 (g b).2 (g e).2 hH hH',
      fun w hwZ => add_nonneg (hH0 w hwZ) (hH0' w hwZ)⟩
  -- a rigid triangle has multiplicities that give a class
  have hclass : ∀ a b (t : MinusTriangle.RigidTriangles (range ∘ (hs.triple hd hA hA').curve 0)
        (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) K
        (g a).1 (F.thetaPoint A j n h ψ) (g' b).1),
      ∃ (e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)))
          ((g a).1 : SymmetricProductSpace X d) (F.thetaPoint A j n h ψ) (g' b).1) (f : X → ℤ),
        e = t.1.1 ∧
        IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
          (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e 0 ∧
        HS.IsTriangleMultiplicities F.lower (F.family A n h)
          (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e f ∧
        (∀ w, (∀ i, w ∉ range (F.lower i)) → (∀ i, w ∉ range (F.family A n h i)) →
          (∀ i, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i)) → 0 ≤ f w) ∧
        ∃ (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          ((g a).1 : SymmetricProductSpace X d) (g b).1) (H : X → ℤ),
          IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0 ∧
          IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ H ∧
          (∀ w ∈ W, H w = f w) ∧ ∀ w ∈ Z, 0 ≤ H w := by
    intro a b t
    set e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)))
      ((g a).1 : SymmetricProductSpace X d) (F.thetaPoint A j n h ψ) (g' b).1 := t.1.1 with he
    obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities e
    have hnn : ∀ w, (∀ i, w ∉ range (F.lower i)) → (∀ i, w ∉ range (F.family A n h i)) →
        (∀ i, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i)) → 0 ≤ f w := by
      intro w h₁ h₂ h₃
      refine hpos a b t w (fun hmem => ?_) _ (hf w h₁ h₂ h₃)
      obtain ⟨i, hmem⟩ := mem_iUnion.1 hmem
      obtain ⟨v, hv⟩ := mem_iUnion.1 hmem
      fin_cases i
      exacts [h₁ v hv, h₂ v hv, h₃ v hv]
    obtain ⟨e₀, hi₀, hoff⟩ := he₀ b
    obtain ⟨φ₀⟩ := hconn a b
    obtain ⟨φ, H, hφ, hH, hHW⟩ := hs.exists_class_vanishing hb (g a).2.1 (g a).2.2 (g b).2.1
      (g b).2.2 (g' b).2.1 (g' b).2.2 φ₀ t.1.2 hi₀ hf hW
      fun w hwW => (hoff w (hD b hwW)).2.2.2
    refine ⟨e, f, rfl, t.1.2, hf, hnn, φ, H, hφ, hH, hHW, fun w hwZ => ?_⟩
    obtain ⟨h₁, h₂, h₃, -⟩ := hW w (hZW hwZ)
    rw [hHW w (hZW hwZ)]
    exact hnn w h₁ h₂ h₃
  have hWo : ∀ w ∈ W, w ∉ circleSet F.lower ∪ circleSet (F.family A n h) := fun w hw hm =>
    hm.elim (fun hm => (mem_iUnion.1 hm).elim (hW w hw).1)
      fun hm => (mem_iUnion.1 hm).elim (hW w hw).2.1
  -- the diagonal
  have hdiag : ∀ a (t : MinusTriangle.RigidTriangles (range ∘ (hs.triple hd hA hA').curve 0)
        (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) K
        (g a).1 (F.thetaPoint A j n h ψ) (g' a).1),
      ∀ w ∈ D a, IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) w t.1.1 0 := by
    intro a t w hwD
    obtain ⟨e₀, -, hoff⟩ := he₀ a
    obtain ⟨u₁, e₁, he₁z, he₁i, hu₁⟩ := nonempty_of_ncard_ne_zero (hodd a).pos.ne'
    obtain ⟨e, f, rfl, he, hf, hnn, φ, H, hφ, hH, hHW, hH0⟩ := hclass a a t
    obtain ⟨_, f₁, rfl, he₁, hf₁, hnn₁, φ₁, H₁, hφ₁, hH₁, hHW₁, hH₁0⟩ :=
      hclass a a ⟨⟨e₁, (he₁i 0).2 rfl⟩, u₁, hu₁⟩
    have hfW : ∀ v ∈ W, f v = 0 ∧ f₁ v = 0 := fun v hv =>
      ⟨(hHW v hv).symm.trans (hself a φ H hφ hH hH0 v (hWo v hv)),
        (hHW₁ v hv).symm.trans (hself a φ₁ H₁ hφ₁ hH₁ hH₁0 v (hWo v hv))⟩
    obtain ⟨φ₂, H₂, hφ₂, hH₂, hdiff⟩ := hs.exists_class_of_lensPoints hd hA hA' φ he he₁ hf hf₁
      (fun v a b c => ⟨hnn v a b c, hnn₁ v a b c⟩) (fun q => ⟨(hbox q).1, (hbox q).2.1⟩)
      hη
      fun q hq s r hs' hr => hfW _ (hZW ((hbox q).2.2 hq s r hs' hr))
    obtain ⟨h₁, h₂, h₃, -⟩ := hoff w hwD
    have hH₂0 : ∀ v ∈ Z, 0 ≤ H₂ v := fun v hv => by
      obtain ⟨h₁, h₂, h₃, -⟩ := hW v (hZW hv)
      obtain ⟨h0, h0'⟩ := hfW v (hZW hv)
      rw [hdiff v h₁ h₂ h₃, h0, h0', sub_zero]
    have hw0 := hself a φ₂ H₂ hφ₂ hH₂ hH₂0 w fun hm' =>
      hm'.elim (fun hm' => (mem_iUnion.1 hm').elim h₁) fun hm' => (mem_iUnion.1 hm').elim h₂
    have hfeq := (hdiff w h₁ h₂ h₃).symm.trans hw0
    have h₁0 := (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique (he₁z w hwD)
      (hf₁ w h₁ h₂ h₃)
    have hf0 := hf w h₁ h₂ h₃
    rw [show f w = 0 by omega] at hf0
    exact hf0
  -- the matrix
  refine det_eq_one_of_strictOrder (r := fun a b => a ≠ b ∧ Le a b) (fun a => ?_)
    (fun a b e h₁ h₂ => ⟨?_, hcomp a b e h₁.2 h₂.2⟩) (fun a h' => h'.1 rfl) fun a b hab hr => ?_
  · rw [Matrix.of_apply]
    refine finsum_triangleWeight_eq_one (by decide) (by decide) (by decide) (hdiag a)
      (fun e he => hP _ _ e he) (hodd a) (fun i => hD a (hp i)) (fun i hmem => ?_) u
    obtain ⟨h₁, h₂, h₃, -⟩ := hW _ (hp i)
    obtain ⟨m, hmem⟩ := mem_iUnion.1 hmem
    obtain ⟨v, hv⟩ := mem_iUnion.1 hmem
    fin_cases m
    exacts [h₁ v hv, h₂ v hv, h₃ v hv]
  · rintro rfl
    obtain ⟨φ, H, hφ, hH, hH0⟩ := h₁.2
    obtain ⟨φ', H', hφ', hH', hH0'⟩ := h₂.2
    exact h₁.1 (hanti a b φ H φ' H' hφ hH hH0 hφ' hH' hH0')
  · rw [Matrix.of_apply]
    have : IsEmpty (Selected ((hs.triple hd hA hA').curve 0) ((hs.triple hd hA hA').curve 1)
        ((hs.triple hd hA hA').curve 2) K P (g b) ⟨_, hθmem⟩ (g' a)) :=
      ⟨fun t => hr ⟨Ne.symm hab, by
        obtain ⟨-, -, -, -, -, -, φ, H, hφ, hH, -, hH0⟩ := hclass b a t.1
        exact ⟨φ, H, hφ, hH, hH0⟩⟩⟩
    exact finsum_of_isEmpty _

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

end
