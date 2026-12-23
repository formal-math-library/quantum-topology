/-
The Leibniz rule for the action of a loop on a product with a cycle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.CornerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopSquares

/-!
# The Leibniz rule

Finitely many points off the circles of three families weigh discs and triangles.  The product with
the image of a cycle under the weighted discs of the last two families is homotopic to the sum of
the two composites of the product with the cycle and the weighted discs of the other pairs (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 4.2.5).

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_leibniz`: the algebra.
* `FurtherProofs.FloerNaturality.areHomotopicAt_rightProduct_loopMap`: the rule.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FurtherTheory.RibbonMaps (loopDiscs loopTriangles)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (convolve restrictCoeff ofBlock isSummable_of_finite)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Algebra

variable {R : Type*} [CommRing R] {A B V : Type*} {f : Flavour} [Finite A] [Finite B] [Finite V]
  {a w₁ : A → A → ℤ → R} {b w₂ : B → B → ℤ → R} {d w₃ : V → V → ℤ → R}
  {t h : A → B → V → ℤ → R}

/-- **The Leibniz rule** at a cycle in the corner of a product. -/
theorem areHomotopicCoefficients_leibniz (ha : ∀ x x' n, n < 0 → a x x' n = 0)
    (hb : HasFlavour .minus b) (hd : ∀ v v' n, n < 0 → d v v' n = 0)
    (h₁ : ∀ x x' n, n < 0 → w₁ x x' n = 0) (h₂ : HasFlavour .minus w₂)
    (h₃ : ∀ v v' n, n < 0 → w₃ v v' n = 0) (ht : HasProductFlavour f t)
    (hh : HasProductFlavour f h)
    (he : ∀ x y v n, convolve w₂ (fun y v => t x y v) y v n +
      (convolve w₁ (fun x v => t x y v) x v n + convolve (fun x v => t x y v) w₃ x v n) +
        productBoundary a b d h x y v n = 0)
    {θ : B × ↥(Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential b (Iic 0) θ = 0) :
    AreHomotopicCoefficients f a d (cornerSum t (levelMap w₂ (Iic 0) θ))
      (convolve w₁ (cornerSum t θ) + convolve (cornerSum t θ) w₃) := by
  have e := areHomotopicCoefficients_cornerSum ha hb hd
    (t := fun x => convolve w₂ fun y v => t x y v)
    (t' := fun x y v n => convolve w₁ (fun x v => t x y v) x v n +
      convolve (fun x v => t x y v) w₃ x v n) hh he hθ
  have e₁ : cornerSum t (levelMap w₂ (Iic 0) θ) =
      cornerSum (fun x => convolve w₂ fun y v => t x y v) θ := funext₃ fun x v n =>
    cornerSum_levelMap (c₄ := t) θ h₂.neg (isSummable_of_finite (h₂.finite (by simp
      [Flavour.minus])) _) (fun x y => ht.neg (x, y)) x v n
  have e₂ : convolve w₁ (cornerSum t θ) + convolve (cornerSum t θ) w₃ =
      cornerSum (fun x y v n => convolve w₁ (fun x v => t x y v) x v n +
        convolve (fun x v => t x y v) w₃ x v n) θ := funext₃ fun x v n => by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, convolve_cornerSum_right h₁ fun x y =>
      ht.neg (x, y), convolve_cornerSum_left (fun x y => ht.neg (x, y)) h₃, ← Finsupp.sum_add]
    exact Finsupp.sum_congr fun y _ => (mul_add _ _ _).symm
  rwa [e₁, e₂]

end Algebra

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {ι : Type*} [Fintype ι] {q : ι → D.Surface} {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
  {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
  (H : IsProductSetting D m f .minus f S₁ S₂ S₃) (hK : Δ.IsRegularFamily 3 J i j l K)
  (hP : Δ.IsRegularPath 3 i j hij (J i j)) (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
  (hR : Δ.IsRegularPath 3 i l hil (J i l)) (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
include H hK hP hQ hR hq

/-- The Leibniz rule of triangles between sets of generators. -/
theorem convolve_loopTriangles_restrict (x : S₁) (y : S₂) (v : S₃) (n : ℤ) :
    convolve (restrictCoeff (loopDiscs (D.curve j) (D.curve l) (D.w m) q (J j l)) S₂ S₂)
        (fun (y : S₂) (v : S₃) => triangles m K x.1 y.1 v.1) y v n +
      (convolve (restrictCoeff (loopDiscs (D.curve i) (D.curve j) (D.w m) q (J i j)) S₁ S₁)
          (fun (x : S₁) (v : S₃) => triangles m K x.1 y.1 v.1) x v n +
        convolve (fun (x : S₁) (v : S₃) => triangles m K x.1 y.1 v.1)
          (restrictCoeff (loopDiscs (D.curve i) (D.curve l) (D.w m) q (J i l)) S₃ S₃) x v n) +
      productBoundary (restrictCoeff (discs m (J i j)) S₁ S₁)
        (restrictCoeff (discs m (J j l)) S₂ S₂) (restrictCoeff (discs m (J i l)) S₃ S₃)
        (fun (x : S₁) (y : S₂) (v : S₃) => loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m)
          q K x.1 y.1 v.1) x y v n = 0 := by
  have h := FurtherTheory.RibbonMaps.convolve_loopTriangles Δ hij hjl hil (by norm_num)
    ENNReal.ofNat_ne_top hP hQ hR hK H.one m hq
    (FurtherTheory.TriangleLevels.levelEndsAt_of_antichain Δ hij hjl hil (by norm_num)
      ENNReal.ofNat_ne_top hP hQ hR hK H.one m H.fst.antichain H.fst.closed H.snd.antichain
      H.snd.closed H.top.antichain H.top.closed H.triangles x.2 y.2 v.2) n
  have e₁ := FlavourLevels.convolve_restrictCoeff (S'' := S₃) (H.fst.respectsBlock_loopDiscs
    (m := m) (q := q) (P := J i j)) fun x v => triangles m K x y.1 v
  have e₂ := FlavourLevels.convolve_restrictCoeff (S'' := S₃) (H.snd.respectsBlock_loopDiscs
    (m := m) (q := q) (P := J j l)) fun y v => triangles m K x.1 y v
  have e₃ := TwoHandle.convolve_restrictCoeff_right (S := S₁)
    (g := fun x v => triangles m K x y.1 v)
    (H.top.respectsBlock_loopDiscs (m := m) (q := q) (P := J i l))
  have e₄ := productBoundary_restrict (n := n) (respectsBlock_discs hij H.fst.closed m (J i j))
    (respectsBlock_discs hjl H.snd.closed m (J j l))
    (respectsBlock_discs hil H.top.closed m (J i l))
    (t := loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) q K)
    (fun _ _ _ _ _ _ _ _ => rfl) x y v
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrFun (congrFun₂ e₂ y v) n) (congrArg₂ (· + ·)
    (congrFun (congrFun₂ e₁ x v) n) (congrFun (congrFun₂ e₃ x v) n))) e₄).trans ?_
  exact (by decide : ∀ a b c d e f : ZMod 2, a + b + (c + d) = e + f →
    c + (a + f) + (b + d + e) = 0) _ _ _ _ _ _ h

variable {v : S₂ × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hv : levelDifferential (restrictCoeff (discs m (J j l)) S₂ S₂) (Iic 0) v = 0)

include hv

omit hK hP hR in
/-- Loops take cycles of the levels `i ≤ 0` to cycles. -/
theorem levelDifferential_loopDiscs : levelDifferential (restrictCoeff (discs m (J j l)) S₂ S₂)
    (Iic 0) (levelMap (restrictCoeff (loopDiscs (D.curve j) (D.curve l) (D.w m) q (J j l)) S₂ S₂)
      (Iic 0) v) = 0 := by
  have := (D.pair j l hjl).finite_generator
  have hd := H.snd.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hQ
  have hw := H.snd.hasFlavour_loopDiscs (m := m) (q := q) H.one hQ
  have hs := fun {c : S₂ → S₂ → ℤ → ZMod 2} (hc : HasFlavour .minus c) =>
    isSummable_of_finite (hc.finite (by simp [Flavour.minus])) (Iic (0 : ℤ))
  have e₁ := FlavourLevels.levelMap_comp hw.neg hd.neg (hs hw) (hs hd) (hs (hw.convolve hd))
  have e₂ := FlavourLevels.levelMap_comp hd.neg hw.neg (hs hd) (hs hw) (hs (hd.convolve hw))
  rw [H.snd.convolve_loopDiscs H.one hQ hq, ← e₁] at e₂
  refine (LinearMap.congr_fun e₂.symm v).trans ?_
  exact (congrArg (levelMap (restrictCoeff (loopDiscs (D.curve j) (D.curve l) (D.w m) q (J j l)) S₂
    S₂) (Iic 0)) hv).trans (map_zero _)

/-- **The Leibniz rule**: the product with the image of a cycle under the points. -/
theorem areHomotopicAt_rightProduct_loopMap :
    AreHomotopicAt m (J i j) (J i l)
      (levelMap (cornerSum (fun (x : S₁) (y : S₂) (v : S₃) => triangles m K x.1 y.1 v.1)
        (levelMap (restrictCoeff (loopDiscs (D.curve j) (D.curve l) (D.w m) q (J j l)) S₂ S₂)
          (Iic 0) v)) f.levels)
      (levelMap (cornerSum (fun (x : S₁) (y : S₂) (v : S₃) => triangles m K x.1 y.1 v.1) v)
          f.levels ∘ₗ loopMap m f S₁ q (J i j) +
        loopMap m f S₃ q (J i l) ∘ₗ levelMap (cornerSum (fun (x : S₁) (y : S₂) (v : S₃) =>
          triangles m K x.1 y.1 v.1) v) f.levels) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have ht := (isTriangleCount_triangles (m := m) (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) hij hjl
    hK).hasProductFlavour H
  have ha := H.fst.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hP
  have hb := H.snd.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hQ
  have hd := H.top.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hR
  have h₁ := H.fst.hasFlavour_loopDiscs (m := m) (q := q) H.one hP
  have h₂ := H.snd.hasFlavour_loopDiscs (m := m) (q := q) H.one hQ
  have h₃ := H.top.hasFlavour_loopDiscs (m := m) (q := q) H.one hR
  have hh : HasProductFlavour f fun (x : S₁) (y : S₂) (v : S₃) =>
      loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) q K x.1 y.1 v.1 :=
    ⟨fun x v n hn => loopTriangles_of_neg hK x.1.1 x.2.1 v.1 hn, fun hf x v =>
      H.finite_loopTriangles hK hf x.1.2 x.2.2 v.2⟩
  have e := areHomotopicCoefficients_leibniz ha.neg hb hd.neg h₁.neg h₂ h₃.neg ht hh
    (convolve_loopTriangles_restrict H hK hP hQ hR hq) hv
  have e₁ := trianglePaths_fst (i := i) (J i j) (J j l) (J i l) hjl
  have e₂ := trianglePaths_snd (l := l) (J i j) (J j l) (J i l) hij
  have e₃ := trianglePaths_top (i := i) (l := l) (J i j) (J j l) (J i l)
  have et := (isTriangleCount_triangles (m := m) (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) hij hjl
    hK).productBoundary_eq_zero H (by norm_num) ENNReal.ofNat_ne_top (by rwa [e₁]) (by rwa [e₂])
      (by rwa [e₃])
  rw [e₁, e₂, e₃] at et
  have hc := isEquivariantChainMap_levelMap ha hd (ht.cornerSum v)
    (convolve_cornerSum_comm hb ht et hv)
  refine ⟨isEquivariantChainMap_levelMap ha hd (ht.cornerSum _) (convolve_cornerSum_comm hb ht et
    (levelDifferential_loopDiscs H hQ hq hv)), (hc.comp (H.fst.isEquivariantChainMap_loopMap H.one
      hP hq)).add ((H.top.isEquivariantChainMap_loopMap H.one hR hq).comp hc), ?_⟩
  rw [h₁.levelMap_comp (ht.cornerSum v), (ht.cornerSum v).levelMap_comp h₃, ← (h₁.convolve
    (ht.cornerSum v)).levelMap_add ((ht.cornerSum v).convolve h₃)]
  exact e.exists_sub_eq ((h₁.convolve (ht.cornerSum v)).add ((ht.cornerSum v).convolve h₃)) ha hd

end FurtherProofs.FloerNaturality
