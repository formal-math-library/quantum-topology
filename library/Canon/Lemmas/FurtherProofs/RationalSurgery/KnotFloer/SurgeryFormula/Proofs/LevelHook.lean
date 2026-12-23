/-
The hooks of the labels at the end of the seam, away from both ends of their window.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.KnotFloer.SurgeryFormula.SeamMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.GeometryHook
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLabels

/-!
# The hooks of the labels

One bound serves all systems on a geometry: for finitely many labels `l` with `q a + l` at least
that far from both ends of `[0, q m)`, near the complex structure every generic set of families
meets those at which, where the counts of the level `l / q` at the corner of `l` modulo `q` hold,
every map with the selected counts as coefficients on the class of the label is bijective onto the
hook, the grading and the level moved by one constant.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalLift.eq`: the normalised lift is unique.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_meetsGeneric_levelHook`: the hooks.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily KnotFloer Finsupp
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **The normalised lift is unique**: two agree at the middle of the first window. -/
theorem IsFractionalLift.eq {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {q : ℕ} {N : ℤ} {ε b : ℝ} {L : ℤ → ℝ → ℝ}
    {γ : Circle → S} {M R : ℝ × ℝ → ℝ} {H H' : ℝ → ℝ}
    (h : IsFractionalLift F a₀ δ₀ q N ε b L γ M R H)
    (h' : IsFractionalLift F a₀ δ₀ q N ε b L γ M R H') : H = H' :=
  Circle.eq_of_exp_eq h.isLift.1 h'.isLift.1 (fun s => (h.isLift.2 s).trans (h'.isLift.2 s).symm)
    ((a₀ + (0 : ℤ) * (2 * π) - δ₀ * 0) / q)
    ((h.window 0 0 (by norm_num)).trans (h'.window 0 0 (by norm_num)).symm)

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n) {Hb H : Fin (G.t + 1) → ℝ → ℝ}
  {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
  (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
    G.F.s₀ (fun _ => id) G.F.map Hb H) (hM : G.F.IsBandLifts Hb M)
  (hR : IsGapLift T (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
  (hH : ∀ Hw, update H G.F.μ Hw = familyLifts G.F M Hw)

include hW hM hR hH

/-- **The hooks of the labels**: one bound for all systems. -/
theorem exists_meetsGeneric_levelHook [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ B : ℤ, ∀ (c : ℝ) (hc : c < 0) (hc' : -c ≤ G.ε / 2) (m a : ℕ) [NeZero m] (ha : a < m)
      (hnm : |n| < q * m)
      (Δ : MultiAnalyticData ((G.system c hc hc' m a ha hnm).quadruple G.p
        ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)))
      (I : Finset ℤ), (∀ l ∈ I, B < q * a + l ∧ q * a + l + B < q * m) →
      ∀ Hδ, IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
        (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hδ →
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace
          ((G.system c hc hc' m a ha hnm).quadruple G.p
            ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).Surface
          ((G.system c hc hc' m a ha hnm).quadruple G.p
            ((G.system c hc hc' m a ha hnm).base_notMem G.picture G.gap)).d)),
        Plus.MeetsGeneric Δ O 0 2 3 (by decide) (by decide) (by decide)
          fun _ _ _ (J : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
                TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) =>
            ∀ l ∈ I, ∀ i : Fin q, l % q = ((i : ℕ) : ℤ) →
            ∀ Kab Kbc Kac : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
            LevelTriangles.HasCounts (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (fun v => G.F.coreGrading Hb v) (l / q) Kab Kbc Kac J
              ((G.system c hc hc' m a ha hnm).secondCorner i) →
            ∀ (lab : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) → ℤ) (t : ℤ),
            (∀ x, lab x = t ↔ (q : ZMod (n + q * m).natAbs) * surgeryLabel (n + q * m).natAbs
              (fractionalFamily G.F (G.δ c m a)) (familyLifts G.F M Hδ) x.1 =
                ((-(q * a + l) : ℤ) : ZMod (n + q * m).natAbs)) →
            ∀ f : ({x // lab x = t} →₀ MvPolynomial (Fin 1) (ZMod 2))
                →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
              (Gen G.F.lower G.F.core →₀ MvPolynomial (Fin 1) (ZMod 2)),
            (∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
              (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
                  (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) J
                  (LevelTriangles.selection (range ∘ G.F.lower)
                    (range ∘ fractionalFamily G.F (G.δ c m a)) (range ∘ G.F.core) G.F.wPoint
                    G.F.zPoint (fun v => G.F.coreGrading Hb v) (l / q)) x.1.1
                  ((G.system c hc hc' m a ha hnm).secondCorner i).1 v.1 //
                IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2)) →
            ∀ κ : ℤ, Function.Bijective
              (hookPart f (fun v => G.F.coreGrading Hb v.1 + κ) (l / q + κ)) := by
  obtain ⟨B, hB⟩ := G.exists_windowData hW hM hR
  refine ⟨q * B + |n|, fun c hc hc' m a _ ha hnm Δ I hI Hδ hδ => ?_⟩
  have D := G.system c hc hc' m a ha hnm
  set N := (n + q * m).natAbs with hNdef
  obtain ⟨Hw, x₀, hHw, hx₀, hcut, hwin⟩ := hB c hc hc' m a ha hnm
  obtain rfl := hHw.eq hδ
  have hN : (N : ℤ) = n + q * m := Int.natAbs_of_nonneg D.middleSlope_pos.le
  choose hrange E hE using fun o : {l // l ∈ I} => hwin N o.1 hN (hI _ o.2).1 (hI _ o.2).2
  let labN : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) → ZMod N := fun x =>
    (q : ZMod N) * surgeryLabel N (fractionalFamily G.F (G.δ c m a)) (familyLifts G.F M Hw) x.1
  let ls : {l // l ∈ I} → ZMod N := fun o => ((-(q * a + o.1) : ℤ) : ZMod N)
  let E' : ∀ o, ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) ≃
      {x // labN x ∈ ({ls o} : Set (ZMod N))} := fun o =>
    (E o).trans (Equiv.subtypeEquivRight fun x => by rw [hH]; exact mem_singleton_iff.symm)
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  let ks : {l // l ∈ I} → Fin q := fun o => ⟨(o.1 % q).toNat, by
    have := Int.emod_nonneg o.1 hq.ne'
    have := Int.emod_lt_of_pos o.1 hq
    omega⟩
  have hks : ∀ o, o.1 % (q : ℤ) = ((ks o : ℕ) : ℤ) := fun o =>
    (Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')).symm
  obtain ⟨O, hO, hodd⟩ := G.exists_meetsGeneric_hook hc hc' ha hnm Δ (lab := labN) hrange hks E'
    hE (θs := fun o => D.secondCorner (ks o)) fun o => rfl
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L', hL', ⟨T₀, hfam⟩, hodd'⟩ := hodd J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP
  refine ⟨L', hL', fun l hl i hi Kab Kbc Kac hcnt lab t hlab f hf κ => ?_⟩
  obtain rfl : ks ⟨l, hl⟩ = i := Fin.ext (Nat.cast_injective ((hks ⟨l, hl⟩).symm.trans hi))
  have hdisc : ∀ x y, minusDifferential (range ∘ G.F.lower)
      (range ∘ fractionalFamily G.F (G.δ c m a)) (fun _ : Fin 1 => G.F.wPoint) Kab
        (single x 1) y ≠ 0 → labN y = labN x := fun x y hne => by
    have : Finite (Gen G.F.lower (fractionalFamily G.F (G.δ c m a))) :=
      (finite_generators (D.isCurveFamily 0) (D.isCurveFamily 2)
        (D.crosses 0 2 (by decide))).to_subtype
    obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 hne
    rw [Finsupp.unique_single e, Fin.default_eq_zero,
      DiscLevels.coeff_minusDifferential (hcnt.finite_discs.1 x y)] at he
    obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero he
    obtain ⟨hlift, hdeg⟩ : (∀ k, IsCircleLift G.F.map (fractionalFamily G.F (G.δ c m a) k)
        (familyLifts G.F M Hw k)) ∧ ∀ k s, familyLifts G.F M Hw k (s + 2 * π) =
          familyLifts G.F M Hw k s + (update (fun _ => (0 : ℤ)) G.F.μ (n + q * m) k : ℤ) *
            (2 * π) := by
      have h := IsFractionalLift.family_lifts translateHeight_spec.2.1
        translateHeight_spec.1.continuous hM hHw
      rw [fractionalFamily_eq_update]
      exact ⟨fun k => (h k).1, fun k => (h k).2⟩
    refine congrArg ((q : ZMod N) * ·)
      (surgeryLabel_eq_of_whitneyClass G.F.isCurveFamily_lower (D.isCurveFamily 2)
        G.F.map_lower hlift hdeg (fun k => ?_) φ)
    rcases eq_or_ne k G.F.μ with rfl | hk
    · rw [Function.update_self, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd_self
    · rw [Function.update_of_ne hk, Int.cast_zero]
  obtain ⟨f₀, -, hbij, hcoeff, -⟩ := G.exists_hookMap hc hc' ha hnm (hrange ⟨l, hl⟩) (hks ⟨l, hl⟩)
    (E' ⟨l, hl⟩) (hE ⟨l, hl⟩) rfl Δ ho hM hHw hx₀ hcut hfam hcnt hdisc (hodd' ⟨l, hl⟩)
  -- the same coefficients on the same class
  let e : {x // lab x = t} ≃ {x // labN x ∈ ({ls ⟨l, hl⟩} : Set (ZMod N))} :=
    Equiv.subtypeEquivRight fun x => (hlab x).trans mem_singleton_iff.symm
  have h : hookPart f (fun v => G.F.coreGrading Hb v.1 + κ) (l / q + κ) =
      hookPart f₀ (fun v => G.F.coreGrading Hb v.1) (l / q) ∘ₗ
        (Finsupp.domLCongr e).toLinearMap :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun v => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, comp_apply, lsingle_apply,
        domLCongr_single, hookPart_single]
      rw [hf, hcoeff, add_sub_add_right_eq_sub]
      rfl
  rw [h]
  exact hbij.comp (Finsupp.domLCongr e).bijective

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
