/-
Generic ends and counts of the twisted diagram without left turns.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SeamTop
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TwistedProductCorners
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TwistedTriangle
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs

/-!
# The ends and counts at the end of the bridge

On data of the quadruple of the twisted system without left turns that mark the basepoint `w`,
there are generic sets of paths of the three pairs of the second map at which the discs of the
middle pair are good and have their ends at the three points at every truncation, and at which
generic families have the ends of the triangles and the counts of every level at every second
corner.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_generic_levelEnds`: the generic sets.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag HeegaardFloer

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace KnotFloer.SurgeryFormula.SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The ends and counts of the diagram without left turns**: generic paths of the three pairs
and generic families have them at every truncation, level and corner. -/
theorem exists_generic_levelEnds [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    {c : ℝ} (hc : c < 0) (hc' : -c ≤ G.ε / 2) {m : ℕ} [NeZero m] (hm : 0 < m) (hnm : |n| < q * m)
    {Hb H : Fin (G.t + 1) → ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (Δ : MultiAnalyticData ((G.system c hc hc' m 0 hm hnm).quadruple G.p
      ((G.system c hc hc' m 0 hm hnm).base_notMem G.picture G.gap)))
    (hw : G.F.wPoint ∈ Δ.marked) :
    ∃ S₁ S₂ S₃ : ((G.system c hc hc' m 0 hm hnm).quadruple G.p
        ((G.system c hc hc' m 0 hm hnm).base_notMem G.picture G.gap)).PathOn → Prop,
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath S₁ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath S₂ ∧
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath S₃ ∧
      ∀ J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
        (Δ.pairData 0 2 (by decide)).IsPath J₁ → (Δ.pairData 2 3 (by decide)).IsPath J₂ →
        (Δ.pairData 0 3 (by decide)).IsPath J₃ → S₁ J₁ → S₂ J₂ → S₃ J₃ →
        Δ.IsGoodPath 3 0 2 (by decide) J₁ ∧
        (∀ N : ℕ, DiscEnds (baseValue N) G.F.lower (fractionalFamily G.F (G.δ c m 0))
          (twistedPoints G.F G.p) J₁) ∧
        (∀ N : ℕ, DiscEnds (baseValue N) G.F.lower G.F.core (twistedPoints G.F G.p) J₃) ∧
        HoldsForGenericTriangleFamily
          (range ∘ ((G.system c hc hc' m 0 hm hnm).quadruple G.p
            ((G.system c hc hc' m 0 hm hnm).base_notMem G.picture G.gap)).curve 0)
          (range ∘ ((G.system c hc hc' m 0 hm hnm).quadruple G.p
            ((G.system c hc hc' m 0 hm hnm).base_notMem G.picture G.gap)).curve 2)
          (range ∘ ((G.system c hc hc' m 0 hm hnm).quadruple G.p
            ((G.system c hc hc' m 0 hm hnm).base_notMem G.picture G.gap)).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃
          fun (L : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
                TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) =>
            (∀ N : ℕ, TriangleEnds (baseValue N) G.F.lower (fractionalFamily G.F (G.δ c m 0))
              G.F.core (twistedPoints G.F G.p) J₁ J₂ J₃ L) ∧
            ∀ (s : ℤ) (r : Fin q), LevelTriangles.HasCounts (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
              (G.F.coreGrading Hb) s J₁ J₂ J₃ L
              ((G.system c hc hc' m 0 hm hnm).secondCorner r) := by
  classical
  have D := G.system c hc hc' m 0 hm hnm
  have hp := D.base_notMem G.picture G.gap
  have hadm : (D.quadruple G.p hp).IsAdmissible := D.isAdmissible_quadruple G.picture G.gap hp
  -- the triple at `w` on the same data
  let Δf := Δ.face ![0, 2, 3] (by decide) (by norm_num)
  have hcurve : ∀ i : Fin 3, (D.second.wTriple D.radius_ne).curve i =
      (D.quadruple G.p hp).curve (![0, 2, 3] i) := fun i => by fin_cases i <;> rfl
  let Δw : MultiAnalyticData (D.second.wTriple D.radius_ne) :=
    { marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      exists_isNearlySymmetric := Δf.exists_isNearlySymmetric.imp fun J hJ i j => by
        rw [hcurve i, hcurve j]; exact hJ i j
      meetsEveryRegion := fun p hp' => by
        simp only [hcurve] at hp' ⊢
        exact Δf.meetsEveryRegion p hp'
      w_mem := fun _ => hw
      disjoint_closure := fun i => by rw [hcurve i]; exact Δf.disjoint_closure i }
  choose C₁ C₂ C₃ hC₁ hC₂ hC₃ hC using fun sr : ℤ × Fin q =>
    G.exists_generic_counts ho hc hc' hm hnm (k := sr.2) (θ := D.secondCorner sr.2) rfl Δ hz hW Δw
      rfl rfl rfl sr.1
  obtain ⟨R, hR, hF⟩ := Plus.exists_generic_families Δ MinusParity.systemInputs rfl hadm
    (Plus.hasPlusTriangleFacts _ Δ rfl hadm) (0 : Fin 1)
  have hgood := Δ.holdsForGenericPath_isGoodPath (p := 3) (by norm_num) ENNReal.ofNat_ne_top
    (show (0 : Fin 4) ≠ 2 by decide) (hadm.pair (by decide))
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : (D.quadruple G.p hp).PathOn → Prop,
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath S₁ ∧ ∀ P, S₁ P →
      Δ.IsGoodPath 3 0 2 (by decide) P ∧ R 0 2 (by decide) P ∧ ∀ sr, C₁ sr P :=
    ⟨_, (Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall (ι := Option (Option (ℤ × Fin q)))
      (P := fun o P => o.elim (Δ.IsGoodPath 3 0 2 (by decide) P)
        fun o => o.elim (R 0 2 (by decide) P) fun sr => C₁ sr P)
      (fun o => by rcases o with _ | _ | sr; exacts [hgood, hR 0 2 (by decide), hC₁ sr]),
      fun P hP => ⟨hP none, hP (some none), fun sr => hP (some (some sr))⟩⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : (D.quadruple G.p hp).PathOn → Prop,
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath S₂ ∧ ∀ P, S₂ P →
      R 2 3 (by decide) P ∧ ∀ sr, C₂ sr P :=
    ⟨_, (Δ.pairData 2 3 (by decide)).holdsForGenericPath_forall (ι := Option (ℤ × Fin q))
      (P := fun o P => o.elim (R 2 3 (by decide) P) fun sr => C₂ sr P)
      (fun o => by rcases o with _ | sr; exacts [hR 2 3 (by decide), hC₂ sr]),
      fun P hP => ⟨hP none, fun sr => hP (some sr)⟩⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : (D.quadruple G.p hp).PathOn → Prop,
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath S₃ ∧ ∀ P, S₃ P →
      R 0 3 (by decide) P ∧ ∀ sr, C₃ sr P :=
    ⟨_, (Δ.pairData 0 3 (by decide)).holdsForGenericPath_forall (ι := Option (ℤ × Fin q))
      (P := fun o P => o.elim (R 0 3 (by decide) P) fun sr => C₃ sr P)
      (fun o => by rcases o with _ | sr; exacts [hR 0 3 (by decide), hC₃ sr]),
      fun P hP => ⟨hP none, fun sr => hP (some sr)⟩⟩
  refine ⟨S₁, S₂, S₃, hS₁.1, hS₂.1, hS₃.1, fun J₁ J₂ J₃ p₁ p₂ p₃ s₁ s₂ s₃ => ?_⟩
  obtain ⟨g₁, r₁, c₁⟩ := hS₁.2 J₁ s₁
  obtain ⟨r₂, c₂⟩ := hS₂.2 J₂ s₂
  obtain ⟨r₃, c₃⟩ := hS₃.2 J₃ s₃
  -- paths of the other pairs
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ Filter.univ_mem (ι := Unit)
    (fun _ i j h => R i j h) fun _ i j h => hR i j h
  let J : Fin 4 → Fin 4 → (D.quadruple G.p hp).PathOn := fun i j =>
    if i = 0 ∧ j = 2 then J₁ else if i = 2 ∧ j = 3 then J₂ else if i = 0 ∧ j = 3 then J₃
      else J' i j
  have hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) ∧ R i j h (J i j) := by
    intro i j h
    by_cases e₁ : i = 0 ∧ j = 2
    · rw [show J i j = J₁ from if_pos e₁]
      obtain ⟨rfl, rfl⟩ := e₁
      exact ⟨p₁, r₁⟩
    by_cases e₂ : i = 2 ∧ j = 3
    · rw [show J i j = J₂ from (if_neg e₁).trans (if_pos e₂)]
      obtain ⟨rfl, rfl⟩ := e₂
      exact ⟨p₂, r₂⟩
    by_cases e₃ : i = 0 ∧ j = 3
    · rw [show J i j = J₃ from ((if_neg e₁).trans (if_neg e₂)).trans (if_pos e₃)]
      obtain ⟨rfl, rfl⟩ := e₃
      exact ⟨p₃, r₃⟩
    rw [show J i j = J' i j from ((if_neg e₁).trans (if_neg e₂)).trans (if_neg e₃)]
    exact ⟨(hJ' i j h).2.1, (hJ' i j h).2.2 ()⟩
  obtain ⟨F, hFgen, hFfam, hd, hQ⟩ := hF J hJ
  obtain ⟨L₀, hL₀⟩ := HS.exists_families Δ (fun i j h => (hJ i j h).1) (ι := Unit)
    (fun _ => F) fun _ => hFgen
  have hpt : ∀ x : ℝ, |x| = 1 / 4 → ∀ i, G.F.band G.F.μ (G.F.s₀, x) ∉
      circleSet (IsTwistedSystem.families G.F G.φ G.γ (G.δ c m 0) i) := by
    intro x hx i h
    rcases eq_or_ne i 3 with rfl | hi
    · exact band_radius_notMem_core (fun e => by norm_num [e] at hx)
        (hx.trans_lt (by norm_num)) h
    · refine D.segment_notMem hx.le ?_
      fin_cases i
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h, absurd rfl hi]
  have hwp : ∀ i, (G.F.band G.F.μ (G.F.s₀, -(1 / 4)) : G.S) ∉
      circleSet (IsTwistedSystem.families G.F G.φ G.γ (G.δ c m 0) i) := hpt _ (by norm_num)
  have hzp : ∀ i, (G.F.band G.F.μ (G.F.s₀, 1 / 4) : G.S) ∉
      circleSet (IsTwistedSystem.families G.F G.φ G.γ (G.δ c m 0) i) := hpt _ (by norm_num)
  have hJp : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) := fun i j h => (hJ i j h).1
  have hdisc := fun (N : ℕ) (j : Fin 4) (h : 0 < j) =>
    (hd N j h).add_points (u' := baseValue N) (f := fun _ => 0) (fun _ => rfl)
      weight_baseValue_eq_zero
      (threePoints_offCurves (M := D.quadruple G.p hp) (0 : Fin 1) hwp hzp 0 j)
      fun x y t a k => threePoints_disc_nonneg (M := D.quadruple G.p hp) Δ (0 : Fin 1) hwp hzp h
        (hJp 0 j h) t a (k := k)
  obtain ⟨K₀, hK₀⟩ := Δ.exists_isNearlySymmetric
  refine ⟨g₁, fun N => hdisc N 2 (by decide), fun N => hdisc N 3 (by decide), ?_⟩
  intro τ hτ
  obtain ⟨hne, U, hU, hUd, hUF⟩ := holdsForGenericTriangleFamily_forall (hK₀ 0 2).1 (hK₀ 2 3).1
    p₁ p₂ p₃ (ι := Option (ℤ × Fin q)) (P := fun o
        (L : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) =>
      o.elim (F 0 2 3 L) fun sr => LevelTriangles.HasCounts (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) G.F.wPoint G.F.zPoint
        (G.F.coreGrading Hb) sr.1 J₁ J₂ J₃ L (D.secondCorner sr.2))
    (fun o => by
      rcases o with _ | sr
      exacts [hFgen 0 2 3 (by decide) (by decide),
        hC sr J₁ J₂ J₃ (c₁ sr) (c₂ sr) (c₃ sr)]) τ hτ
  refine ⟨hne, U, hU, hUd, fun L hL => ⟨fun N => ?_, fun s r => hUF L hL (some (s, r))⟩⟩
  let L' : Fin 4 → Fin 4 → Fin 4 → (D.quadruple G.p hp).FamilyOn := fun i j l =>
    if i = 0 ∧ j = 2 ∧ l = 3 then L.1 else L₀ i j l
  have hL' : ∀ i j l, i < j → j < l → F i j l (L' i j l) := by
    intro i j l hij hjl
    by_cases e : i = 0 ∧ j = 2 ∧ l = 3
    · rw [show L' i j l = L.1 from if_pos e]
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact hUF L hL none
    · rw [show L' i j l = L₀ i j l from if_neg e]
      exact hL₀ () i j l hij hjl
  exact threePoints_triangleEnds (M := D.quadruple G.p hp) Δ (0 : Fin 1) hwp hzp (J := J)
    (L := L') (i := 0) (j := 2) (o := 3) (by decide) (by decide) hJp
    (hFfam 0 2 3 _ (by decide) (by decide) (hL' 0 2 3 (by decide) (by decide)))
    ((hQ L' hL').1 0 2 3 (by decide) (by decide) N)

end KnotFloer.SurgeryFormula.SurgeryGeometry

end
