/-
Lemmas only: near the complex structure the triangles at the top of two waves are an isomorphism.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Matching
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.GuardAntichain
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.WaveUnits
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.SphereHomology
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Triangles at the top of two waves

In a multi-diagram with one basepoint let two families be waves of a band family and let the
generators of a third with the first wave correspond to those with the second along short
triangular regions at the tops.  Points outside the bands that guard the loops and tell the
generators apart make the triangles through the top an isomorphism of chain complexes at regular
paths near the complex structure (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Proposition 9.8).

## Main results

* `FurtherTheory.FloerNaturality.exists_nhds_forall_bijective_waves`: the isomorphism.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Degeneration FloerTheory
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topPoint abs_wave_le)
open FloerAnalysis.FlavourLevels (HasDomainAntichain HasStrongDomainAntichain IsClassClosed)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- The indices of three families. -/
theorem injective_three {N : ℕ} {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    Injective ![i, j, l] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

variable {N : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hk : M.k = 1) (m : Fin M.k)
  {K₀ : Set M.Surface} {G : Fin M.d → ℝ × ℝ → M.Surface} (hG : IsBandFamily K₀ G)
  (hwK : range M.w ⊆ K₀) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
  (hne : v ≠ v') (hj : M.curve j = bandCurve G v) (hl : M.curve l = bandCurve G v')
  {θ : M.Generator j l} (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v'))
  {S : Set (M.Generator i j)} {S' : Set (M.Generator i l)}
  (hS : HasDomainAntichain (M.pair i j hij) S) (hS₁ : IsClassClosed (M.pair i j hij) S)
  (hS' : IsClassClosed (M.pair i l hil) S')
  {Q : Set M.Surface} (hQf : Q.Finite) (hQK : Q ⊆ K₀) (hQ : ∀ p ∈ Q, p ∉ circleSet (M.curve i))
  (hwQ : range M.w ⊆ Q) [Fact (1 ≤ (3 : ℝ≥0∞))] (e : S ≃ S') {ε : ℝ} (hε : 0 < ε)
  (hreg : ∀ x : S, ∃ (τ : Equiv.Perm (Fin M.d)) (r r' : Fin M.d → M.Surface),
    x.1.1 = SymmetricProductSpace.mk r ∧ (e x).1.1 = SymmetricProductSpace.mk r' ∧
      ∀ k, HasWaveRegion' G (M.curve i) ε v v' k (τ k) (r k) (r' k))
  (hsep : ∀ (y y' : S) (φ : WhitneyClass (torus (range ∘ M.curve i))
      (torus (range ∘ M.curve l)) (e y).1.1 (e y').1.1)
    (g : M.Surface → ℤ), IsDomain (range ∘ M.curve i) (range ∘ M.curve l) φ g →
      (∀ p ∈ Q, g p = 0) → y = y')
  {F : Flavour}
  (hflav : (BddBelow F.levels ∧ HasLoopGuard (M.pair i l hil) (range M.w) Q S') ∨
    (HasStrongDomainAntichain (M.pair i j hij) S ∧ HasLoopGuard (M.pair i l hil) ∅ Q S'))

include hG hwK hv hv' hne hj hl hθ hS hS₁ hS' hQf hQK hQ hwQ hε hreg hsep hflav hk

/-- **The triangles at the top of two waves near the complex structure are an isomorphism of
chains.** -/
theorem exists_nhds_forall_bijective_waves :
    ∃ O ∈ 𝓝 (complexStructurePath (d := M.d) (SymmetricProductSpace M.Surface M.d)),
      ∀ L : Fin N → Fin N → M.PathOn, L i j ∈ O → L j l ∈ O → L i l ∈ O →
        Δ.IsRegularPath 3 i j hij (L i j) → Δ.IsRegularPath 3 j l hjl (L j l) →
        Δ.IsRegularPath 3 i l hil (L i l) →
        (∀ y k, DiscLevels.count (M.curve j) (M.curve l) (M.w m) (L j l) θ y k = 0) →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (L i j) (L j l) (L i l) P →
          ∃ K, P K ∧ Δ.IsRegularFamily 3 L i j l K ∧
            levelMap (fun (x : S) (v : S') => triangleLevelCount (range ∘ M.curve i)
                (range ∘ M.curve j) (range ∘ M.curve l) (M.w m) K x.1.1 θ.1 v.1.1) F.levels ∘ₗ
              levelDifferential (fun x y : S => DiscLevels.count (M.curve i) (M.curve j) (M.w m)
                (L i j) x.1 y.1) F.levels =
            levelDifferential (fun x y : S' => DiscLevels.count (M.curve i) (M.curve l) (M.w m)
                (L i l) x.1 y.1) F.levels ∘ₗ
              levelMap (fun (x : S) (v : S') => triangleLevelCount (range ∘ M.curve i)
                (range ∘ M.curve j) (range ∘ M.curve l) (M.w m) K x.1.1 θ.1 v.1.1) F.levels ∧
            Function.Bijective (levelMap (fun (x : S) (v : S') =>
              triangleLevelCount (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
                (M.w m) K x.1.1 θ.1 v.1.1) F.levels) ∧
            Function.Bijective (levelMap (fun (v : S') (x : S) =>
              triangleLevelCount (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
                (M.w m) K x.1.1 θ.1 v.1.1) F.levels) ∧ HasPartnerTriangles m K θ S S' := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  set D := M.face ![i, j, l] (injective_three hij hjl hil) (by norm_num) with hD
  set Δ' := Δ.face ![i, j, l] (injective_three hij hjl hil) (by norm_num) with hΔ'
  have hoff : ∀ p ∈ Q, ∀ (a : Fin 3) k, p ∉ range (D.curve a k) := by
    have hband : ∀ u : ℝ × ℝ, |u.1| + |u.2| < 1 → ∀ p ∈ Q, ∀ k, p ∉ range (bandCurve G u k) := by
      intro u hu p hp k hm
      rw [hG.range_bandCurve] at hm
      obtain ⟨t, rfl⟩ := hm
      exact hG.notMem k (t, wave u t) ((abs_wave_le _ t).trans_lt hu) (hQK hp)
    intro p hp a k hm
    fin_cases a
    · exact hQ p hp (mem_iUnion.2 ⟨k, hm⟩)
    · exact hband v hv p hp k (hj ▸ hm)
    · exact hband v' hv' p hp k (hl ▸ hm)
  have hall : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
  have hguard : HasLoopGuard (D.pair 0 2 h02) (range D.w) Q S' :=
    hflav.elim And.right fun h => h.2.mono (empty_subset _) Subset.rfl
  have hadm : (D.pair 1 2 h12).IsAdmissible := by
    have hGw : IsBandFamily (range M.w) G :=
      ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (hwK h)⟩
    obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave (D := D.pair 1 2 h12) hGw hv hv'
      hne (fun k => congrArg range (congrFun hj k)) fun k => congrArg range (congrFun hl k)
    obtain ⟨R, -⟩ := hG'.exists_pairRealisation
    exact INV.isAdmissible_of_pairRealisation' R
  have hanti : ∀ (x : D.Generator 0 1) (θ' : D.Generator 1 2), ∀ y ∈ S',
      TriangleLevels.HasTriangleAntichain (D := D) (i := 0) (j := 1) (l := 2)
        (TriangleLevels.topZone G ε v v') x θ' y := fun x θ' y hy =>
    TriangleLevels.hasTriangleAntichain_topZone_of_loopGuard (D := D) h01 h12 h02 hall hG hv hv'
      hne hj hl hwK hε hguard subset_rfl hQK hQ x θ' hy
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_bijective_levelMap (D := D) Δ' h01 h12 h02 hall hk m
    hS hS₁ (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ)
    (fun _ _ _ => iff_of_true trivial trivial) hS'
    (fun x _ θ' _ y hy => (hanti x θ' y hy).mono (empty_subset _)) (θ := θ) trivial e
    (fun x => by
      obtain ⟨τ, r, r', hx, hy, hr⟩ := hreg x
      exact TriangleLevels.hasSmallTriangles_of_waveRegions (D := D) (i := 0) (j := 1) (l := 2) hG
        hwK hv hv' hj hl hθ τ hx hy hr (hanti _ θ _ (e x).2)) hQf hoff (hwQ (mem_range_self m))
    (exists_loop_of_waves (D := D) (j := 1) (l := 2) hG hv hv' hj hl hQK hne θ)
    (fun x => by
      obtain ⟨τ, r, r', hx, hy, hr⟩ := hreg x
      exact exists_class_of_waveRegions (D := D) (i := 0) (j := 1) (l := 2) hG hv hv' hj hl hQK hθ
        hoff τ hx hy hr) hsep hflav
  exact ⟨O, hO, fun L h₁ h₂ h₃ r₁ r₂ r₃ => h (fun a b => L (![i, j, l] a) (![i, j, l] b)) h₁ h₂ h₃
    ⟨r₁.path, r₁.regular, r₁.regular_reverse⟩ ⟨r₂.path, r₂.regular, r₂.regular_reverse⟩
    ⟨r₃.path, r₃.regular, r₃.regular_reverse⟩⟩

end FurtherTheory.FloerNaturality

end
