import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.TorAmplitude
import Canon.Lemmas.DerivedGeometry.PointZeroRing

/-!
# Differentials that are a vector bundle

The Tor amplitude of the differentials of a semifree algebra is read off its linear complex.  So
the differentials are perfect of amplitude zero exactly when the algebra is smooth and classical.

## Main results

* `DerivedGeometry.FreeGenerators.hasTorAmplitude_differentialsModule_iff`: any amplitude;
* `DerivedGeometry.FreeGenerators.isPerfectOfTorAmplitude_zero_iff`: amplitude zero.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.FreeGenerators

open DGModule DG SemifreeModule

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The tensor product of the differentials with a dg module in degree zero, given by a module `V`
over `H₀`, is the linear complex with coefficients in `V`. -/
theorem homologyVanishes_tensorSemifree_iff {N : DGModule A.obj} (hN : ∀ n ≠ 0, N.deg n = ⊥)
    {V : Type u} [AddCommGroup V] [Module A.zeroHomology V] (e : N.carrier ≃+ V)
    (he : ∀ (a : A.obj.carrier) (x : N.carrier), e (a • x) = G.classZero a • e x) (d : ℕ) :
    (N.tensorSemifree G.differentialsModule).HomologyVanishes d ↔
      ∀ z : G.Index →₀ V, (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith V z = 0 →
        ∃ w : G.Index →₀ V, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith V w = z := by
  let D : (G.Index →₀ N.carrier) →+ (G.Index →₀ N.carrier) := N.tensorDiff G.differentialsModule
  let E : (G.Index →₀ N.carrier) ≃+ (G.Index →₀ V) := Finsupp.mapRange.addEquiv e
  have hE (x : G.Index →₀ N.carrier) : E (D x) = G.linearDWith V (E x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      ext j
      have hc := mem_cycles_zero_of_discrete hN c
      have h : D (Finsupp.single i c) = Finsupp.single i (N.d c) +
          ((0 : ℤ).negOnePow : ℤ) • N.rightMulVec 0 c (G.partialD (A.obj.d (G.gen i))) :=
        tensorDiff_single (F := G.differentialsModule) i hc.1
      rw [h, show N.d c = 0 from hc.2]
      simp [E, linearDWith_single, he, classZero_twistPow, classZero_partialD]
  have hdeg (m : ℕ) (x : G.Index →₀ N.carrier) :
      x ∈ N.tensorDegree G.differentialsModule m ↔ ∀ i, G.degree i ≠ m → E x i = 0 := by
    refine forall_congr' fun i => ?_
    show x i ∈ N.deg (m - G.degree i) ↔ (_ → e (x i) = 0)
    by_cases hi : G.degree i = m
    · subst hi
      simpa using (mem_cycles_zero_of_discrete hN (x i)).1
    · simp [hi, hN _ (show (m : ℤ) - G.degree i ≠ 0 by omega)]
  constructor
  · intro h z hz hzd
    obtain ⟨w, hw, hwz⟩ := h (x := E.symm z) ⟨(hdeg d _).2 (by simpa using hz), E.injective <|
      (hE _).trans ((congrArg _ (E.apply_symm_apply z)).trans (hzd.trans (map_zero E).symm))⟩
    exact ⟨E w, (hdeg (d + 1) w).1 hw,
      (hE w).symm.trans ((congrArg E hwz).trans (E.apply_symm_apply z))⟩
  · intro h x hx
    obtain ⟨w, hw, hwz⟩ := h (E x) ((hdeg d x).1 hx.1)
      ((hE x).symm.trans ((congrArg E hx.2).trans (map_zero E)))
    exact ⟨E.symm w, (hdeg (d + 1) _).2 (by simpa using hw), E.injective <|
      (hE _).trans ((congrArg _ (E.apply_symm_apply w)).trans hwz)⟩

/-- **The Tor amplitude of the differentials is read off the linear complex**: it lies in `[0, b]`
when the complex is exact above degree `b`, with coefficients in every module. -/
theorem hasTorAmplitude_differentialsModule_iff (b : ℕ) :
    G.differentialsModule.HasTorAmplitude 0 b ↔
      ∀ (V : Type u) [AddCommGroup V] [Module A.zeroHomology V] (d : ℕ), b < d →
        ∀ z : G.Index →₀ V, (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith V z = 0 →
          ∃ w : G.Index →₀ V, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith V w = z := by
  have hA (m : ℤ) (hm : m < 0) (a : A.obj.carrier) (ha : a ∈ A.obj.deg m) : a = 0 :=
    G.eq_zero_of_neg hm ha
  rw [hasTorAmplitude_iff_discrete hA]
  refine ⟨fun h V _ _ d hd => ?_, fun h N hN n hn => ?_⟩
  · have hV (n : ℤ) (hn : n ≠ 0) : zeroDeg V n = ⊥ := if_neg hn
    exact (G.homologyVanishes_tensorSemifree_iff (N := ofZeroHomology (fun m hm =>
      (Submodule.eq_bot_iff _).2 (hA m hm)) V) hV (AddEquiv.refl V) (fun _ _ => rfl) d).1
        (h _ hV d fun hd' => by
          have := hd'.2
          omega)
  · rcases lt_or_ge n 0 with hn0 | hn0
    · intro (x : G.Index →₀ N.carrier) hx
      obtain rfl : x = 0 := Finsupp.ext fun i => by
        have h : x i ∈ N.deg (n - G.degree i) := hx.1 i
        rwa [hN _ (by omega), AddSubgroup.mem_bot] at h
      exact zero_mem _
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
      exact (G.homologyVanishes_tensorSemifree_iff hN
        (AddEquiv.ofBijective (discreteHom hN) (discreteHom_bijective hN))
          (discreteHom_smul hN hA) d).2 (h _ d (by
            by_contra hd
            exact hn ⟨by omega, by omega⟩))

/-- **Smooth algebras by their differentials**: an algebra with `H₀` of finite type has perfect
differentials of Tor amplitude zero exactly when it is smooth and classical. -/
theorem isPerfectOfTorAmplitude_zero_iff [IsNoetherianRing k] [Algebra.FiniteType k A.zeroHomology]
    (hA : IsSemifree A) : (differentials A).IsPerfectOfTorAmplitude 0 0 ↔
      Algebra.Smooth k A.zeroHomology ∧
        ∀ q : ℤ, q ≠ 0 → (DGModule.self A.obj).HomologyVanishes q := by
  obtain ⟨G⟩ := nonempty_of_isSemifree hA
  have key := (Koszul.smooth_and_exact_iff_linearDWith G).trans
    (G.hasTorAmplitude_differentialsModule_iff 0).symm
  refine ⟨fun ⟨Q, hQ, _, hamp⟩ => ?_, fun ⟨hsm, hv⟩ => ?_⟩
  · obtain ⟨hsm, hac⟩ := key.2 <| G.hasTorAmplitude_of_resolution hQ hamp
      G.isSemifreeResolution_differentialsModule
    refine ⟨hsm, fun q hq z hz => ?_⟩
    rcases lt_or_ge q 0 with hq0 | hq0
    · rw [G.eq_zero_of_neg hq0 hz.1]
      exact zero_mem _
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
      exact hac d (by omega) z hz.1 hz.2
  · have hac (q : ℕ) (hq : 1 ≤ q) (z) (hz : z ∈ A.obj.deg q) (hdz : A.obj.d z = 0) :
        ∃ w ∈ A.obj.deg ((q : ℤ) + 1), A.obj.d w = z := hv q (by omega) ⟨hz, hdz⟩
    obtain ⟨Q, hQ, hfin, -⟩ := isQuasiSmoothAlgebra_of_smooth_zeroHomology hA hac
    exact ⟨Q, hQ, hfin, G.hasTorAmplitude_of_resolution
      G.isSemifreeResolution_differentialsModule (key.1 ⟨hsm, hac⟩) hQ⟩

end DerivedGeometry.FreeGenerators
