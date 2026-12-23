/-
Classes of fields without zeros of a manifold cut into two handlebodies, read in degrees.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SourceDisc
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Counting classes of fields by degrees

Let a closed manifold with a frame be the union of the lower handlebodies of two gradient-like
fields along their common level.  A field without zeros lifts to spinors on both, and the factor
of the lifts is a map of the level to the circle.  A map of the level with degree zero along all
circles of one side extends without zeros over that side, so the class of the field is determined
by the class of the factor modulo those of degree zero on the one side and those of degree zero on
the other.

Turaev, *A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds*.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_extension_of_degree`: the extension.
* `FloerAnalysis.SpinClass.exists_injective_to_degreeQuotient`: the invariant.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- The classes of degree zero along the circles of a family. -/
def degreeKer {X : Type*} [TopologicalSpace X] {g : ℕ} (a : Fin g → C(Circle, X)) :
    Submodule ℤ (Bruschlinsky.H1 X) :=
  LinearMap.ker (LinearMap.pi fun i => Bruschlinsky.degree (a i))

/-- A class is there exactly when all its degrees vanish. -/
theorem mem_degreeKer {X : Type*} [TopologicalSpace X] {g : ℕ} {a : Fin g → C(Circle, X)}
    {u : C(X, Circle)} :
    Bruschlinsky.cls u ∈ degreeKer a ↔ ∀ i, Circle.degree (u.comp (a i)) = 0 := by
  simp [degreeKer, funext_iff]

namespace LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g)

/-- **Extension by degrees.**  A map of the level to the circle with degree zero along every
circle is the restriction of a function of the handlebody without zeros. -/
theorem exists_extension_of_degree {a : Fin g → C(Circle, F.level)}
    (ha : ∀ i, Injective (a i)) (har : ∀ i, range (Subtype.val ∘ a i) = F.circle i) {z : M}
    (hz : z ∈ F.level) (hzc : ∀ i, z ∉ F.circle i) {u : C(F.level, Circle)}
    (hu : ∀ i, Circle.degree (u.comp (a i)) = 0) :
    ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
      ∀ p (hp : p ∈ F.level), A p = u ⟨p, hp⟩ := by
  classical
  have : CompactSpace F.level := isCompact_iff_compactSpace.1 F.isClosed_level.isCompact
  choose φ hφ using fun i => Bruschlinsky.isNull_iff_degree_eq_zero.2 (hu i)
  -- an angle on the circles
  have hinj : Injective fun p : Fin g × Circle => a p.1 p.2 := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have hi : ((a i s : F.level) : M) ∈ F.circle i := har i ▸ mem_range_self s
    have hj : ((a j t : F.level) : M) ∈ F.circle j := har j ▸ mem_range_self t
    simp only at h
    rw [h] at hi
    obtain rfl := F.injective (tendsto_nhds_unique hi.2 hj.2)
    rw [ha i h]
  have hcont : Continuous fun p : Fin g × Circle => a p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i => (a i).continuous
  obtain ⟨H, hH⟩ := ContinuousMap.exists_extension' (hcont.isClosedEmbedding hinj)
    ⟨fun p => φ p.1 p.2, continuous_prod_of_discrete_left.2 fun i => (φ i).continuous⟩
  set u₁ : C(F.level, Circle) := ⟨fun p => u p * Circle.exp (-H p), by fun_prop⟩ with hu₁
  have hone : ∀ i s, u₁ (a i s) = 1 := fun i s => by
    have e : H (a i s) = φ i s := congrFun hH (i, s)
    show u (a i s) * Circle.exp (-H (a i s)) = 1
    rw [e, show u (a i s) = Circle.exp (φ i s) from hφ i s, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero]
  -- an angle near the circles
  set K : Set F.level := {p | 1 / 2 ≤ (u₁ p : ℂ).re}
  have hK : IsClosed K := isClosed_le continuous_const (by fun_prop)
  have harg : ContinuousOn (fun p => Complex.arg (u₁ p : ℂ)) K := fun p hp =>
    (ContinuousAt.comp (g := Complex.arg) (f := fun p => (u₁ p : ℂ))
      (Complex.continuousAt_arg (Or.inl (by
        have : (1 : ℝ) / 2 ≤ (u₁ p : ℂ).re := hp
        linarith))) (by fun_prop)).continuousWithinAt
  obtain ⟨H₂, hH₂⟩ := ContinuousMap.exists_restrict_eq hK
    ⟨K.domRestrict fun p => Complex.arg (u₁ p : ℂ), harg.domRestrict⟩
  set u₂ : C(F.level, Circle) := ⟨fun p => u₁ p * Circle.exp (-H₂ p), by fun_prop⟩ with hu₂
  set W : Set F.level := {p | 1 / 2 < (u₁ p : ℂ).re}
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1
    (show IsOpen W from isOpen_lt continuous_const (by fun_prop))
  have hnear : ∀ p ∈ W, u₂ p = 1 := fun p hp => by
    have hpK : p ∈ K := (show (1 : ℝ) / 2 < _ from hp).le
    have e : H₂ p = Complex.arg (u₁ p : ℂ) := DFunLike.congr_fun hH₂ ⟨p, hpK⟩
    show u₁ p * Circle.exp (-H₂ p) = 1
    rw [e, Circle.exp_neg, Circle.exp_arg, mul_inv_cancel]
  set q : M → ℂ := fun p => if hp : p ∈ F.level then (u₂ ⟨p, hp⟩ : ℂ) else 1
  have hq : ∀ p (hp : p ∈ F.level), q p = u₂ ⟨p, hp⟩ := fun p hp => dif_pos hp
  have hqc : ContinuousOn q F.level := continuousOn_iff_continuous_domRestrict.2 <| by
    rw [show F.level.domRestrict q = fun p : F.level => (u₂ p : ℂ) from
      funext fun p => hq p p.2]
    fun_prop
  obtain ⟨κ, hκ, -, -⟩ := F.exists_sourceFrame hz
    ((F.tendsto_atBot_of_level hz).resolve_right fun ⟨i, hi⟩ => hzc i hi)
  obtain ⟨A, hA, hA0, hAq⟩ := exists_extension hκ hqc
    (fun p hp => by rw [hq p hp]; exact Circle.coe_ne_zero _) hV (fun i p hp => by
      obtain ⟨s, rfl⟩ := (har i).ge hp
      have : a i s ∈ W := by
        show (1 : ℝ) / 2 < (u₁ (a i s) : ℂ).re
        rw [hone]
        norm_num
      rw [← hVW] at this
      exact this)
    fun p hp => by
      rw [hq p hp.1, hnear ⟨p, hp.1⟩ (hVW ▸ hp.2)]
      rfl
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq F.isClosed_level (H + H₂)
  refine ⟨fun p => A p * Complex.exp (G p * Complex.I), hA.mul (by fun_prop),
    fun p hp => mul_ne_zero (hA0 p hp) (Complex.exp_ne_zero _), fun p hp => ?_⟩
  have e : G p = H ⟨p, hp⟩ + H₂ ⟨p, hp⟩ := DFunLike.congr_fun hG ⟨p, hp⟩
  show A p * Complex.exp (G p * Complex.I) = _
  rw [hAq p hp, hq p hp, ← Circle.coe_exp, ← Circle.coe_mul, e]
  refine congrArg Subtype.val ?_
  show u ⟨p, hp⟩ * Circle.exp (-H ⟨p, hp⟩) * Circle.exp (-H₂ ⟨p, hp⟩) * _ = _
  rw [mul_assoc, mul_assoc, ← Circle.exp_add, ← Circle.exp_add,
    show -H ⟨p, hp⟩ + (-H₂ ⟨p, hp⟩ + (H ⟨p, hp⟩ + H₂ ⟨p, hp⟩)) = 0 by ring, Circle.exp_zero,
    mul_one]

end LowerFlow

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **The class is read in the degrees.**  The classes of fields without zeros embed in the
classes of maps of the level to the circle modulo those of degree zero along the circles of
either side. -/
theorem exists_injective_to_degreeQuotient
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g g' : ℕ}
    {w w' : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g) (G : LowerFlow w' g')
    (hcov : F.below ∪ G.below = univ) (hint : F.below ∩ G.below = F.level)
    (hlev : G.level = F.level) {a : Fin g → C(Circle, F.level)}
    {b : Fin g' → C(Circle, F.level)} (ha : ∀ i, Injective (a i)) (hb : ∀ j, Injective (b j))
    (har : ∀ i, range (Subtype.val ∘ a i) = F.circle i)
    (hbr : ∀ j, range (Subtype.val ∘ b j) = G.circle j) {z : M} (hz : z ∈ F.level)
    (hza : ∀ i, z ∉ F.circle i) (hzb : ∀ j, z ∉ G.circle j) :
    ∃ f : Manifold.VectorFieldClass (𝓡 3) M →
        Bruschlinsky.H1 F.level ⧸ (degreeKer a ⊔ degreeKer b), Injective f := by
  classical
  have hrep : ∀ s : Manifold.VectorFieldClass (𝓡 3) M, ∃ (u : ∀ x : M, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      Manifold.VectorFieldClass.mk u hu = s := fun s =>
    Quotient.inductionOn s fun v => ⟨v.1, v.2, rfl⟩
  choose u hu huc using hrep
  let n : Manifold.VectorFieldClass (𝓡 3) M → M → ℝ × ℂ := fun s x => frameCoord he x (u s x)
  have hn : ∀ s x, n s x ≠ 0 := fun s x => frameCoord_ne_zero he ((hu s).2.1 x)
  choose s₁ hs₁ l₁ using fun s =>
    F.exists_lift_below (continuous_frameCoord he (hu s).1) (hn s)
  choose s₂ hs₂ l₂ using fun s =>
    G.exists_lift_below (continuous_frameCoord he (hu s).1) (hn s)
  have hlb : ∀ p ∈ F.level, p ∈ F.below ∧ p ∈ G.below := fun p hp => hint.ge hp
  let φ : Manifold.VectorFieldClass (𝓡 3) M → M → ℂ := fun s x => spinorFactor (s₁ s x) (s₂ s x)
  have hφc : ∀ s, ContinuousOn (φ s) F.level := fun s =>
    continuousOn_spinorFactor ((hs₁ s).mono fun p hp => (hlb p hp).1)
      ((hs₂ s).mono fun p hp => (hlb p hp).2) fun p hp => (l₁ s p (hlb p hp).1).2
  have hφe : ∀ s, ∀ p ∈ F.level, s₂ s p = (φ s p * (s₁ s p).1, φ s p * (s₁ s p).2) :=
    fun s p hp => eq_spinorFactor (hn s p) (l₁ s p (hlb p hp).1).1 (l₁ s p (hlb p hp).1).2
      (l₂ s p (hlb p hp).2).1
  have hφ0 : ∀ s, ∀ p ∈ F.level, φ s p ≠ 0 := fun s p hp h0 =>
    (l₂ s p (hlb p hp).2).2 (by rw [hφe s p hp, h0]; simp)
  let c : Manifold.VectorFieldClass (𝓡 3) M → C(F.level, Circle) := fun s =>
    ⟨fun p => ⟨φ s p / (‖φ s p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hφ0 s p p.2))])⟩, by
      have h := (hφc s).domRestrict
      exact (h.div (Complex.continuous_ofReal.comp h.norm) fun p =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφ0 s p p.2))).subtype_mk _⟩
  refine ⟨fun s => Submodule.Quotient.mk (Bruschlinsky.cls (c s)), fun s t hst => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.eq _).1 hst.symm)
  obtain ⟨uA, rfl⟩ := Bruschlinsky.cls_surjective x
  set uB : C(F.level, Circle) := c t / (c s * uA) with huB
  have hBcls : Bruschlinsky.cls uB = y := by
    rw [huB, Bruschlinsky.cls_div, Bruschlinsky.cls_mul, sub_add_eq_sub_sub, ← hxy,
      add_sub_cancel_left]
  rw [← hBcls] at hy
  -- the two extensions
  obtain ⟨A, hA, hA0, hAe⟩ := F.exists_extension_of_degree ha har hz hza (mem_degreeKer.1 hx)
  let j : C(G.level, F.level) := ⟨fun p => ⟨p, hlev ▸ p.2⟩, by fun_prop⟩
  let b' : Fin g' → C(Circle, G.level) := fun i =>
    ⟨fun r => ⟨b i r, hlev.symm ▸ (b i r).2⟩, by fun_prop⟩
  obtain ⟨B, hB, hB0, hBe⟩ := G.exists_extension_of_degree (a := b')
    (fun i r r' h => hb i (Subtype.ext (congrArg (fun x : G.level => (x : M)) h :)))
      (fun i => hbr i)
    (hlev.symm ▸ hz) hzb (u := uB.comp j) fun i => mem_degreeKer.1 hy i
  have : CompactSpace F.level := isCompact_iff_compactSpace.1 F.isClosed_level.isCompact
  obtain ⟨R, hR⟩ := ContinuousMap.exists_restrict_eq F.isClosed_level
    (⟨fun p => Real.log ‖φ t p‖ - Real.log ‖φ s p‖,
      ((hφc t).domRestrict.norm.log fun p => norm_ne_zero_iff.2 (hφ0 t p p.2)).sub
        ((hφc s).domRestrict.norm.log fun p => norm_ne_zero_iff.2 (hφ0 s p p.2))⟩ :
      C(F.level, ℝ))
  let μ : M → ℂ := fun p => A p * (Real.exp (R p) : ℂ)
  let ν : M → ℂ := fun p => (B p)⁻¹
  have hμ : ContinuousOn μ F.below := hA.mul (by fun_prop)
  have hν : ContinuousOn ν G.below := hB.inv₀ hB0
  have hμ0 : ∀ p ∈ F.below, μ p ≠ 0 := fun p hp =>
    mul_ne_zero (hA0 p hp) (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
  have hν0 : ∀ p ∈ G.below, ν p ≠ 0 := fun p hp => inv_ne_zero (hB0 p hp)
  have hscale : ∀ (r : ℂ) (v : ℂ × ℂ), r ≠ 0 → v ≠ 0 → ((r * v.1, r * v.2) : ℂ × ℂ) ≠ 0 :=
    fun r v hr hv h => hv (Prod.ext
      ((mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hr)
      ((mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hr))
  rw [← huc s, ← huc t]
  refine mk_eq_mk_of_lifts he (hu s) (hu t) F.isClosed_below G.isClosed_below hcov (hs₁ s)
    (hs₂ s) (s₁' := fun p => (μ p * (s₁ t p).1, μ p * (s₁ t p).2))
    (s₂' := fun p => (ν p * (s₂ t p).1, ν p * (s₂ t p).2))
    ((hμ.mul (hs₁ t).fst).prodMk (hμ.mul (hs₁ t).snd))
    ((hν.mul (hs₂ t).fst).prodMk (hν.mul (hs₂ t).snd)) (l₁ s) (l₂ s)
    (fun p hp => ⟨(l₁ t p hp).1.mul _, hscale _ _ (hμ0 p hp) (l₁ t p hp).2⟩)
    (fun p hp => ⟨(l₂ t p hp).1.mul _, hscale _ _ (hν0 p hp) (l₂ t p hp).2⟩) fun p hp => ?_
  have hpl : p ∈ F.level := hint ▸ hp
  show φ s p = spinorFactor (μ p * (s₁ t p).1, μ p * (s₁ t p).2)
    (ν p * (s₂ t p).1, ν p * (s₂ t p).2)
  have e1 : ((ν p * (s₂ t p).1, ν p * (s₂ t p).2) : ℂ × ℂ) =
      (ν p * φ t p / μ p * (μ p * (s₁ t p).1), ν p * φ t p / μ p * (μ p * (s₁ t p).2)) := by
    rw [hφe t p hpl]
    have := hμ0 p hp.1
    refine Prod.ext ?_ ?_ <;> field_simp
  rw [e1, spinorFactor_mul (hscale _ _ (hμ0 p hp.1) (l₁ t p hp.1).2)]
  -- the factors agree
  have hexp : (Real.exp (R p) : ℂ) = (‖φ t p‖ : ℂ) / (‖φ s p‖ : ℂ) := by
    have e : R p = Real.log ‖φ t p‖ - Real.log ‖φ s p‖ := DFunLike.congr_fun hR ⟨p, hpl⟩
    rw [e, Real.exp_sub, Real.exp_log (norm_pos_iff.2 (hφ0 t p hpl)),
      Real.exp_log (norm_pos_iff.2 (hφ0 s p hpl)), Complex.ofReal_div]
  have hct : (c t ⟨p, hpl⟩ : ℂ) = c s ⟨p, hpl⟩ * A p * B p := by
    rw [hAe p hpl, hBe p (hlev.symm ▸ hpl), ← Circle.coe_mul, ← Circle.coe_mul]
    refine congrArg Subtype.val ?_
    show c t ⟨p, hpl⟩ = c s ⟨p, hpl⟩ * uA ⟨p, hpl⟩ * uB ⟨p, hpl⟩
    rw [huB, ContinuousMap.div_apply, ContinuousMap.mul_apply]
    exact (mul_div_cancel _ _).symm
  show φ s p = (B p)⁻¹ * φ t p / (A p * (Real.exp (R p) : ℂ))
  rw [hexp]
  have h1 : φ t p / (‖φ t p‖ : ℂ) = φ s p / (‖φ s p‖ : ℂ) * A p * B p := hct
  have := hA0 p hp.1
  have := hB0 p hp.2
  have ht0 : (‖φ t p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφ0 t p hpl))
  have hs0 : (‖φ s p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφ0 s p hpl))
  rw [div_eq_iff ht0] at h1
  generalize (‖φ t p‖ : ℂ) = Nt at h1 ht0 ⊢
  generalize (‖φ s p‖ : ℂ) = Ns at h1 hs0 ⊢
  rw [h1]
  field_simp

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
