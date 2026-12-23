/-
Circle maps on the surface of a turned two-handle triple that extend over a handlebody less a knot.
-/
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.DualMap
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.CircleExtension
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.SurgeredDiagram

/-!
# Extension of circle maps over a handlebody without a knot

A circle map on the common surface of a turned two-handle triple, of degree zero on the circles
that bound discs off the knot, extends over the upper body without the knot.

## Main result

* `FurtherProofs.ContactClass.DualCore.IsCoreSystem.exists_extension`
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

/-- A self-map of the circle that omits `-1` or is constant there has degree zero. -/
theorem degree_eq_zero_of_neg_one {f : C(Circle, Circle)}
    (hf : (∀ z, f z ≠ -1) ∨ ∀ z, f z = -1) : Circle.degree f = 0 := by
  obtain hf | hf := hf
  · have hm : ∀ z, (f z : ℂ) ∈ Complex.slitPlane := fun z =>
      Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hf z (by
        rw [← Circle.exp_arg (f z), h]
        exact Circle.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]; rfl)),
        Circle.coe_ne_zero _⟩
    have hF : Continuous fun t : ℝ => Complex.arg (f (Circle.exp t)) :=
      continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hm _)).comp
        (f := fun t : ℝ => (f (Circle.exp t) : ℂ)) (by fun_prop)
    exact Circle.degree_eq_of_lift hF (fun t => Circle.exp_arg _) (t := 0) (by simp)
  · rw [show f = .const Circle (-1) from ContinuousMap.ext hf, Circle.degree_const]

/-- The second of two curves with one image is the first with a new parameter. -/
theorem exists_comp_eq_of_range_eq {S : Type*} [TopologicalSpace S] [T2Space S]
    {β γ : C(Circle, S)} (hβ : Injective β) (h : range γ ⊆ range β) :
    ∃ φ : C(Circle, Circle), β.comp φ = γ := by
  have he : IsEmbedding β := (β.continuous.isClosedEmbedding hβ).isEmbedding
  choose φ hφ using fun z => h ⟨z, rfl⟩
  exact ⟨⟨φ, he.continuous_iff.2 (by convert γ.continuous using 1; exact funext hφ)⟩,
    ContinuousMap.ext hφ⟩

/-- A circle map on the surface of degree zero on the circles that are not dual to the knot
extends over the upper body without the knot. -/
theorem IsCoreSystem.exists_extension (hs : IsCoreSystem σ b g)
    {i : C(D₀.Surface, ↥(D.upperBody \ range (K 0)))}
    (hi : ∀ x, (i x : X.carrier) = surfaceMap σ x) (w : C(D₀.Surface, Circle))
    (hw : ∀ k : Fin n, Circle.degree (w.comp (b k.succ)) = 0) :
    ∃ V : C(↥(D.upperBody \ range (K 0)), Circle), V.comp i = w := by
  obtain ⟨E, hE, -, hEU⟩ := exists_dualTube σ
  obtain ⟨u, hu, hu1⟩ := exists_dualMap (hs.smooth 0).2
  have hoff : ∀ {γ : C(Circle, D₀.Surface)}, Disjoint (range γ) (range (g 0)) →
      Circle.degree (u.comp γ) = 0 := fun h' => degree_eq_zero_of_neg_one <| .inl fun z hz =>
    disjoint_left.1 h' ⟨z, rfl⟩ ((hu _).1 hz)
  -- the map `u` extends through the surgered manifold
  obtain ⟨V, hV⟩ : ∃ V : C(↥(D.upperBody \ range (K 0)), Circle), ∀ x, V (i x) = u x := by
    obtain ⟨r, hr⟩ := hs.range_snd
    have hc : ∀ j, Continuous (D₀.upper j) := fun j =>
      D₀.isDiagram.complexStructure.isEmbedding.continuous_iff.2
        (D₀.isDiagram.isPointed.upper_isEmbedding j).continuous
    obtain ⟨V₀, hV₀⟩ := DualCore.exists_extension D₀ u (b := fun j => ⟨D₀.upper j, hc j⟩)
      (fun _ => rfl) fun j => by
        have hj : ∀ z, D₀.upper j z ∈ range (g (r.symm j)) := fun z => by
          rw [hr, Equiv.apply_symm_apply]
          exact ⟨z, rfl⟩
        by_cases h0 : r.symm j = 0
        · exact degree_eq_zero_of_neg_one <| .inr fun z => (hu _).2 (h0 ▸ hj z)
        · refine hoff ((hs.disjoint _ _ h0).2.1.mono_left ?_)
          rintro _ ⟨z, rfl⟩
          exact hj z
    have hcont : Continuous fun y : ↥(D.upperBody \ range (K 0)) => E.toBase.symm y :=
      continuous_iff_continuousAt.2 fun y =>
        (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (E.isLocalDiffeomorphAt_toBase
          (by rw [← E.toBase_mem_core_iff, Equiv.apply_symm_apply]; exact y.2.2))).continuousAt.comp
            continuousAt_subtype_val
    refine ⟨V₀.comp ⟨fun y => ⟨E.toBase.symm y, (hEU _).2 (by
      rw [Equiv.apply_symm_apply]; exact y.2.1)⟩, hcont.subtype_mk _⟩, fun x => hV₀ x _ ?_⟩
    exact (Equiv.symm_apply_eq _).2 ((hi x).trans (hE x).symm)
  -- the correction of `w` by a power of `u`
  set m := Circle.degree (w.comp (b 0))
  set ε := Circle.degree (u.comp (b 0)) with hε
  have hε1 : ε * ε = 1 := by
    have := hu1 (b 0) (hs.smooth 0).1 (fun s t => by rw [eq_comm, hs.apply_eq_iff, and_comm])
      (by rw [Reflection.crossingSign_swap]; exact neg_ne_zero.2 hs.crossing)
    obtain h' | h' := Int.natAbs_eq ε <;> rw [h', hε, this] <;> rfl
  let w' : C(D₀.Surface, Circle) := ⟨fun x => w x ^ (1 : ℤ) * u x ^ (-(m * ε)), by fun_prop⟩
  have hw' : ∀ k, Circle.degree (w'.comp (b k)) = 0 := fun k => by
    refine (Circle.degree_zpow_mul_zpow (w.comp (b k)) (u.comp (b k)) 1 (-(m * ε))).trans ?_
    obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_eq_succ
    · linear_combination -m * hε1
    · rw [hw, hoff (hs.disjoint _ _ k.succ_ne_zero).2.2]
      simp
  -- the corrected map extends through the handlebody itself
  obtain ⟨V₁, hV₁⟩ : ∃ V : C(D.upperBody, Circle), ∀ x (y : D.upperBody),
      (y : X.carrier) = surfaceMap σ x → V y = w' x := by
    obtain ⟨r, hr⟩ := hs.range_fst
    set e := σ.surfaceEquiv.1
    have hι := D.isDiagram.complexStructure.isEmbedding
    have hc : ∀ j, Continuous (D.upper j) := fun j =>
      hι.continuous_iff.2 (D.isDiagram.isPointed.upper_isEmbedding j).continuous
    obtain ⟨V, hV⟩ := DualCore.exists_extension D (w'.comp (e.symm : C(D.Surface, D₀.Surface)))
      (b := fun j => ⟨D.upper j, hc j⟩) (fun _ => rfl) fun j => by
        obtain ⟨φ, hφ⟩ := exists_comp_eq_of_range_eq (β := b (r.symm j))
          (γ := (e.symm : C(D.Surface, D₀.Surface)).comp ⟨D.upper j, hc j⟩)
          (hs.smooth _).1.isEmbedding.injective (by
            rintro _ ⟨z, rfl⟩
            obtain ⟨t, ht⟩ := (hr (r.symm j)).superset ⟨z, by rw [Equiv.apply_symm_apply]⟩
            exact ⟨t, e.injective ((hι.injective ht).trans (e.apply_symm_apply _).symm)⟩)
        rw [ContinuousMap.comp_assoc, ← hφ, ← ContinuousMap.comp_assoc, Circle.degree_comp, hw',
          zero_mul]
    exact ⟨V, fun x y hy => (hV (e x) y hy).trans (congrArg w' (e.symm_apply_apply x))⟩
  refine ⟨⟨fun y => V₁ ⟨y, y.2.1⟩ * V y ^ (m * ε), by fun_prop⟩, ContinuousMap.ext fun x => ?_⟩
  change V₁ _ * V (i x) ^ (m * ε) = w x
  rw [hV₁ x _ (hi x), hV]
  change w x ^ (1 : ℤ) * u x ^ (-(m * ε)) * u x ^ (m * ε) = w x
  rw [zpow_one, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

end FurtherProofs.ContactClass.DualCore

end
