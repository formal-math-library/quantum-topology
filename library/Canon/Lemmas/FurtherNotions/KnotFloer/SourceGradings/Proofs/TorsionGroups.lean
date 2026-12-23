/-
Lemmas only: the groups of the torsion generators of a diagram of the knot of a link.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.EveryPart
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.FreePart
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionPart

/-!
# The groups of the torsion generators

On a diagram of the knot of a link with `m + 1` components the generators of the torsion structure
are a graded part.  Its Maslov grading is `m / 2` less than the absolute degree for the basepoint
`w`, and the difference of its Maslov grading and twice its Alexander grading is `m / 2` less than
the absolute degree for the basepoint `z`.  With these gradings it has the hat groups of a grid
diagram of the link.

## Main results

* `FurtherNotions.KnotFloer.exists_torsionPart`: the groups of the torsion generators.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading
open FurtherNotions.LinkKnotFloer ComparisonTheorems.HatHomology
open FloerAnalysis.AnalyticBridge (pointed)
open FarFloer.Signs (toBasedData toBasedDiagram)
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

variable {m n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {D : AnalyticDiagram o} {z : D.Surface} {δ : PointedDegree}
  {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The absolute degrees for the two basepoints along a class of disks from a torsion generator. -/
theorem degree_sub_degree (hδ : IsMoveDegree δ) (hd : 0 < D.genus + 1 - 1)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hF : BP.IsFiltered ⟨pointed D hd, {z}⟩) (ht : HasTorsionChernClass o t) {x y : D.Generator}
    (hx : x ∈ D.spinGenerators t)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {μ : ℤ} {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    δ (pointed D hd) x - δ (pointed D hd) y = μ - 2 * f D.basepoint ∧
      δ ((pointed D hd).atPoint rfl hz) x - δ ((pointed D hd).atPoint rfl hz) y = μ - 2 * f z := by
  have hdiff : ∀ c : ℤ, maslovDifference μ (fun _ : Fin 1 => c) = μ - 2 * c := fun c => by
    simp [maslovDifference]
  have hg := isGradedSet_spinGenerators ht D hd
  constructor
  · refine (hδ.classes (pointed D hd) rfl x y _ (hg.isTorsionAt hx) ⟨φ, μ, fun _ => f D.basepoint,
      hμ, fun _ => (hf _ ((pointed D hd).w_notMem (0 : Fin 1)) _).2 rfl, rfl⟩).trans ?_
    rw [hdiff]
    push_cast
    rfl
  · refine (hδ.classes ((pointed D hd).atPoint rfl hz) rfl x y _
      ((isGradedSet_atPoint rfl hz hF hg).isTorsionAt hx)
      ⟨φ, μ, fun _ => f z, hμ, fun _ => (hf _ hz _).2 rfl, rfl⟩).trans ?_
    rw [hdiff]
    push_cast
    rfl

/-- The generators of a torsion structure, with gradings that are its absolute degrees for the two
basepoints up to constants, are a graded part. -/
theorem exists_gradedPart_spinGenerators (hδ : IsMoveDegree δ) (hd : 0 < D.genus + 1 - 1)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hF : BP.IsFiltered ⟨pointed D hd, {z}⟩) (ht : HasTorsionChernClass o t) {r r' : ℚ}
    (h : ∀ x ∈ D.spinGenerators t, ∃ a b : ℤ, δ (pointed D hd) x = a + r ∧
      δ ((pointed D hd).atPoint rfl hz) x = a - 2 * b + r') :
    ∃ N : GradedPart (toBasedDiagram (pointed D hd)) {z}, N.gens = D.spinGenerators t ∧
      ∀ x ∈ N.gens, δ (pointed D hd) x = N.maslov x + r ∧
        δ ((pointed D hd).atPoint rfl hz) x = N.maslov x - 2 * N.alexander x + r' := by
  choose! a b hab using h
  have hmem : ∀ {x y : D.Generator},
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y →
      x ∈ D.spinGenerators t → y ∈ D.spinGenerators t := fun {x y} φ hx =>
    (isClassClosed_spinGenerators hd t x y ⟨φ⟩).1 hx
  refine ⟨{ gens := D.spinGenerators t
            maslov := a
            alexander := b
            mem_of_class := hmem
            sub_eq := fun {x y φ μ f} hx hμ hf => ?_ }, rfl, hab⟩
  obtain ⟨h₁, h₂⟩ := degree_sub_degree hδ hd hz hF ht hx hμ hf
  have hx₁ := hab x hx
  have hy₁ := hab y (hmem φ hx)
  rw [hx₁.1, hy₁.1] at h₁
  rw [hx₁.2, hy₁.2] at h₂
  have hsum : ∑ i, f ((pointed D hd).w i) = f D.basepoint :=
    Fin.sum_univ_one fun _ => f D.basepoint
  rw [hsum, Finset.sum_singleton]
  have h₃ : (a x : ℚ) - a y = μ - 2 * f D.basepoint := by linarith
  have h₄ : (b x : ℚ) - b y = f z - f D.basepoint := by linarith
  exact ⟨by exact_mod_cast h₃, by exact_mod_cast h₄⟩

/-- The generators of a torsion structure are a graded part, with gradings that are counted from one
of them. -/
theorem exists_gradedPart_of_mem (hδ : IsMoveDegree δ) (hd : 0 < D.genus + 1 - 1)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hF : BP.IsFiltered ⟨pointed D hd, {z}⟩) (ht : HasTorsionChernClass o t) {x₀ : D.Generator}
    (hx₀ : x₀ ∈ D.spinGenerators t) :
    ∃ N : GradedPart (toBasedDiagram (pointed D hd)) {z}, N.gens = D.spinGenerators t ∧
      ∀ x ∈ N.gens, δ (pointed D hd) x = N.maslov x + δ (pointed D hd) x₀ ∧
        δ ((pointed D hd).atPoint rfl hz) x =
          N.maslov x - 2 * N.alexander x + δ ((pointed D hd).atPoint rfl hz) x₀ :=
  exists_gradedPart_spinGenerators hδ hd hz hF ht fun x hx => by
    obtain ⟨_, ⟨φ, μ, _, hμ, _⟩, _⟩ := isGradedSet_spinGenerators ht D hd x hx x₀ hx₀
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨h₁, h₂⟩ := degree_sub_degree hδ hd hz hF ht hx hμ hf
    exact ⟨μ - 2 * f D.basepoint, f z - f D.basepoint, by push_cast; linarith,
      by push_cast; linarith⟩

/-- **The groups of the torsion generators.**  For a system of orientations with free homology the
generators of the torsion structure, graded by the absolute degrees for the two basepoints, have the
hat groups of a grid diagram of the link. -/
theorem exists_torsionPart {G : Diagram n} (hG : G.Presents L) (S : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (hδ : IsMoveDegree δ)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hd : 0 < D.genus + 1 - 1)
    (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
    (ht : HasTorsionChernClass o t) (or : D.Orientations)
    (hor : D.HoldsForGenericPath fun J =>
      Module.Free ℤ (D.integralHomology or J .hat (D.spinGenerators t))) :
    ∃ N : GradedPart (toBasedDiagram (pointed D hd)) {z}, N.gens = D.spinGenerators t ∧
      (∀ x ∈ N.gens, δ (pointed D hd) x = N.maslov x + m / 2 ∧
        δ ((pointed D hd).atPoint rfl (mem_offCurves_of_isKnotDiagram hD)) x =
          N.maslov x - 2 * N.alexander x + m / 2) ∧
      D.HoldsForGenericPath fun J => ∀ e i, Nonempty (N.group
        (A := toBasedData (AnalyticBridge.data D hd)) or J {i} e ≃ₗ[ℤ] hatGroup G S u (e, i)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hz := mem_offCurves_of_isKnotDiagram hD
  have hF := isFiltered_pointed hd hD hK (AnalyticBridge.isAdmissible_pointed D hd hA)
  let δw := δ (pointed D hd)
  let δz := δ ((pointed D hd).atPoint rfl hz)
  have htop := holdsForGenericPath_isGreatest_torsion hd hδ hK hA hD ht
  -- in a degree with homology there is a generator
  have hex : ∀ {d : Module.End (ZMod 2) (D.Generator →₀ ZMod 2)} {f : D.Generator → ℚ} {r : ℚ}
      {T : Set D.Generator}, Nontrivial (Finsupp.supportedHomology d
        (D.spinGenerators t ∩ {x | f x = r}) T) → ∃ x ∈ D.spinGenerators t, f x = r :=
    fun {d f r T} h => by
      by_contra! hne
      have := subsingleton_supportedHomology_of_eq_empty d
        (S := D.spinGenerators t ∩ {x | f x = r})
        (eq_empty_of_forall_notMem fun x hx => hne x hx.1 hx.2) T
      exact not_subsingleton _ this
  -- gradings that are the degrees for the first basepoint, and those for the second up to `r`
  have key : ∀ (N : GradedPart (toBasedDiagram (pointed D hd)) {z}) (r : ℚ),
      N.gens = D.spinGenerators t → (∀ x ∈ N.gens, δw x = N.maslov x + m / 2 ∧
        δz x = N.maslov x - 2 * N.alexander x + r) → D.HoldsForGenericPath fun J =>
      ∃ k : ℤ, r = m / 2 + 2 * k ∧ ∀ e i, Nonempty (N.group
        (A := toBasedData (AnalyticBridge.data D hd)) or J {i + k} e ≃ₗ[ℤ]
          hatGroup G S u (e, i)) := fun N r hN hr => by
    refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data hd
      (AnalyticDiagram.holdsForGenericPath_and
        (holdsForGenericPath_exists_shift_part hG S u hK hd hA hD or)
        (AnalyticDiagram.holdsForGenericPath_and htop hor))
      (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
        (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp'))) ?_
    rintro J ⟨⟨hpart, ⟨hw, hz'⟩, hfree⟩, hreg, hJ⟩
    have hset : ∀ {f : D.Generator → ℤ} {g : D.Generator → ℚ} {r : ℚ},
        (∀ x ∈ N.gens, g x = f x + r) → ∀ e : ℤ,
        N.gens ∩ {x | f x = e} = D.spinGenerators t ∩ {x | g x = e + r} := fun {f g r} h e => by
      rw [← hN]
      ext x
      refine and_congr_right fun hx => ?_
      rw [mem_ofPred_eq, mem_ofPred_eq, h x hx, add_left_inj, Int.cast_inj]
    have hiff : ∀ {d : Module.End (ZMod 2) (D.Generator →₀ ZMod 2)} {f : D.Generator → ℤ}
        {g : D.Generator → ℚ} {r : ℚ}, (∀ x ∈ N.gens, g x = f x + r) → ∀ e : ℤ,
        Nontrivial (Finsupp.supportedHomology d (N.gens ∩ {x | f x = e})
          (N.gens ∩ {x | f x = e + 1})) ↔ Nontrivial (Finsupp.supportedHomology d
            (D.spinGenerators t ∩ {x | g x = e + r})
            (D.spinGenerators t ∩ {x | g x = e + r + 1})) := fun h e => by
      rw [hset h, hset h, Int.cast_add, Int.cast_one, add_right_comm]
    have hr' : ∀ x ∈ N.gens, δz x = ((N.maslov x - 2 * N.alexander x : ℤ) : ℚ) + r := fun x hx => by
      rw [(hr x hx).2]
      push_cast
      rfl
    obtain ⟨x, hx, hxm⟩ := hex hz'.1
    have hxr := (hr' x (hN.ge hx)).symm.trans hxm
    obtain ⟨k, hk, h⟩ := hpart N
      ((free_integralHomology_iff hd hA hp hp' or hJ hreg
        (fun p hp => Finset.mem_singleton.1 hp ▸ hz) N).1 (hN ▸ hfree)) 0
      (N.maslov x - 2 * N.alexander x)
      ⟨(hiff (fun x hx => (hr x hx).1) 0).2 (by simpa using hw.1), fun e he => by
        have := hw.2 ((hiff (fun x hx => (hr x hx).1) e).1 he)
        exact_mod_cast (by linarith : (e : ℚ) ≤ 0)⟩
      ⟨(hiff hr' _).2 (by rw [hxr]; exact hz'.1), fun e he => by
        have := hz'.2 ((hiff hr' e).1 he)
        exact_mod_cast (by linarith : (e : ℚ) ≤ ((N.maslov x - 2 * N.alexander x : ℤ) : ℚ))⟩
    have hk' : ((0 - (N.maslov x - 2 * N.alexander x) : ℤ) : ℚ) = ((2 * k : ℤ) : ℚ) := by rw [hk]
    push_cast at hk' hxr
    exact ⟨k, by linarith, fun e i => by
      have := h e i
      rwa [add_zero] at this⟩
  -- first gradings
  obtain ⟨J, hJ, -⟩ := AnalyticBridge.exists_of_holdsForGenericPath htop
  obtain ⟨x₀, hx₀, h₀⟩ := hex hJ.1
  obtain ⟨N₁, hN₁, h₁⟩ := exists_gradedPart_of_mem hδ hd hz hF ht hx₀
  rw [h₀] at h₁
  obtain ⟨J, k, hk, -⟩ := AnalyticBridge.exists_of_holdsForGenericPath (key N₁ _ hN₁ h₁)
  -- the right gradings
  obtain ⟨N, hN, h⟩ := exists_gradedPart_spinGenerators hδ hd hz hF ht (r := m / 2) (r' := m / 2)
    fun x hx => ⟨N₁.maslov x, N₁.alexander x - k, (h₁ x (hN₁.ge hx)).1, by
      have := (h₁ x (hN₁.ge hx)).2
      push_cast
      linarith⟩
  refine ⟨N, hN, h, AnalyticDiagram.holdsForGenericPath_mono (key N _ hN h)
    fun J ⟨k', hk', h'⟩ e i => ?_⟩
  obtain rfl : k' = 0 := by
    have : (k' : ℚ) = 0 := by linarith
    exact_mod_cast this
  have := h' e i
  rwa [add_zero] at this

end FurtherNotions.KnotFloer

end
