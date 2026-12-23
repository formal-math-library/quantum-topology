/-
The standard diagram of genus one of the three-sphere: admissibility, the one generator and its
grading.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.TorusDisk

/-!
# The grading of the Clifford diagram

The meridian and the longitude of the torus cross once and their complement is connected.  So the
diagram with one basepoint off them is admissible and has one generator; all classes of discs from
it to itself are homotopic, so its relative degree over itself is zero only.

## Main results

* `FloerAnalysis.CliffordDiagram.isAdmissible_diagram`.
* `FloerAnalysis.CliffordDiagram.subsingleton_generator`.
* `FloerAnalysis.CliffordDiagram.eq_zero_of_hasDegreeDifference`.
-/

open Set Metric
open scoped Manifold Real Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.CliffordDiagram

open _root_.FloerAnalysis
open _root_.HeegaardFloer FurtherProofs.RationalSurgery.HeegaardFloer TorusCircles

/-- The images of the lower circle. -/
theorem range_comp_lower :
    range ∘ diagram.lower = TorusModel.meridian (Circle.exp π) :=
  funext fun i => Set.ext fun _ => mem_range_meridianCurve (i := i)

/-- The images of the upper circle. -/
theorem range_comp_upper :
    range ∘ diagram.upper = TorusModel.longitude (Circle.exp π) :=
  funext fun i => Set.ext fun _ => mem_range_longitudeCurve (i := i)

/-- **The diagram is admissible**: the complement of its circles is connected. -/
theorem isAdmissible_diagram : diagram.IsAdmissible := by
  intro P hP _ y hy
  have hcompl : ∀ q : AngleTorus,
      q ∉ Manifold3.circleSet diagram.lower ∪ Manifold3.circleSet diagram.upper ↔
        q.1 ≠ Circle.exp π ∧ q.2 ≠ Circle.exp π := fun q => by
    rw [mem_union, not_or, mem_meridian, mem_longitude, and_comm]
  set T : Set AngleTorus :=
    (fun a : Circle × Circle => AngleTorus.mk a.1 a.2) '' ({Circle.exp π}ᶜ ×ˢ {Circle.exp π}ᶜ)
  have hT : IsPreconnected T :=
    ((isPreconnected_circle_compl _).prod (isPreconnected_circle_compl _)).image _
      (AngleTorus.continuous_mk _root_.continuous_fst _root_.continuous_snd).continuousOn
  have hmem : ∀ q : AngleTorus,
      q ∉ Manifold3.circleSet diagram.lower ∪ Manifold3.circleSet diagram.upper → q ∈ T :=
    fun q hq => ⟨(q.1, q.2), (hcompl q).1 hq, rfl⟩
  have hsub : T ⊆
      (Manifold3.circleSet diagram.lower ∪ Manifold3.circleSet diagram.upper)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hcompl _).2 ha
  rw [hP.1 (diagram.w 0) ⟨mem_univ _, diagram.w_notMem 0⟩ y ?_, hP.2.1 _ (mem_range_self 0)]
  rw [← compl_eq_univ_sdiff]
  exact hT.subset_connectedComponentIn (hmem _ (diagram.w_notMem 0)) hsub (hmem y hy.2)

/-- There is one generator. -/
theorem subsingleton_generator : Subsingleton diagram.Generator := by
  rw [PointedDiagram.Generator, range_comp_lower, range_comp_upper, TorusModel.torus_inter_torus]
  infer_instance

/-- The generator exists. -/
theorem nonempty_generator : Nonempty diagram.Generator := by
  rw [PointedDiagram.Generator, range_comp_lower, range_comp_upper, TorusModel.torus_inter_torus]
  infer_instance

/-- All classes of discs of the first symmetric product of the torus between the tori of a
meridian and a longitude with given ends agree. -/
theorem subsingleton_whitneyClass {a b : Fin 1 → Set AngleTorus}
    (ha : a = TorusModel.meridian (Circle.exp π)) (hb : b = TorusModel.longitude (Circle.exp π))
    (x y : SymmetricProductSpace AngleTorus 1) :
    Subsingleton (WhitneyClass (torus a) (torus b) x y) := by
  subst ha hb
  let e : SymmetricProductSpace AngleTorus 1 ≃ₜ AngleTorus :=
    TorusModel.symmDiffeomorph.toHomeomorph.symm.trans (Homeomorph.funUnique (Fin 1) AngleTorus)
  have he : ∀ p : Fin 1 → AngleTorus, e (SymmetricProductSpace.mk p) = p 0 := fun p => by
    change (TorusModel.symmDiffeomorph.symm (TorusModel.symmDiffeomorph p)) default = p 0
    rw [Diffeomorph.symm_apply_apply]
    rfl
  have h1 : ∀ γ : Fin 1 → Set AngleTorus, MapsTo e (torus γ) (γ 0) := by
    rintro γ _ ⟨p, hp, rfl⟩
    rw [he]
    exact hp 0
  have h2 : ∀ γ : Fin 1 → Set AngleTorus, MapsTo e.symm (γ 0) (torus γ) := by
    intro γ q hq
    refine ⟨fun _ => q, fun k => by rwa [Subsingleton.elim k 0], ?_⟩
    rw [Homeomorph.eq_symm_apply]
    exact he _
  have := TorusDisk.subsingleton_whitneyClass π π (e x) (e y)
  exact (PlaneModel.whitneyClassEquiv e (h1 _) (h1 _) (h2 _) (h2 _) rfl rfl).subsingleton

/-- **The relative degree is zero only.** -/
theorem eq_zero_of_hasDegreeDifference {x y : diagram.Generator} {m : ℤ}
    (h : diagram.HasDegreeDifference x y m) : m = 0 := by
  have := subsingleton_generator
  obtain rfl : x = y := Subsingleton.elim x y
  obtain ⟨φ, μ, n, hμ, hn, rfl⟩ := h
  have hμ0 : μ = 0 := by
    have key : ∀ (a b : Fin 1 → Set AngleTorus) (_ : a = TorusModel.meridian (Circle.exp π))
        (_ : b = TorusModel.longitude (Circle.exp π)) (s : SymmetricProductSpace AngleTorus 1)
        (_ : s ∈ torus a ∩ torus b) (ψ : WhitneyClass (torus a) (torus b) s s),
        IsMaslovIndex a b ψ μ → μ = 0 := by
      rintro a b rfl rfl s hs ψ hψ
      exact (TorusModel.isMaslovIndex_iff hs hs ψ μ).1 hψ
    exact key _ _ range_comp_lower range_comp_upper _ x.2 φ hμ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hff := isDomain_juxtapose x.2 x.2 x.2 hf hf
  rw [(subsingleton_whitneyClass range_comp_lower range_comp_upper _ _).elim (juxtapose φ φ) φ]
    at hff
  have hn0 : ∀ i, n i = 0 := fun i => by
    have hoff : diagram.w i ∈ offCurves (range ∘ diagram.lower) (range ∘ diagram.upper) :=
      diagram.w_notMem i
    have e1 : n i = f (diagram.w i) := (hf _ hoff (n i)).1 (hn i)
    have e2 : n i = f (diagram.w i) + f (diagram.w i) := (hff _ hoff (n i)).1 (hn i)
    linarith
  simp [HeegaardFloer.maslovDifference, hμ0, hn0]

end FurtherProofs.RationalSurgery.FloerAnalysis.CliffordDiagram
