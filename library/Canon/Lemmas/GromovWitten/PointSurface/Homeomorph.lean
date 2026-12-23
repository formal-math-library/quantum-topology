/-
The glued surface of a nodal Riemann surface as the space of complex points of its curve.
-/
import Canon.Lemmas.GromovWitten.PointSurface.OpenSets
import Canon.Lemmas.FurtherProofs.TwistedPicard.FibreFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# The glued surface is the space of complex points

Let a nodal Riemann surface be that of the complex points of a proper curve with at most nodes.  The
space got by gluing the branches of each node is then the space of complex points with its classical
topology, and it is connected if and only if the curve is.

## Main results

* `GromovWitten.IsPointSurface.exists_homeomorph`
* `GromovWitten.IsPointSurface.connectedSpace_iff`
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions (evalOrZero_of_mem)
open StatementNotions.SchemePoints TwistedPicard
open scoped Manifold

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- The points of a basic open set are those where the function does not vanish. -/
theorem mem_pointsIn_basicOpen_iff {U : X.left.Opens} (f : Γ(X.left, U)) {p : analyticPoints X}
    (hp : p ∈ pointsIn U) : p ∈ pointsIn (X.left.basicOpen f) ↔ evalHom p hp f ≠ 0 := by
  obtain ⟨V, hV, hpV, hVU⟩ := exists_isAffineOpen_mem_and_subset (mem_pointsIn_iff.1 hp)
  rw [← evalHom_res hVU p (mem_pointsIn_iff.2 hpV), ← mem_pointsIn_basicOpen hV,
    Scheme.basicOpen_res, pointsIn_inf]
  exact (and_iff_right (mem_pointsIn_iff.2 hpV)).symm

namespace IsPointSurface

/-- The map to the complex points is continuous. -/
theorem continuous [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q) :
    Continuous q := by
  refine continuous_of_isOpen fun V f O hO => ?_
  obtain ⟨F, -, hF⟩ := h.exists_function f
  have hc : ContinuousOn F (q ⁻¹' pointsIn V) := fun x hx =>
    (hF x hx).1.continuousAt.continuousWithinAt
  convert hc.isOpen_inter_preimage (h.isOpen_preimage_and_finite hX V).1 hO using 1
  ext x
  refine exists_prop.symm.trans (exists_congr fun hx => ?_) |>.symm
  rw [mem_preimage, (hF x hx).2, evalOrZero_of_mem f hx]

/-- **The glued surface is the space of complex points.** -/
theorem exists_homeomorph [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) :
    ∃ e : N.Glued ≃ₜ analyticPoints X, ∀ x, e (Quot.mk _ x) = q x := by
  have hr (x y : N.carrier) (hxy : ∃ k, N.node k = (x, y)) : q x = q y := by
    obtain ⟨k, hk⟩ := hxy
    exact h.apply_eq_iff.2 (.inr ⟨k, by simp [hk]⟩)
  have hb : Bijective (Quot.lift q hr : N.Glued → analyticPoints X) := by
    refine ⟨?_, fun p => (h.surjective p).imp' (Quot.mk _) fun _ hx => hx⟩
    rintro ⟨x⟩ ⟨y⟩ hxy
    obtain rfl | ⟨k, hk⟩ := h.apply_eq_iff.1 hxy
    · rfl
    · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
      · exact Quot.sound ⟨k, Prod.ext h1 h2⟩
      · exact (Quot.sound ⟨k, Prod.ext h1 h2⟩).symm
  have : T2Space (analyticPoints X) := t2Space_analyticPoints
  exact ⟨(continuous_quot_lift hr (h.continuous hX)).homeoOfEquivCompactToT2
    (f := .ofBijective _ hb), fun _ => rfl⟩

/-- **The glued surface is connected** if and only if the curve is. -/
theorem connectedSpace_iff [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) : ConnectedSpace N.Glued ↔ ConnectedSpace X.left := by
  obtain ⟨e, -⟩ := h.exists_homeomorph hX
  constructor <;> intro hc
  · have : ConnectedSpace (analyticPoints X) := e.surjective.connectedSpace e.continuous
    have hn : Nonempty (analyticPoints X) := inferInstance
    have : PreconnectedSpace X.left := preconnectedSpace_iff_clopen.2 fun s hs => by
      have hU (U : X.left.Opens) (hU : pointsIn U = ∅) : (U : Set X.left) = ∅ :=
        not_nonempty_iff_eq_empty.1 fun h1 => (exists_mem_pointsIn h1).ne_empty hU
      have hi : pointsIn ⟨sᶜ, hs.compl.isOpen⟩ = (pointsIn ⟨s, hs.isOpen⟩)ᶜ := by
        ext p
        rw [mem_compl_iff, mem_pointsIn_iff, mem_pointsIn_iff]
        rfl
      refine (isClopen_iff.1 ⟨isOpen_compl_iff.1 (hi ▸ isOpen_pointsIn _), isOpen_pointsIn _⟩).imp
        (hU ⟨s, hs.isOpen⟩) fun h1 => compl_empty_iff.1 (hU ⟨sᶜ, hs.compl.isOpen⟩ ?_)
      rw [hi, h1, compl_univ]
    exact { toNonempty := hn.map basePoint }
  · have hn : Nonempty (analyticPoints X) :=
      (exists_mem_pointsIn (X := X) (U := ⊤) univ_nonempty).to_type
    have : PreconnectedSpace (analyticPoints X) := preconnectedSpace_iff_clopen.2 fun s hs => by
      let F := LocallyConstant.charFn ℂ (hs.preimage (h.continuous hX))
      have hd (x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x :=
        mdifferentiableAt_const.congr_of_eventuallyEq (F.isLocallyConstant.eventually_eq x)
      obtain ⟨f, hf⟩ := h.exists_section (U := ⊤)
        (meromorphicOn_of_finset (P := ∅) (fun x _ => hd x) (by simp)) (fun x _ => hd x)
        fun x y _ hxy => congrArg (s.indicator fun _ => 1) hxy
      have hp (p : analyticPoints X) : p ∈ pointsIn ⊤ := by simp [pointsIn_top]
      have hfs (p) : evalHom p (hp p) f = s.indicator 1 p := by
        obtain ⟨x, rfl⟩ := h.surjective p
        rw [← evalOrZero_of_mem, ← hf x (hp _)]
        rfl
      by_contra! hs'
      obtain ⟨a, ha⟩ := hs'.1
      obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem s).1 hs'.2
      have hc : (⊤ : X.left.Opens) ≤ X.left.basicOpen f ⊔ X.left.basicOpen (1 - f) := by
        simpa using X.left.basicOpen_add_le f (1 - f)
      obtain ⟨x, -, hx⟩ := isPreconnected_univ (α := X.left) _ _ (X.left.basicOpen f).2
        (X.left.basicOpen (1 - f)).2 hc
        ⟨basePoint a, trivial, mem_pointsIn_iff.1 ((mem_pointsIn_basicOpen_iff f (hp a)).2
          (by simp [hfs, ha]))⟩
        ⟨basePoint b, trivial, mem_pointsIn_iff.1 ((mem_pointsIn_basicOpen_iff (1 - f) (hp b)).2
          (by simp [hfs, hb]))⟩
      obtain ⟨p, hp'⟩ := exists_mem_pointsIn
        (U := X.left.basicOpen f ⊓ X.left.basicOpen (1 - f)) ⟨x, hx⟩
      rw [pointsIn_inf, mem_inter_iff, mem_pointsIn_basicOpen_iff f (hp p),
        mem_pointsIn_basicOpen_iff (1 - f) (hp p), map_sub, map_one, hfs] at hp'
      by_cases hps : p ∈ s <;> simp [hps] at hp'
    have : ConnectedSpace (analyticPoints X) := { toNonempty := hn }
    exact e.symm.surjective.connectedSpace e.symm.continuous

end IsPointSurface

end GromovWitten
