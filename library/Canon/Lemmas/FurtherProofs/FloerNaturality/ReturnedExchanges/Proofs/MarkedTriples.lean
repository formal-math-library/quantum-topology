/-
The parity of the points of a triple with an exchange and the exchange back.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ReadFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.MovedLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.ExchangedParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.NaturalLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.HomologousLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.LoopTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ExchangedCircle

/-!
# Returned exchanges on marked surfaces

Let three families of circles have an exchange and the exchange back on a marked surface.  Read on
the surface of the diagram, the two points have the parity of the new circle.

## Main results

* `FurtherProofs.FloerNaturality.IsReturnTriple.hasParity`: the parity of the points.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerAnalysis.BDC (curveMap)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N}

section Marked

variable {i j : Fin N} {g : M.Surface → ℤ}
  (hg : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (M.curve i))
    (Manifold3.circleSet (M.curve j)) ∅ g) (Z : MarkedSurface M.Surface)
include hg

/-- Periodic domains on a marked surface. -/
theorem isPeriodicDomain_marked :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet ((markedMulti M Z).curve i))
      (Manifold3.circleSet ((markedMulti M Z).curve j)) ∅ (g ∘ Z.map.symm) := by
  have e : ∀ a, Z.map.symm '' Manifold3.circleSet ((markedMulti M Z).curve a) =
      Manifold3.circleSet (M.curve a) := fun a => by
    rw [← Manifold3.circleSet_comp]
    exact congrArg Manifold3.circleSet (funext₂ fun k t => Z.map.symm_apply_apply _)
  refine .comp Z.map.symm.toHomeomorph.isEmbedding ?_
  rw [image_univ_of_surjective Z.map.symm.toHomeomorph.surjective, image_empty]
  exact (e i).symm ▸ (e j).symm ▸ hg

/-- **Turns on a marked surface.** -/
theorem HasTurns.marked {n : Fin M.d → ℤ} (hn : HasTurns (M.curve i) (M.curve j) g n) :
    HasTurns ((markedMulti M Z).curve i) ((markedMulti M Z).curve j) (g ∘ Z.map.symm) n := by
  have e : ∀ a, (fun k => Z.map.symm ∘ (markedMulti M Z).curve a k) = M.curve a := fun a =>
    funext₂ fun k t => Z.map.symm_apply_apply _
  refine .comp_diffeomorph (MOV.isOrientationPreservingOn_symm Z.isOrientationPreservingOn)
    ((markedMulti M Z).isCurveFamily_curve i) ((markedMulti M Z).isCurveFamily_curve j)
    ((markedMulti M Z).curve_isSmoothEmbedding i) ?_ ?_
  · rw [e, e]
    exact fun u hu v hv => DomainBoundary.eq_on_regions_of_isPeriodicDomain hg u hu v hv
  · rwa [e, e]

end Marked

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Points with one parity** have one image. -/
theorem HasLoopImage.of_hasParity {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Z : MarkedSurface M.Surface} {Δ : MultiAnalyticData M} {m : Fin M.k} {i j l : Fin N}
    {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {q : ι → Z.Carrier}
    (h : HasLoopImage (markedMultiData Z Δ) m hij hjl hil q)
    (H : IsProductSetting (markedMulti M Z) m .minus .minus .minus
      (torsionGenerators (markedMulti M Z) m i j) (torsionGenerators (markedMulti M Z) m j l)
      (torsionGenerators (markedMulti M Z) m i l))
    (hq : ∀ c, q c ∉ ⋃ e, familySet (markedMulti M Z).curve e) (hcard : Even (Fintype.card ι))
    {p : κ → M.Surface} (hp : ∀ c, p c ∉ ⋃ e, familySet M.curve e) (hcard' : Even (Fintype.card κ))
    {μ : (H1 M.Surface →ₗ[ℤ] ℤ) →+ ZMod 2}
    (hμ : HasParity μ (M.curve l) (M.curve i) (Z.map.symm ∘ q))
    (hμ' : HasParity μ (M.curve l) (M.curve i) p) :
    HasLoopImage (markedMultiData Z Δ) m hij hjl hil (Z.map ∘ p) := by
  refine h.congr H hq (notMem_familySet_marked hp Z) (hcard.add hcard') fun g hg => ?_
  obtain ⟨_, _, _, w, _, _, _, _, ⟨-, _, _, -, -, -, hw, -⟩, -⟩ := id h
  obtain ⟨x⟩ : Nonempty (M.Generator i l) := by
    by_contra hc
    have := not_nonempty_iff.1 ((markedPoint M Z i l).nonempty_congr.not.1 hc)
    exact hw (Subsingleton.elim 0 w ▸ zero_mem _)
  have hg' := isPeriodicDomain_swap (isPeriodicDomain_comp_marked (D := M.pair i l hil) hg)
  obtain ⟨n, n', hn, hn'⟩ := SpinPairing.exists_jumps (M.isCurveFamily_curve l)
    (M.isCurveFamily_curve i) (M.transverse l i hil.symm) ⟨x.2.2, x.2.1⟩ hg'
  have hg' := hg'.mono (empty_subset _)
  have e := hμ (M.isCurveFamily_curve l).continuous _ n n' hg' hn hn'
  have e' := hμ' (M.isCurveFamily_curve l).continuous _ n n' hg' hn hn'
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_add]
  refine (congrArg₂ (· + ·) ((congrArg _ (Finset.sum_congr rfl fun c _ => ?_)).trans e) e').trans
    (CharTwo.add_self_eq_zero _)
  exact congrArg g (Z.map.apply_symm_apply (q c)).symm

variable {E : PointedDiagram} (hk : E.k = 1) {m : Fin E.k} {F : BasedSurface}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}
  {c : Fin 3 → CircleFamily E} {hc : AreFamilies E c} {Z : MarkedSurface E.Surface} {k : Fin E.d}
  {q : Fin 2 → Z.Carrier}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The points of a triple** with an exchange and the exchange back on a marked surface have the
parity of the new circle. -/
theorem IsReturnTriple.hasParity (hr : IsReturnTriple (markedMulti hc.multi Z) m k q)
    (h : IsCircleExchange X X' γ) (hX : X.IsReadBy d (c 0)) (hX' : X'.IsReadBy d (c 2)) :
    HasParity (curveParity hk d (degree (curveMap γ))) (c 0) (c 1) (Z.map.symm ∘ q) := by
  have e : ∀ a l, range ((markedMulti hc.multi Z).curve a l) = Z.map '' range (c a l) :=
    fun a l => range_comp Z.map (c a l)
  have hZ : Injective Z.map := Z.map.injective
  refine h.hasParity hk (hc.isDiagramFamily 0) (hc.isDiagramFamily 2) (hc.crosses 0 2 (by decide))
    hX hX' (k := k) (fun l hl => ?_) ?_ fun {g n} hg hn =>
      hr.sub_eq (isPeriodicDomain_marked (M := hc.multi) hg Z) (hn.marked (M := hc.multi) hg Z)
  · have := hr.disjoint l hl
    rwa [e, e, disjoint_image_iff hZ] at this
  · obtain ⟨x, hx⟩ := hr.crossing
    rw [e, e, ← image_inter hZ] at hx
    obtain ⟨y, -, rfl⟩ := hx.ge rfl
    exact ⟨y, hZ.image_injective (hx.trans image_singleton.symm)⟩

include hk in
/-- **The exchange of a circle and back** has an image of the highest class on the surface of each
diagram. -/
theorem IsCircleExchange.exists_hasLoopImage (h : IsCircleExchange X X' γ)
    (hd : F.IsReadOn (E.w m) d) {g : ℕ} (hF : Surface.IsOfType F g 0 0) (hg : 1 < g) :
    ∃ (c : Fin 3 → CircleFamily E) (hc : AreFamilies E c) (Z : MarkedSurface E.Surface)
      (k : Fin E.d) (q : Fin 2 → Z.Carrier) (Δ : MultiAnalyticData hc.multi),
      hc.multi.IsAdmissible ∧ X.IsReadBy d (c 0) ∧ X.IsReadBy d (c 1) ∧ X'.IsReadBy d (c 2) ∧
        IsReturnTriple (markedMulti hc.multi Z) m k q ∧
        IsProductSetting (markedMulti hc.multi Z) m .minus .minus .minus
          (torsionGenerators (markedMulti hc.multi Z) m 1 2)
          (torsionGenerators (markedMulti hc.multi Z) m 2 0)
          (torsionGenerators (markedMulti hc.multi Z) m 1 0) ∧
        HasLoopImage (markedMultiData Z Δ) m (i := 1) (j := 2) (l := 0) (by decide) (by decide)
          (by decide) q := by
  obtain ⟨K, e, X₀, n, x, hx, rfl, rfl⟩ := h.exists_cut hF hg
  obtain ⟨M, m', d', k, q, Δ, hM, hadm, hd', h₀, h₁, h₂, hr, hi⟩ :=
    FloerNaturality.exists_hasLoopImage e ⟨n, x, hx⟩
  obtain ⟨c, hc, Z, rfl, hread⟩ := exists_areFamilies_of_isReadOn hM hd' hk hd
  obtain ⟨Δ₀, rfl⟩ := exists_markedMultiData_eq (M := hc.multi) Z Δ
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  obtain rfl : m' = m := Subsingleton.elim (α := Fin E.k) _ _
  exact ⟨c, hc, Z, k, q, Δ₀, isAdmissible_of_marked Z hadm, hread 0 h₀, hread 1 h₁, hread 2 h₂, hr,
    hi⟩

/-- An image of the highest class for three families is one when a fourth family comes first. -/
theorem hasLoopImage_cons {ι : Type*} [Fintype ι] {Δ : MultiAnalyticData hc.multi}
    {q : ι → Z.Carrier}
    (h₀ : HasLoopImage (markedMultiData Z Δ) m (show (1 : Fin 3) ≠ 2 by decide)
      (show (2 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 0 by decide) q)
    (H₀ : IsProductSetting (markedMulti hc.multi Z) m .minus .minus .minus
      (torsionGenerators (markedMulti hc.multi Z) m 1 2)
      (torsionGenerators (markedMulti hc.multi Z) m 2 0)
      (torsionGenerators (markedMulti hc.multi Z) m 1 0)) {a : CircleFamily E}
    (h : AreFamilies E ![a, c 1, c 2, c 0]) (Δ' : MultiAnalyticData h.multi)
    (hq : ∀ x, q x ∉ ⋃ e, familySet (markedMulti h.multi Z).curve e) :
    HasLoopImage (markedMultiData Z Δ') m (show (1 : Fin 4) ≠ 2 by decide)
      (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide) q := by
  have he : Injective (![3, 1, 2] : Fin 3 → Fin 4) := by decide
  have key : ∀ {c' : Fin 3 → CircleFamily E} (h : AreFamilies E c'), c' = c →
      ∃ Δ : MultiAnalyticData h.multi, HasLoopImage (markedMultiData Z Δ) m
        (show (1 : Fin 3) ≠ 2 by decide) (show (2 : Fin 3) ≠ 0 by decide)
        (show (1 : Fin 3) ≠ 0 by decide) q ∧
        IsProductSetting (markedMulti h.multi Z) m .minus .minus .minus
          (torsionGenerators (markedMulti h.multi Z) m 1 2)
          (torsionGenerators (markedMulti h.multi Z) m 2 0)
          (torsionGenerators (markedMulti h.multi Z) m 1 0) := by
    rintro _ h rfl
    exact ⟨Δ, h₀, H₀⟩
  obtain ⟨Δ₀, h₁, H₁⟩ := key (h.comp he (by norm_num)) (funext fun x => by fin_cases x <;> rfl)
  exact h₁.of_face (D := markedMulti h.multi Z) he (by norm_num) (Δ := markedMultiData Z Δ') H₁ hq

end FurtherProofs.FloerNaturality
