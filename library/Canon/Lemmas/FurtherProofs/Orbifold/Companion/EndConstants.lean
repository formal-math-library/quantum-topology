/-
The index over a four-orbifold with ends and bundles which are the same on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegluedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.StaticIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Transitive
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.GluedNearFinite

/-!
# The index and bundles which are the same on the ends

Infinitely many bundles over a four-orbifold are the same on its cylindrical ends.  The index of the
linearised equation at a connection is four times its charge and a number which depends on the
limits.  For almost all of the bundles this number is the same.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.exists_hasIndices`: **the numbers** for almost all
  bundles.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {C₀ : Set M} {δ : ℝ}

/-- Bundles which are isomorphic along the ends have the same index. -/
private theorem QuaternionBundle.AreIsomorphicAlong.innerPart_eq {T₁ T₂ : MetricFrame I M 4}
    {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {r : ℝ} (hr : 0 < r)
    (h : F.AreIsomorphicAlong {x | r ≤ W.time x} F₁ F₂) (hW : ∀ x, 0 < W.time x → x ∈ C₀)
    (h₁ : F₁.IsRelative F C₀) (h₂ : F₂.IsRelative F C₀) (hN : ∀ k, (N k).HasGap δ) :
    (h₁.ends W hW).innerPart δ = (h₂.ends W hW).innerPart δ := by
  obtain ⟨U, b, g, u, hU, hg, hu, hgu⟩ := h.exists_static hr (h₂.mono fun x hx => hW x
    (hr.trans_le hx))
  refine (h₁.trans h₂.symm subset_rfl).innerPart_eq_of_isBundleMap (W := h₂.ends W hW) (C := C₀) hW
    hU (R := r + 2) hu (fun k p hp q => ?_) hN
  have h3 : r ≤ W.time ((W.endAt k).map p) := by
    refine le_of_le_of_eq ?_ (W.time_map k (by linarith)).symm
    linarith
  rw [← hgu k p hp.le]
  exact (hg.self_of_nhdsSet _ h3).2 q

variable {ι : Type} {l : Ultrafilter ι} {T' : ι → MetricFrame I M 4}
  {F' : ∀ n, QuaternionBundle (T' n)} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Family F Λ}

/-- **The constants of the index** are the same for almost all bundles. -/
theorem Family.IsCylindrical.exists_hasIndices (hC₀ : IsClosed C₀)
    (hWC₀ : ∀ x, 0 < W.time x → x ∈ C₀) (hM : IsSharp I M) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x : M, HasSignChart 4 I x) (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) (hPC : P.IsWithin C₀)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C₀).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (h : ∀ n, (F' n).IsRelative F C₀) :
    ∃ c₀, ∀ᶠ n in l, ((h n).ends W hWC₀).HasIndices ((h n).carryFamily hC₀ hPC).fixedTerm c₀ := by
  cases nonempty_fintype κ
  have hP' (n : ι) := hP.carry_of_isRelative (h n) hC₀ hPC hWC₀
  have hc (n : ι) : ∃ c, ((h n).ends W hWC₀).HasIndices
      ((h n).carryFamily hC₀ hPC).fixedTerm c := by
    obtain ⟨c, -, hc, -⟩ := ((h n).ends W hWC₀).exists_hasIndices hN (hP' n).isAdapted
      (Q := fun k => (N k).perturbation) fun k =>
        ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
    exact ⟨c, hc⟩
  choose c hc using hc
  obtain ⟨S, hS, hSC, h1⟩ := Ends.exists_forall_isReglued hWC₀ hWC hI'
  obtain ⟨m, s, hs, h2⟩ := (h1 l h 1 one_pos).exists
  refine ⟨c m, ?_⟩
  filter_upwards [hs] with n hn
  have hPC' := (h m).isWithin_carryFamily hC₀ hPC
  obtain ⟨O, hO, hSO, h3⟩ := (hP' m).exists_forall_hasIndices hN hM hPC' hC₀ hWC₀ (hc m) hS hSC
    (fun x _ => hI x) fun x _ => hI' x
  obtain ⟨Q, hQO, hQ, hSQ, h4⟩ := h2 (O \ C₀) (hO.sdiff hC₀) (subset_sdiff.2 ⟨hSO, hSC⟩)
  obtain ⟨B, hB, h5⟩ := h3 Q (hQO.trans sdiff_subset) hQ hSQ
  obtain ⟨T'', F'', h6, h7, h8⟩ := h4 B hB n hn
  have h9 : F''.IsRelative (F' m) (C₀ ∪ Oᶜ) :=
    h6.mono fun x hx hx' => hx.elim hx'.2 fun h => h hx'.1
  have h10 := h5 T'' F'' h9 h7
  have h11 := (h9.mono subset_union_left).trans (h m) subset_rfl
  obtain ⟨δ, hδ⟩ := (eventually_all.2 fun k => (N k).eventually_hasGap).exists
  have h12 : c n = c m := funext fun x => by
    rw [(hc n).eq_innerPart_add hN (hP' n).isAdapted hδ, h10.eq_innerPart_add hN
      ((hP' m).carry_of_isRelative (h9.mono subset_union_left) hC₀ hPC' hWC₀).isAdapted hδ]
    exact congrArg (· + _) (h8.innerPart_eq one_pos hWC₀ (h n) h11 hδ)
  exact h12 ▸ hc n

end FurtherProofs.Orbifold
