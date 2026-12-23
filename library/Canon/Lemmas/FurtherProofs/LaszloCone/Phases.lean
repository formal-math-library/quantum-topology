/-
Consequences of conical charts at all points of the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ConeChart
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalRatio
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.PhaseFunctions
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Bundle

/-!
# Moduli spaces with conical charts

When every class of flat connections, reducible or not, has a conical chart, the irreducible classes
are dense and form a connected space, locally constant functions extend over the reducible classes,
and phases along the smooth curves of representations that come from functions near the irreducible
classes come from continuous functions near all classes.

## Main definition

* `FurtherTheory.Faithful.HasConeCharts`: every class has a conical chart.

## Main results

* `FurtherTheory.Faithful.HasConeCharts.dense`, `HasConeCharts.locallyConnectedSpace`,
  `HasConeCharts.preconnectedSpace` and `HasConeCharts.preconnectedSpace_irrTotal`: the topology of
  the moduli space and of the prequantum circle bundle.
* `FurtherTheory.Faithful.HasConeCharts.extendsConstants`
* `FurtherTheory.Faithful.HasConeCharts.hasPhaseFunctions`
-/

open Filter Topology FlatConnection QuantumRep.SUn Set

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- Every class of flat connections has a conical chart. -/
def HasConeCharts (g n : ℕ) (d : ZMod n) : Prop :=
  ∀ m : SpecialUnitaryModuli g n d, Tip.HasConeChart
    (Quotient.mk'' : centralHolonomyVariety g _ (specialUnitaryCentre n d) → _) IsSmoothCurve
      (irreducibleModuli g n d) m

namespace HasConeCharts

variable (hS : HasConeCharts g n d)
include hS

/-- The irreducible classes are dense. -/
theorem dense : Dense (irreducibleModuli g n d) :=
  Tip.dense_of_hasConeChart hS

/-- The moduli space is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace (SpecialUnitaryModuli g n d) :=
  Tip.locallyConnectedSpace_of_hasConeChart hS

/-- The irreducible classes form a connected space. -/
theorem preconnectedSpace (hg : 2 ≤ g) (hn : 0 < n) :
    PreconnectedSpace (irreducibleModuli g n d) := by
  have := connectedSpace_moduli (d := d) hg hn
  exact Subtype.preconnectedSpace (Tip.isPreconnected_of_hasConeChart hS)

/-- The prequantum circle bundle over the irreducible classes is connected. -/
theorem preconnectedSpace_irrTotal (Q : QuantumModuli g n d) : PreconnectedSpace (IrrTotal Q) := by
  have := hS.preconnectedSpace Q.two_le_genus Q.rank_pos
  exact Faithful.preconnectedSpace_irrTotal Q

/-- **Locally constant functions extend** over the reducible classes. -/
theorem extendsConstants : ExtendsConstants g n d := fun _ _ hU hf h x hx =>
  (hS x).eventually_eq hS.dense (hU.mem_nhds hx) hf fun m hm => h m hm.1 hm.2

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  {m₀ : SpecialUnitaryModuli g n d} {O : Set (SpecialUnitaryModuli g n d)}

/-- **Phases near a reducible class come from a function.**  Phases along the smooth curves of
representations that come from functions near every irreducible class come from a continuous
function near every class. -/
theorem exists_phase_near (hO : O ∈ 𝓝 m₀)
    {Ph : (ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) → (ℝ → A) → Prop}
    (h1 : ∀ γ, IsSmoothCurve γ → (∀ t, (Quotient.mk'' (γ t) : SpecialUnitaryModuli g n d) ∈ O) →
      ∃ e : ℝ → A, Continuous e ∧ Ph γ e)
    (h2 : ∀ m ∈ O ∩ irreducibleModuli g n d, ∃ U ∈ 𝓝 m, ∃ G : SpecialUnitaryModuli g n d → A,
      ∀ γ e, Ph γ e → ∀ t, Quotient.mk'' (γ t) ∈ U →
        ∀ᶠ s in 𝓝 t, e s / G (Quotient.mk'' (γ s)) = e t / G (Quotient.mk'' (γ t))) :
    ∃ O' ∈ 𝓝 m₀, ∃ G : SpecialUnitaryModuli g n d → A, ContinuousOn G O' ∧
      ∀ γ e, Ph γ e → ∀ t,
        ContinuousAt (fun s => (Quotient.mk'' (γ s) : SpecialUnitaryModuli g n d)) t →
        Quotient.mk'' (γ t) ∈ O' ∩ irreducibleModuli g n d →
          ∀ᶠ s in 𝓝 t, e s / G (Quotient.mk'' (γ s)) = e t / G (Quotient.mk'' (γ t)) := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have hP : Tip.IsLocalPhase Quotient.mk'' IsSmoothCurve (irreducibleModuli g n d) O Ph := ⟨h1, h2⟩
  obtain ⟨V, hV, G, hG, hVG⟩ := hP.exists_function isOpen_irreducibleModuli hS hO
  refine ⟨V ∩ interior O, inter_mem hV (interior_mem_nhds.2 hO), G, hG.mono inter_subset_left,
    fun γ e he t ht hm => ?_⟩
  obtain ⟨U, hU, f, hf⟩ := h2 _ ⟨interior_subset hm.1.2, hm.2⟩
  filter_upwards [ht.eventually (hVG _ ⟨hm.1.1, hm.2⟩ U hU f hf), hf γ e he t (mem_of_mem_nhds hU)]
    with s hs hs'
  rw [← div_mul_div_cancel (e s) (f (Quotient.mk'' (γ s))), hs', ← inv_div (G _), hs, inv_div,
    div_mul_div_cancel]

/-- A continuous function that is locally constant along the smooth curves of representations, as
long as these are irreducible, is locally constant. -/
theorem eventually_eq_of_curves {F : SpecialUnitaryModuli g n d → A} (hO : O ∈ 𝓝 m₀)
    (hF : ContinuousOn F O)
    (h : ∀ γ, IsSmoothCurve γ → ∀ t, Quotient.mk'' (γ t) ∈ O ∩ irreducibleModuli g n d →
      ∀ᶠ s in 𝓝 t, F (Quotient.mk'' (γ s)) = F (Quotient.mk'' (γ t))) :
    ∀ᶠ m in 𝓝 m₀, F m = F m₀ := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have hI := isOpen_irreducibleModuli (g := g) (n := n) (d := d)
  have hloc {m} (hm : m ∈ interior O ∩ irreducibleModuli g n d) :
      interior O ∩ irreducibleModuli g n d ∈ 𝓝 m := (isOpen_interior.inter hI).mem_nhds hm
  have hP : Tip.IsLocalPhase Quotient.mk'' IsSmoothCurve (irreducibleModuli g n d) (interior O)
      fun γ (e : ℝ → A) => IsSmoothCurve γ ∧ e = 1 :=
    ⟨fun γ hγ _ => ⟨1, continuous_one, hγ, rfl⟩, fun m _ => ⟨univ, univ_mem, 1, fun γ e he t _ => by
      simp [he.2]⟩⟩
  obtain ⟨V, hV, G, -, hG⟩ := hP.exists_function hI hS (interior_mem_nhds.2 hO)
  refine (hS m₀).eventually_eq hS.dense (inter_mem hV (interior_mem_nhds.2 hO))
    (hF.mono (inter_subset_right.trans interior_subset)) fun m hm => ?_
  have hm' := hloc ⟨hm.1.2, hm.2⟩
  filter_upwards [hG m ⟨hm.1.1, hm.2⟩ _ univ_mem 1 fun γ e he t _ => by simp [he.2],
    hG m ⟨hm.1.1, hm.2⟩ _ hm' F fun γ e he t ht => by
      filter_upwards [h γ he.1 t ⟨interior_subset ht.1, ht.2⟩] with s hs
      rw [he.2, hs, Pi.one_apply, Pi.one_apply]] with m' h1 h2
  rw [Pi.one_apply, Pi.one_apply, div_one, div_one] at h1
  rwa [h1, div_right_inj] at h2

omit A in
/-- **The circle bundle near the reducible classes.** -/
theorem hasPhaseFunctions : HasPhaseFunctions g n d where
  locallyConnectedSpace := hS.locallyConnectedSpace
  exists_function _ _ hO _ h1 h2 := hS.exists_phase_near hO h1 h2
  eventually_eq _ _ hO _ hF h := hS.eventually_eq_of_curves hO hF h

end HasConeCharts

end FurtherTheory.Faithful

end
