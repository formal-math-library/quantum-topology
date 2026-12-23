/-
Guarded settings on a surface that is sewn to a torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnGuards
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Grid.TorusDiagram

/-!
# Settings on a sewn surface

Families of circles in general position off a disc stay so with one more circle each on a torus in
the place of the disc.  Guarded settings stay guarded settings.

## Main results

* `FurtherProofs.FloerNaturality.AreFamilies.addCircle`: general position.
* `FurtherProofs.FloerNaturality.IsGuardedSetting.addCircle`: guarded settings.
-/

open Set Function Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Some circles of a system on the torus are a system. -/
theorem isTorusSystem_comp {n n' : ℕ} {δ : Fin n → Circle → AngleTorus} (h : IsTorusSystem δ)
    {e : Fin n' → Fin n} (he : Injective e) : IsTorusSystem (δ ∘ e) where
  contMDiff i := h.contMDiff (e i)
  injective i := h.injective (e i)
  velocity_ne_zero i := h.velocity_ne_zero (e i)
  notMem i := h.notMem (e i)
  isPreconnected_compl i := h.isPreconnected_compl (e i)
  isClosed_range i := h.isClosed_range (e i)
  transverse _ _ hij := h.transverse _ _ (he.ne hij)
  no_triple_point _ _ _ hij hjl hil := h.no_triple_point _ _ _ (he.ne hij) (he.ne hjl) (he.ne hil)

variable {E : PointedDiagram} (N : NeckPlace E) {c : BoundaryCoordinates E.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l) {n : ℕ} {a : Fin n → CircleFamily E}
  {δ : Fin n → Circle → AngleTorus} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  {χ' : C(ModelSurface c, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k} {f : Flavour} {T T' : Set (Fin n)}

/-- **Families in general position** off the disc, with one more circle each on the torus. -/
theorem AreFamilies.addCircle (h : AreFamilies E a) (ha : ∀ i, N.Misses (a i))
    (hδ : IsTorusSystem δ) : AreFamilies (N.model hc) fun i => N.addCircle hc (a i) (δ i) := by
  let M := modelMultiDiagram h.multi c hc.target (disjoint_left.2 fun x hx hx' => by
    have hs := ((hc.mem_source x).1 hx).1
    rcases hx' with hx' | hx'
    · obtain ⟨i, j, t, rfl⟩ := mem_iUnion₂.1 hx'
      exact ha i j t hs
    · exact disjoint_left.1 N.disjoint hs (.inr hx')) hδ
  exact ⟨M.two_le, fun i => ⟨M.curve_isSmoothEmbedding i, M.curve_disjoint i,
    fun m => M.w_notMem m i, M.component i⟩, M.transverse, fun _ _ _ => circleSet_inter_eq_empty M⟩

variable {a₀ b₀ : CircleFamily E} {a₀' b₀' : CircleFamily (N.model hc)}

/-- **Guarded settings** off the disc, with one more circle each on the torus. -/
theorem IsGuardedSetting.addCircle (h : IsGuardedSetting χ m a₀ b₀ f a T T')
    (ha : ∀ i, N.Misses (a i)) (hχ : IsPairingOver c χ χ') (hδ : IsTorusSystem δ)
    (hδ' : AreTorusGuarded δ)
    (hl : ∀ i ∈ T, AreEquivalentFamilies (E.w m) a₀ (a i) →
      AreEquivalentFamilies ((N.model hc).w m) a₀' (N.addCircle hc (a i) (δ i)))
    (hu : ∀ i ∈ T', AreEquivalentFamilies (E.w m) b₀ (a i) →
      AreEquivalentFamilies ((N.model hc).w m) b₀' (N.addCircle hc (a i) (δ i))) :
    IsGuardedSetting (E := N.model hc) χ' m a₀' b₀' f (fun i => N.addCircle hc (a i) (δ i))
      T T' where
  areFamilies := h.areFamilies.addCircle N hc ha hδ
  disjoint := h.disjoint
  lower i hi := hl i hi (h.lower i hi)
  upper i hi := hu i hi (h.upper i hi)
  isGuarded := h.isGuarded.addCircle N hc ha hχ hδ' (fun i =>
    (Grid.isSmoothEmbedding_of_velocity' (hδ.injective i) (hδ.contMDiff i)
      (hδ.velocity_ne_zero i)).isEmbedding.continuous) hδ.notMem

end FurtherProofs.FloerNaturality

end
