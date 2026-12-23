/-
Maps of prequantum circle bundles that preserve parallel transport, reducible classes included.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.GlobalLift
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Horizontal
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ParallelLift
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum

/-!
# Maps that preserve parallel transport

## Main definition

* `FurtherTheory.Faithful.IsParallelOn`: a map of prequantum circle bundles over a map of the
  moduli space preserves the horizontal lifts of smooth curves of representations over an open set.

## Main results

* `FurtherTheory.Faithful.isParallelOn_ofPhase`: such maps given by functions on the moduli space.
-/

open FlatConnection Filter QuantumRep.SUn Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The rotations of the circle bundle over the irreducible locus. -/
@[reducible] def irrAction (Q : QuantumModuli g n d) : MulAction Circle (IrrTotal Q) where
  smul c p := ⟨c • p.1, ((Q.proj_eq_iff _ _).2 ⟨c, rfl⟩) ▸ p.2⟩
  one_smul p := Subtype.ext (one_smul Circle p.1)
  mul_smul a b p := Subtype.ext (mul_smul a b p.1)

attribute [local instance] irrAction

variable (Q Q' : QuantumModuli g n d)

/-- Over the open set `O` the map `Ψ` of the circle bundles is an isomorphism of bundles over the
map `φ` of the moduli space, given by the map `f` of representations, that preserves parallel
transport. -/
structure IsParallelOn (f : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
      centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (φ : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d)
    (O : Set (SpecialUnitaryModuli g n d)) (Ψ : Q.Total → Q'.Total) : Prop where
  continuousOn : ContinuousOn Ψ (Q.proj ⁻¹' O)
  map_smul : ∀ (c : Circle) p, Q.proj p ∈ O → Ψ (c • p) = c • Ψ p
  proj_eq : ∀ p, Q.proj p ∈ O → Q'.proj (Ψ p) = φ (Q.proj p)
  parallel : ∀ γ c c', IsParallelLift Q γ c → IsParallelLift Q' (fun t => f (γ t)) c' → ∀ t,
    Q.proj (c t) ∈ O ∩ irreducibleModuli g n d → ∃ k : Circle, ∀ᶠ s in 𝓝 t, Ψ (c s) = k • c' s

variable {Q Q'} {f : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
    centralHolonomyVariety g _ (specialUnitaryCentre n d)}
  {φ : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d}
  {O : Set (SpecialUnitaryModuli g n d)} {Ψ : Q.Total → Q'.Total}

/-- A map that preserves parallel transport over a set does so over a smaller one. -/
theorem IsParallelOn.mono (h : IsParallelOn Q Q' f φ O Ψ) {O' : Set (SpecialUnitaryModuli g n d)}
    (hO : O' ⊆ O) : IsParallelOn Q Q' f φ O' Ψ :=
  ⟨h.continuousOn.mono (preimage_mono hO), fun c p hp => h.map_smul c p (hO hp),
    fun p hp => h.proj_eq p (hO hp), fun γ c c' hc hc' t ht =>
      h.parallel γ c c' hc hc' t ⟨hO ht.1, ht.2⟩⟩

/-- A map that near every point of a set is a rotation of one that preserves parallel transport does
so. -/
theorem isParallelOn_of_forall_exists (h : ∀ m ∈ O, ∃ (U : Set _) (Φ : Q.Total → Q'.Total)
    (k : Circle), U ∈ 𝓝 m ∧ IsParallelOn Q Q' f φ U Φ ∧ ∀ p, Q.proj p ∈ U → Ψ p = k • Φ p) :
    IsParallelOn Q Q' f φ O Ψ := by
  have hsmul : ∀ (c : Circle) p, Q.proj (c • p) = Q.proj p := fun c p =>
    ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
  have hsmul' : ∀ (c : Circle) p, Q'.proj (c • p) = Q'.proj p := fun c p =>
    ((Q'.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
  refine ⟨fun p hp => ?_, fun c p hp => ?_, fun p hp => ?_, fun γ c c' hc hc' t ht => ?_⟩
  · obtain ⟨U, Φ, k, hU, hΦ, hk⟩ := h _ hp
    have hU' : Q.proj ⁻¹' U ∈ 𝓝 p := Q.isQuotientMap_proj.continuous.continuousAt hU
    exact (((hΦ.continuousOn.continuousAt hU').const_smul k).congr
      (eventually_of_mem hU' fun q hq => (hk q hq).symm)).continuousWithinAt
  · obtain ⟨U, Φ, k, hU, hΦ, hk⟩ := h _ hp
    have hpU := mem_of_mem_nhds hU
    rw [hk _ (by rwa [hsmul]), hk p hpU, hΦ.map_smul c p hpU, ← mul_smul, mul_comm, mul_smul]
  · obtain ⟨U, Φ, k, hU, hΦ, hk⟩ := h _ hp
    have hpU := mem_of_mem_nhds hU
    rw [hk p hpU, hsmul', hΦ.proj_eq p hpU]
  · obtain ⟨U, Φ, k, hU, hΦ, hk⟩ := h _ ht.1
    obtain ⟨l, hl⟩ := hΦ.parallel γ c c' hc hc' t ⟨mem_of_mem_nhds hU, ht.2⟩
    refine ⟨k * l, ?_⟩
    filter_upwards [hl, (Q.isQuotientMap_proj.continuous.comp hc.continuous).continuousAt hU]
      with s hs hsU
    rw [hk _ hsU, hs, mul_smul]

/-- The map of the circle bundles given by a function on the moduli space and local sections. -/
def ofPhase (Q Q' : QuantumModuli g n d)
    (φ : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d)
    (σ : SpecialUnitaryModuli g n d → Q.Total) (σ' : SpecialUnitaryModuli g n d → Q'.Total)
    (G : SpecialUnitaryModuli g n d → Circle) (p : Q.Total) : Q'.Total :=
  (circlePhase (σ (Q.proj p)) p * G (Q.proj p)) • σ' (φ (Q.proj p))

/-- The map given by a function preserves parallel transport when the function makes up for the
phases of the horizontal lifts relative to the sections. -/
theorem isParallelOn_ofPhase {O' : Set (SpecialUnitaryModuli g n d)}
    {σ : SpecialUnitaryModuli g n d → Q.Total} {σ' : SpecialUnitaryModuli g n d → Q'.Total}
    {G : SpecialUnitaryModuli g n d → Circle}
    (hφ : Continuous φ) (hf : ∀ ρ, φ (Quotient.mk'' ρ) = Quotient.mk'' (f ρ)) (hO : IsOpen O)
    (hφO : MapsTo φ O O') (hσ : ContinuousOn σ O) (hσ' : ContinuousOn σ' O')
    (hσO : ∀ x ∈ O, Q.proj (σ x) = x) (hσO' : ∀ x ∈ O', Q'.proj (σ' x) = x)
    (hG : ContinuousOn G O)
    (hpar : ∀ γ c c', IsParallelLift Q γ c → IsParallelLift Q' (fun t => f (γ t)) c' → ∀ t,
      Q.proj (c t) ∈ O ∩ irreducibleModuli g n d → ∃ k : Circle, ∀ᶠ s in 𝓝 t,
        circlePhase (σ' (Q'.proj (c' s))) (c' s) / circlePhase (σ (Q.proj (c s))) (c s) =
          k * G (Q.proj (c s))) :
    IsParallelOn Q Q' f φ O (ofPhase Q Q' φ σ σ' G) := by
  have hsmul : ∀ (c : Circle) p, Q.proj (c • p) = Q.proj p := fun c p =>
    ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
  have hsmul' : ∀ (c : Circle) p, Q'.proj (c • p) = Q'.proj p := fun c p =>
    ((Q'.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
  have hπ := Q.isQuotientMap_proj.continuous
  have hm : MapsTo Q.proj (Q.proj ⁻¹' O) O := mapsTo_preimage _ _
  have hphase : ∀ p, Q.proj p ∈ O → circlePhase (σ (Q.proj p)) p • σ (Q.proj p) = p := fun p hp =>
    circlePhase_smul ((Q.proj_eq_iff _ _).1 (hσO _ hp))
  refine ⟨?_, fun c p hp => ?_, fun p hp => ?_, fun γ c c' hc hc' t ht => ?_⟩
  · exact ((ContinuousOn.circlePhase Q.proj_eq_iff Q.free (hσ.comp hπ.continuousOn hm)
      continuousOn_id fun p hp => hσO _ hp).mul (hG.comp hπ.continuousOn hm)).smul
        (hσ'.comp (hφ.comp hπ).continuousOn fun p hp => hφO hp)
  · have h1 : circlePhase (σ (Q.proj p)) (c • p) = c * circlePhase (σ (Q.proj p)) p :=
      circle_eq_of_smul_eq Q.free (p := σ (Q.proj p)) (by
        have h2 := hphase (c • p) (by rwa [hsmul])
        rw [hsmul] at h2
        rw [h2, mul_smul, hphase p hp])
    simp only [ofPhase, hsmul, h1, mul_assoc, mul_smul]
  · exact (hsmul' _ _).trans (hσO' _ (hφO hp))
  · obtain ⟨k, hk⟩ := hpar γ c c' hc hc' t ht
    refine ⟨k⁻¹, ?_⟩
    filter_upwards [hk, (hπ.comp hc.continuous).continuousAt.eventually (hO.mem_nhds ht.1)]
      with s hs hsO
    have h1 : φ (Q.proj (c s)) = Q'.proj (c' s) := by rw [hc.proj_eq, hf, hc'.proj_eq]
    have h2 : circlePhase (σ' (Q'.proj (c' s))) (c' s) • σ' (Q'.proj (c' s)) = c' s :=
      circlePhase_smul ((Q'.proj_eq_iff _ _).1 (hσO' _ (h1 ▸ hφO hsO)))
    rw [ofPhase, h1]
    conv_rhs => rw [← h2, ← mul_smul]
    congr 1
    rw [eq_inv_mul_iff_mul_eq, mul_left_comm, ← hs, mul_div_cancel]

end FurtherTheory.Faithful
