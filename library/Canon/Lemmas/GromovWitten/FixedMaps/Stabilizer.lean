/-
The automorphisms of a fixed map that keep all numbers.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.NumberedParts
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The automorphisms of a numbered fixed map

An automorphism of a fixed map that keeps all its vertices and covers consists of automorphisms of
the curves at the vertices and of rotations of the covers.  A cover `z ↦ z ^ d` has `d` rotations.

## Main results

* `GromovWitten.FixedMaps.HasNumbering.card_stabilizer`
-/

open Function MulAction Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A continuous map of the sphere is a rotation if it has the same power as the identity. -/
theorem exists_eq_turn {d : ℕ} (hd : 0 < d) {ψ : OnePoint ℂ → OnePoint ℂ} (hψ : Continuous ψ)
    (h : ∀ z, OnePoint.map (· ^ d) (ψ z) = OnePoint.map (· ^ d) z) :
    ∃ r : Circle, r ^ d = 1 ∧ ψ = turn r := by
  have h1 (z : ℂ) : ∃ w : ℂ, (w : OnePoint ℂ) = ψ z := by
    refine OnePoint.ne_infty_iff_exists.1 fun hz => ?_
    have := h z
    rw [hz] at this
    exact OnePoint.infty_ne_coe _ this
  choose u hu using h1
  have hud (z) : u z ^ d = z ^ d := OnePoint.coe_injective (by
    have := h z
    rwa [← hu] at this)
  have huc : Continuous u := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 <| by
    rw [show ((↑) : ℂ → OnePoint ℂ) ∘ u = ψ ∘ (↑) from funext hu]
    exact hψ.comp OnePoint.continuous_coe
  have hfin : {w : ℂ | w ^ d = 1}.Finite := finite_of_ncard_pos (by
    rw [ncard_pow_eq hd one_ne_zero]
    exact hd)
  have hconst {z : ℂ} (hz : z ≠ 0) : u z / z = u 1 / 1 :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected.constant_of_mapsTo
      (T := {w : ℂ | w ^ d = 1}) (f := fun z => u z / z) hfin.isDiscrete
      (huc.continuousOn.div continuousOn_id fun z hz => hz) (fun z hz => by
        change (u z / z) ^ d = 1
        rw [div_pow, hud]
        exact div_self (pow_ne_zero _ hz)) hz one_ne_zero
  have hr : u 1 ^ d = 1 := by rw [hud, one_pow]
  obtain ⟨r, hr'⟩ : ∃ r : Circle, (r : ℂ) = u 1 :=
    ⟨⟨u 1, mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one hr hd.ne')⟩, rfl⟩
  refine ⟨r, Circle.coe_injective (by rw [Circle.coe_pow, hr', hr, Circle.coe_one]),
    funext fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => exact (map_pow_eq_endPoint_iff hd (s := true)).1 (h ∞)
  | coe z =>
    rw [← hu, turn_coe, hr']
    congr 1
    by_cases hz : z = 0
    · subst hz
      simpa [hd.ne'] using hud 0
    · rw [← div_eq_iff hz, hconst hz, div_one]

/-- The circle has `d` roots of unity of order `d`. -/
theorem card_circle_pow_eq_one {d : ℕ} (hd : 0 < d) : Nat.card {r : Circle // r ^ d = 1} = d := by
  conv_rhs => rw [← ncard_pow_eq hd one_ne_zero]
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (.ofBijective (fun r => ⟨r.1, ?_⟩) ⟨fun r s h => ?_, fun z => ?_⟩)
  · exact (Circle.coe_pow _ _).symm.trans (congrArg _ r.2)
  · exact Subtype.ext (Circle.coe_injective (Subtype.mk.inj h))
  · exact ⟨⟨⟨z, mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one z.2 hd.ne')⟩,
      Subtype.ext z.2⟩, rfl⟩

variable {g d h n a b e : ℕ} {Γ Γ' : FixedGraph g d h a b e} {m m' : Fin n → Fin a ⊕ Fin b}
  {N N' : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {C' : ∀ v, StableNodalCurve (Γ'.genus v) (N' v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {i' : ∀ v, (C' v).carrier → f.curve.carrier}
  {j j' : Fin e → OnePoint ℂ → f.curve.carrier} {ν : f.Numbering a b e}

namespace HasNumbering

/-- **The covers** are determined by the numbering, up to rotations. -/
theorem exists_turn (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') (k : Fin e) :
    ∃ r : Circle, r ^ (Γ.degree k : ℕ) = 1 ∧ ∀ z, j' k z = j k (turn r z) := by
  have hj (z) : j k (invFun (j k) (j' k z)) = j' k z :=
    invFun_eq ((hν.range_cover_eq hν' hA hA' k).superset (mem_range_self z))
  obtain ⟨r, hr, h⟩ := exists_eq_turn (Γ.degree_pos k) (ψ := fun z => invFun (j k) (j' k z))
    ((hA.cover k).2.1.isInducing.continuous_iff.2 (by
      simpa only [comp_def, hj] using (hA'.cover k).2.1.continuous)) fun z => by
    rw [← (hA.cover k).2.2, hj, (hA'.cover k).2.2, hν.degree_eq hν' hA hA']
  exact ⟨r, hr, fun z => by rw [← h, hj]⟩

/-- **The automorphisms of a numbered fixed map** are those of the curves at its vertices and the
rotations of its covers. -/
theorem card_stabilizer (hν : HasNumbering ν Γ m C i j) (hA : IsAssembly Γ m C f i j) :
    Nat.card (stabilizer f.automorphisms ν) =
      (∏ v : {v // ¬ IsPoint Γ m v}, Nat.card (automorphisms (C v))) *
        ∏ k, (Γ.degree k : ℕ) := by
  let R (σ : f.automorphisms) (p : (∀ v : {v // ¬ IsPoint Γ m v}, automorphisms (C v)) ×
      ∀ k, {r : Circle // r ^ (Γ.degree k : ℕ) = 1}) : Prop :=
    (∀ v x, σ.1 (i v.1 x) = i v.1 ((p.1 v).1 x)) ∧ ∀ k z, σ.1 (j k z) = j k (turn (p.2 k).1 z)
  have h₁ (σ : stabilizer f.automorphisms ν) : ∃ p, R σ p := by
    have hσ := hν.smul σ
    rw [σ.2] at hσ
    obtain ⟨H, hH, hHσ⟩ := σ.1.2
    have hA' := hA.map hH
    rw [hHσ] at hA'
    choose φ hφ hφi using fun v : {v // ¬ IsPoint Γ m v} => hσ.exists_isNodalIso hν hA' hA v.2
    choose r hr hrj using hν.exists_turn hσ hA hA'
    exact ⟨⟨fun v => ⟨_, φ v, hφ v, rfl⟩, fun k => ⟨r k, hr k⟩⟩, fun v x => (hφi v x).symm, hrj⟩
  have h₂ (p) : ∃ σ : stabilizer f.automorphisms ν, R σ p := by
    classical
    have hA' := hA.smul (c := 1) (r := fun k => (p.2 k).1) fun k => by rw [(p.2 k).2, inv_one]
    obtain ⟨H, hH, hi, hj⟩ := hA.exists_isIso hA'
      (φ := fun v => if hv : ¬ IsPoint Γ m v then (p.1 ⟨v, hv⟩).1 else id) fun v hv => by
        obtain ⟨φ, hφ, hp⟩ := (p.1 ⟨v, hv⟩).2
        exact ⟨φ, hφ, by rw [dif_pos hv, hp]⟩
    have hH' : f.IsIso f H := ⟨hH.1, hH.2.1, fun x => (turn_one _).symm.trans (hH.2.2 x)⟩
    have hR : R ⟨H.toEquiv, H, hH', rfl⟩ p := ⟨fun v x => by
      have := hi v v.2 x
      rwa [dif_pos v.2] at this, hj⟩
    refine ⟨⟨_, (hν.smul ⟨H.toEquiv, H, hH', rfl⟩).unique ⟨fun k z => ?_, fun s => ?_,
      fun v hv x => ?_⟩ (hA.map hH')⟩, hR⟩
    · exact (congrArg _ (hR.2 k z)).trans (hν.cover k _)
    · rw [comp_apply, hR.2, turn_endPoint]
      exact hν.ends s
    · rw [comp_apply, hR.1 ⟨v, hv⟩]
      exact hν.curve v hv _
  have h₃ {σ σ' p} (h : R σ p) (h' : R σ' p) : σ = σ' := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 x
    exacts [(h.1 v x).trans (h'.1 v x).symm, (h.2 k z).trans (h'.2 k z).symm]
  have h₄ {σ p p'} (h : R σ p) (h' : R σ p') : p = p' := by
    refine Prod.ext (funext fun v => Subtype.ext (Equiv.ext fun x => ?_))
      (funext fun k => Subtype.ext (Circle.coe_injective ?_))
    · exact (hA.curve v v.2).2.1.injective ((h.1 v x).symm.trans (h'.1 v x))
    · have := (hA.cover k).2.1.injective ((h.2 k ((1 : ℂ) : OnePoint ℂ)).symm.trans (h'.2 k _))
      simpa using OnePoint.coe_injective this
  choose F hF using h₁
  rw [Nat.card_congr (.ofBijective F ⟨fun σ σ' h => Subtype.ext (h₃ (hF σ) (h ▸ hF σ')),
    fun p => ?_⟩), Nat.card_prod, Nat.card_pi, Nat.card_pi]
  · exact congrArg _ (Finset.prod_congr rfl fun k _ => card_circle_pow_eq_one (Γ.degree_pos k))
  · obtain ⟨σ, hσ⟩ := h₂ p
    exact ⟨σ, h₄ (hF σ) hσ⟩

end HasNumbering

end GromovWitten.FixedMaps
