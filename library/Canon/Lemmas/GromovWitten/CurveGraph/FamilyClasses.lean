/-
Cohomology classes on spaces glued from families of stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Orbifold
import Canon.Lemmas.GromovWitten.FixedMaps.OrbifoldClasses

/-!
# Classes on a space glued from families of stable curves

A space is glued from products of moduli spaces of stable curves by relabellings.  A cohomology
class on it is the same as a family of classes on these products that the relabellings respect.

## Main results

* `GromovWitten.CurveGraph.existsUnique_pullback`
-/

open GromovWitten.FixedMaps StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveGraph

open StableNodalCurve (Moduli)

attribute [local instance] StableMappingClass.Moduli.t2Space

/-- Relabelled families of curves have equally many automorphisms. -/
theorem IsRelabelling.prod_card_automorphisms_eq {V V' : Type} [Fintype V] [Fintype V']
    {g n : V → ℕ} {g' n' : V' → ℕ} {f : (∀ v, Moduli (g v) (n v)) → ∀ v, Moduli (g' v) (n' v)}
    (hf : IsRelabelling f) {C : ∀ v, StableNodalCurve (g v) (n v)}
    {D : ∀ v, StableNodalCurve (g' v) (n' v)} (h : f (fun v => .mk (C v)) = fun v => .mk (D v)) :
    ∏ v, Nat.card (automorphisms (D v)) = ∏ v, Nat.card (automorphisms (C v)) := by
  obtain ⟨τ, hg, σ, hτ⟩ := hf
  rw [← τ.prod_comp]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨φ, hφ, hm⟩ := (relabelModuli_mk_eq_iff (hg v) (σ v)).1
    ((hτ _ v).symm.trans (congrFun h (τ v)))
  exact card_automorphisms_relabelled (σ v) φ hφ hm

variable {I : Type} [Finite I] {V : I → Type} [∀ i, Fintype (V i)] {N : I → ℕ}
  {g n : ∀ i, V i → ℕ} {F : Type 1} [TopologicalSpace F] [T2Space F]
  {q : ∀ i, C(∀ v, Moduli (g i v) (n i v), F)} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Finite (G i)] [∀ i, MulAction (G i) (∀ v, Moduli (g i v) (n i v))]

/-- **A class on a space glued from families of curves** is the same as a family of classes on the
products of moduli spaces that the gluing homeomorphisms respect. -/
theorem existsUnique_pullback (e : ∀ i, Fin (N i) ≃ V i) (hs : ∀ i v, 2 < 2 * g i v + n i v)
    (hqo : ∀ i, IsOpenMap (q i)) (hsurj : ∀ p, ∃ i x, q i x = p)
    (hG : ∀ i (s : G i), IsRelabelling fun x : ∀ v, Moduli (g i v) (n i v) => s • x)
    {S : ∀ i j, Set ((∀ v, Moduli (g i v) (n i v)) ≃ₜ ∀ v, Moduli (g j v) (n j v))}
    (hS : ∀ i j x y, q i x = q j y ↔ ∃ e ∈ S i j, e x = y)
    (hSG : ∀ i, ∀ e, e ∈ S i i ↔ ∃ s : G i, ∀ x, e x = s • x)
    {c : ∀ i, ComplexCohomology (∀ v, Moduli (g i v) (n i v))}
    (hc : ∀ i j, ∀ e ∈ S i j, ComplexCohomology.pullback (e : C(_, _)) (c j) = c i) :
    ∃! x : ComplexCohomology F, ∀ i, ComplexCohomology.pullback (q i) x = c i := by
  choose K _ _ weight h hw _ using fun i => exists_isOrbifoldAtlas (e i) (hs i) one_ne_zero
  have := fun i => ContinuousConstSMul.mk fun s : G i => (hG i s).isHomeomorph.continuous
  refine existsUnique_pullback_of_isOrbifoldAtlas
    (chart := fun i x => (familyChart (e i) (g i) (n i) x).enlarge (K i)) h
    (fun i s x => ((hG i s).exists_isLift (e i) (e i) x).imp fun _ hφ => ⟨hφ.1, hφ.2, hφ.3⟩)
    hqo hsurj (fun i s x => ?_) hS hSG hc
  obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (g i v) (n i v), (fun v => Moduli.mk (C v)) = x :=
    ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨D, hD⟩ : ∃ D : ∀ v, StableNodalCurve (g i v) (n i v),
      (fun v => Moduli.mk (D v)) = s • fun v => Moduli.mk (C v) :=
    ⟨fun v => ((s • fun v => Moduli.mk (C v)) v).out, funext fun v => Quot.out_eq _⟩
  rw [← hD, hw, hw, (hG i s).prod_card_automorphisms_eq hD.symm]

end GromovWitten.CurveGraph
