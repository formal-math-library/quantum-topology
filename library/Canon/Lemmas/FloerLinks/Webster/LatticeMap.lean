/-
Lemmas only: the map of the integral forms into a module spanned by lowered vectors.
-/
import Canon.Lemmas.FloerLinks.Webster.ColouringUnique
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.LoweringSpan

/-!
# The map of the integral form of `V(λ)` into a module with the same highest weight

A weight basis of Lusztig's form of `V(λ)` maps into every free module of finite rank with a
highest weight vector of weight `λ`, equivariantly and injectively.  If after an extension of
scalars the lowered vectors span, the rank of the module is the number of basis vectors and
their images span.

## Main results

* `FloerLinks.Webster.exists_latticeMap`: the map.
* `FloerLinks.Webster.rho_F_latticeMap`, `FloerLinks.Webster.rho_K_latticeMap`: it carries
  the operators `F_i` and `K_i⁻¹` along.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {n : I → ℕ} {lam : Λ}
  (hn : ∀ i, G.coroot i lam = n i) {N : ℕ}
  (e : Module.Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm G.cartan n))
  (deg : Fin N → I →₀ ℕ) (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace G.cartan n (deg s))
  (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
    IntegrableModule.RootForm.integralForm G.cartan n)
  {k : Type u} [CommRing k] {q : kˣ} {X : LusztigRep G k q}

section Exists

variable [IsDomain k] {L : Type*} [Field L] [Algebra k L] [FaithfulSMul k L] {qL : Lˣ}
  (hqL : (qL : L) = algebraMap k L q) (hq : ∀ m : ℕ, m ≠ 0 → qL ^ m ≠ 1)
  [Module.Free k X.V] [Module.Finite k X.V] {v : X.V} (hv : v ∈ X.weight lam) (hv0 : v ≠ 0)
  (hE : ∀ i, X.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0)
  {R : Type*} [CommRing R] [Nontrivial R] [Algebra k R] (hX : lowerSpan R X v = ⊤)

include hn he hspan hqL hq hv hv0 hE hX

/-- **The map of the integral form**: it is equivariant and carries the highest weight vector
along; the module has rank `N` and the images of the basis span after extension of scalars. -/
theorem exists_latticeMap :
    ∃ g : (Fin N → k) →ₗ[k] X.V,
      g (specVec G n e k q (IntegrableModule.RootForm.vector G.cartan n)) = v ∧
      (∀ a z, g (weylRep G n lam hn e deg he hspan k q a z) = X.ρ a (g z)) ∧
      Module.finrank k X.V = N ∧
      Submodule.span R (Set.range fun s => (1 : R) ⊗ₜ[k] g (Pi.single s 1)) = ⊤ := by
  let Y := weylModule G n lam hn e deg he hspan k q
  have : Module.Free k Y.V := inferInstanceAs (Module.Free k (Fin N → k))
  have : Module.Finite k Y.V := inferInstanceAs (Module.Finite k (Fin N → k))
  let w : Y.V := specVec G n e k q (IntegrableModule.RootForm.vector G.cartan n)
  have hw : w ∈ Y.weight lam := by
    have h := specVec_mem_coordDegree G n lam e deg he k q
      (IntegrableModule.vector_mem_weightSpace G.cartan n)
    rw [Finsupp.sum_zero_index, sub_zero] at h
    exact h
  have hEw : ∀ i, Y.ρ (RestrictedUq.E G.latticeDatum k q i 1) w = 0 := fun i =>
    weylRep_E_vector G n lam hn e deg he hspan k q i one_ne_zero
  have hgen : Function.Surjective fun a => Y.ρ a w :=
    surjective_weylRep_specVec_vector G n lam hn e deg he hspan k q
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd (e.repr.injective (Subsingleton.elim _ (e.repr 0)))
        (IntegrableModule.vector_ne_zero G.cartan n)
    · exact h
  have hw0 : w ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := hgen (Pi.single ⟨0, hN⟩ 1)
    simp only [h, map_zero] at ha
    exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin N => k) ⟨0, hN⟩ 1).symm.trans
      (congrFun ha.symm _))
  have h1 : ∀ b, Y.ρ b w = 0 → X.ρ b v = 0 := fun b =>
    rho_apply_eq_zero_of_highestWeight hqL hq hn hw hv hw0 hEw hE
  have h2 : ∀ b, X.ρ b v = 0 → Y.ρ b w = 0 := fun b =>
    rho_apply_eq_zero_of_highestWeight hqL hq hn hv hw hv0 hE hEw
  choose a ha using hgen
  change ∀ z, Y.ρ (a z) w = z at ha
  have key : ∀ b, X.ρ (a (Y.ρ b w)) v = X.ρ b v := fun b => by
    refine sub_eq_zero.1 ?_
    rw [← LinearMap.sub_apply, ← map_sub]
    exact h1 _ (by rw [map_sub, LinearMap.sub_apply, ha, sub_self])
  let g : Y.V →ₗ[k] X.V :=
    { toFun := fun z => X.ρ (a z) v
      map_add' := fun y z => by
        rw [← LinearMap.add_apply, ← map_add, ← key (a y + a z)]
        simp only [map_add, LinearMap.add_apply, ha]
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← LinearMap.smul_apply, ← map_smul, ← key (c • a z)]
        simp only [map_smul, LinearMap.smul_apply, ha] }
  have hgv : g w = v := by
    have h := key 1
    rwa [map_one, map_one, Module.End.one_apply, Module.End.one_apply] at h
  have hgρ : ∀ b z, g (Y.ρ b z) = X.ρ b (g z) := fun b z => by
    show X.ρ (a (Y.ρ b z)) v = X.ρ b (X.ρ (a z) v)
    conv_lhs => rw [← ha z]
    rw [← Module.End.mul_apply (Y.ρ b), ← map_mul, key, map_mul, Module.End.mul_apply]
  have hginj : Function.Injective g :=
    LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun z hz => by
      rw [← ha z]
      exact h2 _ hz)
  have hwords : ∀ l : List I, lowerWord X l v = g (lowerWord Y l w) := fun l => by
    induction l using List.reverseRecOn with
    | nil => exact hgv.symm
    | append_singleton l i ih => rw [lowerWord_concat, lowerWord_concat, ih, hgρ]
  have hspan' : Submodule.span R (Set.range fun s => (1 : R) ⊗ₜ[k] g (Pi.single s 1)) = ⊤ := by
    refine top_le_iff.1 (hX ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨l, rfl⟩
    show (1 : R) ⊗ₜ[k] lowerWord X l v ∈ _
    rw [hwords]
    generalize (lowerWord Y l w : Fin N → k) = z
    rw [show g z = ∑ s, z s • g (Pi.single s 1) from
        (congrArg g (pi_eq_sum_univ' z)).trans ((map_sum g _ _).trans
          (Finset.sum_congr rfl fun s _ => map_smul g _ _)), TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul R]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨g, hgv, hgρ, le_antisymm ?_ ?_, hspan'⟩
  · have h := finrank_range_le_card (R := R) fun s => (1 : R) ⊗ₜ[k] g (Pi.single s 1)
    rw [Set.finrank, hspan', finrank_top] at h
    rwa [Module.finrank_baseChange, Fintype.card_fin] at h
  · have h : Module.finrank k (Fin N → k) ≤ Module.finrank k X.V :=
      LinearMap.finrank_le_finrank_of_injective (f := g) hginj
    rwa [Module.finrank_fin_fun] at h

end Exists

variable {g : (Fin N → k) →ₗ[k] X.V}
  (hg : ∀ a z, g (weylRep G n lam hn e deg he hspan k q a z) = X.ρ a (g z))
  {y : IntegrableModule.RootForm G.cartan n}
  (hy : y ∈ IntegrableModule.RootForm.integralForm G.cartan n)

include hg hy

/-- An equivariant map carries `F_i` along. -/
theorem rho_F_latticeMap (i : I) :
    X.ρ (RestrictedUq.F G.latticeDatum k q i 1) (g (specVec G n e k q y)) =
      g (specVec G n e k q (IntegrableModule.opF G.cartan n i y)) := by
  rw [← hg, weylRep_F_specVec G n lam hn e deg he hspan k q i 1 hy, dividedPower_one]

/-- An equivariant map carries `K_i⁻¹` along. -/
theorem rho_K_latticeMap (i : I) :
    X.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) (g (specVec G n e k q y)) =
      g (specVec G n e k q (IntegrableModule.opKInv G.cartan n i y)) := by
  rw [← hg]
  refine congrArg g ((weylRep_specVec G n lam hn e deg he hspan k q
    ⟨_, Uq.K_mem_lusztigForm _⟩ hy).trans (congrArg (specVec G n e k q) ?_))
  rw [← IntegrableModule.opTorus_neg_root G.cartan n G.latticeDatum (eval_root G n hn) i]
  exact LinearMap.congr_fun (IntegrableModule.rep_K G.cartan n G.latticeDatum
    (eval_root G n hn) _) y

end FloerLinks.Webster
