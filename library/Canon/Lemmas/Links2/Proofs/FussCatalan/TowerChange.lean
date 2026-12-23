/-
The planar algebra of a subfactor does not depend on the Jones tower.
-/
import Canon.Lemmas.PlanarAlgebra.Transport
import Canon.Lemmas.Subfactor.TowerPresentationProperties
import Canon.Lemmas.Subfactor.TowerPresentationUnique
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso
import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# The planar algebras of two Jones towers

The planar algebras that two Jones towers of one inclusion carry on their relative commutants are
isomorphic, whatever algebras hold the towers.

## Main results

* `Published2.Links.FussCatalan.exists_starAlgEquiv_toFun`
-/

namespace Published2.Links.FussCatalan

open PlanarAlgebraB Subfactor

universe u v w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {δ : ℝ}
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {incl' : ∀ k, relativeCommutant (T' 0) (T' k) →ₐ[ℂ] relativeCommutant (T' 0) (T' (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}
  {Φ' : Presentation ℂ (fun k => relativeCommutant (T' 0) (T' k))
    (fun k => relativeCommutant (T' 0) (T' k)) incl'}

/-- The planar algebras of two Jones towers of one inclusion are isomorphic. -/
theorem exists_starAlgEquiv_toFun (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
    (hΦ' : IsTowerPlanarAlgebra N M δ T' e' tr' Φ') :
    ∃ θ : ∀ n, relativeCommutant (T 0) (T n) ≃⋆ₐ[ℂ] relativeCommutant (T' 0) (T' n),
      ∀ n (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false n n),
        θ n (Φ.toFun n (MonoidAlgebra.of ℂ _ S)) =
          Φ'.toFun n (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun j => θ j) S)) := by
  obtain ⟨⟨hJ, -, hδ, -⟩, -, hv, hE, F, E, hF, hEx, hcl⟩ := hΦ
  obtain ⟨⟨hJ', -, -, -⟩, -, hv', hE', F', E₁, hF', hEx', hcl'⟩ := hΦ'
  have hT := hJ.isAlgebraic
  have hT' := hJ'.isAlgebraic
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  obtain ⟨Ξ, hΞ, hΞe, hΞtr, hΞE, -⟩ := hJ.exists_starAlgEquiv_iSup_relativeCommutant hJ'
  have hle : ∀ n, relativeCommutant (T 0) (T n) ≤ ⨆ j, relativeCommutant (T 0) (T j) :=
    fun n => le_iSup (fun j => relativeCommutant (T 0) (T j)) n
  have hle' : ∀ n, relativeCommutant (T' 0) (T' n) ≤ ⨆ j, relativeCommutant (T' 0) (T' j) :=
    fun n => le_iSup (fun j => relativeCommutant (T' 0) (T' j)) n
  choose θ hθ using fun n =>
    BasicConstruction.exists_starAlgEquiv_restrict (hle n) (hle' n) Ξ fun x => hΞ 0 n x
  have hθtr : ∀ n (x : relativeCommutant (T 0) (T n)), tr' (θ n x) = tr x := fun n x => by
    rw [hθ, hΞtr]
  have hθe : ∀ n (x : relativeCommutant (T 0) (T n)) i, (x : B) = e i → (θ n x : B') = e' i :=
    fun n x i hx => by rw [hθ]; exact hΞe i ⟨x, hle n x.2⟩ hx
  -- closing the last string
  have hlast : ∀ n (x : relativeCommutant (T 0) (T (n + 1))) (z : relativeCommutant (T 0) (T n)),
      (z : B) = E n x → (θ n z : B') = E₁ n (θ (n + 1) x) := fun n x z hz => by
    have hx : ((θ (n + 1) x : relativeCommutant (T' 0) (T' (n + 1))) : B') ∈ T' (n + 1) :=
      Tower.mem_of_mem_relativeCommutant (θ (n + 1) x).2
    have hz' : ((θ n z : relativeCommutant (T' 0) (T' n)) : B') ∈ T' n :=
      Tower.mem_of_mem_relativeCommutant (θ n z).2
    refine ((hEx' n).apply_eq_of_forall_tr_mul hx hz' fun w hw => ?_).symm
    rw [hT'.tr_mul_comm n _ hw _ hz', hT'.tr_mul_comm (n + 1) _ (hT'.mono n hw) _ hx, hθ, hθ]
    refine hΞE n ⟨x, hle _ x.2⟩ ⟨z, hle _ z.2⟩ (fun y hy => ?_) w hw
    have hx0 := Tower.mem_of_mem_relativeCommutant x.2
    show tr ((z : B) * y) = tr ((x : B) * y)
    rw [hT.tr_mul_comm n _ (Tower.mem_of_mem_relativeCommutant z.2) _ hy,
      hT.tr_mul_comm (n + 1) _ hx0 _ (hT.mono n hy), hz, ((hEx n).apply_mem _ hx0).2 y hy]
  -- closing the first string
  have hfirst : ∀ n (x z : relativeCommutant (T 0) (T (n + 1))),
      (z : B) = F (n + 1) x → (θ (n + 1) z : B') = F' (n + 1) (θ (n + 1) x) := fun n x z hz => by
    refine ((hF' (n + 1)).apply_eq_of_forall_tr_mul (θ (n + 1) x).2 ?_ fun w hw => ?_).symm
    · rw [hθ]
      exact (hΞ 1 (n + 1) _).2 (hz ▸ ((hF (n + 1)).apply_mem _ x.2).1)
    · obtain ⟨y, hy⟩ := (θ (n + 1)).surjective ⟨w, (hF' (n + 1)).le hw⟩
      have hyw : ((θ (n + 1) y : relativeCommutant (T' 0) (T' (n + 1))) : B') = w :=
        congrArg Subtype.val hy
      have hy1 : (y : B) ∈ relativeCommutant (T 1) (T (n + 1)) := by
        rw [hθ] at hyw
        exact (hΞ 1 (n + 1) ⟨y, hle _ y.2⟩).1 (hyw ▸ hw)
      rw [← hyw, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← map_mul, ← map_mul, hθtr, hθtr,
        MulMemClass.coe_mul, MulMemClass.coe_mul, hz]
      exact ((hF (n + 1)).apply_mem _ x.2).2 _ hy1
  have hΩ : ∀ n (x : relativeCommutant (T' 0) (T' n)) (y : relativeCommutant (T 0) (T n)),
      (θ n).symm x = y ↔ (x : B') = θ n y := fun n x y =>
    ⟨fun h => by rw [← h, StarAlgEquiv.apply_symm_apply], fun h => by
      rw [show x = θ n y from Subtype.ext h, StarAlgEquiv.symm_apply_apply]⟩
  have hclose : ∀ k (S' : TangleB (fun k => relativeCommutant (T' 0) (T' k)) false (k + 1) (k + 1))
      (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)),
      (θ (k + 1)).symm (Φ'.toFun (k + 1) (MonoidAlgebra.of ℂ _ S')) =
        Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S) →
      (θ k).symm (Φ'.toFun k (MonoidAlgebra.of ℂ _ S'.closeRight)) =
        Φ.toFun k (MonoidAlgebra.of ℂ _ S.closeRight) := fun k S' S h => by
    have h1 := IsAlgebraicJonesTower.toFun_closeRight Φ (fun k x => (hv k x).1)
      (fun k x => (hcl k x).2) S
    have h2 := IsAlgebraicJonesTower.toFun_closeRight Φ' (fun k x => (hv' k x).1)
      (fun k x => (hcl' k x).2) S'
    rw [hΩ] at h ⊢
    rw [h2, h, ← hlast k _ ((δ : ℂ)⁻¹ • Φ.toFun k (MonoidAlgebra.of ℂ _ S.closeRight)) (by
      show (δ : ℂ)⁻¹ • (Φ.toFun k (MonoidAlgebra.of ℂ _ S.closeRight) : B) = _
      rw [h1, inv_smul_smul₀ hδ0]), map_smul]
    exact smul_inv_smul₀ hδ0 _
  have h := Φ.map_toFun_relabel Φ' (fun k => (θ k).symm.toAlgEquiv) (fun k => θ k)
    (fun k l => ?_) (fun k i hi hik => ?_) (fun k x => ?_) hclose (fun k S' S h => ?_)
    (fun k q hq => ?_)
  · exact ⟨θ, fun n S => Subtype.ext ((hΩ n _ _).1 (h n S)).symm⟩
  · exact (hΩ k _ _).2 (by rw [(hv' k _).1, (hv k _).1])
  · refine (hΩ k _ _).2 ?_
    rw [hE' k i hi hik, ← hθe k ((δ : ℂ)⁻¹ • Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)))
      i (by
        show (δ : ℂ)⁻¹ • (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = _
        rw [hE k i hi hik, inv_smul_smul₀ hδ0]), map_smul]
    exact smul_inv_smul₀ hδ0 _
  · refine (hΩ (k + 1) _ _).2 ?_
    obtain ⟨y, rfl⟩ : ∃ y, θ k y = x := ⟨_, (θ k).apply_symm_apply x⟩
    rw [(hv' k _).2.1, hθ, hθ]
    refine congrArg (fun z => (Ξ z : B')) (Subtype.ext ?_)
    show (y : B) = incl k ((θ k).symm (θ k y))
    rw [StarAlgEquiv.symm_apply_apply, (hv k y).2.1]
  · have h1 := IsAlgebraicJonesTower.toFun_capLeft Φ (fun k x => (hv k x).1)
      (fun k x => (hcl k x).1) S
    have h2 := IsAlgebraicJonesTower.toFun_capLeft Φ' (fun k x => (hv' k x).1)
      (fun k x => (hcl' k x).1) S'
    refine (hΩ (k + 1) _ _).2 ?_
    rw [h2, (hΩ (k + 1) _ _).1 h,
      ← hfirst k _ ((δ : ℂ)⁻¹ • Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S.capLeft)) (by
        show (δ : ℂ)⁻¹ • (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S.capLeft) : B) = _
        rw [h1, inv_smul_smul₀ hδ0]), map_smul]
    exact smul_inv_smul₀ hδ0 _
  · have h1 : Φ.toFun k (MonoidAlgebra.of ℂ _ (1 : TangleB (fun k => relativeCommutant (T 0) (T k))
        false (k + 1) (k + 1)).closeRight) = (δ : ℂ) • 1 := by
      refine Subtype.ext ?_
      rw [IsAlgebraicJonesTower.toFun_closeRight Φ (fun k x => (hv k x).1) (fun k x => (hcl k x).2),
        Φ.toFun_of_one]
      show (δ : ℂ) • E k 1 = (δ : ℂ) • (1 : B)
      rw [hT.traceExpectation_one (hEx k)]
    rw [h1, smul_mul_assoc, one_mul] at hq
    exact (smul_eq_zero.1 hq).resolve_left hδ0

end Published2.Links.FussCatalan
