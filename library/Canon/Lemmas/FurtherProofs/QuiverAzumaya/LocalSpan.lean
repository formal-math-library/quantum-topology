/-
Near a stable point the invariants of the small quantum group are spanned by semi-invariants.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.InvariantRep
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SemiInvariantImage
import Canon.Lemmas.ShortProofs.QuiverFinite.SemiInvariantGenerators

/-!
# Semi-invariants near a stable point

The invariants of the small quantum group are a locally finite representation of the general linear
groups at the vertices, with an action of the classical coordinate ring.  At a stable point such a
representation is spanned by semi-invariants modulo the functions that vanish there, hence, by
Nakayama's lemma, near the point.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_sub_mem_of_isEquivariant`: the general statement.
* `FurtherProofs.QuiverAzumaya.exists_span_semiInvariants`: the one for the quantised quiver
  algebra.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver ReductiveDatum MvPolynomial
  FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs.QuiverFinite
open RootPairing.Base (WeightRep)

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

omit [LinearOrder Q.I₁] in
/-- Multiples of the character keep the stable points. -/
theorem isStablePoint_mul {θ : Q.I₀ → ℤ} {m : ℕ} (hm : 0 < m)
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hx : FramedCoordinateRing.IsStablePoint θ x) :
    FramedCoordinateRing.IsStablePoint (fun v => m * θ v) x := by
  obtain ⟨hθ, hd, hst⟩ := hx
  refine ⟨?_, hd, fun U hU h₀ h₁ => ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, hθ, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hm) (hst U hU h₀ h₁)

set_option backward.isDefEq.respectTransparency false in
/-- The invariants of the small quantum group with the action of the coordinate ring. -/
theorem exists_isEquivariant (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) :
    ∃ (E : Submodule ℂ (DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ))
      (ρ : WeightRep ℂ (base (vertexDatum d)) E)
      (T : FramedCoordinateRing ℂ Q d →ₗ[ℂ] E →ₗ[ℂ] E),
      (∀ a : DetLocalizedQuantumQuiverAlgebra q Q d, Submodule.Quotient.mk a ∈ E ↔
        a ∈ QuantumGlModuleAlgebra.smallInvariantLifts
          q ξ) ∧
      (∀ z m, (T z m : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ) =
        frobeniusEmbedding Q d hℓ hℓ1 hq z •
          (m : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ)) ∧
      IsEquivariant ρ T ∧
      (∀ m : E, ∃ W : Submodule ℂ E, m ∈ W ∧ Module.Finite ℂ W ∧ ρ.IsStable W) ∧
      (∀ μ, ρ.wt μ ≠ ⊥ → ∑ s, μ s = 0) ∧
      ∀ (θ : Q.I₀ → ℤ) (n : ℕ) (s : E), s ∈ ρ.wt (fun t => n * θ t.1) →
        (∀ i, ρ.e i s = 0 ∧ ρ.f i s = 0) → ∃ r ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n,
          (s : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ) =
            Submodule.Quotient.mk r := by
  obtain ⟨E, ρ, hE, hEz, hfin, hwt, hsemi, hact⟩ := exists_invariantRep (d := d) hℓ hℓ1 hq ξ
  let A := DetLocalizedQuantumQuiverAlgebra q Q d
  let Fr : FramedCoordinateRing ℂ Q d →ₐ[ℂ] A := frobeniusEmbedding Q d hℓ hℓ1 hq
  let T : FramedCoordinateRing ℂ Q d →ₗ[ℂ] E →ₗ[ℂ] E := LinearMap.mk₂ ℂ
    (fun z m => ⟨Fr z • (m : A ⧸ reductionIdeal q ξ), hEz z m m.2⟩)
    (fun z z' m => Subtype.ext (by simp [add_smul])) (fun c z m => Subtype.ext (by simp))
    (fun z m m' => Subtype.ext (by simp))
    (fun c z m => Subtype.ext (smul_comm (Fr z) c (m : A ⧸ reductionIdeal q ξ)))
  refine ⟨E, ρ, T, hE, fun z m => rfl,
    { one := fun m => Subtype.ext ((congrArg (· • (m : A ⧸ reductionIdeal q ξ))
        (map_one Fr)).trans (one_smul A _))
      map_e := fun p z m => Subtype.ext ((hact z m (T z m) rfl).1 p)
      map_f := fun p z m => Subtype.ext ((hact z m (T z m) rfl).2.1 p)
      mem_wt := fun z κ μ m h => (hact z m (T z m) rfl).2.2 κ μ h }, hfin, hwt,
    fun θ n s hs hs' => ?_⟩
  obtain ⟨s, hsE⟩ := s
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ s
  exact ⟨r, (hsemi θ n r hsE).2 ⟨hs, hs'⟩, rfl⟩

section Nakayama

open Submodule

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z]

/-- Nakayama's lemma at a point. -/
theorem exists_smul_mem {M : Type*} [AddCommGroup M] [Module Z M] (x : Z →ₐ[ℂ] ℂ)
    {E S : Submodule Z M} (hE : E.FG) (h : E ≤ S ⊔ RingHom.ker x • E) :
    ∃ g, x g ≠ 0 ∧ ∀ m ∈ E, g • m ∈ S := by
  obtain ⟨g, hg, hgS⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hE le_rfl h
  refine ⟨g, fun h0 => ?_, fun m hm => hgS (smul_mem_pointwise_smul _ g _ hm)⟩
  have h1 : x (g - 1) = 0 := hg
  rw [map_sub, map_one, h0] at h1
  norm_num at h1

variable {A : Type*} [Ring A] [Algebra ℂ A] [Algebra Z A]

omit [Algebra ℂ Z] in
/-- The span over a central subring is spanned over the field by the products. -/
theorem mem_span_mul {R : Set A} {b : A} (hb : b ∈ span Z R) :
    b ∈ span ℂ {y | ∃ z : Z, ∃ r ∈ R, y = algebraMap Z A z * r} := by
  induction hb using span_induction with
  | mem r hr => exact subset_span ⟨1, r, hr, by rw [map_one, one_mul]⟩
  | zero => exact zero_mem _
  | add b b' _ _ hb hb' => exact add_mem hb hb'
  | smul z b _ hb =>
    rw [Algebra.smul_def]
    refine span_induction (p := fun b _ => algebraMap Z A z * b ∈ span ℂ _) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨z', r, hr, rfl⟩
      exact subset_span ⟨z * z', r, hr, by rw [map_mul, mul_assoc]⟩
    · rw [mul_zero]; exact zero_mem _
    · exact fun y y' _ _ hy hy' => by rw [mul_add]; exact add_mem hy hy'
    · exact fun c y _ hy => by rw [mul_smul_comm]; exact smul_mem _ _ hy

/-- A submodule of a quotient that is spanned modulo the functions vanishing at a point is spanned
near the point. -/
theorem exists_sub_mem_of_span [IsNoetherianRing Z] [Module.Finite Z A] {M : Type*}
    [AddCommGroup M] [Module ℂ M] [Module Z M] [IsScalarTower ℂ Z M] (π : A →ₗ[Z] M)
    (hπ : Function.Surjective π) {E : Submodule Z M} (x : Z →ₐ[ℂ] ℂ) {R : Set A}
    (h : ∀ m ∈ E, m ∈ span ℂ (π '' R) ⊔ span ℂ {m | ∃ z : Z, ∃ m' ∈ E, x z = 0 ∧ z • m' = m})
    {a : A} (ha : π a ∈ E) :
    ∃ g : Z, x g ≠ 0 ∧ ∃ b ∈ span ℂ {y | ∃ z : Z, ∃ r ∈ R, y = algebraMap Z A z * r},
      π (algebraMap Z A g * a - b) = 0 := by
  have : Module.Finite Z M := Module.Finite.of_surjective π hπ
  have hle : E ≤ (span Z R).map π ⊔ RingHom.ker x • E := fun m hm => by
    refine (sup_le (span_le.2 ?_) (span_le.2 ?_) : _ ≤ ((span Z R).map π ⊔
      RingHom.ker x • E).restrictScalars ℂ) (h m hm)
    · rintro _ ⟨r, hr, rfl⟩
      exact mem_sup_left (mem_map_of_mem (subset_span hr))
    · rintro _ ⟨z, m', hm', hz, rfl⟩
      exact mem_sup_right (smul_mem_smul hz hm')
  obtain ⟨g, hg, hgS⟩ := exists_smul_mem x (IsNoetherian.noetherian E) hle
  obtain ⟨b, hb, hbg⟩ := hgS _ ha
  exact ⟨g, hg, b, mem_span_mul hb, by
    rw [map_sub, ← Algebra.smul_def, map_smul, hbg, sub_self]⟩

omit [LinearOrder Q.I₁] in
/-- **A quotient with a representation is spanned by semi-invariants near a stable point.** -/
theorem exists_sub_mem_of_isEquivariant [Algebra (FramedCoordinateRing ℂ Q d) A]
    [Module.Finite (FramedCoordinateRing ℂ Q d) A] {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (FramedCoordinateRing ℂ Q d) M] [IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) M]
    (π : A →ₗ[FramedCoordinateRing ℂ Q d] M) (hπ : Function.Surjective π) {E : Submodule ℂ M}
    {ρ : WeightRep ℂ (base (vertexDatum d)) E} {T : FramedCoordinateRing ℂ Q d →ₗ[ℂ] E →ₗ[ℂ] E}
    (hTz : ∀ z m, (T z m : M) = z • (m : M)) (hT : IsEquivariant ρ T)
    (hfin : ∀ m : E, ∃ W : Submodule ℂ E, m ∈ W ∧ Module.Finite ℂ W ∧ ρ.IsStable W)
    (hwt : ∀ μ, ρ.wt μ ≠ ⊥ → ∑ s, μ s = 0) {θ : Q.I₀ → ℤ}
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hx : FramedCoordinateRing.IsStablePoint θ x)
    {R : Set A} (hR : ∀ (j : ℕ) (s : E), s ∈ ρ.wt (fun t => j * θ t.1) →
      (∀ i, ρ.e i s = 0 ∧ ρ.f i s = 0) → ∃ r ∈ R, π r = s) {a : A} (ha : π a ∈ E) :
    ∃ g : FramedCoordinateRing ℂ Q d, x g ≠ 0 ∧ ∃ b ∈ span ℂ {y | ∃ z, ∃ r ∈ R,
        y = algebraMap (FramedCoordinateRing ℂ Q d) A z * r},
      π (algebraMap (FramedCoordinateRing ℂ Q d) A g * a - b) = 0 := by
  have := isNoetherianRing_framedCoordinateRing (Q := Q) (d := d)
  let E' : Submodule (FramedCoordinateRing ℂ Q d) M :=
    { carrier := E, add_mem' := E.add_mem, zero_mem' := E.zero_mem
      smul_mem' := fun z m hm => by rw [← hTz z ⟨m, hm⟩]; exact SetLike.coe_mem _ }
  refine exists_sub_mem_of_span π hπ (E := E') x (fun m hm => ?_) ha
  have h := mem_map_of_mem (f := E.subtype) (mem_semiInvariants_sup hT hx hfin hwt ⟨m, hm⟩)
  rw [Submodule.map_sup, map_span, map_span] at h
  refine (sup_le_sup (span_mono ?_) (span_mono ?_) : _ ≤ span ℂ (π '' R) ⊔ _) h
  · rintro _ ⟨s, ⟨j, hs, hs'⟩, rfl⟩
    exact hR j s hs hs'
  · rintro _ ⟨_, ⟨z, m', hz, rfl⟩, rfl⟩
    exact ⟨z, m', m'.2, hz, (hTz z m').symm⟩

end Nakayama

set_option backward.isDefEq.respectTransparency false in
/-- **Near a stable point the invariants of the small quantum group are spanned by
semi-invariants.** -/
theorem exists_span_semiInvariants (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ} {m : ℕ} (hm : 0 < m)
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hs : FramedCoordinateRing.IsStablePoint θ x)
    {a : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a ∈ QuantumGlModuleAlgebra.smallInvariantLifts
      q ξ) :
    ∃ g : FramedCoordinateRing ℂ Q d, x g ≠ 0 ∧ ∃ b ∈ Submodule.span ℂ
      {y | ∃ (z : FramedCoordinateRing ℂ Q d) (k : ℕ), ∃ r ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
        y = frobeniusEmbedding Q d hℓ hℓ1 hq z * r},
      frobeniusEmbedding Q d hℓ hℓ1 hq g * a - b ∈ reductionIdeal q ξ := by
  obtain ⟨E, ρ, T, hE, hTz, hT, hfin, hwt, hsemi⟩ := exists_isEquivariant (d := d) hℓ hℓ1 hq ξ
  have hc : ∀ z a, frobeniusEmbedding Q d hℓ hℓ1 hq z * a =
      a * frobeniusEmbedding Q d hℓ hℓ1 hq z := fun z a => (Subalgebra.mem_center_iff.1
    (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  have := moduleFinite_frobeniusEmbedding hℓ hℓ1 hq hc
  have hsmul : ∀ (z : FramedCoordinateRing ℂ Q d)
      (m : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ),
      z • m = frobeniusEmbedding Q d hℓ hℓ1 hq z • m := fun z m =>
    (algebraMap_smul (DetLocalizedQuantumQuiverAlgebra q Q d) z m).symm
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d)
      (DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ) :=
    ⟨fun c z m => by rw [hsmul, hsmul, map_smul, smul_assoc]⟩
  obtain ⟨g, hg, b, hb, hgb⟩ := exists_sub_mem_of_isEquivariant
    ((reductionIdeal (d := d) q ξ).mkQ.restrictScalars (FramedCoordinateRing ℂ Q d))
    (Submodule.mkQ_surjective (reductionIdeal (d := d) q ξ)) (E := E) (ρ := ρ) (T := T)
    (R := {r | ∃ k : ℕ, r ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k)})
    (fun z m => (hTz z m).trans (hsmul z m).symm) hT hfin hwt (isStablePoint_mul hm hs)
    (fun j s hs hs' => by
      obtain ⟨r, hr, h⟩ := hsemi θ (m * j) s (by
        convert hs using 2
        funext t
        push_cast
        ring) hs'
      exact ⟨r, ⟨j, hr⟩, h.symm⟩) (a := a) ((hE a).2 ha)
  refine ⟨g, hg, b, Submodule.span_mono ?_ hb, (Submodule.Quotient.mk_eq_zero _).1 hgb⟩
  rintro _ ⟨z, r, ⟨k, hr⟩, rfl⟩
  exact ⟨z, k, r, hr, rfl⟩

end FurtherProofs.QuiverAzumaya
end
