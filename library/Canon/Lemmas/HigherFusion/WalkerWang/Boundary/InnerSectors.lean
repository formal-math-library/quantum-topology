/-
Sectors made by local unitaries.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ConeGeometry
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Sectors made by local unitaries

Every observable lies in the auxiliary algebra, as every finite volume lies over some cone.
Observables of disjoint regions commute, so conjugation with a unitary of a finite volume is a
sector, which one moves into any cone by undoing the conjugation.

## Main definitions

* `HigherFusion.WalkerWang.innerEnd`: the endomorphism `x ↦ w x w*` of the auxiliary algebra.

## Main results

* `HigherFusion.WalkerWang.apply_mem_auxiliaryAlgebra`
* `HigherFusion.WalkerWang.isTransporter_star_innerEnd`
* `HigherFusion.WalkerWang.isSector_innerEnd`
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (localDim T) ι)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {θ₀ : ℝ}

include hι in
/-- The algebra of a finite volume lies in that of every region containing it. -/
theorem apply_mem_regionAlgebra {Γ : Set Site} (X : Finset Site) (hX : (X : Set Site) ⊆ Γ)
    (a : VolumeOp (localDim T) X) : ι X a ∈ hι.regionAlgebra Γ :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_iUnion₂.2 ⟨X, hX, a, rfl⟩))

/-- Observables of disjoint regions commute. -/
theorem commute_of_mem_regionAlgebra {Γ Γ' : Set Site} (h : Disjoint Γ Γ') {a b : A}
    (ha : a ∈ hι.regionAlgebra Γ) (hb : b ∈ hι.regionAlgebra Γ') : Commute a b := by
  have hX : ∀ (X : Finset Site), (X : Set Site) ⊆ Γ → ∀ (x : VolumeOp (localDim T) X),
      ∀ b ∈ hι.regionAlgebra Γ', Commute (ι X x) b := by
    intro X hX x b hb
    have hle : hι.regionAlgebra Γ' ≤ StarSubalgebra.centralizer ℂ (Set.range (ι X)) := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
      · rintro _ hy
        obtain ⟨Y, hY, y, rfl⟩ := Set.mem_iUnion₂.1 hy
        have hd : Disjoint X Y := Finset.disjoint_coe.1 (h.mono hX hY)
        refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
        rintro _ ⟨z, rfl⟩
        exact ⟨(hι.commute_apply hd z y).eq, by
          rw [← map_star]
          exact (hι.commute_apply hd (star z) y).eq⟩
      · rw [StarSubalgebra.coe_centralizer]
        exact Set.isClosed_centralizer _
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle hb) _ ⟨x, rfl⟩).1
  have hle : hι.regionAlgebra Γ ≤
      StarSubalgebra.centralizer ℂ (hι.regionAlgebra Γ' : Set A) := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
    · rintro _ hy
      obtain ⟨X, hX', x, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg =>
        ⟨(hX X hX' x g hg).eq.symm, (hX X hX' x _ (star_mem hg)).eq.symm⟩
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
  exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle ha) _ hb).1).symm

/-- An observable of a region lies in its von Neumann algebra. -/
theorem apply_mem_regionVonNeumann {Γ : Set Site} {a : A} (ha : a ∈ hι.regionAlgebra Γ) :
    π a ∈ regionVonNeumann hι π Γ := by
  change π a ∈ StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
    (Set.range (π.comp (hι.regionAlgebra Γ).subtype)) : Set (H →L[ℂ] H))
  rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer_centralizer]
  exact Set.subset_centralizer_centralizer (Or.inl ⟨⟨a, ha⟩, rfl⟩)

/-- The von Neumann algebras of the cones lie in the auxiliary algebra. -/
theorem mem_auxiliaryAlgebra_of_cone (C : Cone θ₀) {x : H →L[ℂ] H}
    (hx : x ∈ regionVonNeumann hι π C.sites) : x ∈ auxiliaryAlgebra hι π θ₀ :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_iUnion.2 ⟨C, hx⟩))

variable (θ₀) in
/-- Every observable lies in the auxiliary algebra. -/
theorem apply_mem_auxiliaryAlgebra (a : A) : π a ∈ auxiliaryAlgebra hι π θ₀ := by
  have hc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le π a
  have hcl : IsClosed (π ⁻¹' (auxiliaryAlgebra hι π θ₀ : Set (H →L[ℂ] H))) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage hc
  refine closure_minimal ?_ hcl (hι.dense a)
  rintro b hb
  obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 hb
  obtain ⟨C, hC⟩ := Cone.exists_subset_sites θ₀ X
  exact mem_auxiliaryAlgebra_of_cone hι π C
    (apply_mem_regionVonNeumann hι π (apply_mem_regionAlgebra hι X hC x))

variable (θ₀) in
/-- The image of a unitary observable in the auxiliary algebra. -/
noncomputable def auxUnitary (w : unitary A) : unitary (auxiliaryAlgebra hι π θ₀) :=
  ⟨⟨π w, apply_mem_auxiliaryAlgebra hι π θ₀ w⟩, Unitary.mem_iff.2
    ⟨Subtype.ext (by
      change star (π w) * π w = 1
      rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem w.2, map_one]),
    Subtype.ext (by
      change π w * star (π w) = 1
      rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem w.2, map_one])⟩⟩

/-- The endomorphism `x ↦ w x w*` of the auxiliary algebra. -/
noncomputable def innerEnd (w : unitary (auxiliaryAlgebra hι π θ₀)) :
    auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀ :=
  (Unitary.conjStarAlgAut ℂ _ w).toStarAlgHom

/-- Its values. -/
theorem innerEnd_apply (w : unitary (auxiliaryAlgebra hι π θ₀))
    (x : auxiliaryAlgebra hι π θ₀) :
    innerEnd hι π w x = (w : auxiliaryAlgebra hι π θ₀) * x * star (w : auxiliaryAlgebra hι π θ₀) :=
  rfl

/-- The inverse unitary moves the inner endomorphism into every cone. -/
theorem isTransporter_star_innerEnd (C : Cone θ₀) (w : unitary (auxiliaryAlgebra hι π θ₀)) :
    IsTransporter hι π (innerEnd hι π w) C (star (w : auxiliaryAlgebra hι π θ₀)) := by
  have key : ∀ x, star (w : auxiliaryAlgebra hι π θ₀) * innerEnd hι π w x =
      x * star (w : auxiliaryAlgebra hι π θ₀) := fun x => by
    rw [innerEnd_apply, ← mul_assoc, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  exact ⟨(star w).2, fun x _ _ _ => key x, fun _ _ x _ => key x⟩

/-- An inner endomorphism by a unitary observable of a cone is localised there. -/
theorem isTransporter_one_innerEnd (C : Cone θ₀) (w : unitary A)
    (hw : (w : A) ∈ hι.regionAlgebra C.sites) :
    IsTransporter hι π (innerEnd hι π (auxUnitary hι π θ₀ w)) C 1 := by
  have key : ∀ x : auxiliaryAlgebra hι π θ₀, Commute (π w) (x : H →L[ℂ] H) →
      1 * innerEnd hι π (auxUnitary hι π θ₀ w) x = x * 1 := by
    intro x hx
    rw [one_mul, mul_one, innerEnd_apply]
    apply Subtype.ext
    change π w * (x : H →L[ℂ] H) * star (π w) = x
    rw [hx.eq, mul_assoc, ← map_star, ← map_mul, Unitary.mul_star_self_of_mem w.2, map_one, mul_one]
  refine ⟨one_mem _, fun x a ha hx => key x ?_, fun C' hd x hx => key x ?_⟩
  · rw [hx]
    exact (commute_of_mem_regionAlgebra hι disjoint_compl_right hw ha).map π
  · have hmem : π w ∈ (StarSubalgebra.centralizer ℂ
        (Set.range (π.comp (hι.regionAlgebra C'.sites).subtype)) :
          StarSubalgebra ℂ (H →L[ℂ] H)) := by
      refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      exact ⟨((commute_of_mem_regionAlgebra hι hd hb hw).map π).eq, by
        have := ((commute_of_mem_regionAlgebra hι hd (star_mem hb) hw).map π).eq
        rwa [map_star] at this⟩
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ hmem).1

/-- An inner endomorphism by a unitary of the von Neumann algebra of a cone is localised
there. -/
theorem isTransporter_one_innerEnd_vonNeumann (C : Cone θ₀)
    (w : unitary (auxiliaryAlgebra hι π θ₀))
    (hw : ((w : auxiliaryAlgebra hι π θ₀) : H →L[ℂ] H) ∈ regionVonNeumann hι π C.sites) :
    IsTransporter hι π (innerEnd hι π w) C 1 := by
  have key : ∀ x : auxiliaryAlgebra hι π θ₀,
      Commute ((w : auxiliaryAlgebra hι π θ₀) : H →L[ℂ] H) (x : H →L[ℂ] H) →
      1 * innerEnd hι π w x = x * 1 := by
    intro x hx
    have hx' : Commute (w : auxiliaryAlgebra hι π θ₀) x := Subtype.ext hx
    rw [one_mul, mul_one, innerEnd_apply, hx'.eq, mul_assoc, Unitary.mul_star_self_of_mem w.2,
      mul_one]
  have hobs : ∀ {Γ : Set Site} {a : A}, Disjoint C.sites Γ → a ∈ hι.regionAlgebra Γ →
      π a ∈ (StarSubalgebra.centralizer ℂ (Set.range (π.comp (hι.regionAlgebra C.sites).subtype)) :
        StarSubalgebra ℂ (H →L[ℂ] H)) := by
    intro Γ a hd ha
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    exact ⟨((commute_of_mem_regionAlgebra hι hd hb ha).map π).eq, by
      have := ((commute_of_mem_regionAlgebra hι hd (star_mem hb) ha).map π).eq
      rwa [map_star] at this⟩
  refine ⟨one_mem _, fun x a ha hx => key x ?_, fun C' hd x hx => key x ?_⟩
  · rw [hx]
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 hw _
      (hobs disjoint_compl_right ha)).1).symm
  · have hcent : ((w : auxiliaryAlgebra hι π θ₀) : H →L[ℂ] H) ∈ (StarSubalgebra.centralizer ℂ
        (Set.range (π.comp (hι.regionAlgebra C'.sites).subtype)) :
          StarSubalgebra ℂ (H →L[ℂ] H)) := by
      refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      exact ⟨((StarSubalgebra.mem_centralizer_iff ℂ).1 hw _ (hobs hd.symm hb)).1, by
        have := ((StarSubalgebra.mem_centralizer_iff ℂ).1 hw _ (hobs hd.symm (star_mem hb))).1
        rwa [map_star] at this⟩
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ hcent).1

/-- Conjugation by a unitary of a finite volume is a sector. -/
theorem isSector_innerEnd (w : unitary A) (X : Finset Site) (a : VolumeOp (localDim T) X)
    (hw : (w : A) = ι X a) : IsSector hι π (innerEnd hι π (auxUnitary hι π θ₀ w)) := by
  obtain ⟨C, hC⟩ := Cone.exists_subset_sites θ₀ X
  exact ⟨⟨C, isTransporter_one_innerEnd hι π C w (hw ▸ apply_mem_regionAlgebra hι X hC a)⟩,
    fun C => ⟨_, isTransporter_star_innerEnd hι π C _⟩⟩

/-- The identity is moved into every cone by one. -/
theorem isTransporter_one_id (C : Cone θ₀) :
    IsTransporter hι π (StarAlgHom.id ℂ _) C 1 :=
  ⟨one_mem _, fun x _ _ _ => by simp, fun _ _ x _ => by simp⟩

end HigherFusion.WalkerWang
