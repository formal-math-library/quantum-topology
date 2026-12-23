/-
Sectors as strong limits of conjugations by localised involutions.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ChargedSector.InvolutionLimit
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SectorIsometry

/-!
# Sectors as limits of conjugations

A sequence of self-adjoint involutions of the algebra of one cone gives a sector when, for every
cone, some self-adjoint involution of the auxiliary algebra implements the limit of the
conjugations on all operators commuting with certain observables of that cone. This is how
endless strings give charges.

## Main results

* `HigherFusion.WalkerWang.commute_regionVonNeumann_apply`
* `HigherFusion.WalkerWang.mem_regionVonNeumann_of_tendstoOp`
* `HigherFusion.WalkerWang.exists_sector_of_conjTendsto`
-/

open Quantum.Lattice Filter Topology

namespace HigherFusion.WalkerWang

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (localDim T) ι} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ₀ : ℝ}

/-- The von Neumann algebra of a region commutes with the observables of a disjoint one. -/
theorem commute_regionVonNeumann_apply {Γ Γ' : Set Site} (h : Disjoint Γ Γ') {x : H →L[ℂ] H}
    (hx : x ∈ regionVonNeumann hι π Γ) {a : A} (ha : a ∈ hι.regionAlgebra Γ') :
    Commute x (π a) := by
  have hmem : π a ∈ (StarSubalgebra.centralizer ℂ
      (Set.range (π.comp (hι.regionAlgebra Γ).subtype)) : StarSubalgebra ℂ (H →L[ℂ] H)) := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    exact ⟨((commute_of_mem_regionAlgebra hι h hb ha).map π).eq, by
      have := ((commute_of_mem_regionAlgebra hι h (star_mem hb) ha).map π).eq
      rwa [map_star] at this⟩
  exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ hmem).1).symm

/-- A strong limit of observables of a region lies in its von Neumann algebra. -/
theorem mem_regionVonNeumann_of_tendstoOp {Γ : Set Site} {P : InvolutionSeq H} {L : H →L[ℂ] H}
    (hL : P.TendstoOp L) (hP : ∀ m, ∃ a ∈ hι.regionAlgebra Γ, P.op m = π a) :
    L ∈ regionVonNeumann hι π Γ := by
  refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_
  have hc : ∀ g, g ∈ (StarSubalgebra.centralizer ℂ (Set.range (π.comp
      (hι.regionAlgebra Γ).subtype)) : StarSubalgebra ℂ (H →L[ℂ] H)) → Commute g L :=
    fun g hg => hL.commute fun m => by
      obtain ⟨a, ha, he⟩ := hP m
      rw [he]
      exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 hg _ ⟨⟨a, ha⟩, rfl⟩).1).symm
  exact ⟨(hc g hg).eq, (hc _ (star_mem hg)).eq⟩

/-- The involution `L` implements the conjugations of `P` on what commutes with the observables
`b` of `C`. -/
def IsImplementerOff (hι : IsQuasiLocalAlgebra (localDim T) ι) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (P : InvolutionSeq H) (C : Cone θ₀) (L : H →L[ℂ] H) (b : ℕ → A) : Prop :=
  L ∈ auxiliaryAlgebra hι π θ₀ ∧ L * L = 1 ∧ star L = L ∧
    (∀ m, b m ∈ hι.regionAlgebra C.sites) ∧ (∀ m, Commute L (π (b m))) ∧
    ∀ x, (∀ m, Commute x (π (b m))) → P.ConjTendsto x (L * x * L)

/-- Conjugations by involutions of one cone that are implemented off every cone converge to a
sector, which is its own inverse. -/
theorem exists_sector_of_conjTendsto {P : InvolutionSeq H} {C₀ : Cone θ₀}
    (hP : ∀ m, ∃ a ∈ hι.regionAlgebra C₀.sites, P.op m = π a)
    (h : ∀ C : Cone θ₀, ∃ L b, IsImplementerOff hι π P C L b) :
    ∃ ρ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀,
      IsSector hι π ρ ∧ (∀ x, ρ (ρ x) = x) ∧
        ∀ x : auxiliaryAlgebra hι π θ₀, P.ConjTendsto x (ρ x) := by
  set B := auxiliaryAlgebra hι π θ₀
  have hBcl : IsClosed (B : Set (H →L[ℂ] H)) := StarSubalgebra.isClosed_topologicalClosure _
  have hdom : B ≤ P.conjDomain B := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
      (InvolutionSeq.isClosed_conjDomain hBcl)
    refine Set.iUnion_subset fun C x hx => ?_
    obtain ⟨C', hdis⟩ := C.exists_disjoint
    obtain ⟨L, b, hL, -, hLs, hb, -, hlim⟩ := h C'
    refine ⟨L * x * L, mul_mem (mul_mem hL (mem_auxiliaryAlgebra_of_cone hι π C hx)) hL,
      hlim x fun m => commute_regionVonNeumann_apply hdis hx (hb m), ?_⟩
    rw [show star (L * x * L) = L * star x * L by rw [star_mul, star_mul, hLs, mul_assoc]]
    exact hlim _ fun m => commute_regionVonNeumann_apply hdis (star_mem hx) (hb m)
  obtain ⟨ρ, hρ⟩ := InvolutionSeq.exists_starAlgHom hdom
  have himp : ∀ {C : Cone θ₀} {L : H →L[ℂ] H} {b}, IsImplementerOff hι π P C L b →
      ∀ x : B, (∀ m, Commute (x : H →L[ℂ] H) (π (b m))) → (ρ x : H →L[ℂ] H) = L * x * L :=
    fun hI x hx => (hρ x).unique (hI.2.2.2.2.2 _ hx)
  refine ⟨ρ, ⟨⟨C₀, ?_⟩, fun C => ?_⟩, ?_, hρ⟩
  · have key : ∀ x : B, (∀ m, Commute (x : H →L[ℂ] H) (P.op m)) → 1 * ρ x = x * 1 := fun x hx => by
      rw [one_mul, mul_one]
      refine Subtype.ext ((hρ x).unique fun v => tendsto_const_nhds.congr fun m => ?_)
      have := congrArg (fun f => f (P.op m v)) (hx m).eq
      simp only [mul_apply_eq_comp, P.apply_apply] at this
      exact this
    refine ⟨one_mem _, fun x e he hx => key x fun m => ?_, fun C' hdis x hx => key x fun m => ?_⟩
    · obtain ⟨a, ha, e'⟩ := hP m
      rw [hx, e']
      exact (commute_of_mem_regionAlgebra hι disjoint_compl_left he ha).map π
    · obtain ⟨a, ha, e'⟩ := hP m
      rw [e']
      exact commute_regionVonNeumann_apply hdis hx ha
  · obtain ⟨L, b, hI⟩ := h C
    have hI' := hI
    obtain ⟨hL, hLL, hLs, hb, -⟩ := hI
    have key : ∀ x : B, (∀ m, Commute (x : H →L[ℂ] H) (π (b m))) →
        (⟨L, hL⟩ : B) * ρ x = x * ⟨L, hL⟩ := fun x hx => Subtype.ext <| by
      change L * (ρ x : H →L[ℂ] H) = x * L
      rw [himp hI' x hx, ← mul_assoc, ← mul_assoc, hLL, one_mul]
    refine ⟨⟨L, hL⟩, Unitary.mem_iff.2 ⟨Subtype.ext ?_, Subtype.ext ?_⟩,
      fun x e he hx => key x fun m => ?_, fun C' hdis x hx => key x fun m =>
        commute_regionVonNeumann_apply hdis hx (hb m)⟩
    · change star L * L = 1
      rw [hLs, hLL]
    · change L * star L = 1
      rw [hLs, hLL]
    · rw [hx]
      exact (commute_of_mem_regionAlgebra hι disjoint_compl_left he (hb m)).map π
  · let _ : CStarAlgebra B :=
      have := hBcl
      StarSubalgebra.cstarAlgebra _
    have hcont : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun y => by
      simpa using NonUnitalStarAlgHom.norm_apply_le ρ y
    refine fun y => closure_minimal (fun x hx => ?_)
      (isClosed_eq (hcont.comp hcont) continuous_id) (dense_cone y)
    obtain ⟨C, hC⟩ := hx
    obtain ⟨C', hdis⟩ := C.exists_disjoint
    obtain ⟨L, b, hI⟩ := h C'
    have hI' := hI
    obtain ⟨hL, hLL, -, hb, hLb, -⟩ := hI
    have e₁ := himp hI' x fun m => commute_regionVonNeumann_apply hdis hC (hb m)
    have e₂ : (ρ ⟨L, hL⟩ : H →L[ℂ] H) = L := by rw [himp hI' ⟨L, hL⟩ hLb, hLL, one_mul]
    have e₃ : ρ x = ⟨L, hL⟩ * x * ⟨L, hL⟩ := Subtype.ext e₁
    change ρ (ρ x) = x
    refine Subtype.ext ?_
    rw [e₃, map_mul, map_mul]
    change (ρ ⟨L, hL⟩ : H →L[ℂ] H) * (ρ x : H →L[ℂ] H) * (ρ ⟨L, hL⟩ : H →L[ℂ] H) = x
    rw [e₂, e₁, ← mul_assoc, ← mul_assoc, hLL, one_mul, mul_assoc, hLL, mul_one]

end HigherFusion.WalkerWang
