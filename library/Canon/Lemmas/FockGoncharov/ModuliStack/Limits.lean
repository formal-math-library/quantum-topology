/-
Limits of framed local systems and of matrices.
-/
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Limit
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenOrbit
import Canon.Lemmas.FockGoncharov.ModuliStack.Represents

/-!
# Limits of framed local systems

## Main statements

* `FockGoncharov.PunctureGenerators.exists_tendsto_family`: limits of framed local systems are
  limits of matrices.
* `FockGoncharov.PunctureGenerators.exists_tendsto_orbit`: a family of framed representations that
  comes near every framed local system comes near every framed representation.
-/

open CategoryTheory Filter Matrix Topology ComparisonTheorems.FramedModuli
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n m : ℕ}

private instance : FirstCountableTopology (GL (Fin m) ℂ) := by
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℂ))
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  exact Units.isInducing_embedProduct.firstCountableTopology

/-- Cosets of matrices that converge have representatives that converge. -/
theorem exists_tendsto_mk_eq {H : Subgroup (GL (Fin m) ℂ)} {c : ℕ → GL (Fin m) ℂ ⧸ H}
    {u : GL (Fin m) ℂ} (h : Tendsto c atTop (𝓝 (u : GL (Fin m) ℂ ⧸ H))) :
    ∃ z : ℕ → GL (Fin m) ℂ, (∀ᶠ k in atTop, (z k : GL (Fin m) ℂ ⧸ H) = c k) ∧
      Tendsto z atTop (𝓝 u) :=
  LowerHemicontinuousAt.exists_seq_tendsto
    (isOpenMap_iff_lowerHemicontinuous.1 QuotientGroup.isOpenMap_coe _) h rfl

namespace PunctureGenerators

variable [PathConnectedSpace ↥((P : Set M)ᶜ)] (S : PunctureGenerators P x₀ g n)

/-- **Limits of framed local systems are limits of matrices.** -/
theorem exists_tendsto_family {Lseq : ℕ → FramedLocalSystem ℂ m P} {L : FramedLocalSystem ℂ m P}
    (h : FramedLocalSystem.IsLimit Lseq L) {y : FramedMatrices m g n ℂ}
    (hy : S.Represents L y.representation) : ∃ z : ℕ → FramedMatrices m g n ℂ,
      (∀ q, Tendsto (fun k => (z k).family q) atTop (𝓝 (y.family q))) ∧
      ∀ k, ∃ k' r, S.Represents (Lseq k') r ∧
        ∃ b : MatrixAut m ℂ, b • r = (z k).representation := by
  have : Countable (FundamentalGroup ↥((P : Set M)ᶜ) x₀) := S.surjective_lift.countable
  obtain ⟨r, hr, hry⟩ := S.represents_iff.1 hy
  choose s hs using fun k => PunctureRepresentation.exists_isOf S.toDiscs (Lseq k)
  obtain ⟨t, ht, hlim⟩ := LowerHemicontinuousAt.exists_seq_tendsto
    (isOpenMap_iff_lowerHemicontinuous.1 (MulAction.isOpenQuotientMap_quotientMk
      (Γ := PGL(m, ℂ)) (T := FramedRep S.toDiscs m)).isOpenMap _)
    ((isLimit_iff (s := fun k => (s k).equivFramedRep) (r := r.equivFramedRep) hs hr).1 h) rfl
  obtain ⟨h₁, h₂⟩ := tendsto_iff.1 hlim
  -- matrices of the limit and of the members of the sequence
  let gen := Sum.elim S.α (Sum.elim S.β S.γ)
  have hy₁ : ∀ l, r.hom (gen l) = ProjGenLinGroup.mk (y.family (.inl l)) := fun l =>
    MatrixAut.bijective_ofProj.1 (by
      rcases l with i | i | j
      · exact congrFun (congrArg FramedRepresentation.α hry) i
      · exact congrFun (congrArg FramedRepresentation.β hry) i
      · exact congrFun (congrArg FramedRepresentation.γ hry) j)
  have hy₂ : ∀ j, r.flag (S.puncture j) = (y.family (.inr j) : Flag ℂ m) := fun j =>
    MatrixAut.bijective_ofFlag.1 (congrFun (congrArg FramedRepresentation.flag hry) j)
  choose u₁ hu₁ hlim₁ using fun l => exists_tendsto_mk_eq (u := y.family (.inl l)) (by
    have := h₁ (gen l)
    rw [show r.equivFramedRep.hom (gen l) = _ from hy₁ l] at this
    exact this)
  choose u₂ hu₂ hlim₂ using fun j => exists_tendsto_mk_eq (u := y.family (.inr j)) (by
    have := h₂ (S.puncture j)
    rw [show r.equivFramedRep.flag (S.puncture j) = _ from hy₂ j] at this
    exact this)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.and ((eventually_all.2 hu₁).and (eventually_all.2 hu₂)))
  have key : ∀ k, ∃ z : FramedMatrices m g n ℂ, z.family = Sum.elim (u₁ · (k + N)) (u₂ · (k + N)) ∧
      ∃ k' r, S.Represents (Lseq k') r ∧ ∃ b : MatrixAut m ℂ, b • r = z.representation := by
    intro k
    obtain ⟨hk, hk₁, hk₂⟩ := hN (k + N) (Nat.le_add_left N k)
    let r' := PunctureRepresentation.equivFramedRep.symm (t (k + N))
    have e : ∀ l, MatrixAut.ofProj (r'.hom (gen l)) = MatrixAut.conj (u₁ l (k + N)) := fun l =>
      congrArg MatrixAut.ofProj (hk₁ l).symm
    obtain ⟨z, hz, hz'⟩ := FramedMatrices.exists_family_eq (r := S.toPoint r')
      (y := Sum.elim (u₁ · (k + N)) (u₂ · (k + N))) (fun i => e (.inl i))
      (fun i => e (.inr (.inl i))) (fun j => e (.inr (.inr j)))
      fun j => congrArg MatrixAut.ofFlag (hk₂ j).symm
    obtain ⟨a, ha⟩ : ∃ a : PGL(m, ℂ), a • s (k + N) = r' :=
      let ⟨a, ha⟩ := (Quotient.exact hk : MulAction.orbitRel _ _ _ _)
      ⟨a, congrArg PunctureRepresentation.equivFramedRep.symm ha⟩
    exact ⟨z, hz, k + N, S.toPoint (s (k + N)), S.represents_iff.2 ⟨_, hs _, rfl⟩, .ofProj a, by
      rw [hz', ← ha, S.toPoint_smul]⟩
  choose z hz hz' using key
  refine ⟨z, fun q => ?_, hz'⟩
  simp only [hz]
  rcases q with l | j
  · exact (hlim₁ l).comp (tendsto_add_atTop_nat N)
  · exact (hlim₂ j).comp (tendsto_add_atTop_nat N)

/-- A family of framed representations that comes near every framed local system comes near every
framed representation. -/
theorem exists_tendsto_orbit {A : Type} [CommRing A] {s : FramedMatrices m g n A}
    (h : ∀ L : FramedLocalSystem ℂ m P, ∃ Lseq : ℕ → FramedLocalSystem ℂ m P,
      FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, ∃ (L' : FramedLocalSystem ℂ m P) (v : A →+* ℂ),
        (Lseq k).IsIsomorphic L' ∧ S.Represents L' (s.map v).representation)
    (y : FramedMatrices m g n ℂ) : ∃ z : ℕ → FramedMatrices m g n ℂ,
      (∀ q, Tendsto (fun k => ((z k).family q : Matrix (Fin m) (Fin m) ℂ)) atTop
        (𝓝 (y.family q))) ∧
      ∀ k, ∃ (v : A →+* ℂ) (b : MatrixAut m ℂ),
        b • (s.map v).representation = (z k).representation := by
  obtain ⟨L, hL⟩ := S.exists_represents y.representation
  obtain ⟨Lseq, hlim, hs⟩ := h L
  obtain ⟨z, hz, hz'⟩ := S.exists_tendsto_family hlim hL
  refine ⟨z, fun q => (Units.continuous_val.tendsto _).comp (hz q), fun k => ?_⟩
  obtain ⟨k', r, hr, b, hb⟩ := hz' k
  obtain ⟨L', v, hL', hv⟩ := hs k'
  obtain ⟨a, ha⟩ := (S.isIsomorphic_iff hr hv).1 hL'
  exact ⟨v, b * a⁻¹, by rw [← ha, ← hb, mul_smul, inv_smul_smul]⟩

end PunctureGenerators

end FockGoncharov
