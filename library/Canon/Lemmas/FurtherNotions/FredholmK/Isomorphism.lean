import Canon.Lemmas.FurtherNotions.FredholmK.HasDifference
import Canon.Lemmas.FurtherNotions.FredholmK.ToFredholm

/-!
# Karoubi's group and the group of Fredholm families

Over a compact Hausdorff space twisted equivariant K-theory by gradations and by Fredholm operators
agree.  A triple has the class of each Fredholm family whose two gradations differ by it.

## Main results

* `FurtherNotions.FredholmK.existsUnique_addEquiv`: the isomorphism of the two groups.
* `AltlandZirnbauer.TopologicalPhases.existsUnique_addEquiv_fredholmK`: the isomorphism of the group
  of topological phases of free systems and the group of Fredholm families.
-/

noncomputable section

open KTheory

namespace FurtherNotions

/-- A triple isomorphic to the difference of the two gradations of a family is such a difference. -/
lemma TwistedFredholm.HasDifference.of_iso {τ : EquivariantTwist} {P : TwistedFredholm τ}
    {T T' : GradationTriple τ} (h : P.HasDifference T) (i : T'.Iso T) : P.HasDifference T' := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨f, hf, hf₁, hf₂⟩ := i
  refine ⟨fun x => (ψ x).comp (f x).toLinearMap, fun x => (h₁ x).comp (f x).injective,
    h₂.comp hf.continuous, fun e x v => ?_, fun x v => ?_, fun x v => ?_,
    fun x w hw => h₆ x w fun v => ?_⟩
  · exact (congrArg (ψ _) (hf.map_op e rfl v)).trans (h₃ e x (f x v))
  · exact (congrArg (ψ x) (hf₁ x v)).trans (h₄ x (f x v))
  · exact (congrArg (ψ x) (hf₂ x v)).trans (h₅ x (f x v))
  · obtain ⟨v, rfl⟩ := (f x).surjective v
    exact hw v

namespace FredholmK

variable {τ : EquivariantTwist} [CompactSpace τ.space] [T2Space τ.space] [τ.kernel.FiniteIndex]

/-- Homomorphisms on Karoubi's group that agree on differences are equal. -/
lemma hom_ext_of_hasDifference {G : Type*} [AddCommGroup G] {f g : KaroubiK τ →+ G}
    (h : ∀ (P : TwistedFredholm τ) (T : GradationTriple τ), P.HasDifference T →
      f (KaroubiK.mk T) = g (KaroubiK.mk T)) : f = g := by
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  refine FramePair.hom_ext fun Q => ?_
  obtain ⟨Q', hQ, P, hP⟩ := exists_hasDifference Q
  rw [← hQ, h P _ hP]

variable (τ) in
/-- **Karoubi's group is the group of Fredholm families.** -/
theorem existsUnique_addEquiv : ∃! Ψ : KaroubiK τ ≃+ FredholmK τ,
    ∀ (P : TwistedFredholm τ) (T : GradationTriple τ), P.HasDifference T →
      Ψ (KaroubiK.mk T) = mk P := by
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  have h (P : TwistedFredholm τ) (T : GradationTriple τ) (hT : P.HasDifference T) :
      ofKaroubi (KaroubiK.mk T) = mk P := by rw [← hT.toKaroubi_mk, ofKaroubi_toKaroubi]
  refine ⟨ofKaroubi.toAddEquiv toKaroubi (hom_ext_of_hasDifference fun P T hT => ?_)
    (AddMonoidHom.ext ofKaroubi_toKaroubi), h, fun Ψ hΨ => ?_⟩
  · exact (congrArg toKaroubi (h P T hT)).trans hT.toKaroubi_mk
  · exact AddEquiv.ext fun a => DFunLike.congr_fun (hom_ext_of_hasDifference (f := Ψ.toAddMonoidHom)
      (g := ofKaroubi) fun P T hT => (hΨ P T hT).trans (h P T hT).symm) a

end FredholmK

end FurtherNotions

namespace AltlandZirnbauer.TopologicalPhases

open FurtherNotions

variable {d : ℕ} (σ : LatticeSymmetry d)

/-- **The group of topological phases of free systems is the group of Fredholm families.** -/
theorem existsUnique_addEquiv_fredholmK : ∃! Ψ : TopologicalPhases σ ≃+ FredholmK σ.twist,
    ∀ (P : InsulatorPair σ) (T : GradationTriple σ.twist) (F : TwistedFredholm σ.twist),
      P.IsBlochTransform T → F.HasDifference T → Ψ (mk P) = FredholmK.mk F := by
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_karoubiK (σ := σ)
  obtain ⟨Ψ, hΨ, -⟩ := FredholmK.existsUnique_addEquiv σ.twist
  refine ⟨Φ.trans Ψ, fun P T F hP hF => (congrArg Ψ (hΦ P T hP)).trans (hΨ F T hF),
    fun Ψ' hΨ' => ?_⟩
  let +nondep : Fintype (σ.twist.sym ⧸ σ.twist.kernel) := Fintype.ofFinite _
  have h : (Φ.symm.trans Ψ').toAddMonoidHom = Ψ.toAddMonoidHom := FramePair.hom_ext fun Q => by
    obtain ⟨Q', hQ, F, hF⟩ := exists_hasDifference Q
    obtain ⟨P, -, i⟩ := exists_bandTriple_iso Q'
    have hP := P.isBlochTransform_bandTriple
    rw [← hQ, ← KaroubiK.mk_iso i, ← hΦ P _ hP]
    show Ψ' (Φ.symm (Φ (mk P))) = Ψ (Φ (mk P))
    rw [Φ.symm_apply_apply, hΨ' P _ F hP (hF.of_iso i), hΦ P _ hP, hΨ F _ (hF.of_iso i)]
  refine AddEquiv.ext fun a => ?_
  have h₁ := DFunLike.congr_fun h (Φ a)
  exact (congrArg Ψ' (Φ.symm_apply_apply a).symm).trans h₁

end AltlandZirnbauer.TopologicalPhases

end
