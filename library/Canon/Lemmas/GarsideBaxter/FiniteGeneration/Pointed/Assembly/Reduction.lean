import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Assembly.Quotient
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CentralQuotient

/-!
# The reduction to the quotient by the central part of the group

For a generating family in a finite-dimensional Hopf algebra, the cohomology is finite when that
of the quotient by the central part of the group is.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.exists_quotient_centralPart`.
-/

noncomputable section

universe u

namespace GarsideBaxter.FiniteGeneration.Pointed.SkewFamily

variable {k H : Type u} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {Γ ι : Type*} [CommGroup Γ] [Finite Γ]

/-- **The quotient by the central part of the group.** -/
theorem exists_quotient_centralPart (F : SkewFamily k H Γ ι) (hgen : F.generatedSpan = ⊤) :
    ∃ (Q : Type u) (_ : Ring Q) (_ : HopfAlgebra k Q) (π : H →ₐc[k] Q),
      Function.Surjective π ∧
      (∀ y, π y = 0 → y ∈ Ideal.span (Set.range fun a : F.centralPart => F.group a - 1)) ∧
      (∀ a ∈ F.centralPart, π (F.group a) = 1) ∧
      FiniteDimensional k Q ∧ (HasFiniteCohomology k Q → HasFiniteCohomology k H) := by
  let φ : Γ →* GroupLike k H :=
    { toFun := fun a => ⟨F.group a, F.isGroupLikeElem a⟩
      map_one' := GroupLike.val_injective (map_one F.group)
      map_mul' := fun a b => GroupLike.val_injective (map_mul F.group a b) }
  have hI : ∀ g ∈ F.centralPart.map φ, ∀ h : H, (g : GroupLike k H).val * h = h * g.val := by
    rintro _ ⟨a, ha, rfl⟩ h
    exact F.commute_of_mem_centralPart hgen ha h
  have : Finite (F.centralPart.map φ) := ((Set.toFinite _).image φ).to_subtype
  obtain ⟨Q, _, _, π, hπ, hker, hQ⟩ := exists_centralQuotient hI
  refine ⟨Q, _, _, π, hπ, fun y hy => ?_, fun a ha => ?_,
    Module.Finite.of_surjective (π : H →ₐ[k] Q).toLinearMap hπ, hQ⟩
  · refine Ideal.span_mono ?_ ((hker y).1 hy)
    rintro _ ⟨⟨_, a, ha, rfl⟩, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · refine sub_eq_zero.1 ?_
    rw [← map_one π, ← map_sub]
    exact (hker _).2 (sub_one_mem_groupIdeal (Subgroup.mem_map_of_mem φ ha))

end GarsideBaxter.FiniteGeneration.Pointed.SkewFamily

end
