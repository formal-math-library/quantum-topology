import Canon.Lemmas.Links2.Proofs.CohomologyWithSupports.ShiftData
import Canon.Published2.CohomologyWithSupports.Connecting

/-!
# Milnor's shift and the connecting homomorphism

On a space with a shift the proof of Milnor's duality theorem relates a cocycle `β` to the
coboundary of a part of `β` whose support is bounded below. The official connecting homomorphism
belongs to the family of the closed sets on which the height is bounded below and the family of
those on which it is bounded above.

## Main results

* `Published2.Links.ShiftConnecting.isShift_iff_exists`: the relation, for every family of supports.
* `Published2.Links.ShiftConnecting.connecting_eq_of_isShift`: related cocycles have classes that
  correspond under the connecting homomorphism.
* `Published2.Links.ShiftConnecting.isShift_iff`: the converse, when the whole space is a support.
-/

noncomputable section

namespace Published2.Links.ShiftConnecting

open AlgebraicTopology AlgebraicTopology.MilnorShift CohomologyWithSupports Set TopologicalSpace

universe u v w

variable {E : Type u} [TopologicalSpace E]

/-- The closed sets on which a function is bounded below. -/
def boundedBelow (f : E → ℝ) : Order.Ideal (Closeds E) where
  carrier := {K | ∃ m, ∀ x ∈ K, m ≤ f x}
  lower' _ _ h := fun ⟨m, hm⟩ => ⟨m, fun x hx => hm x (h hx)⟩
  nonempty' := ⟨⊥, 0, fun _ hx => hx.elim⟩
  directed' K := fun ⟨m, hm⟩ L ⟨l, hl⟩ => ⟨K ⊔ L, ⟨min m l, fun x hx => hx.elim
    (fun h => (min_le_left m l).trans (hm x h)) fun h => (min_le_right m l).trans (hl x h)⟩,
    le_sup_left, le_sup_right⟩

variable (D : MilnorShift.ShiftData E)

/-- The closed sets on which the height is bounded below. -/
abbrev upper : Order.Ideal (Closeds E) :=
  boundedBelow D.height

/-- The closed sets on which the height is bounded above. -/
abbrev lower : Order.Ideal (Closeds E) :=
  boundedBelow (-D.height)

/-- Every closed set is the union of a member of the first and a member of the second family. -/
theorem sup_eq_top : upper D ⊔ lower D = ⊤ := by
  refine Order.Ideal.top_mem_iff_eq_top.1 (Order.Ideal.mem_sup.2
    ⟨⟨{x | 0 ≤ D.height x}, isClosed_le continuous_const D.continuous_height⟩, ⟨0, fun _ hx => hx⟩,
      ⟨{x | D.height x ≤ 0}, isClosed_le D.continuous_height continuous_const⟩,
      ⟨0, fun _ hx => neg_nonneg.2 hx⟩, fun x _ => le_total 0 (D.height x)⟩)

variable {D} {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}

/-- The cochains with support bounded below are those with supports in the family of supports and in
the first family. -/
theorem cochains_inf_upper :
    cochains R A (ShiftData.supportFamily D ⊓ upper D) n = D.above R A n := by
  ext φ
  constructor
  · rintro ⟨K, ⟨⟨S, hS, hK⟩, m, hm⟩, h⟩
    exact ⟨S, hS, m, (supportedIn_iff_isVanishingOn_compl.2
      (mem_relativeCochains_iff_forall.1 h)).mono fun x hx => ⟨hK hx, hm x hx⟩⟩
  · rintro ⟨S, hS, m, h⟩
    exact ⟨⟨D.upper S m, D.isClosed_upper hS m⟩, ⟨⟨S, hS, inter_subset_left⟩, m, fun _ hx => hx.2⟩,
      mem_relativeCochains_iff_forall.2 (supportedIn_iff_isVanishingOn_compl.1 h)⟩

/-- The cochains with support bounded above are those with supports in the family of supports and in
the second family. -/
theorem cochains_inf_lower :
    cochains R A (ShiftData.supportFamily D ⊓ lower D) n = D.below R A n := by
  ext φ
  constructor
  · rintro ⟨K, ⟨⟨S, hS, hK⟩, m, hm⟩, h⟩
    exact ⟨S, hS, -m, (supportedIn_iff_isVanishingOn_compl.2
      (mem_relativeCochains_iff_forall.1 h)).mono fun x hx => ⟨hK hx, le_neg_of_le_neg (hm x hx)⟩⟩
  · rintro ⟨S, hS, m, h⟩
    exact ⟨⟨D.lower S m, D.isClosed_lower hS m⟩, ⟨⟨S, hS, inter_subset_left⟩, -m,
      fun _ hx => neg_le_neg hx.2⟩,
      mem_relativeCochains_iff_forall.2 (supportedIn_iff_isVanishingOn_compl.1 h)⟩

/-- **The relation for every family of supports**: `ζ` is the coboundary of a cochain `φ` such that
`β = φ + ψ`, where `φ` and `ψ` have their supports in the family, those of `φ` in the first of the
two families and those of `ψ` in the second. -/
theorem isShift_iff_exists {β : singularCochain E A n} {ζ : singularCochain E A (n + 1)} :
    D.IsShift R β ζ ↔ ∃ φ ∈ cochains R A (ShiftData.supportFamily D ⊓ upper D) n,
      ∃ ψ ∈ cochains R A (ShiftData.supportFamily D ⊓ lower D) n,
        φ + ψ = β ∧ singularCoboundary R E A n φ = ζ := by
  rw [cochains_inf_upper, cochains_inf_lower]
  exact ⟨fun ⟨φ, hφ, hψ, h⟩ => ⟨φ, hφ, β - φ, hψ, add_sub_cancel φ β, h⟩,
    fun ⟨φ, hφ, ψ, hψ, e, h⟩ => ⟨φ, hφ, e ▸ (add_sub_cancel_left φ ψ).symm ▸ hψ, h⟩⟩

/-- If the whole space is a support, every closed set belongs to the family of supports. -/
theorem supportFamily_eq_top (hD : univ ∈ D.supports) : ShiftData.supportFamily D = ⊤ :=
  Order.Ideal.top_mem_iff_eq_top.1 ⟨univ, hD, subset_univ _⟩

/-- If the whole space is a support, the cochains with support bounded below are those with supports
in the first family. -/
theorem cochains_upper (hD : univ ∈ D.supports) : cochains R A (upper D) n = D.above R A n := by
  rw [← cochains_inf_upper, supportFamily_eq_top hD, top_inf_eq]

/-- If the whole space is a support, the cochains with support bounded above are those with supports
in the second family. -/
theorem cochains_lower (hD : univ ∈ D.supports) : cochains R A (lower D) n = D.below R A n := by
  rw [← cochains_inf_lower, supportFamily_eq_top hD, top_inf_eq]

/-- **Related cocycles correspond under the connecting homomorphism**, for every family of
supports. -/
theorem connecting_eq_of_isShift {β : singularCochain E A n}
    (hβ : β ∈ singularCocyclesB R E A n) {ζ : singularCochain E A (n + 1)}
    (h : D.IsShift R β ζ) : ∃ hζ : ζ ∈ cocycles R A (upper D ⊓ lower D) (n + 1),
      connecting R A (sup_eq_top D) n (Submodule.Quotient.mk ⟨β, hβ⟩) =
        Submodule.Quotient.mk ⟨ζ, hζ⟩ := by
  obtain ⟨b, ⟨K, hK, hbK⟩, c, ⟨L, hL, hcL⟩, rfl, rfl⟩ := isShift_iff_exists.1 h
  have hb₁ : b ∈ cochains R A (upper D) n := ⟨K, hK.2, hbK⟩
  have hb₂ : c ∈ cochains R A (lower D) n := ⟨L, hL.2, hcL⟩
  have h0 : singularCoboundary R E A n b = -singularCoboundary R E A n c :=
    eq_neg_of_add_eq_zero_left ((map_add _ b c).symm.trans hβ)
  have hζ : singularCoboundary R E A n b ∈ cocycles R A (upper D ⊓ lower D) (n + 1) :=
    ⟨mem_cochains_inf (sup_eq_top D) (singularCoboundary_mem_cochains hb₁)
      (h0 ▸ Submodule.neg_mem _ (singularCoboundary_mem_cochains hb₂)),
      singularCoboundary_sq_apply R E A n b⟩
  exact ⟨hζ, ((existsUnique_connecting (sup_eq_top D) _).choose_spec.2 _
    ⟨b, hb₁, c, hb₂, hβ, hζ, rfl, rfl⟩).symm⟩

/-- **If the whole space is a support, the relation is the connecting homomorphism.** -/
theorem isShift_iff (hD : univ ∈ D.supports) {β : singularCochain E A n}
    (hβ : β ∈ singularCocyclesB R E A n) {ζ : singularCochain E A (n + 1)} :
    D.IsShift R β ζ ↔ ∃ hζ : ζ ∈ cocycles R A (upper D ⊓ lower D) (n + 1),
      connecting R A (sup_eq_top D) n (Submodule.Quotient.mk ⟨β, hβ⟩) =
        Submodule.Quotient.mk ⟨ζ, hζ⟩ := by
  refine ⟨connecting_eq_of_isShift hβ, fun ⟨hζ, h⟩ => ?_⟩
  obtain ⟨φ, hφ, ψ, hψ, hc, hz, h1, h2⟩ :=
    (existsUnique_connecting (sup_eq_top D) (Submodule.Quotient.mk ⟨β, hβ⟩)).choose_spec.1
  obtain ⟨γ, hγ, η, hη, hγη, hγ0⟩ := exists_add_eq_sub (sup_eq_top D) h1
  obtain ⟨c, ⟨K, hK, hcK⟩, hc'⟩ : ∃ c ∈ cochains R A (upper D ⊓ lower D) n,
      singularCoboundary R E A n c = ζ - singularCoboundary R E A n φ :=
    (Submodule.Quotient.eq _).1 (h.symm.trans h2)
  refine ⟨φ + γ + c, (cochains_upper hD).le
    (Submodule.add_mem _ (Submodule.add_mem _ hφ hγ) ⟨K, hK.1, hcK⟩), ?_, ?_⟩
  · have h3 : γ + η = β - (φ + ψ) := hγη
    rw [← cochains_lower hD, show β - (φ + γ + c) = ψ + η - c by
      rw [← sub_add_cancel β (φ + ψ), ← h3]; abel]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hψ hη) ⟨K, hK.2, hcK⟩
  · rw [map_add, map_add, hγ0, hc', add_zero, add_sub_cancel]

end Published2.Links.ShiftConnecting
