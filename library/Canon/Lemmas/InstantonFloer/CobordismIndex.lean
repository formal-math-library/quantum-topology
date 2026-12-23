/-
The index of the linearised operator over a cobordism, from its kernel when it is onto.
-/
import Canon.InstantonFloer.CobordismSign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The index of the linearised operator over a cobordism

A linear operator that is onto has a kernel whose dimension is its index.  So a regular moduli space
of solutions over a cobordism has no points of negative dimension, and at its points of dimension
zero the linearised operator is bijective.

## Main results

* `SingularInstanton.Border.IsFraming.finrank_ker_add`: the dimension of the kernel.
* `SingularInstanton.HasIndex.of_bijOn`: a bijective linearised operator has the index zero.
* `SingularInstanton.HasIndex.nonneg`, `SingularInstanton.HasIndex.bijOn`: the index of a linearised
  operator that is onto.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

namespace Border

variable {U T : Type*}

/-- The product with the orientation that an empty border gives has the sign `1`. -/
theorem productSign_of_level_zero {b : Border U T} (hb : b.m = 0 ∧ b.n = 0) (b' : Border U T) :
    b.productSign b' = 1 := by
  rw [productSign, hb.1, zero_mul, pow_zero]

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b : Border U T}

/-- **The index of a linear map that is onto** is the dimension of its kernel. -/
theorem IsFraming.finrank_ker_add (hb : b.IsFraming D U0 T0 Q0) {L : U0 →ₗ[ℝ] T}
    (hL : ∀ u : U0, L u = D u) (hs : Set.SurjOn D U0 T0) :
    FiniteDimensional ℝ L.ker ∧ Module.finrank ℝ L.ker + b.m = b.n := by
  choose v hv hDv using fun j => hs (hb.1 j)
  let q : U0 →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun := fun u => b.Q u
      map_add' := fun u w => hb.2.2.1 u u.2 w w.2
      map_smul' := fun c u => hb.2.2.2.1 c u u.2 }
  let V : (Fin b.m → ℝ) →ₗ[ℝ] U0 := Fintype.linearCombination ℝ fun j => (⟨v j, hv j⟩ : U0)
  have hV : ∀ p, D (V p : U) = ∑ j, p j • b.ψ j := fun p => by
    rw [← hL, show V p = ∑ j, p j • (⟨v j, hv j⟩ : U0) from Fintype.linearCombination_apply ..,
      map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hL, hDv]
  let F : L.ker × (Fin b.m → ℝ) →ₗ[ℝ] Fin b.n → ℝ :=
    LinearMap.coprod (q ∘ₗ L.ker.subtype) (b.M.mulVecLin - q ∘ₗ V)
  have hF : ∀ (k : L.ker) p, extend D b.ψ b.Q b.M (((k.1 - V p : U0) : U), p) = (0, F (k, p)) :=
    fun k p => by
      refine Prod.ext ?_ ?_
      · change D ((k.1 - V p : U0) : U) + ∑ j, p j • b.ψ j = 0
        rw [← hL, map_sub, hL (V p), hV, show L k.1 = 0 from k.2, zero_sub, neg_add_cancel]
      · change q (k.1 - V p) + b.M.mulVec p = q k.1 + (b.M.mulVec p - q (V p))
        rw [map_sub]
        abel
  have hbij : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_zero F).2 fun x hx => ?_, fun y => ?_⟩
    · have h0 : extend D b.ψ b.Q b.M (((0 : U0) : U), 0) = (0, 0) := by
        have h := hF 0 0
        rwa [map_zero, sub_zero, show F (0, 0) = 0 from map_zero F] at h
      have h1 := (hb.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (((x.1.1 - V x.2 : U0) : U), x.2))
        (y₂ := (((0 : U0) : U), 0)) ⟨(x.1.1 - V x.2).2, by rw [hF, hx]⟩ ⟨U0.zero_mem, h0⟩
      have h2 : x.2 = 0 := congrArg Prod.snd h1
      have h3 : x.1.1 - V x.2 = 0 := Subtype.ext (congrArg Prod.fst h1)
      rw [h2, map_zero, sub_zero] at h3
      exact Prod.ext (Subtype.ext h3) h2
    · obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hb.2.2.2.2 0 T0.zero_mem y
      have h1 : D u + ∑ j, p j • b.ψ j = 0 := congrArg Prod.fst hx
      have h2 : L (⟨u, hu⟩ + V p) = 0 := by rw [map_add, hL, hL, hV, h1]
      refine ⟨(⟨⟨u, hu⟩ + V p, h2⟩, p), ?_⟩
      have h3 := hF ⟨⟨u, hu⟩ + V p, h2⟩ p
      rw [add_sub_cancel_right, hx] at h3
      exact (congrArg Prod.snd h3).symm
  have hfin : FiniteDimensional ℝ L.ker := FiniteDimensional.of_injective (F ∘ₗ LinearMap.inl ℝ _ _)
    (hbij.1.comp LinearMap.inl_injective)
  refine ⟨hfin, ?_⟩
  have h := (LinearEquiv.ofBijective F hbij).finrank_eq
  simpa using h

/-- A linear map of index zero that is onto is injective. -/
theorem IsFraming.injOn (hb : b.IsFraming D U0 T0 Q0) {L : U0 →ₗ[ℝ] T}
    (hL : ∀ u : U0, L u = D u) (hs : Set.SurjOn D U0 T0) (h0 : b.n = b.m) : Set.InjOn D U0 := by
  obtain ⟨hfin, h1⟩ := hb.finrank_ker_add hL hs
  have h2 : L.ker = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  intro u hu w hw e
  exact congrArg Subtype.val (LinearMap.ker_eq_bot.1 h2
    (show L ⟨u, hu⟩ = L ⟨w, hw⟩ by rw [hL, hL, e]))

end Border

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P : ℝ → Form → Form} {A : PairPath} {d : ℤ}

/-- **A bijective linearised operator** has the index zero. -/
theorem HasIndex.of_bijOn
    (h : Set.BijOn ((cobordismSpaces W G).extend (cobordismOperator W G P A) 0)
      ((cobordismSpaces W G).domain (cobordismOperator W G P A) 0)
      ((cobordismSpaces W G).values 0)) : HasIndex W G P A 0 := by
  refine ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, ⟨fun j => j.elim0, fun i => i.elim0,
    fun _ _ _ _ => funext fun i => i.elim0, fun _ _ _ => funext fun i => i.elim0,
    fun w hw y => ?_⟩, rfl⟩
  obtain ⟨u, hu, rfl⟩ := h.surjOn hw
  refine ⟨(u, Fin.elim0), ⟨hu, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun x hx => ?_⟩
  · simp [Border.extend]
  · refine Prod.ext (h.injOn hx.1 hu ?_) (funext fun i => i.elim0)
    simpa [Border.extend] using congrArg Prod.fst hx.2

section Onto

variable (h : HasIndex W G P A d)
  (hD : IsLinearOn ((cobordismSpaces W G).extend (cobordismOperator W G P A) 0)
    ((cobordismSpaces W G).domain (cobordismOperator W G P A) 0) ((cobordismSpaces W G).values 0))
  (hs : Set.SurjOn ((cobordismSpaces W G).extend (cobordismOperator W G P A) 0)
    ((cobordismSpaces W G).domain (cobordismOperator W G P A) 0) ((cobordismSpaces W G).values 0))
include h hD hs

/-- The index of a linearised operator that is onto is not negative. -/
theorem HasIndex.nonneg : 0 ≤ d := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := hD
  rw [← hE, ← hF] at hb hs
  have := (hb.finrank_ker_add (L := IsLinearMap.mk' _ hl) (fun _ => rfl) hs).2
  omega

/-- A linearised operator of index zero that is onto is bijective. -/
theorem HasIndex.bijOn (hd : d = 0) :
    Set.BijOn ((cobordismSpaces W G).extend (cobordismOperator W G P A) 0)
      ((cobordismSpaces W G).domain (cobordismOperator W G P A) 0)
      ((cobordismSpaces W G).values 0) := by
  classical
  refine ⟨fun u hu => ?_, ?_, hs⟩
  · obtain ⟨-, F, hF⟩ := hD
    rw [SobolevData.extend]
    split_ifs with hw
    · exact hw.choose_spec.1.2.1
    · exact hF ▸ F.zero_mem
  · obtain ⟨b, hb, h0⟩ := h
    obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := hD
    rw [← hE, ← hF] at hb hs
    rw [← hE]
    exact hb.injOn (L := IsLinearMap.mk' _ hl) (fun _ => rfl) hs (by omega)

end Onto

end SingularInstanton
