/-
Complex framings of complex linear maps.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ComplexFraming

/-!
# Existence of complex framings

A linear map on good sections which commutes with complex structures has a complex framing if it
has a framing.  If the vectors of the framing lie in a complex subspace, those of the complex
framing can be taken there.

## Main results

* `FurtherProofs.InstantonKnot.exists_isComplexFraming_of_isFraming`: the complex framing.
* `FurtherProofs.InstantonKnot.exists_isComplexFraming`: the case of one space.
-/

open FarTopology.InstantonClosed.Cylinder (divNat_finProdFinEquiv exists_isComplexFraming_of_subset)
open SingularInstanton (Border)

namespace FurtherProofs.InstantonKnot

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {Q₀ : Set (X → ℝ)}

section TwoSpaces

variable {U : Submodule ℝ X} {V Ψ : Submodule ℝ Y} {D : X → Y} {J : X → X} {J' : Y → Y}

/-- A complex framing on the good sections with good images gives one on all good sections. -/
private theorem exists_isComplexFraming_of_restricted {U' : Submodule ℝ X}
    (hU' : ∀ u, u ∈ U' ↔ u ∈ U ∧ D u ∈ V) (hJJ : ∀ u ∈ U, J (J u) = -u)
    (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u) (hQJ : ∀ q ∈ Q₀, (fun u => -q (J u)) ∈ Q₀)
    {b : Border X Y} (hb : b.IsComplexFraming D J J' U' V Q₀) (hΨ : ∀ j, b.ψ j ∈ Ψ) :
    ∃ c : Border X Y, c.IsComplexFraming D J J' U V Q₀ ∧ ∀ j, c.ψ j ∈ Ψ := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQI, hψ, hQ₀, -, -, hx⟩ := hb
  have hre (i : Fin l) : (fun u => (Q u i).re) ∈ Q₀ := by
    simpa [Border.ofComplex, Border.Q, divNat_finProdFinEquiv] using hQ₀ (finProdFinEquiv (i, 0))
  let Q' (u : X) (i : Fin l) : ℂ := ⟨(Q u i).re, -(Q (J u) i).re⟩
  have hQ' (i) : (fun u => (Border.ofComplex J' k l ψ Q' M).Q u i) ∈ Q₀ := by
    by_cases hi : (i.modNat : ℕ) = 0
    · convert hre i.divNat using 1
      exact funext fun u => if_pos hi
    · convert hQJ _ (hre i.divNat) using 1
      exact funext fun u => if_neg hi
  have hQQ' (u) (hu : u ∈ U') : Q' u = Q u := funext fun i => Complex.ext rfl (by
    simp [Q', hQI u hu i])
  refine ⟨_, ⟨k, l, ψ, Q', M, rfl, fun u hu i => ?_, hψ, hQ', fun u hu v hv => funext fun i =>
    (hQ _ (hQ' i)).map_add ⟨u, hu⟩ ⟨v, hv⟩, fun c u hu => funext fun i =>
    (hQ _ (hQ' i)).map_smul c ⟨u, hu⟩, fun f hf y => ?_⟩, hΨ⟩
  · have h1 : (Q (-u) i).re = -(Q u i).re := (hQ _ (hre i)).map_neg ⟨u, hu⟩
    exact Complex.ext (by simp [Q']) (by simp [Q', hJJ u hu, h1])
  · refine (existsUnique_congr fun x => ?_).2 (hx f hf y)
    have h1 (h : x.1 ∈ U') : Border.extend D (Border.ofComplex J' k l ψ Q' M).ψ
        (Border.ofComplex J' k l ψ Q' M).Q (Border.ofComplex J' k l ψ Q' M).M x =
          Border.extend D (Border.ofComplex J' k l ψ Q M).ψ (Border.ofComplex J' k l ψ Q M).Q
            (Border.ofComplex J' k l ψ Q M).M x := by
      simp only [Border.extend, Border.ofComplex, Border.ψ, Border.Q, Border.M, hQQ' _ h]
      rfl
    refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ⟨((hU' _).1 h).1, (h1 h).trans h'⟩⟩
    have h2 : x.1 ∈ U' := (hU' _).2 ⟨h, by
      rw [eq_sub_of_add_eq (congrArg Prod.fst h')]
      exact sub_mem hf (sum_mem fun j _ => V.smul_mem _ (hψ j))⟩
    exact ⟨h2, (h1 h2).symm.trans h'⟩

private theorem isLinearMap_of_le {U' : Submodule ℝ X} (h : U' ≤ U) {f : X → Y}
    (hf : IsLinearMap ℝ fun u : U => f u) : IsLinearMap ℝ fun u : U' => f u :=
  (hf.mk' _ ∘ₗ Submodule.inclusion h).isLinear

/-- **Complex framings by vectors in a subspace** exist if a framing by such vectors exists and the
test forms, which the complex structure preserves, separate the sections. -/
theorem exists_isComplexFraming_of_isFraming {b : Border X Y} (hb : b.IsFraming D U V Q₀)
    (hbΨ : ∀ j, b.ψ j ∈ Ψ) (hD : IsLinearMap ℝ fun u : U => D u)
    (hJ : IsLinearMap ℝ fun u : U => J u) (hJU : ∀ u ∈ U, J u ∈ U) (hJJ : ∀ u ∈ U, J (J u) = -u)
    (hJ' : IsLinearMap ℝ fun f : V => J' f) (hJV : ∀ f ∈ V, J' f ∈ V)
    (hJJ' : ∀ f ∈ V, J' (J' f) = -f) (hJΨ : ∀ f ∈ Ψ, J' f ∈ Ψ) (hDJ : ∀ u ∈ U, D (J u) = J' (D u))
    (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hQJ : ∀ q ∈ Q₀, (fun u => -q (J u)) ∈ Q₀) :
    ∃ c : Border X Y, c.IsComplexFraming D J J' U V Q₀ ∧ ∀ j, c.ψ j ∈ Ψ := by
  let D₀ : U →ₗ[ℝ] Y := hD.mk' _
  let U' : Submodule ℝ X := (V.comap D₀).map U.subtype
  have hU' (u) : u ∈ U' ↔ u ∈ U ∧ D u ∈ V :=
    ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩, fun hu => ⟨⟨u, hu.1⟩, hu.2, rfl⟩⟩
  have hle : U' ≤ U := fun u hu => ((hU' u).1 hu).1
  have hker : FiniteDimensional ℝ D₀.ker := by
    let Q : D₀.ker →ₗ[ℝ] Fin b.n → ℝ :=
      ⟨⟨fun u => b.Q u, fun u v => hb.2.2.1 u u.1.2 v v.1.2⟩, fun c u => hb.2.2.2.1 c u u.1.2⟩
    have h1 (u : D₀.ker) : Border.extend D b.ψ b.Q b.M ((u : X), 0) = (0, Q u) := by
      have h2 : D u = 0 := u.2
      simp [Border.extend, h2, Q]
    exact .of_injective Q fun u v huv => Subtype.ext (Subtype.ext (congrArg Prod.fst
      ((hb.2.2.2.2 0 V.zero_mem (Q u)).unique ⟨u.1.2, h1 u⟩ ⟨v.1.2, (h1 v).trans (by rw [huv])⟩)))
  have hcoker (f) (hf : f ∈ V) : ∃ u ∈ U', f - D u ∈ Submodule.span ℝ (Set.range b.ψ) := by
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hb.2.2.2.2 f hf 0
    have h1 : D x.1 = f - ∑ j, x.2 j • b.ψ j := eq_sub_of_add_eq (congrArg Prod.fst hx')
    refine ⟨x.1, (hU' _).2 ⟨hx, h1 ▸ sub_mem hf (sum_mem fun j _ => V.smul_mem _ (hb.1 j))⟩, ?_⟩
    rw [h1, sub_sub_cancel]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc, hcΨ, -⟩ := exists_isComplexFraming_of_subset (T0 := V) (Ψ := Ψ)
    (isLinearMap_of_le hle hD) (fun u hu => ((hU' u).1 hu).2)
    ⟨D₀.ker.map U.subtype, inferInstance, fun u hu hu' => ⟨⟨u, hle hu⟩, hu', rfl⟩⟩
    ⟨_, .span_of_finite ℝ (Set.finite_range _),
      Submodule.span_le.2 (Set.range_subset_iff.2 hb.1),
      Submodule.span_le.2 (Set.range_subset_iff.2 hbΨ), hcoker⟩
    (isLinearMap_of_le hle hJ) (fun u hu => (hU' _).2 ⟨hJU u (hle hu), by
      rw [hDJ u (hle hu)]
      exact hJV _ ((hU' u).1 hu).2⟩) (fun u hu => hJJ u (hle hu)) hJ' hJV hJJ'
    (fun u hu => hDJ u (hle hu)) (fun q hq => isLinearMap_of_le hle (hQ q hq))
    hJΨ subset_rfl (fun u hu => hsep u (hle hu)) hQJ
  exact exists_isComplexFraming_of_restricted hU' hJJ hQ hQJ hc hcΨ

end TwoSpaces

variable {U Ψ : Submodule ℝ X} {D J : X → X} {b : Border X X}

/-- The case of one space with a complex structure. -/
theorem exists_isComplexFraming_of_mem (hb : b.IsFraming D U U Q₀) (hbΨ : ∀ j, b.ψ j ∈ Ψ)
    (hD : IsLinearMap ℝ fun u : U => D u) (hJ : IsLinearMap ℝ fun u : U => J u)
    (hJU : ∀ u ∈ U, J u ∈ U) (hJJ : ∀ u ∈ U, J (J u) = -u) (hJΨ : ∀ u ∈ Ψ, J u ∈ Ψ)
    (hDJ : ∀ u ∈ U, D (J u) = J (D u)) (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u)
    (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0) (hQJ : ∀ q ∈ Q₀, (fun u => -q (J u)) ∈ Q₀) :
    ∃ c : Border X X, c.IsComplexFraming D J J U U Q₀ ∧ ∀ j, c.ψ j ∈ Ψ :=
  exists_isComplexFraming_of_isFraming hb hbΨ hD hJ hJU hJJ hJ hJU hJJ hJΨ hDJ hQ hsep hQJ

/-- **Complex framings exist** if a framing exists and the test forms, which the complex structure
preserves, separate the sections. -/
theorem exists_isComplexFraming (hb : b.IsFraming D U U Q₀)
    (hD : IsLinearMap ℝ fun u : U => D u) (hJ : IsLinearMap ℝ fun u : U => J u)
    (hJU : ∀ u ∈ U, J u ∈ U) (hJJ : ∀ u ∈ U, J (J u) = -u) (hDJ : ∀ u ∈ U, D (J u) = J (D u))
    (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hQJ : ∀ q ∈ Q₀, (fun u => -q (J u)) ∈ Q₀) :
    ∃ c : Border X X, c.IsComplexFraming D J J U U Q₀ :=
  (exists_isComplexFraming_of_mem hb hb.1 hD hJ hJU hJJ hJU hDJ hQ hsep hQJ).imp fun _ => And.left

end FurtherProofs.InstantonKnot
