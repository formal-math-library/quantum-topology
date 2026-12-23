/-
Piecewise smoothly immersed pieces of ribbons.
-/
import Canon.Knot.TrivalentGraph
import Canon.Lemmas.Knot.TrivalentGraph.Immersion
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Piecewise smoothly immersed maps of the plane

Ways to show `Knot.IsPiecewiseImmersed`, from one immersion, from one immersion on every strip of
a row of parallel strips, or by composition with an immersion, and two consequences: near each
point such a map neither stretches nor shrinks distances by more than a bounded factor.
-/

open Set Filter Function Asymptotics
open scoped Topology ContDiff

namespace Knot

variable {Y E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {φ : Y → ℝ × ℝ} {f : Y → E}

namespace IsPiecewiseImmersed

/-- A smooth immersion of the plane gives a piecewise immersed map. -/
theorem of_immersion (F : ℝ × ℝ → E) (h : ∀ y, F (φ y) = f y)
    (hF : ∀ y, ContDiffAt ℝ ∞ F (φ y)) (hi : ∀ y, Injective (fderiv ℝ F (φ y))) :
    IsPiecewiseImmersed φ f := by
  refine fun p => ⟨{univ}, by simp, fun K hK => ?_⟩
  obtain rfl := Finset.mem_singleton.1 hK
  exact ⟨isClosed_univ, convex_univ, F, fun y _ => ⟨h y, hF y, hi y⟩⟩

/-- A smooth map of the plane with a differentiable left inverse gives a piecewise immersed
map. -/
theorem of_leftInverse (F : ℝ × ℝ → E) (G : E → ℝ × ℝ) (h : ∀ y, F (φ y) = f y)
    (hF : ContDiff ℝ ∞ F) (hG : Differentiable ℝ G) (hGF : ∀ q, G (F q) = q) :
    IsPiecewiseImmersed φ f :=
  of_immersion F h (fun _ => hF.contDiffAt) fun _ =>
    injective_fderiv_of_leftInverse (hG _) (hF.differentiable (by simp) _) (.of_forall hGF)

/-- A map that is a smooth immersion on each of the strips `[a + k δ, a + (k + 1) δ] × ℝ` is
piecewise immersed. -/
theorem of_strips (a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ k : ℤ, ∃ F : ℝ × ℝ → E, ∀ y, (φ y).1 ∈ Icc (a + k * δ) (a + (k + 1) * δ) →
      F (φ y) = f y ∧ ContDiffAt ℝ ∞ F (φ y) ∧ Injective (fderiv ℝ F (φ y))) :
    IsPiecewiseImmersed φ f := by
  intro p
  set k₀ : ℤ := ⌊(p.1 - a) / δ⌋ with hk₀
  let K : ℤ → Set (ℝ × ℝ) := fun k => Prod.fst ⁻¹' Icc (a + k * δ) (a + (k + 1) * δ)
  refine ⟨({K (k₀ - 1), K k₀} : Finset (Set (ℝ × ℝ))), ?_, fun S hS => ?_⟩
  · have h1 : (k₀ : ℝ) * δ ≤ p.1 - a := (le_div_iff₀ hδ).1 (Int.floor_le _)
    have h2 : p.1 - a < (k₀ + 1) * δ := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one _)
    refine mem_of_superset ((isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show p.1 ∈ Ioo (a + (k₀ - 1) * δ) (a + (k₀ + 1) * δ) from
        ⟨by linarith, by linarith⟩)) ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, K, mem_preimage, mem_Icc, Int.cast_sub, Int.cast_one,
      sub_add_cancel]
    rcases le_total q.1 (a + k₀ * δ) with h | h
    · exact .inl ⟨hq.1.le, h⟩
    · exact .inr ⟨h, hq.2.le⟩
  · have hS' : ∃ k : ℤ, S = K k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨k, rfl⟩ := hS'
    exact ⟨isClosed_Icc.preimage continuous_fst,
      (convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ), h k⟩

/-- A piecewise immersed map followed by a smooth immersion is piecewise immersed. -/
theorem comp (h : IsPiecewiseImmersed φ f) {G : E → E'} {g : Y → E'}
    (hG : ContDiff ℝ ∞ G) (hi : ∀ x, Injective (fderiv ℝ G x)) (hg : ∀ y, G (f y) = g y) :
    IsPiecewiseImmersed φ g := by
  intro p
  obtain ⟨𝒦, hp, hK⟩ := h p
  refine ⟨𝒦, hp, fun K hK' => ?_⟩
  obtain ⟨h1, h2, F, hF⟩ := hK K hK'
  refine ⟨h1, h2, G ∘ F, fun y hy => ?_⟩
  obtain ⟨he, hd, hinj⟩ := hF y hy
  refine ⟨by rw [comp_apply, he, hg], hG.contDiffAt.comp _ hd, ?_⟩
  exact injective_fderiv_comp (hG.differentiable (by simp) _)
    (hd.differentiableAt (by simp)) (hi _) hinj

/-- Near a point of its domain a piecewise immersed map and the coordinates differ from their
values at the point by comparable amounts. -/
theorem isBigO_both (h : IsPiecewiseImmersed φ f) (y₀ : Y) :
    ((fun y => f y - f y₀) =O[comap φ (𝓝 (φ y₀))] fun y => φ y - φ y₀) ∧
      (fun y => φ y - φ y₀) =O[comap φ (𝓝 (φ y₀))] fun y => f y - f y₀ := by
  classical
  obtain ⟨𝒦, hp, hK⟩ := h (φ y₀)
  set l := comap φ (𝓝 (φ y₀)) with hl
  set u : Y → E := fun y => f y - f y₀ with hu
  set v : Y → ℝ × ℝ := fun y => φ y - φ y₀ with hv
  set T := 𝒦.filter (φ y₀ ∈ ·) with hT
  have hle : l ≤ T.sup fun K => l ⊓ 𝓟 (φ ⁻¹' K) := by
    intro S hS
    simp only [Finset.sup_eq_iSup, mem_iSup, mem_inf_principal] at hS
    have hout : ∀ᶠ q in 𝓝 (φ y₀), ∀ K ∈ 𝒦.filter (φ y₀ ∉ ·), q ∉ K :=
      (Filter.eventually_all_finset _).2 fun K hK' =>
        (hK K (Finset.mem_filter.1 hK').1).1.isOpen_compl.mem_nhds (Finset.mem_filter.1 hK').2
    filter_upwards [preimage_mem_comap hp, preimage_mem_comap hout,
      (Filter.eventually_all_finset T).2 hS] with y hy hy' hall
    obtain ⟨K, hK', hyK⟩ := mem_iUnion₂.1 hy
    have : φ y₀ ∈ K := by
      by_contra hc
      exact hy' K (Finset.mem_filter.2 ⟨hK', hc⟩) hyK
    exact hall K (Finset.mem_filter.2 ⟨hK', this⟩) hyK
  have key : ∀ K ∈ T, u =O[l ⊓ 𝓟 (φ ⁻¹' K)] v ∧ v =O[l ⊓ 𝓟 (φ ⁻¹' K)] u := by
    intro K hK'
    obtain ⟨hK𝒦, hy₀⟩ := Finset.mem_filter.1 hK'
    obtain ⟨-, -, F, hF⟩ := hK K hK𝒦
    obtain ⟨he₀, hd, hinj⟩ := hF y₀ hy₀
    have hd' : DifferentiableAt ℝ F (φ y₀) := hd.differentiableAt (by simp)
    have heq : (fun y => F (φ y) - F (φ y₀)) =ᶠ[l ⊓ 𝓟 (φ ⁻¹' K)] u :=
      eventually_inf_principal.2 <| .of_forall fun y hy => by
        simp only [hu, (hF y hy).1, he₀]
    have t : Tendsto φ (l ⊓ 𝓟 (φ ⁻¹' K)) (𝓝 (φ y₀)) := tendsto_comap.mono_left inf_le_left
    exact ⟨(hd'.hasFDerivAt.isBigO_sub.comp_tendsto t).congr' heq EventuallyEq.rfl,
      ((isBigO_sub_rev_of_injective_fderiv hd' hinj).comp_tendsto t).congr' EventuallyEq.rfl heq⟩
  suffices ∀ T' ⊆ T, u =O[T'.sup fun K => l ⊓ 𝓟 (φ ⁻¹' K)] v ∧
      v =O[T'.sup fun K => l ⊓ 𝓟 (φ ⁻¹' K)] u from
    ⟨(this T subset_rfl).1.mono hle, (this T subset_rfl).2.mono hle⟩
  intro T' hT'
  induction T' using Finset.induction_on with
  | empty => simp
  | @insert K T'' _ ih =>
    obtain ⟨h1, h2⟩ := key K (hT' (Finset.mem_insert_self _ _))
    obtain ⟨i1, i2⟩ := ih ((Finset.subset_insert _ _).trans hT')
    simp only [Finset.sup_insert]
    exact ⟨h1.sup i1, h2.sup i2⟩

end IsPiecewiseImmersed

end Knot
