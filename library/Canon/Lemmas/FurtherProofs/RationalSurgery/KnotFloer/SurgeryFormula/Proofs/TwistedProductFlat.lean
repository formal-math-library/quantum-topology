/-
Domains of two families of waves that do not jump at the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTest
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.EndClassWindows
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingRadius
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductLenses

/-!
# Flat domains at the meridian

The cores cut no surface in two, so neither do closed strips about those of the tunnels.  A pair
of waves leaves these strips only with its two curves at the meridian.  A function on the regions
of the pair that jumps across neither of them therefore has one value at all marked points.

## Main results

* `KnotFloer.SurgeryFormula.isPreconnected_compl_tunnels`: the surface cut along the cores of the
  tunnels.
* `KnotFloer.SurgeryFormula.IsWavePair.eq_of_hasJump_zero`: one value at the marked points.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {v v' : ℝ × ℝ} {a b : Fin (t + 1) → Circle → S}

/-- **The cores of the tunnels do not separate**: every point off them is in the closure of the
complement of all cores. -/
theorem isPreconnected_compl_tunnels (F : WindingFrame S (t + 1)) :
    IsPreconnected (⋃ i : Fin t, range fun s => F.band (F.μ.succAbove i) (s, 0))ᶜ := by
  refine F.core_isPreconnected.subset_closure (fun x hx hm => hx ?_) fun x hx => ?_
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨_, Circle.exp s, F.core_exp _ _⟩
  by_cases hc : x ∈ circleSet F.core
  swap
  · exact subset_closure hc
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hc
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain rfl : j = F.μ := by
    by_contra hj
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hx (mem_iUnion.2 ⟨i, s, (F.core_exp _ _).symm⟩)
  rw [F.core_exp]
  refine mem_closure_of_tendsto (f := fun τ : ℝ => F.band F.μ (s, τ)) (b := 𝓝[>] 0)
    ((((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).tendsto' 0 _ rfl).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with τ hτ
  exact F.band_notMem_core (j := F.μ) (p := (s, τ)) (abs_lt.2 ⟨by linarith [hτ.1], hτ.2⟩) hτ.1.ne'

variable [RiemannSurface S]

/-- **One value at the marked points.**  A function on the regions of two families of waves that
jumps across neither curve at the meridian is constant on the marked points. -/
theorem IsWavePair.eq_of_hasJump_zero (h : IsWavePair F v v' a b) {f : S → ℤ}
    (hf : ∀ u ∈ (circleSet a ∪ circleSet b)ᶜ,
      ∀ u' ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ u, f u' = f u)
    (ha : ∀ θ, a F.μ (Circle.exp θ) ∉ circleSet b → HasJump f (a F.μ) θ 0)
    (hb : ∀ θ, b F.μ (Circle.exp θ) ∉ circleSet a → HasJump f (b F.μ) θ 0)
    {x y : S} (hx : x ∈ tunnelOutside F a b) (hy : y ∈ tunnelOutside F a b) : f x = f y := by
  classical
  have : T2Space S := F.isOfType.t2Space
  set r : ℝ := max (|v.1| + |v.2|) (|v'.1| + |v'.2|) / 2 with hr
  have hr0 : 0 ≤ r := div_nonneg (le_max_of_le_left (by positivity)) (by norm_num)
  have hr1 : r < 1 / 2 := by
    have := max_lt h.small h.small'
    rw [hr]
    linarith
  set G : Fin t → ℝ × ℝ → S := fun i => F.band (F.μ.succAbove i)
  set K : Set S := (⋃ i, G i '' (univ ×ˢ Icc (-r) r))ᶜ with hK
  have hclosed : ∀ i, IsClosed (G i '' (univ ×ˢ Icc (-r) r)) := fun i => by
    have e : G i '' (univ ×ˢ Icc (-r) r) = G i '' (Icc 0 (2 * π) ×ˢ Icc (-r) r) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨⟨s, θ⟩, ⟨-, hθ⟩, rfl⟩
      refine ⟨(toIcoMod Real.two_pi_pos 0 s, θ), ⟨?_, hθ⟩, ?_⟩
      · obtain ⟨h0, h1⟩ := toIcoMod_mem_Ico Real.two_pi_pos 0 s
        exact ⟨h0, by linarith⟩
      · conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s, zsmul_eq_mul]
        exact ((F.isBand _).periodic_int _ _ _).symm
    rw [e]
    exact ((isCompact_Icc.prod isCompact_Icc).image
      (F.isBand _).contMDiff.continuous).isClosed
  have hKo : IsOpen K := (isClosed_iUnion_of_finite hclosed).isOpen_compl
  have hKc : IsPreconnected K :=
    isPreconnected_compl_closed_strips (fun i => F.isBand _)
      (fun i j p p' hp hp' e => Fin.succAbove_right_injective (F.band_disjoint _ _ p p' hp hp' e))
      hr0 (hr1.trans (by norm_num)) (isPreconnected_compl_tunnels F)
  -- the waves stay in the strips
  have hwave : ∀ {A : Fin (t + 1) → Circle → S} {w : ℝ × ℝ}, |w.1| + |w.2| ≤ 2 * r →
      (∀ j, j ≠ F.μ → ∀ s, A j (Circle.exp s) = tunnelBand F j (s, wave w s)) →
      ∀ k θ, A k (Circle.exp θ) ∈ K → k = F.μ := by
    intro A w hw hA k θ hm
    by_contra hk
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    refine hm (mem_iUnion.2 ⟨i, (θ, wave w θ / 2), ⟨trivial, ?_⟩, (hA _ hk θ).symm⟩)
    have := (Isotopy.abs_wave_le w θ).trans hw
    exact ⟨by linarith [neg_abs_le (wave w θ)], by linarith [le_abs_self (wave w θ)]⟩
  -- the marked points
  have hmem : ∀ {x}, x ∈ tunnelOutside F a b → x ∈ K ∧
      x ∉ (⋃ i, circleSet (![a, b] i)) ∪ circleSet a ∩ circleSet b := by
    refine fun {x} hx => ⟨fun hm => ?_, ?_⟩
    · obtain ⟨i, ⟨s, θ⟩, ⟨-, hθ⟩, rfl⟩ := mem_iUnion.1 hm
      refine hx.2 _ (Fin.succAbove_ne F.μ i) (s, 2 * θ) ?_ ?_
      · rw [abs_lt]
        constructor <;> linarith [hθ.1, hθ.2]
      · show F.band _ (s, 2 * θ / 2) = G i (s, θ)
        rw [show 2 * θ / 2 = θ by ring]
    · rintro (hm | hm)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        fin_cases i
        exacts [hx.1 (Or.inl hi), hx.1 (Or.inr hi)]
      · exact hx.1 (Or.inl hm.1)
  have hU : (⋃ i, circleSet (![a, b] i)) = circleSet a ∪ circleSet b := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset
      (subset_iUnion (fun i => circleSet (![a, b] i)) 0)
      (subset_iUnion (fun i => circleSet (![a, b] i)) 1))
    fin_cases i
    exacts [subset_union_left, subset_union_right]
  have hZ : (circleSet a ∩ circleSet b).Finite := by
    refine (finite_iUnion fun l => finite_iUnion fun k =>
      (finite_crossings h.family h.family' h.crosses l k).image fun p => a l p.1).subset ?_
    rintro z ⟨hza, hzb⟩
    obtain ⟨l, u, rfl⟩ := mem_iUnion.1 hza
    obtain ⟨k, u', hu'⟩ := mem_iUnion.1 hzb
    exact mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨k, (u, u'), hu'.symm, rfl⟩⟩
  obtain ⟨hxK, hxU⟩ := hmem hx
  obtain ⟨hyK, hyU⟩ := hmem hy
  refine HS.eq_of_hasJump_zero_on (C := ![a, b]) (Fin.forall_fin_two.2 ⟨h.family, h.family'⟩) hZ
    ?_ (by rwa [hU]) hKo hKc ?_ hxK hxU hyK hyU
  · intro i i' hne
    fin_cases i <;> fin_cases i'
    exacts [absurd rfl hne, subset_rfl, (inter_comm _ _).subset, absurd rfl hne]
  · intro i k θ hk hkZ
    fin_cases i
    · obtain rfl := hwave (by rw [hr]; linarith [le_max_left (|v.1| + |v.2|) (|v'.1| + |v'.2|)])
        h.apply_tunnel k θ hk
      exact ha θ fun hm => hkZ ⟨mem_iUnion.2 ⟨_, mem_range_self _⟩, hm⟩
    · obtain rfl := hwave (by rw [hr]; linarith [le_max_right (|v.1| + |v.2|) (|v'.1| + |v'.2|)])
        h.apply_tunnel' k θ hk
      exact hb θ fun hm => hkZ ⟨hm, mem_iUnion.2 ⟨_, mem_range_self _⟩⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
