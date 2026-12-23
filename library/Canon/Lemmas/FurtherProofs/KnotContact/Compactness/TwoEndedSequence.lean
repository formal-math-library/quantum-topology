/-
The setting of compactness of a convergent sequence of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismWeight

/-!
# The setting of a convergent sequence of cobordisms

Cobordisms with the same diffeomorphism and the same distance of their ends have one weight.  If
their structures converge, the targets of all of them are one setting of compactness.

## Main results

* `KnotContact.Compactness.exists_isSetting_of_tendsto`.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}

/-- The terms of a convergent sequence of targets are, with the limit, a compact set. -/
theorem TendstoTarget.exists_subseq {S T : ℕ → Target} {T' : Target} (h : TendstoTarget S T')
    (hT : ∀ n, T n ∈ insert T' (range S)) : ∃ T'' ∈ insert T' (range S), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ TendstoTarget (fun n => T (φ n)) T'' := by
  by_cases hc : ∃ T'' ∈ insert T' (range S), ∃ᶠ n in atTop, T n = T''
  · obtain ⟨T'', hT'', h1⟩ := hc
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop h1
    exact ⟨T'', hT'', φ, hφ, Target.tendstoTarget_of_isSame fun n => h1 n ▸ .refl _⟩
  push Not at hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc T' (mem_insert _ _))
  choose m hm using fun n => (hT (n + N)).resolve_left (hN _ (Nat.le_add_left N n))
  have hm' : Tendsto m atTop atTop := tendsto_atTop.2 fun M => by
    have h1 := (Finset.range M).eventually_all.2 fun k _ =>
      (tendsto_add_atTop_nat N).eventually (hc (S k) (.inr ⟨k, rfl⟩))
    filter_upwards [h1] with n hn
    exact not_lt.1 fun h2 => hn _ (Finset.mem_range.2 h2) (hm n).symm
  refine ⟨T', mem_insert _ _, (· + N), fun a b hab => Nat.add_lt_add_right hab N, ?_⟩
  simp only [← hm]
  exact ⟨h.1.comp hm', h.2.comp hm'⟩

/-- **The setting of a convergent sequence of cobordisms** with the same ends.  The weight and the
radius do not depend on the structures. -/
theorem exists_isSetting_of_tendsto (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) :
    ∃ (f : Phase → ℝ) (κ R₀ : ℝ) (A₀ A₁ : Set Phase), C.ratio < κ ∧
      (∀ C' : Cobordism K₀ p₀ J₀ K₁ p₁ J₁, C'.map = C.map → C'.ratio = C.ratio →
        Target.IsTwoEnded ⟨C'.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
          (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁) ∧
      ∀ (D : ℕ → Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (C' : Cobordism K₀ p₀ J₀ K₁ p₁ J₁),
        C'.map = C.map → C'.ratio = C.ratio →
        (∀ n, (D n).map = C.map ∧ (D n).ratio = C.ratio) →
        TendstoSmoothlyOn univ punctured (fun n => (D n).acs) C'.acs →
        ∀ R ≥ R₀, IsSetting (cobordismTargets C' f κ ∪ ⋃ n, cobordismTargets (D n) f κ)
          (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) := by
  have hκ := lt_add_one C.ratio
  obtain ⟨f, A₀, A₁, hf⟩ := exists_forall_isTwoEnded hJ₀ hJ₁ C.map C.ratio_pos hκ
  obtain ⟨R₀, hR₀⟩ := exists_isSetting_of_ends C hJ₀ hJ₁ h₀ h₁ hκ rfl rfl
  refine ⟨f, _, R₀, A₀, A₁, hκ, hf, fun D C' hC' hC'r hD hlim R hR => ?_⟩
  convert hR₀ R hR (insert ⟨C'.acs, f⟩ (range fun n => ⟨(D n).acs, f⟩)) A₀ A₁ ?_ ?_ using 1
  · rw [biUnion_insert, biUnion_range]
    simp only [cobordismTargets, hC', (hD _).1]
    exact (union_eq_right.2 fun S hS => .inl (hS.imp_right .inl)).symm
  · rintro _ (rfl | ⟨n, rfl⟩)
    · exact hf C' hC' hC'r
    · exact hf (D n) (hD n).1 (hD n).2
  · exact fun T => TendstoTarget.exists_subseq ⟨hlim, tendstoSmoothlyOn_const _ _ _⟩

end KnotContact.Compactness

end
