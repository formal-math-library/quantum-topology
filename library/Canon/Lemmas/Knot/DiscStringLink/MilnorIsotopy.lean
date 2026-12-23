/-
Milnor's invariants of isotopic string links agree.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.FurtherTheory.TangleClosure.FixedEnds
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.DiscStringLink.Smooth

/-!
# Milnor's invariants and isotopy

An isotopy of string links is the restriction of an isotopy of the cylinder that fixes its boundary.
So isotopic string links have the same longitude words and the same invariants of Milnor, for
sequences of indices with and without repetitions.

## Main results

* `DiscStringLink.exists_isAmbientIsotopyRel_of_isotopic`: isotopy extension.
* `DiscStringLink.isMilnorInvariant_iff_of_isotopic`: isotopic string links have the same
  invariants.
-/

open IsotopyExtension Set Topology unitInterval
open scoped ContDiff Manifold

noncomputable section

namespace DiscStringLink

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The strings of a string link are a system of upward arcs. -/
theorem isUpSystem_curve (γ : DiscStringLink p) : FloerLinks.GrigsbyNi.IsUpSystem γ.curve where
  arc i :=
    { contDiff := γ.contDiff_curve i
      deriv_ne_zero t _ := γ.deriv_curve_ne_zero i t
      injOn t _ t' _ h := (γ.isSmoothStringLink_curve.2.2.2.2 i i t ‹_› t' ‹_› h).2
      mem_openCylinder t ht := γ.isSmoothStringLink_curve.2.2.2.1 i t ht
      zero := by
        rw [γ.curve_zero i]
        exact ⟨mem_ball_zero_iff.1 (p i).2, rfl⟩
      one := by
        rw [γ.curve_one i]
        exact ⟨mem_ball_zero_iff.1 (p i).2, rfl⟩
      transverse t ht := by
        obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
        have h : γ.curve i =ᶠ[𝓝 t] fun s => ((p i : ℂ), s) := by
          have hs : ∀ᶠ s in 𝓝 t, s ≤ ε ∨ 1 - ε ≤ s := by
            rcases ht with rfl | rfl
            · exact (eventually_le_nhds hε).mono fun _ => Or.inl
            · exact (eventually_ge_nhds (by linarith)).mono fun _ => Or.inr
          exact hs.mono fun s hs => Prod.ext (congrArg Subtype.val (hcol i s hs).1) (hcol i s hs).2
        rw [h.deriv_eq, ((hasDerivAt_const t _).prodMk (hasDerivAt_id t)).deriv]
        exact one_ne_zero }
  disjoint i j t ht t' ht' h := (γ.isSmoothStringLink_curve.2.2.2.2 i j t ht t' ht' h).1

/-- **Isotopy extension.** Isotopic string links are carried to each other by an isotopy of the
cylinder that fixes its boundary. -/
theorem exists_isAmbientIsotopyRel_of_isotopic {γ γ' : DiscStringLink p}
    (h : Clasper.VerticalStringLink.Isotopic γ γ') :
    ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, IsAmbientIsotopyRel cylinder H ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H 1 (γ.curve i t) = γ'.curve i t := by
  obtain ⟨Γ, ⟨-, hs, hh⟩, rfl, rfl⟩ := h
  obtain ⟨H, hH, h1⟩ := FurtherTheory.TangleClosure.exists_isotopy_of_levelled
    (fun s => (isUpSystem_curve (Γ s)).tangle) (Λ := fun _ => id) (Λ' := fun _ => id)
    (Sum.rec (fun i => ((contMDiff_subtype_val.comp (hs i)).contDiff).prodMk (hh i))
      fun j => j.elim0) contDiff_snd (fun _ => contDiff_id) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (by
      rintro i t (rfl | rfl) s s'
      · exact (curve_zero (Γ s) i).trans (curve_zero (Γ s') i).symm
      · exact (curve_one (Γ s) i).trans (curve_one (Γ s') i).symm)
  exact ⟨H, hH, fun i t ht => h1 (Sum.inl i) t ht⟩

/-- A longitude word stays one when the string link is moved by an isotopy of the cylinder that
fixes its boundary. -/
theorem IsZeroFramedLongitudeWord.of_isAmbientIsotopyRel {p : Fin n → ℂ} {b : puncturedDisc p}
    {a : Fin n → C(I, ℂ)} {L L' : Fin n → ℝ → ℂ × ℝ} {k : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (h : IsZeroFramedLongitudeWord p b a L k j w) (hL' : IsSmoothStringLink p L')
    {H : ℝ → ℂ × ℝ → ℂ × ℝ} (hH : IsAmbientIsotopyRel cylinder H)
    (h1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H 1 (L i t) = L' i t) :
    IsZeroFramedLongitudeWord p b a L' k j w := by
  obtain ⟨hb, ha, -, e, ι, K, τ, l, he, hι, hτ, hK0, hKe, hKc, hl, hw, hmem⟩ := h
  obtain ⟨⟨K', -, hleft, -⟩, hfr, hmaps, -⟩ := hH.2.2 1
  have hHc : Continuous (H 1) := (hH.1.comp (contDiff_prodMk_right 1)).continuous
  -- points of the boundary
  have hend : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ s, s = 0 ∨ s = 1 → H 1 (z, s) = (z, s) := fun z hz s hs =>
    hfr _ (FloerLinks.GrigsbyNi.frontier_cylinder.ge ⟨⟨mem_closedBall_zero_iff.2 hz, by
      rcases hs with rfl | rfl <;> simp⟩, fun h => by
      rcases hs with rfl | rfl
      exacts [lt_irrefl _ h.2.1, lt_irrefl _ h.2.2]⟩)
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, H 1 ((b : ℂ), s) = ((b : ℂ), s) := fun s hs =>
    hfr _ (FloerLinks.GrigsbyNi.frontier_cylinder.ge ⟨⟨mem_closedBall_zero_iff.2 hb.le, hs⟩,
      fun h => (mem_ball_zero_iff.1 h.1).ne hb⟩)
  have hcomp : ∀ x ∈ complement L, H 1 x ∈ complement L' := fun x hx => ⟨hmaps hx.1, fun h => by
    obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
    exact hx.2 (mem_iUnion.2 ⟨i, t, ht, hleft.injective ((h1 i t ht).trans e)⟩)⟩
  have haj : ∀ v, ‖a j v‖ ≤ 1 := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [(ha.2.1 j).1, hb]
    · exact (ha.2.2.2.1 j v hv).le
  let φ : C(complement L, complement L') :=
    ⟨fun x => ⟨H 1 x, hcomp x x.2⟩, (hHc.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨hb, ha, hL', e, φ.comp ι, ⟨fun x => H 1 (K x), hHc.comp K.continuous⟩, τ,
    l.map φ.continuous, he, fun z => ?_, hτ, fun s => ?_, fun u => ?_, fun u s hu => ?_,
    fun t => ?_, hw, ?_⟩
  · exact (congrArg (H 1) (hι z)).trans (hend z (mem_closedBall_zero_iff.1 z.2.1) 0 (Or.inl rfl))
  · exact (congrArg (H 1) (hK0 s)).trans (h1 j s s.2)
  · obtain ⟨v, hv, h0, h1⟩ := hKe u
    exact ⟨v, hv, (congrArg (H 1) h0).trans (hend _ (haj v) 0 (Or.inl rfl)),
      (congrArg (H 1) h1).trans (hend _ (haj v) 1 (Or.inr rfl))⟩
  · exact hcomp _ (hKc u s hu)
  · refine (congrArg (H 1) (hl t)).trans ?_
    split_ifs
    · exact hend _ (haj _) 0 (Or.inl rfl)
    · rfl
    · exact hend _ (haj _) 1 (Or.inr rfl)
    · exact hside _ ⟨by linarith [t.2.2], by linarith⟩
  · have h := Subgroup.mem_map_of_mem (FundamentalGroup.map φ (ι b)).op hmem
    rw [Subgroup.map_lowerCentralSeries] at h
    have h' := Subgroup.lowerCentralSeries_mono k le_top h
    rw [map_mul, map_inv] at h'
    exact (congrArg (fun g => (MulOpposite.op g)⁻¹ * _)
      (FundamentalGroup.map_comp_apply φ ι b _)).symm ▸ h'

/-- **Isotopy invariance.** Isotopic string links have the same Milnor invariants, for sequences of
indices with and without repetitions. -/
theorem isMilnorInvariant_iff_of_isotopic {γ γ' : DiscStringLink p}
    (h : Clasper.VerticalStringLink.Isotopic γ γ') {b : puncturedDisc (centres p)}
    {a : Fin n → C(I, ℂ)} {J : List (Fin n)} {j : Fin n} {μ : ℤ} :
    IsMilnorInvariant (centres p) b a γ.curve J j μ ↔
      IsMilnorInvariant (centres p) b a γ'.curve J j μ := by
  have key : ∀ {γ γ' : DiscStringLink p}, Clasper.VerticalStringLink.Isotopic γ γ' →
      IsMilnorInvariant (centres p) b a γ.curve J j μ →
        IsMilnorInvariant (centres p) b a γ'.curve J j μ := by
    rintro γ γ' h ⟨hJ, w, hw, hμ⟩
    obtain ⟨H, hH, h1⟩ := exists_isAmbientIsotopyRel_of_isotopic h
    exact ⟨hJ, w, hw.of_isAmbientIsotopyRel γ'.isSmoothStringLink_curve hH h1, hμ⟩
  exact ⟨key h, key h.symm⟩

end DiscStringLink
