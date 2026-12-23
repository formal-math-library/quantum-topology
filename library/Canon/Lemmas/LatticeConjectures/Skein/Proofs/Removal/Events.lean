/-
Invariants of ribbon graphs off curves extend when they are unchanged by passages.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Chain
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.CubeRelation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Event
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.GeneralFamily

/-!
# Extension of invariants across removed curves

A function of ribbon graphs off the axes of finitely many disjoint tubes that is unchanged by
loose moves off the axes and by passages takes one value at the two ends of every loose move: the
move is put in general position, between two times of crossings it is a loose move off the axes,
and at each time of crossings it is a chain of passages. So an invariant off the axes that is
unchanged by passages extends across them. Across finitely many points every invariant extends,
because a family in general position never meets them.

## Main results

* `LatticeConjectures.Removal.map_eq_of_isLooseMove`: one value at the ends of a loose move.
* `LatticeConjectures.Removal.exists_isRegionInvariant_extension`: extension across axes.
* `LatticeConjectures.Removal.exists_isRegionInvariant_extension_points`: extension across points.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

/-- A subset of the unit interval with finite complement there is dense in it. -/
theorem exists_mem_of_finite_compl {P : Icc (0 : ℝ) 1 → Prop} (hP : {t | ¬ P t}.Finite)
    (t : Icc (0 : ℝ) 1) {U : Set (Icc (0 : ℝ) 1)} (hU : U ∈ 𝓝 t) : ∃ a ∈ U, P a := by
  by_contra! h
  refine ((hP.subset fun a ha => h a ha).image ((↑) : Icc (0 : ℝ) 1 → ℝ)).not_infinite ?_
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ t U |>.1 hU
  obtain ⟨d, hd, hdV⟩ := Metric.mem_nhds_iff.1 hV
  refine (Ioo_infinite (show max 0 ((t : ℝ) - d) < min 1 ((t : ℝ) + d) from ?_)).mono
    fun x hx => ?_
  · simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, ?_⟩, ?_, ?_⟩ <;> linarith [t.2.1, t.2.2]
  · simp only [mem_Ioo, max_lt_iff, lt_min_iff] at hx
    refine ⟨⟨x, hx.1.1.le, hx.2.1.le⟩, hVU (hdV ?_), rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- A function on a set of the unit interval with finite complement that is constant near every
point of the interval is constant. -/
theorem eq_of_locally_constant {X : Type*} {P : Icc (0 : ℝ) 1 → Prop} (hP : {t | ¬ P t}.Finite)
    (g : Icc (0 : ℝ) 1 → X)
    (hloc : ∀ t, ∃ U ∈ 𝓝 t, ∀ a ∈ U, ∀ b ∈ U, P a → P b → g a = g b)
    {a b : Icc (0 : ℝ) 1} (ha : P a) (hb : P b) : g a = g b := by
  set S := {t : Icc (0 : ℝ) 1 | ∀ᶠ s in 𝓝 t, P s → g s = g a} with hS
  have hopen : IsOpen S := isOpen_iff_eventually.2 fun t ht => eventually_eventually_nhds.2 ht
  have hclosed : IsClosed S := by
    refine ⟨isOpen_iff_eventually.2 fun t ht => ?_⟩
    obtain ⟨U, hU, hUc⟩ := hloc t
    obtain ⟨c, hcU, hcP, hc⟩ : ∃ c ∈ U, P c ∧ g c ≠ g a := by
      by_contra! h
      exact ht (eventually_of_mem hU fun s hs hPs => h s hs hPs)
    filter_upwards [eventually_mem_nhds_iff.2 hU] with s hs hsS
    obtain ⟨d, ⟨hdU, hdS⟩, hdP⟩ := exists_mem_of_finite_compl hP s (inter_mem hs hsS)
    exact hc ((hUc c hcU d hdU hcP hdP).trans (hdS hdP))
  have haS : a ∈ S := by
    obtain ⟨U, hU, hUc⟩ := hloc a
    exact eventually_of_mem hU fun s hs hPs => hUc s hs a (mem_of_mem_nhds hU) hPs ha
  exact ((eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, haS⟩) b).self_of_nhds
    hb).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Type*} {f : InManifold C o → X} {W A : Set M}

/-- The stages of a loose move in an open set lie in one chart with values in the set. -/
theorem exists_chart_of_isLooseMove (hW : IsOpen W) {T T' : InManifold C o}
    (h : IsLooseMove W T T') : ∃ (ψ : ℝ × ℝ × ℝ → M) (N : Set (ℝ × ℝ × ℝ)) (F : LooseFamily C),
      IsSpaceChart o ψ N ∧ MapsTo ψ N W ∧
      (∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N) ∧
      T.figure = Figure.image I ψ (shapeFigure (F.shapeAt 0)) ∧
      T'.figure = Figure.image I ψ (shapeFigure (F.shapeAt 1)) := by
  obtain ⟨ψ, N, F, hψ, hF, h0, h1⟩ := h
  exact ⟨ψ, N ∩ ψ ⁻¹' W, F,
    hψ.mono (hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hW) inter_subset_left,
    fun x hx => hx.2, fun t ht x hx => ⟨(hF t ht).1 hx, (hF t ht).2 (mem_image_of_mem ψ hx)⟩,
    h0, h1⟩

variable [CompleteSpace E] {m : ℕ} {σ : Fin m → ℝ × ℝ × ℝ → M}

/-- **One value at the two ends of a loose move.** A function of ribbon graphs that is unchanged
by loose moves off the axes of tubes and by passages takes one value at the two ends of a loose
move whose ends miss the axes. -/
theorem map_eq_of_isLooseMove (hW : IsOpen W) (hU : IsOpen (W \ A))
    (hσ : ∀ j, IsSpaceChart o (σ j) univ)
    (hdisj : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hA : A = ⋃ j, range fun z : ℝ => σ j (0, 0, z))
    (hf : ∀ T T', IsLooseMove (W \ A) T T' → f T = f T')
    (hpass : ∀ T T', IsPassage W A T T' → f T = f T') {T T' : InManifold C o}
    (h : IsLooseMove W T T') (hT : T.support ⊆ W \ A) (hT' : T'.support ⊆ W \ A) :
    f T = f T' := by
  obtain ⟨ψ, N, F₀, hψ, hWN, hF₀, h0, h1⟩ := exists_chart_of_isLooseMove hW h
  obtain ⟨F, T₀, T₁, hF, hT₀, hT₁, hm₀, hm₁, hpl, htr, hlevel⟩ :=
    exists_generalFamily hψ hWN hU (fun j => contMDiff_axis (hσ j)) hA.subset F₀ hF₀ h0 h1 hT hT'
  choose G hG using fun t : Icc (0 : ℝ) 1 => exists_looseGraph hψ (F.isLoose t t.2) (hF t t.2)
  set P : Icc (0 : ℝ) 1 → Prop := fun t => ∀ x ∈ shapePoints (F.shapeAt t), ψ x ∉ A with hP
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hend : ∀ {t : Icc (0 : ℝ) 1} {S : InManifold C o},
      S.figure = Figure.image I ψ (shapeFigure (F.shapeAt t)) → S.support ⊆ W \ A → P t :=
    fun {t S} hS hS' x hx => (hS' (support_of_figure_eq hS ▸ mem_image_of_mem ψ hx)).2
  have hP₀ : P ⟨0, hz⟩ := hend hT₀ hm₀.support_subset.2
  have hP₁ : P ⟨1, ho⟩ := hend hT₁ hm₁.support_subset.2
  have hfin : {t | ¬ P t}.Finite := by
    refine Finite.subset (((finite_iUnion fun r => (finite_axis_crossings hψ hWN hU hσ hdisj hA F
      hF htr r).image Prod.fst).preimage Subtype.val_injective.injOn)) fun t ht => ?_
    simp only [P, mem_ofPred_eq, not_forall, not_not] at ht
    obtain ⟨x, hx, hxA⟩ := ht
    rcases hx with hx | hx
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, rfl⟩ := hr
      exact mem_iUnion.2 ⟨r, ((t : ℝ), s), ⟨⟨t.2, hs⟩, hxA⟩, rfl⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      obtain ⟨q, hq, rfl⟩ := hc
      exact absurd hxA (hpl t t.2 c q hq)
  have hseg : ∀ a b : Icc (0 : ℝ) 1,
      (∀ t ∈ uIcc (a : ℝ) b, ∀ x ∈ shapePoints (F.shapeAt t), ψ x ∉ A) → f (G a) = f (G b) :=
    fun a b hoff => hf _ _ (isLooseMove_segment hψ hWN F hF a.2 b.2 hoff (hG a) (hG b))
  have key : f (G ⟨0, hz⟩) = f (G ⟨1, ho⟩) := by
    refine eq_of_locally_constant hfin (fun t => f (G t)) (fun t₀ => ?_) hP₀ hP₁
    obtain ⟨ρ, hρ, hgap⟩ := exists_crossing_gap hψ hWN hU hσ hdisj hA F hF hpl htr (t₀ : ℝ)
    have hnear : ∀ d : ℝ, 0 < d → {a : Icc (0 : ℝ) 1 | |(a : ℝ) - t₀| < d} ∈ 𝓝 t₀ := fun d hd =>
      (isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const).mem_nhds
        (by simpa using hd)
    by_cases hoff : P t₀
    · refine ⟨_, hnear ρ hρ, fun a ha b hb _ _ => hseg a b fun t ht => ?_⟩
      have ha' := abs_lt.1 (show |(a : ℝ) - t₀| < ρ from ha)
      have hb' := abs_lt.1 (show |(b : ℝ) - t₀| < ρ from hb)
      have ht' : |t - t₀| ≤ ρ := by
        rcases mem_uIcc.1 ht with ht | ht <;> exact abs_le.2 ⟨by linarith, by linarith⟩
      rcases eq_or_ne t (t₀ : ℝ) with rfl | hne
      exacts [hoff, hgap t (uIcc_subset_Icc a.2 b.2 ht) ht' hne]
    have ht₀ : (t₀ : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨t₀.2.1.lt_of_ne fun e => hoff ((Subtype.ext e.symm : t₀ = ⟨0, hz⟩).symm ▸ hP₀),
        t₀.2.2.lt_of_ne fun e => hoff ((Subtype.ext e : t₀ = ⟨1, ho⟩).symm ▸ hP₁)⟩
    obtain ⟨δ, hδ, hev⟩ :=
      map_eq_of_event hψ hWN hU hσ hdisj hA F hF hpl htr hlevel hf hpass ht₀
    obtain ⟨d, hd, hdρ, hdδ, hd0, hd1⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ ρ ∧ d ≤ δ ∧ d ≤ t₀ ∧
        (t₀ : ℝ) + d ≤ 1 := by
      refine ⟨min (min ρ δ) (min t₀ (1 - t₀)), lt_min (lt_min hρ hδ)
        (lt_min ht₀.1 (sub_pos.2 ht₀.2)), (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
      linarith [(min_le_right (min ρ δ) (min (t₀ : ℝ) (1 - t₀))).trans (min_le_right _ _)]
    set l : Icc (0 : ℝ) 1 := ⟨t₀ - d, by linarith, by linarith [ht₀.2]⟩ with hl
    set r : Icc (0 : ℝ) 1 := ⟨t₀ + d, by linarith [ht₀.1], hd1⟩ with hr
    have hlr : f (G l) = f (G r) := hev d ⟨hd, hdδ⟩ _ _ (hG l) (hG r)
    refine ⟨_, hnear d hd, fun a ha b hb hPa hPb => ?_⟩
    suffices hside : ∀ c : Icc (0 : ℝ) 1, |(c : ℝ) - t₀| < d → P c → f (G c) = f (G l) from
      (hside a ha hPa).trans (hside b hb hPb).symm
    intro c hc hPc
    obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
    rcases lt_trichotomy (c : ℝ) t₀ with hlt | heq | hgt
    · refine hseg c l fun t ht => hgap t (uIcc_subset_Icc c.2 l.2 ht) ?_ ?_
      · rcases mem_uIcc.1 ht with ht | ht <;> simp only [hl] at ht <;>
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rcases mem_uIcc.1 ht with ht | ht <;> simp only [hl] at ht <;> intro e <;> linarith
    · exact absurd (Subtype.ext heq ▸ hPc) hoff
    · refine (hseg c r fun t ht => hgap t (uIcc_subset_Icc c.2 r.2 ht) ?_ ?_).trans hlr.symm
      · rcases mem_uIcc.1 ht with ht | ht <;> simp only [hr] at ht <;>
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rcases mem_uIcc.1 ht with ht | ht <;> simp only [hr] at ht <;> intro e <;> linarith
  have e₀ : G ⟨0, hz⟩ = T₀ := InManifold.ext_figure ((hG _).trans hT₀.symm)
  have e₁ : G ⟨1, ho⟩ = T₁ := InManifold.ext_figure ((hG _).trans hT₁.symm)
  rw [e₀, e₁] at key
  rw [hf T T₀ hm₀, key, ← hf T' T₁ hm₁]

/-- **One value at the two ends of a loose move, across points.** -/
theorem map_eq_of_isLooseMove_points (hW : IsOpen W) (hA : A.Finite) (hU : IsOpen (W \ A))
    (hf : ∀ T T', IsLooseMove (W \ A) T T' → f T = f T') {T T' : InManifold C o}
    (h : IsLooseMove W T T') (hT : T.support ⊆ W \ A) (hT' : T'.support ⊆ W \ A) :
    f T = f T' := by
  obtain ⟨ψ, N, F₀, hψ, hWN, hF₀, h0, h1⟩ := exists_chart_of_isLooseMove hW h
  obtain ⟨n, p, rfl⟩ := hA.fin_embedding
  obtain ⟨F, T₀, T₁, hF, hT₀, hT₁, hm₀, hm₁, hpl, htr, -⟩ :=
    exists_generalFamily hψ hWN hU (γ := fun j _ => p j) (fun _ => contMDiff_const)
      (fun x ⟨j, hj⟩ => mem_iUnion.2 ⟨j, 0, hj⟩) F₀ hF₀ h0 h1 hT hT'
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ x ∈ shapePoints (F.shapeAt t), ψ x ∉ range p := by
    intro t ht x hx hxA
    rw [uIcc_of_le zero_le_one] at ht
    rcases hx with hx | hx
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, rfl⟩ := hr
      obtain ⟨j, hj⟩ := hxA
      have h2 := (htr r t ht s hs j 0 hj).ne_zero 2
      simp [Function.comp_def] at h2
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      obtain ⟨q, hq, rfl⟩ := hc
      exact hpl t ht c q hq hxA
  rw [hf T T₀ hm₀, hf T₀ T₁ (isLooseMove_segment hψ hWN F hF (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hoff hT₀ hT₁), ← hf T' T₁ hm₁]

section Relations

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} [AddCommGroup X] [Module k X]
  [FiniteDimensional ℝ E] [T2Space M]

/-- **Extension of an invariant across axes.** An invariant off the axes of finitely many
disjoint tubes that is unchanged by passages extends to an invariant on the whole open set. -/
theorem exists_isRegionInvariant_extension (hW : IsOpen W) (hU : IsOpen (W \ A))
    (hσ : ∀ j, IsSpaceChart o (σ j) univ)
    (hdisj : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hA : A = ⋃ j, range fun z : ℝ => σ j (0, 0, z)) (hf : IsRegionInvariant k θ (W \ A) f)
    (hpass : ∀ T T', IsPassage W A T T' → f T = f T') :
    ∃ F : InManifold C o → X, IsRegionInvariant k θ W F ∧
      ∀ T, T.support ⊆ W \ A → F T = f T := by
  obtain ⟨F, hmove, hagree⟩ := exists_extension hW hU (fun j => contMDiff_axis (hσ j)) hA.subset
    fun T T' h => map_eq_of_isLooseMove hW hU hσ hdisj hA hf.map_move hpass h
  exact ⟨F, isRegionInvariant_of_agree hW hU (fun j => contMDiff_axis (hσ j)) hA.subset hf hmove
    hagree, hagree⟩

/-- **Extension of an invariant across points.** An invariant off finitely many points of an open
set extends to an invariant on the whole set. -/
theorem exists_isRegionInvariant_extension_points (hW : IsOpen W) (hA : A.Finite)
    (hf : IsRegionInvariant k θ (W \ A) f) :
    ∃ F : InManifold C o → X, IsRegionInvariant k θ W F ∧
      ∀ T, T.support ⊆ W \ A → F T = f T := by
  have hU : IsOpen (W \ A) := hW.sdiff hA.isClosed
  obtain ⟨n, p, hp⟩ := hA.fin_embedding
  have hsub : A ⊆ ⋃ j, range fun _ : ℝ => p j := hp ▸ fun x ⟨j, hj⟩ => mem_iUnion.2 ⟨j, 0, hj⟩
  obtain ⟨F, hmove, hagree⟩ := exists_extension hW hU (fun _ => contMDiff_const) hsub
    fun T T' h => map_eq_of_isLooseMove_points hW hA hU hf.map_move h
  exact ⟨F, isRegionInvariant_of_agree hW hU (fun _ => contMDiff_const) hsub hf hmove hagree,
    hagree⟩

end Relations

end LatticeConjectures.Removal
