/-
The maps of selected triangles at a second basepoint that the outgoing pair alone tells apart.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Ontoness
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Potentials
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts

/-!
# Selected triangles at a second basepoint

Let two points lie in one region of the first and of the second pair of three families, and let
the periodic domains of the third pair that vanish at one vanish at the other, as for a rational
homology sphere.  If selected triangles, any two of which differ by discs, are a chain map onto
on `HF^∞` at the first point, they are one at the second.  So a member of the sorted triangle maps
at one basepoint of the annulus gives one at every other (Ozsváth and Szabó, Lemma 2.19).

## Main results

* `FloerTheory.NegativeDefinite.count_eq_rebaseCoeff`: the discs at the second point.
* `FloerTheory.NegativeDefinite.onto_comm_comp_equiv`: renamed generators.
* `FloerTheory.NegativeDefinite.onto_comm_at_second_basepoint`: the maps at the second point.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.FlavourLevels
  FloerAnalysis.Degeneration FloerAnalysis.MinusTriangle FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

section Reindex

variable {R : Type*} [CommRing R] {G G' G₁ G₁' : Type*} [Finite G] [Finite G'] (σ : G₁ ≃ G)
  (σ' : G₁' ≃ G')

omit [Finite G] in
/-- The map of renamed coefficients is the renamed map. -/
theorem levelMap_comp_equiv {f : G → G' → ℤ → R} (hf : ∀ x y, {n | f x y n ≠ 0}.Finite)
    (v : G₁ × Flavour.infinity.levels →₀ R) :
    Finsupp.domLCongr (R := R) (σ'.prodCongr (Equiv.refl _))
        (levelMap (fun x y => f (σ x) (σ' y)) Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels
        (Finsupp.domLCongr (R := R) (σ.prodCongr (Equiv.refl _)) v) := by
  have : Finite G₁' := Finite.of_equiv _ σ'.symm
  have hs := isSummable_of_finite hf Flavour.infinity.levels
  have hs' := isSummable_of_finite (c := fun x y => f (σ x) (σ' y)) (fun x y => hf (σ x) (σ' y))
    Flavour.infinity.levels
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [Finsupp.domLCongr_single, show Finsupp.domLCongr (R := R) (σ'.prodCongr (Equiv.refl _))
        (levelMap (fun x y => f (σ x) (σ' y)) Flavour.infinity.levels (Finsupp.single (x, i) r))
          (y, j) = levelMap (fun x y => f (σ x) (σ' y)) Flavour.infinity.levels
            (Finsupp.single (x, i) r) (σ'.symm y, j) from rfl,
      levelMap_single_apply hs']
    change _ = levelMap f _ (Finsupp.single (σ x, i) r) (y, j)
    rw [levelMap_single_apply hs, σ'.apply_symm_apply]

variable {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}
  (hc : ∀ x y, {n | c x y n ≠ 0}.Finite) (hc' : ∀ x y, {n | c' x y n ≠ 0}.Finite)
  (hf : ∀ x y, {n | f x y n ≠ 0}.Finite)

include hc hc' hf

/-- **A chain map onto on `HF^∞` stays one on renamed generators.** -/
theorem onto_comm_comp_equiv
    (hcomm : ∀ v, levelDifferential c' Flavour.infinity.levels
        (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v))
    (honto : ∀ v', levelDifferential c' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
        levelMap f Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels)) :
    (∀ v, levelDifferential (fun x y => c' (σ' x) (σ' y)) Flavour.infinity.levels
        (levelMap (fun x y => f (σ x) (σ' y)) Flavour.infinity.levels v) =
      levelMap (fun x y => f (σ x) (σ' y)) Flavour.infinity.levels
        (levelDifferential (fun x y => c (σ x) (σ y)) Flavour.infinity.levels v)) ∧
    ∀ v', levelDifferential (fun x y => c' (σ' x) (σ' y)) Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (fun x y => c (σ x) (σ y)) Flavour.infinity.levels v = 0 ∧
        levelMap (fun x y => f (σ x) (σ' y)) Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential (fun x y => c' (σ' x) (σ' y))
            Flavour.infinity.levels) := by
  set E := Finsupp.domLCongr (R := R) (M := R)
    (σ.prodCongr (Equiv.refl Flavour.infinity.levels))
  set E' := Finsupp.domLCongr (R := R) (M := R)
    (σ'.prodCongr (Equiv.refl Flavour.infinity.levels))
  have ec : ∀ v, E (levelDifferential (fun x y => c (σ x) (σ y)) Flavour.infinity.levels v) =
      levelDifferential c Flavour.infinity.levels (E v) := levelMap_comp_equiv σ σ hc
  have ec' : ∀ v, E' (levelDifferential (fun x y => c' (σ' x) (σ' y)) Flavour.infinity.levels v) =
      levelDifferential c' Flavour.infinity.levels (E' v) := levelMap_comp_equiv σ' σ' hc'
  have ef : ∀ v, E' (levelMap (fun x y => f (σ x) (σ' y)) Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (E v) := levelMap_comp_equiv σ σ' hf
  refine ⟨fun v => E'.injective ?_, fun v' hv' => ?_⟩
  · rw [ec', ef, ef, ec, hcomm]
  obtain ⟨v, hv, w, hw⟩ := honto (E' v') (by rw [← ec', hv', map_zero])
  refine ⟨E.symm v, E.injective (by rw [ec, E.apply_symm_apply, hv, map_zero]), E'.symm w,
    E'.injective ?_⟩
  rw [ec', E'.apply_symm_apply, hw, map_sub, ef, E.apply_symm_apply]

end Reindex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {p p' : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A count of discs that are not negative is their number at every multiplicity. -/
theorem count_eq_natCard_of_nonneg (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) (hp : p ∈ offCurves (range ∘ α) (range ∘ β))
    (hfin : ∀ x y n, Finite (DiscLevels.LevelDisc α β p Jab x y n))
    (hpos : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n → 0 ≤ n) (x y : Gen α β) (n : ℤ) :
    DiscLevels.count α β p Jab x y n =
      (Nat.card (DiscLevels.LevelDisc α β p Jab x y n) : ZMod 2) := by
  rcases lt_or_ge n 0 with hn | hn
  · have : IsEmpty (DiscLevels.LevelDisc α β p Jab x y n) :=
      ⟨fun t => hn.not_ge (hpos x y t.1 n t.2)⟩
    rw [DiscLevels.count_of_neg x y hn, Nat.card_of_isEmpty, Nat.cast_zero]
  · exact DiscLevels.levelCount_eq_natCard hα hβ hαβ hp hn (hfin x y n)

/-- **The counts of discs at the second point are those at the first renumbered.** -/
theorem count_eq_rebaseCoeff (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    (hp : p ∈ offCurves (range ∘ α) (range ∘ β)) (hp' : p' ∈ offCurves (range ∘ α) (range ∘ β))
    (hfin : ∀ x y n, Finite (DiscLevels.LevelDisc α β p Jab x y n))
    (hpos : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n → 0 ≤ n)
    (hfin' : ∀ x y n, Finite (DiscLevels.LevelDisc α β p' Jab x y n))
    (hpos' : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) p' t.1.1 n → 0 ≤ n)
    {G : Set (SymmetricProductSpace S d)} {f : SymmetricProductSpace S d → ℤ}
    (hf : IsPotential (range ∘ α) (range ∘ β) p p' G f) {x y : Gen α β} (hx : x.1 ∈ G)
    (hy : y.1 ∈ G) (n : ℤ) :
    DiscLevels.count α β p' Jab x y n =
      rebaseCoeff (fun z : Gen α β => f z.1) (fun z => f z.1) (DiscLevels.count α β p Jab)
        x y n := by
  rw [rebaseCoeff, count_eq_natCard_of_nonneg hα hβ hαβ hp' hfin' hpos',
    count_eq_natCard_of_nonneg hα hβ hαβ hp hfin hpos]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_))
  obtain ⟨m, hm, hmu⟩ := existsUnique_mult t.1.1 hp
  obtain ⟨m', hm', hmu'⟩ := existsUnique_mult t.1.1 hp'
  have e := hf _ hx _ hy t.1.1 m m' hm hm'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rwa [show n + f y.1 - f x.1 = m by have := hmu' n h; omega]
  · rwa [show n = m' by have := hmu _ h; omega]

/-- **A chain map of selected triangles onto on `HF^∞` at the first point is one at the second**,
when only the third pair tells the points apart. -/
theorem onto_comm_at_second_basepoint (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hαγ : Crosses α γ)
    (h : LevelEnds α β γ p Jab Jbc Jac K) (h' : LevelEnds α β γ p' Jab Jbc Jac K)
    (hab : p' ∈ connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) p)
    (hbc : p' ∈ connectedComponentIn (offCurves (range ∘ β) (range ∘ γ)) p)
    (hac : ∀ P : S → ℤ, Manifold3.IsPeriodicDomain univ (curveUnion (range ∘ α))
      (curveUnion (range ∘ γ)) {p} P → P p' = 0)
    {θ : SymmetricProductSpace S d}
    {Sel : ∀ x v, TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      x θ v → Prop}
    {G G' : Type*} [Finite G] [Finite G'] (e : G → Gen α β) (e' : G' → Gen α γ)
    (hjoin : ∀ y y' : G', Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ))
      (e' y).1 (e' y').1))
    (hrel : ∀ x₀ y₀ x y ψ₀ ψ, Sel (e x₀).1 (e' y₀).1 ψ₀ → Sel (e x).1 (e' y).1 ψ →
      DifferByDiscs (range ∘ α) (range ∘ β) (range ∘ γ) p p' ψ₀ ψ)
    (fc : ∀ x y, {n | DiscLevels.count α β p Jab (e x) (e y) n ≠ 0}.Finite)
    (fc' : ∀ x y, {n | DiscLevels.count α γ p Jac (e' x) (e' y) n ≠ 0}.Finite)
    (ff : ∀ x y, {n | selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p Sel K
      (e x).1 (e' y).1 n ≠ 0}.Finite)
    (hcomm : ∀ v, levelDifferential (fun x y => DiscLevels.count α γ p Jac (e' x) (e' y))
        Flavour.infinity.levels (levelMap (fun x y => selectedLevelCount (range ∘ α) (range ∘ β)
          (range ∘ γ) p Sel K (e x).1 (e' y).1) Flavour.infinity.levels v) =
      levelMap (fun x y => selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p Sel K
          (e x).1 (e' y).1) Flavour.infinity.levels
        (levelDifferential (fun x y => DiscLevels.count α β p Jab (e x) (e y))
          Flavour.infinity.levels v))
    (honto : ∀ v', levelDifferential (fun x y => DiscLevels.count α γ p Jac (e' x) (e' y))
        Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (fun x y => DiscLevels.count α β p Jab (e x) (e y))
          Flavour.infinity.levels v = 0 ∧
        levelMap (fun x y => selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p Sel K
            (e x).1 (e' y).1) Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential
            (fun x y => DiscLevels.count α γ p Jac (e' x) (e' y)) Flavour.infinity.levels))
    {G₁ G₁' : Type*} (σ : G₁ ≃ G) (σ' : G₁' ≃ G') {c₁ : G₁ → G₁ → ℤ → ZMod 2}
    {c₁' : G₁' → G₁' → ℤ → ZMod 2} {f₁ : G₁ → G₁' → ℤ → ZMod 2}
    (ec : ∀ x y n, c₁ x y n = DiscLevels.count α β p' Jab (e (σ x)) (e (σ y)) n)
    (ec' : ∀ x y n, c₁' x y n = DiscLevels.count α γ p' Jac (e' (σ' x)) (e' (σ' y)) n)
    (ef : ∀ x y n, f₁ x y n = selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p' Sel K
      (e (σ x)).1 (e' (σ' y)).1 n) :
    (∀ v, levelDifferential c₁' Flavour.infinity.levels (levelMap f₁ Flavour.infinity.levels v) =
      levelMap f₁ Flavour.infinity.levels (levelDifferential c₁ Flavour.infinity.levels v)) ∧
    ∀ v', levelDifferential c₁' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c₁ Flavour.infinity.levels v = 0 ∧
        levelMap f₁ Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c₁' Flavour.infinity.levels) := by
  classical
  have hca : ∀ k, IsClosed ((range ∘ α) k) := fun k => (isCompact_range (hα.continuous k)).isClosed
  have hcb : ∀ k, IsClosed ((range ∘ β) k) := fun k => (isCompact_range (hβ.continuous k)).isClosed
  have hcc : ∀ k, IsClosed ((range ∘ γ) k) := fun k => (isCompact_range (hγ.continuous k)).isClosed
  have hac₀ : p ∈ offCurves (range ∘ α) (range ∘ γ) := by
    simp [offCurves, curveUnion, fun k => (h.off k).1, fun k => (h.off k).2.2]
  have hac₁ : p' ∈ offCurves (range ∘ α) (range ∘ γ) := by
    simp [offCurves, curveUnion, fun k => (h'.off k).1, fun k => (h'.off k).2.2]
  -- the potential of the third pair
  set H := range fun y => (e' y).1 with hH
  obtain ⟨g₀, hg₀⟩ : ∃ g, IsPotential (range ∘ α) (range ∘ γ) p p' H g := by
    rcases isEmpty_or_nonempty G' with hG | ⟨⟨y₀⟩⟩
    · exact ⟨0, fun x hx => (IsEmpty.false hx.choose).elim⟩
    · exact exists_isPotential hac₀ hac₁ (range_subset_iff.2 fun y => (e' y).2) (e' y₀).2
        (hasBalancedLoops_of_periodic hca hcc hac₀ hac₁ hac _)
        (forall_mem_range.2 fun y => hjoin y₀ y)
  have hf := isPotential_zero_of_mem_connectedComponentIn hca hcb hab (range fun x => (e x).1)
  obtain ⟨g, hg, hfg⟩ := exists_isTrianglePotential (Sel := Sel) (fun k => (h.off k).1)
    (fun k => (h.off k).2.1) (fun k => (h.off k).2.2) (fun k => (h'.off k).1)
    (fun k => (h'.off k).2.1) (fun k => (h'.off k).2.2) hf hg₀
    (hasBalancedLoops_of_mem_connectedComponentIn hcb hcc hbc θ)
    (forall_mem_range.2 fun x₀ => forall_mem_range.2 fun y₀ => forall_mem_range.2 fun x =>
      forall_mem_range.2 fun y ψ₀ ψ h₀ h₁ => hrel x₀ y₀ x y ψ₀ ψ h₀ h₁)
  have hab₀ : p ∈ offCurves (range ∘ α) (range ∘ β) :=
    connectedComponentIn_nonempty_iff.1 ⟨p', hab⟩
  have hab₁ : p' ∈ offCurves (range ∘ α) (range ∘ β) := connectedComponentIn_subset _ _ hab
  -- at the second point the coefficients are those at the first renumbered
  obtain ⟨hcomm', honto'⟩ := onto_comm_of_rebased (fun _ : G => (0 : ℤ)) (fun y => g (e' y).1)
    fc fc' ff
    (c₁ := fun x y => DiscLevels.count α β p' Jab (e x) (e y))
    (c₁' := fun x y => DiscLevels.count α γ p' Jac (e' x) (e' y))
    (f₁ := fun x y => selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p' Sel K
      (e x).1 (e' y).1)
    (fun x y n => count_eq_rebaseCoeff hα hβ hαβ hab₀ hab₁ h.finite_ab h.nonneg_ab h'.finite_ab
      h'.nonneg_ab hf (mem_range_self x) (mem_range_self y) n)
    (fun x y n => count_eq_rebaseCoeff hα hγ hαγ hac₀ hac₁ h.finite_ac h.nonneg_ac h'.finite_ac
      h'.nonneg_ac hg (mem_range_self x) (mem_range_self y) n)
    (fun x y n => selectedLevelCount_eq_rebaseCoeff (fun k => (h.off k).1) (fun k => (h.off k).2.1)
      (fun k => (h.off k).2.2) (fun k => (h'.off k).1) (fun k => (h'.off k).2.1)
      (fun k => (h'.off k).2.2) hfg K (mem_range_self x) (mem_range_self y) n)
    hcomm honto
  obtain rfl : c₁ = fun x y => DiscLevels.count α β p' Jab (e (σ x)) (e (σ y)) :=
    funext fun x => funext fun y => funext (ec x y)
  obtain rfl : c₁' = fun x y => DiscLevels.count α γ p' Jac (e' (σ' x)) (e' (σ' y)) :=
    funext fun x => funext fun y => funext (ec' x y)
  obtain rfl : f₁ = fun x y => selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p' Sel K
      (e (σ x)).1 (e' (σ' y)).1 := funext fun x => funext fun y => funext (ef x y)
  refine onto_comm_comp_equiv σ σ' (c := fun x y => DiscLevels.count α β p' Jab (e x) (e y))
    (c' := fun x y => DiscLevels.count α γ p' Jac (e' x) (e' y))
    (f := fun x y => selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p' Sel K
      (e x).1 (e' y).1) (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) hcomm' honto'
  · refine (finite_rebaseCoeff (fun _ : G => (0 : ℤ)) (fun _ => 0) fc x y).subset fun n hn => ?_
    rwa [mem_ofPred_eq, count_eq_rebaseCoeff hα hβ hαβ hab₀ hab₁ h.finite_ab h.nonneg_ab
      h'.finite_ab h'.nonneg_ab hf (mem_range_self x) (mem_range_self y) n] at hn
  · refine (finite_rebaseCoeff (fun y => g (e' y).1) (fun y => g (e' y).1) fc' x y).subset
      fun n hn => ?_
    rwa [mem_ofPred_eq, count_eq_rebaseCoeff hα hγ hαγ hac₀ hac₁ h.finite_ac h.nonneg_ac
      h'.finite_ac h'.nonneg_ac hg (mem_range_self x) (mem_range_self y) n] at hn
  · refine (finite_rebaseCoeff (fun _ : G => (0 : ℤ)) (fun y => g (e' y).1) ff x y).subset
      fun n hn hz => hn ?_
    exact (selectedLevelCount_eq_rebaseCoeff (fun k => (h.off k).1)
      (fun k => (h.off k).2.1) (fun k => (h.off k).2.2) (fun k => (h'.off k).1)
      (fun k => (h'.off k).2.1) (fun k => (h'.off k).2.2) hfg K (mem_range_self x)
      (mem_range_self y) n).trans hz

end FloerTheory.NegativeDefinite

end
