/-
The hat homology of one class of a twisted surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.ClassTransport
import Canon.Lemmas.KnotFloer.SurgeryFormula.HatCount

/-!
# The hat homology in a twisted surgery triangle

The hat complex of the first generators of a twisted triangle has the homology of the cone of the
second map.  So the middle complex has no more hat homology than the two others together.  When all
counts keep a colour of the generators, this holds for the generators of each colour.

## Main definitions

* `KnotFloer.SurgeryFormula.hatRank`: the dimension of the hat homology of counts.

## Main results

* `KnotFloer.SurgeryFormula.hatRank_eq_finrank`: the part of multiplicity zero has it.
* `KnotFloer.SurgeryFormula.hatRank_count`: that of the counts of discs.
* `KnotFloer.SurgeryFormula.IsTwistedTriangle.hatRank_le`: the bound.
* `KnotFloer.SurgeryFormula.IsTwistedTriangle.hatRank_le_of_keeps`: the bound for one colour.
-/

noncomputable section

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Surgery Module
open scoped Manifold Polynomial

namespace KnotFloer.SurgeryFormula

/-- *The hat rank* of counts: the dimension of their hat homology. -/
def hatRank {G : Type*} (c : G → G → ℤ → ZMod 2) : ℕ :=
  finrank (ZMod 2) (differentialHomology (Plus.hatMap c))

/-- The rank only depends on the counts of multiplicity zero. -/
theorem hatRank_congr_zero {G : Type*} {c c' : G → G → ℤ → ZMod 2} (h : ∀ x y, c x y 0 = c' x y 0) :
    hatRank c = hatRank c' := by
  have e : levelMap c Flavour.hat.levels = levelMap c' Flavour.hat.levels :=
    levelMap_congr (D := {0}) (sub_mem_of_hat rfl) fun x y n (hn : n = 0) => hn ▸ h x y
  rw [hatRank, hatRank, Plus.hatMap, Plus.hatMap, e]

/-- **The hat rank is the dimension of the homology** of the part of multiplicity zero. -/
theorem hatRank_eq_finrank {G K : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (e : G ≃ K) {δ : (K →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2)}
    (hδ : ∀ x y, δ (Finsupp.single (e x) 1) (e y) = c x y 0) :
    hatRank c = finrank (ZMod 2) (differentialHomology δ) :=
  (homologyEquivOfEquiv (Finsupp.domLCongr e) (Finsupp.lhom_ext' fun x => LinearMap.ext_ring
    (Finsupp.ext fun y => by
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [Plus.hatMap_single hc, hδ]))).finrank_eq

/-- **The hat rank along a bijection** of the generators that keeps the counts of multiplicity
zero. -/
theorem hatRank_of_equiv {G G' : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (e : G ≃ G') (h : ∀ x y, c' (e x) (e y) 0 = c x y 0) :
    hatRank c = hatRank c' :=
  have : Finite G' := Finite.of_equiv G e
  hatRank_eq_finrank hc e fun x y => (Plus.hatMap_single hc' _ _).trans (h x y)

/-- **The hat rank of the counts of discs** is the dimension of the hat Floer homology. -/
theorem hatRank_count {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} (a b : Fin d → Circle → S) (p : S) {w : Fin k → S}
    (hw : Set.range w = {p})
    [Finite (Degeneration.Gen a b)] (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    hatRank (DiscLevels.count a b p J) =
      finrank (ZMod 2) (hatFloerHomology (Set.range ∘ a) (Set.range ∘ b) w J) := by
  have : Finite ↥(torus.model (SymmetricProductSpace.mk : (Fin d → S) → _) (Set.range ∘ a) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ b)) := ‹Finite (Degeneration.Gen a b)›
  rw [HatDifferential.hatFloerHomology_eq]
  refine hatRank_eq_finrank (fun x y n => DiscLevels.count_of_neg x y) (Equiv.refl _) fun x y => ?_
  refine (HatDifferential.single_apply x y).trans ((HatDifferential.diskCount_congr fun φ _ =>
    and_congr_right fun _ => ⟨fun h => ?_, fun h i => ?_⟩).trans (if_neg (lt_irrefl 0)).symm)
  · obtain ⟨i, rfl⟩ := hw.ge rfl
    exact h i
  · rwa [show w i = p from hw.le ⟨i, rfl⟩]

/-- The hat homology of counts as a space over the field with two elements. -/
private def HatSpace {G : Type*} (c : G → G → ℤ → ZMod 2) : Type _ :=
  levelHomology c Flavour.hat.levels

section Instances

variable {G : Type*} (c : G → G → ℤ → ZMod 2)

private instance : AddCommGroup (HatSpace c) :=
  inferInstanceAs (AddCommGroup (levelHomology c Flavour.hat.levels))

private instance : Module (ZMod 2)[X] (HatSpace c) :=
  inferInstanceAs (Module (ZMod 2)[X] (levelHomology c Flavour.hat.levels))

private instance : Module (ZMod 2) (HatSpace c) :=
  Module.compHom (HatSpace c) (algebraMap (ZMod 2) (ZMod 2)[X])

private instance : IsScalarTower (ZMod 2) (ZMod 2)[X] (HatSpace c) :=
  .of_algebraMap_smul fun _ _ => rfl

variable {c}

/-- The space is the homology of the part of multiplicity zero. -/
private theorem nonempty_hatSpace_equiv [Finite G] (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Nonempty (differentialHomology (Plus.hatMap c) ≃ₗ[ZMod 2] HatSpace c) := by
  have h : Commute (lowerLevel (ZMod 2) G Flavour.hat.levels)
      (levelDifferential c Flavour.hat.levels) := by
    refine LinearMap.ext fun v => ?_
    change lowerLevel (ZMod 2) G Flavour.hat.levels (levelMap c Flavour.hat.levels v) =
      levelMap c Flavour.hat.levels (lowerLevel (ZMod 2) G Flavour.hat.levels v)
    exact lowerLevel_levelMap Flavour.hat (isSummable_hat_plus hc).1 hc v
  let f : LinearMap.ker (levelDifferential c Flavour.hat.levels) →ₗ[ZMod 2] HatSpace c :=
    AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk'
      (fun v => (PolynomialHomology.cycleClass h v.1 v.2 : HatSpace c)) fun _ _ => rfl)
  have hf : Function.Surjective f := fun a => by
    obtain ⟨v, hv, e⟩ := PolynomialHomology.exists_cycleClass_eq h a
    exact ⟨⟨v, hv⟩, e⟩
  have hker : LinearMap.ker f = (LinearMap.range (levelDifferential c Flavour.hat.levels)).comap
      (LinearMap.ker (levelDifferential c Flavour.hat.levels)).subtype :=
    Submodule.ext fun v => PolynomialHomology.cycleClass_eq_zero h (hv := v.2)
  exact ⟨(homologyEquivOfEquiv (Plus.hatEquiv G) (LinearMap.ext fun v =>
    (Plus.hatMap_hatEquiv c v).symm)).symm.trans ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (f.quotKerEquivOfSurjective hf))⟩

end Instances

/-- Counts whose composite vanishes at the multiplicity zero have composite zero on the hat
levels. -/
private theorem levelMap_hat_comp {X Y Z : Type*} [Finite Y] [Finite Z] {D : Set ℤ}
    (h0 : (0 : ℤ) ∈ D) {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    (ha : ∀ x y n, n < 0 → a x y n = 0) (hb : ∀ x y n, n < 0 → b x y n = 0)
    {c : X → Z → ℤ → ZMod 2} (h : ∀ x y n, n ∈ D → convolve a b x y n = c x y n) :
    levelMap b Flavour.hat.levels ∘ₗ levelMap a Flavour.hat.levels =
      levelMap c Flavour.hat.levels := by
  have := ordConnected_levels Flavour.hat
  have hL : BddBelow Flavour.hat.levels := bddBelow_singleton (a := (0 : ℤ))
  rw [levelMap_comp_of_bddBelow hL ha hb, levelMap_congr (sub_mem_of_hat h0) h]

/-- No counts give the zero map. -/
private theorem levelMap_zero {X Y : Type*} (L : Set ℤ) :
    levelMap (0 : X → Y → ℤ → ZMod 2) L = 0 :=
  LinearMap.ext fun u => by simp [levelMap, Finsupp.linearCombination_apply]

variable {G₁ G₂ Q : Type*} {D : Set ℤ} {g : G₁ ⊕ Q ≃ G₂} {c₁ : G₁ → G₁ → ℤ → ZMod 2}
  {c₂ : G₂ → G₂ → ℤ → ZMod 2} {cQ : Q → Q → ℤ → ZMod 2} {f₁ : G₁ → G₂ → ℤ → ZMod 2}
  {f₂ : G₂ → Q → ℤ → ZMod 2} {H : G₁ → Q → ℤ → ZMod 2} {P : Type*} [LinearOrder P] {A : G₂ → P}
  [Finite G₁] [Finite G₂] [Finite Q]

/-- **The hat homology in a twisted triangle**: the middle complex has at most as much as the two
others together. -/
theorem IsTwistedTriangle.hatRank_le (h : IsTwistedTriangle D g c₁ c₂ cQ f₁ f₂ H A)
    (h0 : (0 : ℤ) ∈ D) : hatRank c₂ ≤ hatRank c₁ + hatRank cQ := by
  have := ordConnected_levels Flavour.hat
  have hL : BddBelow Flavour.hat.levels := bddBelow_singleton (a := (0 : ℤ))
  obtain ⟨e⟩ := h.nonempty_linearEquiv hL (sub_mem_of_hat h0)
  obtain ⟨i, p, k, -, hpk, -⟩ := exists_exact_cone Flavour.hat h.neg₂ h.negQ h.neg_second
    (isSummable_hat_plus h.neg₂).1 (isSummable_hat_plus h.negQ).1
    (isSummable_hat_plus h.neg_second).1
    (fun v => LinearMap.congr_fun ((levelMap_hat_comp h0 h.neg₂ h.neg₂ (c := 0) h.sq₂).trans
      (levelMap_zero _)) v)
    (fun v => LinearMap.congr_fun ((levelMap_hat_comp h0 h.negQ h.negQ (c := 0) h.sqQ).trans
      (levelMap_zero _)) v)
    (fun v => LinearMap.congr_fun ((levelMap_hat_comp h0 h.neg_second h.negQ
      fun x y n hn => (h.comm_second x y n hn).symm).trans
      (levelMap_hat_comp h0 h.neg₂ h.neg_second fun _ _ _ _ => rfl).symm) v)
  let e₁ : HatSpace c₁ ≃ₗ[(ZMod 2)[X]] HatSpace (coneCoeff c₂ cQ f₂) := e
  let p₁ : HatSpace (coneCoeff c₂ cQ f₂) →ₗ[(ZMod 2)[X]] HatSpace c₂ := p
  let k₁ : HatSpace c₂ →ₗ[(ZMod 2)[X]] HatSpace cQ := k
  let p' := (p₁ ∘ₗ e₁.toLinearMap).restrictScalars (ZMod 2)
  let k' := k₁.restrictScalars (ZMod 2)
  have hker : LinearMap.ker k' = LinearMap.range p' :=
    Submodule.ext fun v => (hpk v).trans (e₁.surjective.exists (p := fun u => p₁ u = v))
  obtain ⟨i₁⟩ := nonempty_hatSpace_equiv h.neg₁
  obtain ⟨i₂⟩ := nonempty_hatSpace_equiv h.neg₂
  obtain ⟨iQ⟩ := nonempty_hatSpace_equiv h.negQ
  have := finite_differentialHomology (Plus.hatMap c₁)
  have := finite_differentialHomology (Plus.hatMap c₂)
  have := finite_differentialHomology (Plus.hatMap cQ)
  have := Module.Finite.equiv i₁
  have := Module.Finite.equiv i₂
  have := Module.Finite.equiv iQ
  have h₁ := k'.finrank_range_add_finrank_ker
  have h₂ := p'.finrank_range_le
  have h₃ := Submodule.finrank_le (LinearMap.range k')
  rw [hker] at h₁
  rw [hatRank, hatRank, hatRank, i₁.finrank_eq, i₂.finrank_eq, iQ.finrank_eq]
  omega

/-- Counts that keep a colour keep the generators of one colour together. -/
private theorem keepsClass_subtype {X Y K : Type*} {u : X → K} {v : Y → K} {t : K}
    {c : X → Y → ℤ → ZMod 2} (h : ∀ x y n, c x y n ≠ 0 → v y = u x) :
    KeepsClass (Subtype.val : {x // u x = t} → X) (Subtype.val : {y // v y = t} → Y) c :=
  fun x y n hn => ⟨⟨y, (h _ y n hn).trans x.2⟩, rfl⟩

/-- **The hat homology of one colour.**  The same for the generators of one colour, when all counts
of the triangle other than those of the homotopy keep the colour. -/
theorem IsTwistedTriangle.hatRank_le_of_keeps {K : Type*} {u₁ : G₁ → K} {u₂ : G₂ → K} {v : Q → K}
    (h : IsTwistedTriangle D g c₁ c₂ cQ f₁ f₂ H A) (h0 : (0 : ℤ) ∈ D)
    (hc₁ : ∀ x y j, c₁ x y j ≠ 0 → u₁ y = u₁ x) (hc₂ : ∀ x y j, c₂ x y j ≠ 0 → u₂ y = u₂ x)
    (hcQ : ∀ x y j, cQ x y j ≠ 0 → v y = v x) (hf₁ : ∀ x y j, f₁ x y j ≠ 0 → u₂ y = u₁ x)
    (hf₂ : ∀ x y j, f₂ x y j ≠ 0 → v y = u₂ x) (t : K) :
    hatRank (fun x y : {x // u₂ x = t} => c₂ x y) ≤
      hatRank (fun x y : {x // u₁ x = t} => c₁ x y) +
        hatRank (fun x y : {x // v x = t} => cQ x y) := by
  obtain ⟨H', h', hH⟩ := h.exists_keeps_null hc₁ hcQ hf₁ hf₂
  have hg₁ : ∀ x, u₂ (g (Sum.inl x)) = u₁ x := fun x =>
    hf₁ x _ 0 (by rw [h.lead_first]; exact one_ne_zero)
  have hgQ : ∀ q, u₂ (g (Sum.inr q)) = v q := fun q =>
    (hf₂ _ q 0 (by rw [h.lead_second]; exact one_ne_zero)).symm
  let g' : {x // u₁ x = t} ⊕ {q // v q = t} ≃ {y // u₂ y = t} :=
    Equiv.ofBijective (fun p => ⟨g (Sum.map Subtype.val Subtype.val p), by
      rcases p with x | q
      exacts [(hg₁ x.1).trans x.2, (hgQ q.1).trans q.2]⟩)
    ⟨fun p q h => (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)
      (g.injective (congrArg Subtype.val h)), fun y => by
        obtain ⟨x | q, hy⟩ := g.surjective y.1
        · exact ⟨Sum.inl ⟨x, (hg₁ x).symm.trans (hy ▸ y.2)⟩, Subtype.ext hy⟩
        · exact ⟨Sum.inr ⟨q, (hgQ q).symm.trans (hy ▸ y.2)⟩, Subtype.ext hy⟩⟩
  exact (h'.comap Subtype.val_injective Subtype.val_injective Subtype.val_injective g'
    (fun _ => rfl) (keepsClass_subtype hc₁) (keepsClass_subtype hc₂) (keepsClass_subtype hcQ)
    (keepsClass_subtype hf₁) (keepsClass_subtype hf₂) (keepsClass_subtype hH)).hatRank_le h0

end KnotFloer.SurgeryFormula

end
