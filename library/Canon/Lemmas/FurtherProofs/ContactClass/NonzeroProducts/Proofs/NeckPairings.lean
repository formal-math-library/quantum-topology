/-
Products on long necks, for counts without the basepoint.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.HatData
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.TurnedProducts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.FreeCurves
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinTriples

/-!
# Products on a long neck

Let a triple with one basepoint be stabilised in the region of the basepoint, with the circles of a
thin triple and a long neck.  The discs and triangles that avoid the basepoint are pairs, those of
low index are regular, and their counts are those of the triple: for every crossing of the torus for
the discs, and for the upper crossing of the thin circles for the triangles.  So the products on
which a cocycle does not vanish are the same.

## Main results

* `FurtherProofs.ContactClass.isLowHatRegular_neck`,
  `FurtherProofs.ContactClass.isHatRegularFamily_neck`: regular discs and triangles.
* `FurtherProofs.ContactClass.hatDifferential_neck_apply`,
  `FurtherProofs.ContactClass.triangleMap_neck_apply`: their counts.
* `FurtherProofs.ContactClass.isNonzeroPairing_neck_iff`,
  `FurtherProofs.ContactClass.hasNonzeroProduct_neck_iff`: the products.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace Metric
open FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles FurtherTheory.FloerNaturality
open FloerTheory.TorusTwist
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal NNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

section Algebra

variable {X Y Z X' Y' Z' : Type*}

/-- **Pairings of three complexes with copies.**  Let three complexes and a product have one copy of
a second such system, or several copies of its first complex, one of which has the second product
and the others the product zero.  Then the two systems have the same pairings that are not zero. -/
theorem exists_pairing_iff (e₁ : X ↪ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z')
    {d₁ : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2} {d₂ : (Y →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2}
    {d₃ : (Z →₀ ZMod 2) →ₗ[ZMod 2] Z →₀ ZMod 2}
    {t : (X →₀ ZMod 2) ⊗[ZMod 2] (Y →₀ ZMod 2) →ₗ[ZMod 2] Z →₀ ZMod 2}
    {d₁' : (X' →₀ ZMod 2) →ₗ[ZMod 2] X' →₀ ZMod 2} {d₂' : (Y' →₀ ZMod 2) →ₗ[ZMod 2] Y' →₀ ZMod 2}
    {d₃' : (Z' →₀ ZMod 2) →ₗ[ZMod 2] Z' →₀ ZMod 2}
    {t' : (X' →₀ ZMod 2) ⊗[ZMod 2] (Y' →₀ ZMod 2) →ₗ[ZMod 2] Z' →₀ ZMod 2}
    (h₁ : ∀ x y, d₁' (.single (e₁ x) 1) (e₁ y) = d₁ (.single x 1) y)
    (h₁' : ∀ x, ∀ y ∉ range e₁, d₁' (.single (e₁ x) 1) y = 0)
    (h₁'' : ∀ x ∉ range e₁, ∀ y, d₁' (.single x 1) (e₁ y) = 0)
    (h₂ : ∀ x y, d₂' (.single (e₂ x) 1) (e₂ y) = d₂ (.single x 1) y)
    (h₃ : ∀ x y, d₃' (.single (e₃ x) 1) (e₃ y) = d₃ (.single x 1) y)
    (ht : ∀ x y v, t' (.single (e₁ x) 1 ⊗ₜ .single (e₂ y) 1) (e₃ v) =
      t (.single x 1 ⊗ₜ .single y 1) v)
    (ht' : ∀ x ∉ range e₁, ∀ y v, t' (.single x 1 ⊗ₜ .single (e₂ y) 1) (e₃ v) = 0) (U : Set Z) :
    (∃ (x : X' →₀ ZMod 2) (z : Y' →₀ ZMod 2) (f : Z' → ZMod 2), d₁' x = 0 ∧ d₂' z = 0 ∧
        support f ⊆ e₃ '' U ∧ (∀ v, Finsupp.linearCombination (ZMod 2) f (d₃' v) = 0) ∧
        Finsupp.linearCombination (ZMod 2) f (t' (x ⊗ₜ z)) ≠ 0) ↔
      ∃ (x : X →₀ ZMod 2) (z : Y →₀ ZMod 2) (f : Z → ZMod 2), d₁ x = 0 ∧ d₂ z = 0 ∧
        support f ⊆ U ∧ (∀ v, Finsupp.linearCombination (ZMod 2) f (d₃ v) = 0) ∧
        Finsupp.linearCombination (ZMod 2) f (t (x ⊗ₜ z)) ≠ 0 := by
  let π := Finsupp.lcomapDomain (R := ZMod 2) (M := ZMod 2) e₁ e₁.injective
  let E₂ := Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) e₂
  let E₃ := Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) e₃
  have hπ : ∀ x, π (.single (e₁ x) 1) = .single x 1 := fun x => Finsupp.comapDomain_single ..
  have hπ' : ∀ x ∉ range e₁, π (.single x 1) = 0 := fun x hx => Finsupp.ext fun y =>
    Finsupp.single_eq_of_ne fun h => hx ⟨y, h⟩
  have c₁ : d₁' ∘ₗ Finsupp.lmapDomain _ _ e₁ = Finsupp.lmapDomain _ _ e₁ ∘ₗ d₁ := by
    ext x y
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    by_cases hy : y ∈ range e₁
    · obtain ⟨y, rfl⟩ := hy
      rw [Finsupp.mapDomain_apply e₁.injective, h₁]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hy, h₁' x y hy]
  have c₁' : π ∘ₗ d₁' = d₁ ∘ₗ π := by
    ext x y
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    by_cases hx : x ∈ range e₁
    · obtain ⟨x, rfl⟩ := hx
      rw [hπ]
      exact h₁ x y
    · rw [hπ' x hx, map_zero]
      exact h₁'' x hx y
  have c₂ : d₂' ∘ₗ E₂.toLinearMap = E₂.toLinearMap ∘ₗ d₂ := by
    ext x y
    obtain ⟨y, rfl⟩ := e₂.surjective y
    simp [E₂, h₂]
  have c₃ : d₃' ∘ₗ E₃.toLinearMap = E₃.toLinearMap ∘ₗ d₃ := by
    ext x y
    obtain ⟨y, rfl⟩ := e₃.surjective y
    simp [E₃, h₃]
  have ct : t' ∘ₗ TensorProduct.map .id E₂.toLinearMap =
      E₃.toLinearMap ∘ₗ t ∘ₗ TensorProduct.map π .id := by
    ext x y v
    obtain ⟨v, rfl⟩ := e₃.surjective v
    by_cases hx : x ∈ range e₁
    · obtain ⟨x, rfl⟩ := hx
      simp [E₂, E₃, hπ, ht]
    · simp [E₂, E₃, hπ' x hx, ht' x hx]
  have hE : ∀ (f : Z' → ZMod 2) v, Finsupp.linearCombination (ZMod 2) f (E₃ v) =
      Finsupp.linearCombination (ZMod 2) (f ∘ e₃) v := fun f v => by
    rw [← Finsupp.linearCombination_mapDomain]
    exact congrArg _ (Finsupp.equivMapDomain_eq_mapDomain e₃ v)
  constructor
  · rintro ⟨x, z, f, hx, hz, hf, hd, hne⟩
    refine ⟨π x, E₂.symm z, f ∘ e₃, ?_, ?_, fun v hv => ?_, fun v => ?_, ?_⟩
    · rw [← LinearMap.comp_apply, ← c₁', LinearMap.comp_apply, hx, map_zero]
    · have := LinearMap.congr_fun c₂ (E₂.symm z)
      simpa [hz] using this.symm
    · obtain ⟨w, hw, he⟩ := hf hv
      exact e₃.injective he ▸ hw
    · rw [← hE]
      exact (congrArg _ (LinearMap.congr_fun c₃ v).symm).trans (hd _)
    · rw [← hE]
      have := LinearMap.congr_fun ct (x ⊗ₜ E₂.symm z)
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
      rwa [← this]
  · rintro ⟨x, z, f, hx, hz, hf, hd, hne⟩
    refine ⟨x.mapDomain e₁, E₂ z, f ∘ e₃.symm, ?_, ?_, fun v hv => ?_, fun v => ?_, ?_⟩
    · exact (LinearMap.congr_fun c₁ x).trans (by simp [hx])
    · exact (LinearMap.congr_fun c₂ z).trans (by simp [hz])
    · exact ⟨e₃.symm v, hf hv, e₃.apply_symm_apply v⟩
    · obtain ⟨v, rfl⟩ := E₃.surjective v
      refine (congrArg _ (LinearMap.congr_fun c₃ v)).trans ((hE _ _).trans ?_)
      rw [comp_assoc, e₃.symm_comp_self, comp_id, hd]
    · have := LinearMap.congr_fun ct (x.mapDomain e₁ ⊗ₜ z)
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe] at this
      rw [this, hE, comp_assoc, e₃.symm_comp_self, comp_id]
      rwa [show π (x.mapDomain e₁) = x from Finsupp.comapDomain_mapDomain _ e₁.injective x]

end Algebra

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hT : T.IsThinTriple) (hk : D.k = 1)
  (hρ : ρ < 2 * T.radius)
  (hw : ∀ m, D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0))
include h hT hk hρ hw

/-- The low discs of the paths of a long neck that avoid the basepoint are regular. -/
theorem isLowHatRegular_neck {i j : Fin 3} (hij : i < j) :
    IsLowHatRegular ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne) (J' i j) := by
  intro x' y' φ' μ' hfree hμ' hle u' hu' hne
  obtain ⟨x, p, hp, hx⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem (i := i) (j := j) x'
  obtain ⟨y, q, hq, hy⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem (i := i) (j := j) y'
  let m : Fin D.k := Fin.cast hk.symm 0
  have hT' := fun i => (subset_iUnion (fun i => range (T.circle i)) i).trans hT.iUnion_subset
  obtain ⟨u, e, hue⟩ := h.exists_isPairDisc_of_mem (h.disc_mem_target hT' (hw m)
    (fun h' => disjoint_left.1 S.disjoint h' (Or.inr ⟨m, rfl⟩)) hij hu' ((hfree m 0).2 rfl))
  have hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c p) := congrArg Subtype.val hx
  have hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c q) := congrArg Subtype.val hy
  have he := ((h.exists_mem_moduliSpace_iff hT.hasSimpleDiscs hij hx' hy' hue hρ.le).1 ⟨_, hu'⟩).2
  refine (h.index_eq_one_of_pair hT.hasSimpleDiscs hij hx' hy' hue hT.hasOldDiscs hk hρ.le ?_ hμ'
    hle hu' hne).1
  rcases hT.hasSimpleDiscs.constant_or_injective i j hij p q e he with h' | h' <;> omega

/-- So are the low triangles of its family. -/
theorem isHatRegularFamily_neck :
    IsHatRegularFamily (modelMultiDiagram D c hc hdis T.isTorusSystem) 0 1 2 K' := by
  intro x' y' v' ψ' μ' hfree hμ' hle u' hu'
  obtain ⟨x, p, hp, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
  obtain ⟨y, q, hq, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem y'
  obtain ⟨v, r, hr, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem v'
  let m : Fin D.k := Fin.cast hk.symm 0
  have hT' := fun i => (subset_iUnion (fun i => range (T.circle i)) i).trans hT.iUnion_subset
  have hR := hT.hasRegularTriangles
  have hpqr : T.triangleIndex p q r ≤ 0 := by rcases hR.index_mem p q r with h' | h' <;> omega
  obtain ⟨u, e, hue⟩ := h.exists_isPairDisc_of_mem (h.triangle_mem_target hT' (hw m)
    (fun h' => disjoint_left.1 S.disjoint h' (Or.inr ⟨m, rfl⟩)) hu' ((hfree m 0).2 rfl))
  have hmem : u' ∈ levelTriangles K' (oldMap c (D.w m)) (overGenerator hc hdis T.isTorusSystem x hp)
      (overGenerator hc hdis T.isTorusSystem y hq) (overGenerator hc hdis T.isTorusSystem v hr)
      (μ' - T.triangleIndex p q r + T.triangleIndex p q r) 0 := by
    rw [sub_add_cancel]
    exact ⟨ψ', fun μ => ⟨fun h' => (existsUnique_index (by decide) (by decide) (by decide) _).unique
      h' hμ', fun h' => h' ▸ hμ'⟩, hfree m, hu'⟩
  have hx := h.apply_of_mem_torus x.2.1 (hT.range_circle_subset 0 hp.1)
  have hy := h.apply_of_mem_torus y.2.1 (hT.range_circle_subset 1 hq.1)
  have hv := h.apply_of_mem_torus v.2.1 (hT.range_circle_subset 0 hr.1)
  obtain ⟨⟨ψ, -, -, hu⟩, he⟩ := (h.mem_levelTriangles_iff hT.hasOldTriangles hk hue rfl rfl rfl
    (S.w_notMem m) (D.w_notMem_familySet m) hρ.le (hT.range_circle_subset 0 hp.1)
    (hT.range_circle_subset 1 hq.1) (hT.range_circle_subset 0 hr.1) hpqr).1 hmem
  have key := h.isRegularTriangle_pair hue hρ (by norm_num) ENNReal.ofNat_ne_top
    ⟨⟨p, q, r, hpqr, he.1⟩, he.2⟩ (S.regular_family.1 _ _ _ ψ u hu)
    (w := ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩)
    (fun _ => rfl) (hR.isRegularTriangle p q r e he _ fun _ => rfl)
  rw [hx.2, hy.2, hv.2] at key
  exact key

omit hT hk hρ hw [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The pairs of a tuple off the disc of the neck are in the domain of its map. -/
theorem mem_source_neck {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, a ∉ (S.coord.coord 0).source) {e : AngleTorus} (he : e ∈ crossNbhd 1) :
    sumTuple x e ∈ Θ.source :=
  h.mem_source x (fun a ha ⟨_, hζ, hae⟩ => hx a ha (hae ▸ (S.coord.coord 0).map_target
    (S.target ▸ closedBall_subset_ball h.two_mul_lt hζ))) e he

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The hat differential of a path of a long neck**: that of the triple for each crossing of the
torus. -/
theorem hatDifferential_neck_apply (hD : D.IsAdmissible) {i j : Fin 3} (hij : i < j)
    (x y : D.Generator i j) {p q : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hq : q ∈ range (T.circle i) ∩ range (T.circle j)) :
    (p = q → ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).hatDifferential
        (J' i j) (Finsupp.single (overGenerator hc hdis T.isTorusSystem x hp) 1)
        (overGenerator hc hdis T.isTorusSystem y hq) =
      (D.pair i j hij.ne).hatDifferential (J i j) (Finsupp.single x 1) y) ∧
    (p ≠ q → ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).hatDifferential
        (J' i j) (Finsupp.single (overGenerator hc hdis T.isTorusSystem x hp) 1)
        (overGenerator hc hdis T.isTorusSystem y hq) = 0) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).k) :=
    inferInstanceAs (Subsingleton (Fin D.k))
  let m : Fin D.k := Fin.cast hk.symm 0
  have hT' := fun i => (subset_iUnion (fun i => range (T.circle i)) i).trans hT.iUnion_subset
  have hms : D.w m ∉ (S.coord.coord 0).source := fun h' =>
    disjoint_left.1 S.disjoint h' (Or.inr ⟨m, rfl⟩)
  have htgt : ∀ u ∈ levelDiscs (J' i j) (oldMap c (D.w m))
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) 0,
      ∀ z, u z ∈ Θ.target := fun u ⟨_, ⟨_, h0⟩, hu⟩ => h.disc_mem_target hT' (hw m) hms hij hu h0
  have := (D.pair i j hij.ne).finite_generator
  have := ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).finite_generator
  have hl := MinusTriangle.levelCount_zero
    (a := range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
    (b := range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
    (modelMultiDiagram D c hc hdis T.isTorusSystem).w m (J' i j)
    (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
  refine ⟨fun hpq => ?_, fun hpq => ?_⟩
  · refine (hl.trans (h.count_eq_of_mem hT.hasSimpleDiscs hT.hasOldDiscs hk hρ.le hij rfl rfl
      (S.w_notMem m) (D.w_notMem_familySet m) hpq (fun u ⟨_, ⟨_, h0⟩, hu⟩ z => mem_source_neck h
        (S.disc_notMem_source (hw m) hij hu h0 z) (hT.range_circle_subset i hp.1)) htgt ?_)).trans
        (MinusTriangle.levelCount_zero D.w m (J i j) x y).symm
    obtain ⟨l, w, hwl⟩ := (Δ.pairData i j hij.ne).exists_range_eq_marked
    obtain ⟨e⟩ := nonempty_levelDisc_equiv (P := J i j) (a := D.w m) (x := x) (y := y) (n := 0)
    have hr := S.regular_path i j hij
    have := (Δ.pairData i j hij.ne).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hr.path
      hr.isMinusRegular hk m hwl (FlavourLevels.hasDomainAntichain_of_isAdmissible (hD.pair hij.ne)
        univ) (mem_univ x) (mem_univ y) 0
    exact Finite.of_equiv _ e
  · exact hl.trans (h.count_eq_zero_of_mem hT.hasSimpleDiscs hT.hasOldDiscs hk hρ.le hij rfl rfl
      (S.w_notMem m) (D.w_notMem_familySet m) hpq htgt)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The triangle map of a long neck**: that of the triple for the upper crossing of the two thin
circles, and zero for the lower one. -/
theorem triangleMap_neck_apply (x : D.Generator 0 1) (y : D.Generator 1 2) (v : D.Generator 0 2)
    {p q r : AngleTorus} (hp : p ∈ range (T.circle 0) ∩ range (T.circle 1))
    (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)) :
    triangleMap (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
        (modelMultiDiagram D c hc hdis T.isTorusSystem).w K'
        (Finsupp.single (overGenerator hc hdis T.isTorusSystem x hp) 1 ⊗ₜ
          Finsupp.single (overGenerator hc hdis T.isTorusSystem y hq) 1)
        (overGenerator hc hdis T.isTorusSystem v hr) =
      triangleMap (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) D.w K
        (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v * (T.triangles p q r).ncard := by
  let m : Fin D.k := Fin.cast hk.symm 0
  have hT' := fun i => (subset_iUnion (fun i => range (T.circle i)) i).trans hT.iUnion_subset
  have hms : D.w m ∉ (S.coord.coord 0).source := fun h' =>
    disjoint_left.1 S.disjoint h' (Or.inr ⟨m, rfl⟩)
  have hti : T.triangleIndex p q r ≤ 0 := by
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    rcases hT.hasRegularTriangles.index_mem p q r with h' | h' <;> omega
  have key := fun μ => h.ncard_levelTriangles_of_mem hT.hasOldTriangles hk
    (x' := overGenerator hc hdis T.isTorusSystem x hp)
    (y' := overGenerator hc hdis T.isTorusSystem y hq)
    (v' := overGenerator hc hdis T.isTorusSystem v hr) rfl rfl rfl
    (S.w_notMem m) (D.w_notMem_familySet m) hρ.le (hT.range_circle_subset 0 hp.1)
    (hT.range_circle_subset 1 hq.1) (hT.range_circle_subset 0 hr.1) (μ := μ) (n := 0) hti
    (fun u ⟨_, _, h0, hu⟩ e he z => mem_source_neck h
      (S.triangle_notMem_source (hw m) hu ((h0 0).2 rfl) z)
      (hT.hasNearTriangles.mem_crossNbhd e ⟨⟨p, q, r, hti, he.1⟩, he.2⟩ z))
    (fun u' ⟨_, _, h0, hu'⟩ => h.triangle_mem_target hT' (hw m) hms hu' ((h0 0).2 rfl))
  refine (FloerNaturality.triangleMap_single_apply (D := modelMultiDiagram D c hc hdis
    T.isTorusSystem) hk m (by decide) K' _ _ _).trans ?_
  rw [FloerNaturality.triangleMap_single_apply hk m (by decide)]
  rcases (T.triangles p q r).eq_empty_or_nonempty with hem | hne
  · have := key (-T.triangleIndex p q r)
    rw [hem, ncard_empty, mul_zero, neg_add_cancel] at this
    rw [hem, ncard_empty, Nat.cast_zero, mul_zero]
    exact (congrArg (Nat.cast (R := ZMod 2)) this).trans Nat.cast_zero
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have := key 0
    rw [hT.hasRegularTriangles.index_eq_zero p q r hne, zero_add] at this
    exact (congrArg (Nat.cast (R := ZMod 2)) this).trans (Nat.cast_mul _ _)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **Pairings on a long neck** that are not zero are those of the triple. -/
theorem isNonzeroPairing_neck_iff (hD : D.IsAdmissible) {U : Set (D.Generator 0 2)}
    {U' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2)}
    (hU : AreAbove hc hdis T.isTorusSystem U U') :
    IsNonzeroPairing (D := modelMultiDiagram D c hc hdis T.isTorusSystem) (i := 0) (j := 1)
        (l := 2) (by decide) (by decide) (by decide) (J' 0 1) (J' 1 2) (J' 0 2) K' U' ↔
      IsNonzeroPairing (D := D) (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
        (J 0 1) (J 1 2) (J 0 2) K U := by
  have hp := hT.crossing_mem
  obtain ⟨q, hq, hqu⟩ := hT.exists_crossing (i := 1) (by decide)
  obtain ⟨r, hr, hru⟩ := hT.exists_crossing (i := 0) (by decide)
  let e₁ : D.Generator 0 1 ↪ (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1 :=
    ⟨fun x => overGenerator hc hdis T.isTorusSystem x hp, fun x y hxy =>
      (overGenerator_inj hc hdis T.isTorusSystem hxy).1⟩
  let e₂ := Equiv.ofBijective _ (bijective_overGenerator (hc := hc) (hdis := hdis) hq hqu)
  let e₃ := Equiv.ofBijective _ (bijective_overGenerator (hc := hc) (hdis := hdis) hr hru)
  have hU' : U' = e₃ '' U := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := e₃.surjective y
    exact (hU x r hr).trans e₃.injective.mem_set_image.symm
  have hd := fun {i j : Fin 3} (hij : i < j) (x y : D.Generator i j) {p q : AngleTorus} hp hq =>
    hatDifferential_neck_apply h hT hk hρ hw hD hij x y (p := p) (q := q) hp hq
  have hne : ∀ x', x' ∉ range e₁ → ∃ x p, ∃ hp : p ∈ range (T.circle 0) ∩ range (T.circle 1),
      p ≠ AngleTorus.proj (-(Real.pi / 2 : ℝ)) ∧
        x' = overGenerator hc hdis T.isTorusSystem x hp := fun x' hx' => by
    obtain ⟨x, p, hp, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
    refine ⟨x, p, hp, ?_, rfl⟩
    rintro rfl
    exact hx' ⟨x, rfl⟩
  rw [hU']
  refine exists_pairing_iff e₁ e₂ e₃ (fun x y => (hd (by decide) x y hp hp).1 rfl)
    (fun x y' hy' => ?_) (fun x' hx' y => ?_) (fun x y => (hd (by decide) x y hq hq).1 rfl)
    (fun x y => (hd (by decide) x y hr hr).1 rfl) (fun x y v => ?_) (fun x' hx' y v => ?_) U
  · obtain ⟨y, p', hp', hne, rfl⟩ := hne y' hy'
    exact (hd (by decide) x y hp hp').2 hne.symm
  · obtain ⟨x, p', hp', hne, rfl⟩ := hne x' hx'
    exact (hd (by decide) x y hp' hp).2 hne
  · refine (triangleMap_neck_apply h hT hk hρ hw x y v hp hq hr).trans ?_
    rw [(hT.triangles_eq hq hr).1, Nat.cast_one, mul_one]
  · obtain ⟨x, p', hp', hne, rfl⟩ := hne x' hx'
    refine (triangleMap_neck_apply h hT hk hρ hw x y v hp' hq hr).trans ?_
    rw [hT.triangles_eq_empty hp' hne, ncard_empty, Nat.cast_zero, mul_zero]

omit h hT hk hρ hw [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A generator of the model, read in the other order. -/
theorem swapGenerator_overGenerator {i j : Fin 3} (x : D.Generator i j) {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j)) :
    swapGenerator (overGenerator hc hdis T.isTorusSystem x hp) =
      overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm :=
  Subtype.ext rfl

/-- **Products on a long neck** that are not zero are those of the triple. -/
theorem hasNonzeroProduct_neck_iff (hD : D.IsAdmissible)
    (hD' : (modelMultiDiagram D c hc hdis T.isTorusSystem).IsAdmissible)
    {U : Set (D.Generator 2 0)}
    {U' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 2 0)}
    (hU : AreAbove hc hdis T.isTorusSystem U U')
    (hUc : IsClassClosed (D.pair 2 0 (by decide)) U) :
    HasNonzeroProduct (modelMultiDiagram D c hc hdis T.isTorusSystem) 2 0 1 U' ↔
      HasNonzeroProduct D 2 0 1 U := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hUc' : IsClassClosed ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 2 0 h02.symm)
      U' := fun x' y' ⟨φ⟩ => by
    obtain ⟨x, p, hp, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
    obtain ⟨y, q, hq, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem y'
    have := MarkedCircles.HasOldDiscs.nonempty_class hT.hasOldDiscs hk
      (show (0 : Fin 3) < 2 by decide) (x := swapGenerator y) (y := swapGenerator x)
      (x' := swapGenerator (overGenerator hc hdis T.isTorusSystem y hq))
      (y' := swapGenerator (overGenerator hc hdis T.isTorusSystem x hp)) rfl rfl
      (Duality.classEquiv φ)
    exact (hU x p hp).trans ((isClassClosed_swap _ hUc _ _ this).symm.trans (hU y q hq).symm)
  obtain ⟨τ, hτ, hfam⟩ := h.family
  obtain ⟨P, Q, R, L, hP, hQ, hR, hL, eP, eQ, eR, eL⟩ := exists_regular_of_isHatRegularFamily Δ'
    h01 h12 h02 hD' (h.path 0 1 (by decide)) (h.path 1 2 (by decide)) (h.path 0 2 (by decide))
    (isLowHatRegular_neck h hT hk hρ hw (by decide))
    (isLowHatRegular_neck h hT hk hρ hw (by decide))
    (isLowHatRegular_neck h hT hk hρ hw (by decide)) hτ hfam (isHatRegularFamily_neck h hT hk hρ hw)
  rw [hasNonzeroProduct_iff_isNonzeroPairing (hil := h12.symm) hk hD hUc
    (S.regular_path 0 1 (by decide)) (S.regular_path 1 2 (by decide))
    (S.regular_path 0 2 (by decide)) S.regular_family, hasNonzeroProduct_iff_isNonzeroPairing
      (D := modelMultiDiagram D c hc hdis T.isTorusSystem) (hil := h12.symm) hk hD' hUc' hP hQ hR
      hL]
  unfold IsNonzeroPairing
  rw [eP, eQ, eR, eL]
  refine isNonzeroPairing_neck_iff h hT hk hρ hw hD fun x p hp => ?_
  rw [mem_preimage, swapGenerator_overGenerator]
  exact hU (swapGenerator x) p hp.symm

end FurtherProofs.ContactClass

end
