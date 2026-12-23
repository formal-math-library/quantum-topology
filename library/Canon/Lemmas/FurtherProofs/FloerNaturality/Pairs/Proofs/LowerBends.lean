/-
Bend morphisms and changes of the lower circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.UpperBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.LowerNecks

/-!
# Bend morphisms and changes of the lower circles

A disc is off three families `a', a, b` of circles, and the model surface has one handle more there,
with the circles of a thin triple of the torus.  Over short necks the square of the triangle maps of
`a', a, b`, of those of the new families and of the maps `x ↦ x × {c}` commutes.  So the bend
morphisms commute with the morphisms of the triangle maps, such as the changes of the lower circles.

## Main definitions

* `FurtherProofs.FloerNaturality.AreFamilies.lowTurnGens`: the generators at the pairs of a
  triple.
* `FurtherProofs.FloerNaturality.IsBentLowTurn`: the triangle maps of the new families give one
  morphism.

## Main results

* `FurtherProofs.FloerNaturality.comp_eq_of_isBentLowTurn`: the square of the triangle maps.
* `FurtherProofs.FloerNaturality.lowerHom_comp_of_isBendHom`: changes of the lower circles.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Bounds

variable {D : MultiDiagram 3} {m : Fin D.k} {V S : ∀ i j, Set (D.Generator i j)}

/-- The bounds of low triangles and discs for two families of lower circles. -/
theorem IsSideSetting.exists_lowBounds_lower (H : IsSideSetting D m .minus {0, 1} {2} S)
    (h₀₁ : V 0 1 = torsionGenerators D m 0 1) (h₀₂ : V 0 2 = S 0 2) (h₁₂ : V 1 2 = S 1 2) :
    ∃ n, HasLowTriangleBound D V n ∧
      ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n := by
  have hs : ∀ i ∈ ({0, 1} : Set (Fin 3)), HasDomainGuard D (blockDomains D {0, 1}) ∅ (S i 2) :=
    fun i hi => (H.strong (show (-1 : ℤ) < 0 by norm_num) i hi 2 rfl).mono le_sup_left subset_rfl
      subset_rfl
  refine exists_lowBounds_of_guards H.one (exists_hasLowTriangleBound_of_first H.one m
    H.lower.isBlock (.inr rfl) (.inl rfl) (fun _ hx => h₀₁.subset hx) (h₀₂ ▸ hs 0 (.inl rfl)))
    (B := blockDomains D {0, 1}) fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  exacts [h₀₁ ▸ H.lower.hasBlockGuard H.one (by decide) (.inl rfl) (.inr rfl) ∅,
    h₀₂ ▸ hs 0 (.inl rfl), h₁₂ ▸ hs 1 (.inr rfl)]

end Bounds

variable {E : PointedDiagram} {M N : NeckPlace E}

/-- The generators in `S` for the second and the last family, those in `S₂` for the first and the
last one, and the torsion generators of the first two. -/
def AreFamilies.lowTurnGens {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (m : Fin E.k)
    (S S₂ : TupleSystem E) (i j : Fin 3) : Set (H.multi.Generator i j) :=
  if j = 1 then torsionGenerators H.multi m i j
  else {x | x.1 ∈ (![S₂, S, S] : Fin 3 → TupleSystem E) i (a i) (a j)}

variable (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S S₂ : TupleSystem E}
  {Q Q₂ : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ a₂ b₀ : CircleFamily E} {S' S₂' : TupleSystem (N.model hc)}
  {Q' Q₂' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' a₂' b₀' : CircleFamily (N.model hc)}
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  (hB₂ : N.Bends hc m S₂ Q₂ a₂ b₀ S₂' Q₂' a₂' b₀') (hQ₂' : IsSidedClass (E := N.model hc) m S₂' Q₂')
  (hR₂' : HasReferences (E := N.model hc) m Q₂' a₂' b₀')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
  {v' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₂' b₀'}

section Core

variable {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))

/-- The families `a`, with the circles `δ` of the torus, have triangle maps from the pair of the
second and the last one to that of the first and the last one, and these are the morphism `g` after
the identifications. -/
structure IsBentLowTurn {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    (g : v.complex ⟶ v'.complex) : Prop where
  /-- The second and the last family are a setting. -/
  pair : Q' f ![N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] {0} {1}
  /-- The maps have antichains and top generators. -/
  corner : IsLowCorner (H.addCircle N hc ha hδ).multi m f (show (0 : Fin 3) ≠ 1 by decide)
    ((H.addCircle N hc ha hδ).lowTurnGens m S' S₂' 1 2)
    ((H.addCircle N hc ha hδ).lowTurnGens m S' S₂' 0 2)
  /-- The morphism is the class of the maps. -/
  eq_homMk : ∀ {X : MarkedSurface (N.model hc).Surface}
    {Δ : MultiAnalyticData (H.addCircle N hc ha hδ).multi}
    {r : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 1)
      ((H.addCircle N hc ha hδ).isDiagramFamily 2)
      ((H.addCircle N hc ha hδ).crosses 1 2 (by decide)) X}
    {q : CirclePath (E := N.model hc) S₂' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
      ((H.addCircle N hc ha hδ).isDiagramFamily 2)
      ((H.addCircle N hc ha hδ).crosses 0 2 (by decide)) X} {φ ra rb hs ra' rb' hs'},
    (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 1 2 (by decide)
      r.2.1 →
    (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 0 2 (by decide)
      q.2.1 →
    IsLowTurnRule (M := (H.addCircle N hc ha hδ).multi) (l := 2) (show (0 : Fin 3) ≠ 1 by decide) m
      f ((H.addCircle N hc ha hδ).lowTurnGens m S' S₂' 1 2)
      ((H.addCircle N hc ha hδ).lowTurnGens m S' S₂' 0 2) X Δ r.2.1 q.2.1 φ →
    ∃ h, (vertexIso hQ' hR' ⟨_, _, _, _, _, ra, rb, hs, X, r⟩ v).hom ≫ g =
      VariableComplex.homMk (C := circleComplex (E := N.model hc) m f r)
        (C' := circleComplex (E := N.model hc) m f q) φ h ≫
        (vertexIso hQ₂' hR₂' ⟨_, _, _, _, _, ra', rb', hs', X, q⟩ v').hom

include hM in
/-- **Bend morphisms commute with changes of the lower circles.** -/
theorem comp_eq_of_isBentLowTurn (hQ : IsSidedClass m S Q) (hQ₂ : IsSidedClass m S₂ Q₂)
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {n : ℕ}
    (hn : HasLowTriangleBound H.multi (H.lowTurnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.lowTurnGens m S S₂ i j) n)
    (hT : IsLowCorner H.multi m f (show (0 : Fin 3) ≠ 1 by decide) (H.lowTurnGens m S S₂ 1 2)
      (H.lowTurnGens m S S₂ 0 2))
    {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)} {h₂ : IsDiagramFamily E (a 2)}
    {h₁₂ : CurveFamily.Crosses (a 1) (a 2)} {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {Z : MarkedSurface E.Surface} {ra rb hs ra' rb' hs'}
    {r : LowPath (D := withCircles h₁ h₂ h₁₂) (Δ.pairData 1 2 (by decide)) 3
      {x | x.1 ∈ S (a 1) (a 2)} Z}
    {q : LowPath (D := withCircles h₀ h₂ h₀₂) (Δ.pairData 0 2 (by decide)) 3
      {x | x.1 ∈ S₂ (a 0) (a 2)} Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨_, _, h₁, h₂, h₁₂, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨_, _, h₁, h₂, h₁₂, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨_, _, h₀, h₂, h₀₂, ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₂ b₀).IsGood M)
    (hw : (⟨_, _, h₀, h₂, h₀₂, ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₂ b₀).IsGood N)
    {g g'} (hg : IsBendHom hB hQ' hR' hu v g) (hg' : IsBendHom hB₂ hQ₂' hR₂' hw v' g')
    {g₁ : v.complex ⟶ v'.complex}
    (hg₁ : ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
      (hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper]), IsTorusMotion σ →
        IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id →
          IsBentLowTurn hQ' hR' hQ₂' hR₂' H ha hδ g₁)
    (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S₂' Q₂' a₂' b₀' S₂' Q₂' a₂' b₀')
    {φ} (hφ : IsLowTurnRule (M := H.multi) (l := 2) (show (0 : Fin 3) ≠ 1 by decide) m f
      (H.lowTurnGens m S S₂ 1 2) (H.lowTurnGens m S S₂ 0 2) Z Δ r.1 q.1 φ) {hc'} :
    VariableComplex.homMk (C := circleComplex m f (⟨_, r⟩ : CirclePath S h₁ h₂ h₁₂ Z))
      (C' := circleComplex m f (⟨_, q⟩ : CirclePath S₂ h₀ h₂ h₀₂ Z)) φ hc' ≫ g' = g ≫ g₁ := by
  have haM : ∀ i, M.Misses (a i) := Fin.forall_fin_succ.2
    ⟨hw'.lower, Fin.forall_fin_two.2 ⟨hu'.lower, hu'.upper⟩⟩
  have hV : ∀ i j, i < j → ∀ x ∈ H.lowTurnGens m S S₂ i j, ∀ y,
      Nonempty (H.multi.DiscClass x y) → y ∈ H.lowTurnGens m S S₂ i j := fun i j hij x hx y h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    · exact (isClassClosed_torsionGenerators (D := H.multi) (a := 0) (b := 1) m (by decide) x y
        h).1 hx
    · exact (((hQ₂.isSided hs').isDiscSetting (i := 0) (j := 1) (ha := h₀) (hb := h₂) (hx := h₀₂)
        rfl rfl).closed x y h).1 hx
    · exact (((hQ.isSided hs).isDiscSetting (i := 0) (j := 1) (ha := h₁) (hb := h₂) (hx := h₁₂)
        rfl rfl).closed x y h).1 hx
  obtain ⟨ψ, hψ, h0, hid, hev, hor⟩ := exists_discTranslation M.coord M.target
  obtain ⟨p, ⟨σ, hσ', hδ, hσ, hσu, ht, key⟩, hpu, hpw, hp⟩ :=
    ((frequently_exists_lowerNecks (m := m) (f := f) (N.ofFamilies H ha) hc (hT.product Z).one hn
      hn' hV rfl hT.product (M := M.ofFamilies H haM) hM hΔ hu'.isKeptBy (hT.top Z Δ) hr
        hq).and_eventually
        ((hg.eventually_translated hQ hM hu' hψ h0 hor hid hev).and
          ((hg'.eventually_translated hQ₂ hM hw' hψ h0 hor hid hev).and hev))).exists
  obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, K, l, hl, key⟩ := key (ψ p) ⟨hor p, hid p, hp⟩
  have hT' := hg₁ hδ hσ ht
  let K' := H.addCircle N hc ha hδ
  have hdis := disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint
  have A₁ : AreAbove hc.target hdis hδ (H.lowTurnGens m S S₂ 1 2) (K'.lowTurnGens m S' S₂' 1 2) :=
    fun x p hp => hB.mem_iff hu.lower hu.upper h₁ h₂ h₁₂ hσ isTorusMotion_refl hσ
      (range_comp ..).symm hσu ra rb x.1 x.2 p hp
  have A₀ : AreAbove hc.target hdis hδ (H.lowTurnGens m S S₂ 0 2) (K'.lowTurnGens m S' S₂' 0 2) :=
    fun x p hp => hB₂.mem_iff hw.lower hw.upper h₀ h₂ h₀₂ isTorusMotion_refl isTorusMotion_refl
      isTorusMotion_refl (image_id _) (image_id _) ra' rb' x.1 x.2 p hp
  have m₀ : AngleTorus.mk 1 1 ∈ range torusLower ∩ range torusUpper := ⟨⟨1, rfl⟩, 1, rfl⟩
  have m₁ : σ (AngleTorus.mk 1 1) ∈ range (σ ∘ torusLower) ∩ range torusUpper :=
    ⟨⟨1, rfl⟩, hσu.subset (mem_image_of_mem σ m₀.2)⟩
  have r₁ := hB.lower hu.lower h₁ hσ ra
  have r₂ := hB.upper (σ := .refl _ _ _) hu.upper h₂ isTorusMotion_refl rb
  have r₀ := hB₂.lower (σ := .refl _ _ _) hw.lower h₀ isTorusMotion_refl ra'
  have r₃ := hB₂.upper (σ := .refl _ _ _) hw.upper h₂ isTorusMotion_refl rb'
  have k₁ := hpu.lifted (i := 1) (j := 2) hB hQ' hR' H ha hδ hS' hX' hσ (range_comp σ torusLower)
    hσu.symm A₁ m₁ (h₀' := K'.isDiagramFamily 1) (h₁' := K'.isDiagramFamily 2)
    (h₀₁' := K'.crosses 1 2 (by decide)) (ra' := r₁) (rb' := r₂) (hs' := hT'.pair) U hU K l hl S₁
    hS₁
  have k₀ := hpw.lifted (i := 0) (j := 2) hB₂ hQ₂' hR₂' H ha hδ hS₂' hX₂' isTorusMotion_refl
    (image_id _).symm (image_id _).symm A₀ m₀ (h₀' := K'.isDiagramFamily 0)
    (h₁' := K'.isDiagramFamily 2) (h₀₁' := K'.crosses 0 2 (by decide)) (ra' := r₀) (rb' := r₃)
    (hs' := hB₂.pair hw.lower hw.upper hs') U hU K l hl S₀ hS₀
  obtain ⟨b, ⟨X, Δ', P', R', hP₁, hR₁, hP₂, hR₂, hsq⟩, k₁, k₀⟩ := (key.and (k₁.and k₀)).exists
  obtain ⟨O₁, hO₁, k₁⟩ := k₁ X Δ' P' hP₁ hP₂
  obtain ⟨O₀, hO₀, k₀⟩ := k₀ X Δ' R' hR₁ hR₂
  obtain ⟨W₁, hW₁, W₀, hW₀, hsq⟩ := hsq (K'.lowTurnGens m S' S₂') A₁ A₀ m₁ m₀ hT'.corner.product
  obtain ⟨P₁, hP₁', hP₁O⟩ := ((frequently_isRegularPath (markedMultiData (M := K'.multi) X Δ')
    (show (1 : Fin 3) ≠ 2 by decide) hP₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₁ hW₁))).exists
  obtain ⟨P₀, hP₀', hP₀O⟩ := ((frequently_isRegularPath (markedMultiData (M := K'.multi) X Δ')
    (show (0 : Fin 3) ≠ 2 by decide) hR₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₀ hW₀))).exists
  obtain ⟨ψ', φ', hψ', hφ'⟩ := hT'.corner.exists_isLowerMap hP₁' hP₀'
  obtain ⟨i₁, e₁⟩ := k₁ (lowPathOf _ hP₁') hP₁O.1
  obtain ⟨i₀, e₀⟩ := k₀ (lowPathOf _ hP₀') hP₀O.1
  obtain ⟨i, e⟩ := hT'.eq_homMk (r := ⟨_, lowPathOf _ hP₁'⟩) (q := ⟨_, lowPathOf _ hP₀'⟩)
    (ra := r₁) (rb := r₂) (hs := hT'.pair) (ra' := r₀) (rb' := r₃)
    (hs' := hB₂.pair hw.lower hw.upper hs') hP₁' hP₀' ⟨ψ', hψ', hφ'⟩
  have h := hsq P₁ hP₁O.2 P₀ hP₀O.2 hP₁' hP₀' φ φ' hφ ⟨ψ', hψ', hφ'⟩
  have s := (VariableComplex.homMk_comp hc' i₀).trans
    (((VariableComplex.homMk_eq_iff _ _).2 h.symm).trans (VariableComplex.homMk_comp i₁ i).symm)
  rw [e₁, e₀]
  exact (CommSq.vert_comp ⟨s⟩ ⟨e.symm⟩).w

include hB in
/-- The identity for families of one handlebody. -/
theorem isBentLowTurn_id {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    (hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper])
    (ht : IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id)
    (h : Q f ![a 0, a 1, a 2] {0, 1} {2}) :
    IsBentLowTurn hQ' hR' hQ' hR' H ha hδ (𝟙 v.complex) := by
  have h' := hB.lower_triple (ha 0) (ha 1) (ha 2) hσ hδ ht h
  have e : ![N.addCircle hc (a 0) torusLower, N.addCircle hc (a 1) (σ ∘ torusLower),
      N.addCircle hc (a 2) torusUpper] = fun i =>
        N.addCircle hc (a i) (![torusLower, σ ∘ torusLower, torusUpper] i) :=
    funext fun i => by fin_cases i <;> rfl
  obtain ⟨K, HK⟩ : IsSided (E := N.model hc) m f S' (fun i =>
      N.addCircle hc (a i) (![torusLower, σ ∘ torusLower, torusUpper] i)) {0, 1} {2} :=
    e ▸ hQ'.isSided h'
  refine ⟨hQ'.pair h' (i := 1) (j := 2) (by decide) (by simp) (by simp),
    HK.isLowCorner (i := 0) (j := 1) (l := 2) (by simp) (by simp) rfl (by decide), ?_⟩
  intro X Δ r q φ ra rb hs ra' rb' hs' hr hq hφ
  obtain ⟨i, e'⟩ := lowerHom_eq_homMk (E := N.model hc) K (i := 0) (j := 1) (l := 2)
    (hQ'.isSided h') (by decide) (by decide) (by decide) (r := r) (q := q)
    ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hr.path)
    ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hq.path) hφ
  let u : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra, rb, hs, X, r⟩
  let w : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra', rb', hs', X, q⟩
  have e₁ := (isEdgeRelation_vertexIso hQ' hR').lower u (hc := w.isLower) (hx := w.crosses)
    (hc₀ := ra') (hs := hs') q (hQ'.isSided h') h'
  exact ⟨i, (Category.comp_id _).trans ((vertexIso_comp hQ' hR' u w v).symm.trans
    (congrArg (· ≫ (vertexIso hQ' hR' w v).hom) (e₁.trans e')))⟩

end Core

variable (hQ : IsSidedClass m S Q) {Z : MarkedSurface E.Surface} {a' a b : CircleFamily E}
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {ha' : IsDiagramFamily E a'}
  {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a' b}

include hM in
/-- **Bend morphisms and changes of the lower circles.** -/
theorem lowerHom_comp_of_isBendHom (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (h : Q .minus ![a', a, b] {0, 1} {2}) (H : AreFamilies E ![a', a, b])
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {ra rb ra' hs hs'}
    (r : LowPath (D := withCircles ha hb hx) (Δ.pairData 1 2 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (q : LowPath (D := withCircles ha' hb hx') (Δ.pairData 0 2 (by decide)) 3 {x | x.1 ∈ S a' b} Z)
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨a', b, ha', hb, hx', ra', rb, hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hw : (⟨a', b, ha', hb, hx', ra', rb, hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    {g g'} (hg : IsBendHom hB hQ' hR' hu v g) (hg' : IsBendHom hB hQ' hR' hw v g') :
    lowerHom (hQ.isSided (hQ.of_minus h)) ⟨_, r⟩ ⟨_, q⟩ ≫ g' = g := by
  have HS : IsSideSetting H.multi m .minus {0, 1} {2} (H.gens S) := (hQ.isSided h).choose_spec
  have hm : ∀ i, N.Misses (![a', a, b] i) := Fin.forall_fin_succ.2
    ⟨hw.lower, Fin.forall_fin_two.2 ⟨hu.lower, hu.upper⟩⟩
  have hT : IsLowCorner H.multi m f (show (0 : Fin 3) ≠ 1 by decide) (H.lowTurnGens m S S 1 2)
    (H.lowTurnGens m S S 0 2) := (HS.of_minus f).isLowCorner (.inl rfl) (.inr rfl) rfl (by decide)
  obtain ⟨n, hn, hn'⟩ := HS.exists_lowBounds_lower (V := H.lowTurnGens m S S) rfl rfl rfl
  obtain ⟨ψ, φ, hψ, hφ⟩ := hT.exists_isLowerMap hr hq
  obtain ⟨i, e⟩ := lowerHom_eq_homMk H (i := 0) (j := 1) (l := 2) (hQ.isSided (hQ.of_minus h))
    (by decide) (by decide) (by decide) (r := ⟨_, r⟩) (q := ⟨_, q⟩) r.2.1 q.2.1 ⟨ψ, hψ, hφ⟩
  refine (congrArg (· ≫ g') e).trans ((comp_eq_of_isBentLowTurn hM hB hQ' hR' hB hQ' hR' H hm hQ hQ
    hΔ hn hn' hT hr hq hu' hu hw' hw hg hg' (g₁ := 𝟙 v.complex) ?_ hS' hX' hS' hX'
      ⟨ψ, hψ, hφ⟩).trans (Category.comp_id g))
  intro σ hδ hσ ht
  exact isBentLowTurn_id hB hQ' hR' H hm hσ hδ ht (hQ.of_minus h)

end FurtherProofs.FloerNaturality
