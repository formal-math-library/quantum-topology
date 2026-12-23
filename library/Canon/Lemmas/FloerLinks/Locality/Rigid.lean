/-
Tangle maps without crossings inside whose insides take one pigment are told by the root value.
-/
import Canon.Lemmas.FloerLinks.Locality.Ratio
import Canon.Lemmas.FloerLinks.Locality.Webs
import Canon.Lemmas.FloerLinks.TangleMaps.Basic
import Canon.Lemmas.FloerLinks.RootValue.MoveValues
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMatrices

/-!
# Rigidity of tangles without crossings whose insides take one pigment

The components of a tangle map are matrices whose entries, at colourings of the webs, are zero
unless the pigments outside agree, and by locality differ between two contexts by one factor that
is the same for all maps.  When the insides of all colourings that agree outside take one pigment,
each entry is a factor times one at the oriented resolutions coloured by one pigment, which is the
root value.  So two maps with one root value are equal.

## Main definitions

* `FloerLinks.Locality.HasOnePigmentInside`: colourings that agree outside have one pigment
  inside.

## Main results

* `FloerLinks.Locality.isRigid_of_hasOnePigmentInside`: **rigidity, every degree**.
* `FloerLinks.Locality.isRigid_of_forall_not_inDisc`: empty insides.
-/

open GlFoam GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' E E' F F' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' n : ℕ} {d e : ℤ}

/-- Colourings of resolutions of completions that agree outside have one pigment inside. -/
def HasOnePigmentInside (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop :=
  ∀ (E E' : DrawnDiagram) (m' : ℕ), AgreeOutside E E' U m' → SameInside D E U m m' →
    SameInside D' E' U m m' → ∀ (r : E.State) (r' : E'.State), SameOuter E E' m' r r' →
      ∀ γ γ', (E.resolution r).IsColouring γ → (E'.resolution r').IsColouring γ' →
        SameOuterColours (N := N) U γ γ' → ∃ a : Fin N,
          (∀ i, (E.resolution r).tail i ∈ U → (E.resolution r).head i ∈ U → γ i = {a}) ∧
            ∀ i, (E'.resolution r').tail i ∈ U → (E'.resolution r').head i ∈ U → γ' i = {a}

/-- A completion of a tangle without crossings has none inside. -/
theorem numCrossings_eq (hs : SameInside D E U m m') (hm : D.numCrossings = m) :
    E.numCrossings = m' := by
  have := hs.2.1
  omega

/-- Without crossings inside the choices inside are all zero. -/
theorem innerState_eq_zero (hm : D.numCrossings = m) (r : D.State) :
    innerState D m r = fun _ => 0 := by
  funext i
  rw [innerState, dif_neg (by omega)]

/-- The matrix of the maps of a list of pieces. -/
def listMatrix {Γ Γ' : PlaneWeb} (L : List (LocalTerm N))
    (W : Fin L.length → FoamBetween Γ Γ') :
    Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N)) (RatFunInt N) :=
  ∑ k, algebraMap (SymPoly N ℤ) (RatFunInt N) (L.get k).coeff • colourMatrix N (W k)

/-- An entry that is not zero is at colourings that agree outside. -/
theorem colours_of_listMatrix_ne_zero {Γ Γ' : PlaneWeb} (hU : StrictConvex ℝ U)
    (hUc : IsClosed U) {L : List (LocalTerm N)} {W : Fin L.length → FoamBetween Γ Γ'}
    (hW : ∀ k, (L.get k).IsRealizedBy U (W k)) {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} (h : listMatrix L W γ γ' ≠ 0) :
    Γ.IsColouring γ ∧ Γ'.IsColouring γ' ∧ SameOuterColours U γ γ' := by
  classical
  rw [listMatrix, Matrix.sum_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply] at hk
  obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hk)
  obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hy
  exact ⟨(W k).isColouring_bottomPigments y, (W k).isColouring_topPigments y,
    fun i i' hi ht hh => bottomPigments_eq_topPigments hU hUc (hW k) y ht hh hi⟩

/-- Resolutions of completions without crossings inside are contexts. -/
theorem isContext_resolution (hm : D.numCrossings = m) (hm' : D'.numCrossings = m)
    (hE : AgreeOutside E E' U m') (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
    (hF : AgreeOutside F F' U n) (ht : SameInside D F U m n) (ht' : SameInside D' F' U m n)
    {r : E.State} {r' : E'.State} {s : F.State} {s' : F'.State} (hr : SameOuter E E' m' r r')
    (hsr : SameOuter F F' n s s') {γ : Fin (E.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (E'.resolution r').numEdges → Finset (Fin N)}
    {δ : Fin (F.resolution s).numEdges → Finset (Fin N)}
    {δ' : Fin (F'.resolution s').numEdges → Finset (Fin N)}
    (hγ : (E.resolution r).IsColouring γ) (hγ' : (E'.resolution r').IsColouring γ')
    (hδ : (F.resolution s).IsColouring δ) (hδ' : (F'.resolution s').IsColouring δ')
    (hc : SameInnerColours U γ δ) (hc' : SameInnerColours U γ' δ')
    (ho : SameOuterColours U γ γ') (ho' : SameOuterColours U δ δ') :
    IsPlainContext U γ γ' δ δ' := by
  obtain ⟨hU, hUc, hne, hEu, hEu', hEf, hEf', -⟩ := id hE
  obtain ⟨-, -, -, hFu, hFu', hFf, hFf', -⟩ := id hF
  have z := numCrossings_eq hs hm
  have z' := numCrossings_eq hs' hm'
  have w := numCrossings_eq ht hm
  have w' := numCrossings_eq ht' hm'
  exact
    { strict := hU
      closed := hUc.isClosed
      arcs := isArcEnd_resolution hU hne hEf z r
      arcsTop := isArcEnd_resolution hU hne hEf' z' r'
      arcs' := isArcEnd_resolution hU hne hFf w s
      arcsTop' := isArcEnd_resolution hU hne hFf' w' s'
      crossingless := List.forall_mem_cons.2 ⟨not_isVertex_resolution hU hne hEf z r,
        List.forall_mem_cons.2 ⟨not_isVertex_resolution hU hne hEf' z' r',
          List.forall_mem_cons.2 ⟨not_isVertex_resolution hU hne hFf w s,
            List.forall_mem_singleton.2 (not_isVertex_resolution hU hne hFf' w' s')⟩⟩⟩
      inner := innerSegments_resolution_congr hU.convex hne hEu hFu
        (sameInside_trans (sameInside_symm hs) ht) hEf hFf r s fun i => by
          rw [innerState_eq_zero z, innerState_eq_zero w]
      innerTop := innerSegments_resolution_congr hU.convex hne hEu' hFu'
        (sameInside_trans (sameInside_symm hs') ht') hEf' hFf' r' s' fun i => by
          rw [innerState_eq_zero z', innerState_eq_zero w']
      outer := outerSegments_resolution_congr hE r r' hr
      outer' := outerSegments_resolution_congr hF s s' hsr
      fillable := E.isFillable_resolution r γ hγ
      fillableTop := E'.isFillable_resolution r' γ' hγ'
      fillable' := F.isFillable_resolution s δ hδ
      fillableTop' := F'.isFillable_resolution s' δ' hδ'
      colours := hc
      coloursTop := hc'
      coloursOuter := ho
      coloursOuter' := ho' }

/-- **The entries of all lists of pieces in two contexts differ by one factor.** -/
theorem exists_listMatrix_ratio {Γ Γ' Δ Δ' : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    {δ' : Fin Δ'.numEdges → Finset (Fin N)} (C : IsPlainContext U γ γ' δ δ') :
    ∃ κ : RatFunInt N, ∀ (L : List (LocalTerm N)) (W : Fin L.length → FoamBetween Γ Γ')
      (V : Fin L.length → FoamBetween Δ Δ'), (∀ k, (L.get k).IsRealizedBy U (W k)) →
        (∀ k, (L.get k).IsRealizedBy U (V k)) →
          listMatrix L V δ δ' = κ * listMatrix L W γ γ' := by
  obtain ⟨κ, hκ⟩ := C.exists_ratio
  refine ⟨κ, fun L W V hW hV => ?_⟩
  rw [listMatrix, listMatrix, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, hκ _ _ _ (hW k) (hV k), smul_eq_mul, smul_eq_mul,
    mul_left_comm]

/-- A component of a map of pieces, by the list of pieces for the choices inside. -/
theorem exists_component_listMatrix {f : GradedChainMap N E E' d}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hf : IsLocalMapWith U m tf f) {r : E.State}
    {r' : E'.State} {s s' : ℕ → ℕ} (hs : innerState E m r = s) (hs' : innerState E' m r' = s')
    (h : SameOuter E E' m r r') :
    ∃ W : Fin (tf s s').length → FoamBetween (E.resolution r) (E'.resolution r'),
      (∀ k, ((tf s s').get k).IsRealizedBy U (W k)) ∧
        ∀ v, stateVector N E' r' (f.component r r' v) =
          Matrix.vecMul (stateVector N E r v) (listMatrix _ W) := by
  classical
  subst hs hs'
  obtain ⟨W, hreal, hcomp⟩ := (hf r r').2 h
  refine ⟨W, hreal, fun v => ?_⟩
  rw [hcomp, LinearMap.sum_apply, map_sum, listMatrix, Matrix.vecMul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, map_smul, stateVector_foamMap, Matrix.vecMul_smul, algebraMap_smul]

/-- A component of a map of pieces without crossings inside, by one list of pieces. -/
theorem exists_realisations {f : GradedChainMap N E E' d}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hz : E.numCrossings = m)
    (hz' : E'.numCrossings = m) (hf : IsLocalMapWith U m tf f) {r : E.State} {r' : E'.State}
    (h : SameOuter E E' m r r') :
    ∃ W : Fin (tf (fun _ => 0) fun _ => 0).length →
        FoamBetween (E.resolution r) (E'.resolution r'),
      (∀ k, ((tf (fun _ => 0) fun _ => 0).get k).IsRealizedBy U (W k)) ∧
        ∀ v, stateVector N E' r' (f.component r r' v) =
          Matrix.vecMul (stateVector N E r v) (listMatrix _ W) :=
  exists_component_listMatrix hf (innerState_eq_zero hz r) (innerState_eq_zero hz' r') h

open Classical in
/-- The root value is the entry at one pigment between the oriented resolutions. -/
theorem monochromeValue_eq_listMatrix (hE : E.IsUncoloured) {f : GradedChainMap N E E' d}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (a : Fin N)
    {W : Fin (tf (fun _ => 0) fun _ => 0).length →
      FoamBetween (E.resolution (orientedState E)) (E'.resolution (orientedState E'))}
    (hW : ∀ v, stateVector N E' (orientedState E') (f.component (orientedState E) (orientedState E') v)
      = Matrix.vecMul (stateVector N E (orientedState E) v) (listMatrix _ W)) :
    monochromeValue hE a (f.toFun 0) = listMatrix _ W (monochrome a) (monochrome a) := by
  rw [monochromeValue, monochromeFunctional_eq, monochromeCycle, extendedMap,
    resolutionCoordinates_baseChange_single (f.toFun 0) (orientedIndex E) (orientedIndex E')
      (listMatrix _ W) ?_ _]
  · exact vecMul_colourPoint _ _ _
  intro y
  rw [Window.toFun_apply, Finset.sum_eq_single (orientedIndex E)
    (fun s _ hs => by rw [Pi.single_eq_of_ne hs, map_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  exact hW y

/-- **Tangles whose insides take one pigment are rigid in every degree.** -/
theorem isRigid_of_hasOnePigmentInside (hm : D.numCrossings = m) (hm' : D'.numCrossings = m)
    (h : HasOnePigmentInside N D D' U m) : IsRigid N D D' U m d := by
  classical
  intro E E' m' hA hs hs' p f g hft hgt hfp hgp
  obtain ⟨-, tf, hf, -⟩ := hft
  obtain ⟨-, tg, hg, -⟩ := hgt
  obtain ⟨hU, hUc, -, hEu, hEu', -⟩ := id hA
  have z := numCrossings_eq hs hm
  have z' := numCrossings_eq hs' hm'
  have ho : SameOuter E E' m' (orientedState E) (orientedState E') := sameOuter_orientedState
  obtain ⟨W₀, hW₀, hf₀⟩ := exists_realisations z z' hf ho
  obtain ⟨X₀, hX₀, hg₀⟩ := exists_realisations z z' hg ho
  have hmono : ∀ a, listMatrix _ W₀ (monochrome a) (monochrome a) =
      listMatrix _ X₀ (monochrome a) (monochrome a) := fun a => by
    rw [← monochromeValue_eq_listMatrix hEu a hf₀,
      ← monochromeValue_eq_listMatrix hEu a hg₀, hfp hEu a, hgp hEu a]
  have hcomp : ∀ r r', f.component r r' = g.component r r' := by
    intro r r'
    by_cases hr : SameOuter E E' m' r r'
    swap
    · rw [(hf r r').1 hr, (hg r r').1 hr]
    obtain ⟨W, hW, hfr⟩ := exists_realisations z z' hf hr
    obtain ⟨X, hX, hgr⟩ := exists_realisations z z' hg hr
    refine LinearMap.ext fun v => stateVector_injective ?_
    rw [hfr, hgr]
    suffices hM : listMatrix _ W = listMatrix _ X by rw [hM]
    refine Matrix.ext fun γ γ' => ?_
    by_cases hne : (E.resolution r).IsColouring γ ∧ (E'.resolution r').IsColouring γ' ∧
        SameOuterColours U γ γ'
    swap
    · rw [by_contra fun q => hne (colours_of_listMatrix_ne_zero hU hUc.isClosed hW q),
        by_contra fun q => hne (colours_of_listMatrix_ne_zero hU hUc.isClosed hX q)]
    obtain ⟨hγ, hγ', hout⟩ := hne
    obtain ⟨a, ha, ha'⟩ := h E E' m' hA hs hs' r r' hr γ γ' hγ hγ' hout
    have C : IsPlainContext U (monochrome a) (monochrome a) γ γ' := isContext_resolution hm hm' hA hs
      hs' hA hs hs' ho hr (isColouring_monochrome (thickness_orientedState hEu) a)
      (isColouring_monochrome (thickness_orientedState hEu') a) hγ hγ'
      (fun i i' h₁ h₂ q₁ q₂ => (ha i' (q₁ ▸ h₁) (q₂ ▸ h₂)).symm)
      (fun i i' h₁ h₂ q₁ q₂ => (ha' i' (q₁ ▸ h₁) (q₂ ▸ h₂)).symm)
      (fun _ _ _ _ _ => rfl) hout
    obtain ⟨κ, hκ⟩ := exists_listMatrix_ratio C
    rw [hκ _ W₀ W hW₀ hW, hκ _ X₀ X hX₀ hX, hmono]
  refine FoamKom.isHomotopic_of_eq rfl fun i => LinearMap.ext fun x => funext fun r' => ?_
  rw [Window.toFun_apply, Window.toFun_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [hcomp]

/-- A resolution of a completion of an empty inside has no segment there. -/
theorem not_inner_of_forall_not_inDisc (hA : AgreeOutside E E' U m') (hm : D.numCrossings = m)
    (hD : D.IsUncoloured) (hDf : FitsDisc D U m) (hs : SameInside D E U m m')
    (hempty : ∀ i, ¬ InDisc D U i) (r : E.State) (i : Fin (E.resolution r).numEdges) :
    ¬ ((E.resolution r).tail i ∈ U ∧ (E.resolution r).head i ∈ U) := by
  rintro ⟨h₁, h₂⟩
  have hmem : ((E.resolution r).tail i, (E.resolution r).head i, (E.resolution r).thickness i) ∈
      innerSegments U (E.resolution r) := ⟨i, h₁, h₂, rfl⟩
  rw [innerSegments_resolution_congr hA.1.convex hA.2.2.1 hA.2.2.2.1 hD (sameInside_symm hs)
    hA.2.2.2.2.2.1 hDf r (orientedState D) fun j => by
      rw [innerState_eq_zero (numCrossings_eq hs hm), innerState_eq_zero hm]] at hmem
  obtain ⟨j, hj₁, hj₂, -⟩ := hmem
  change D.pieceTail (D.pieceAt _ j) ∈ U at hj₁
  change D.pieceHead (D.pieceAt _ j) ∈ U at hj₂
  generalize D.pieceAt (orientedState D) j = x at hj₁ hj₂
  rcases x with q | ⟨c, k⟩
  · exact hempty q ⟨hj₁, hj₂⟩
  · obtain ⟨hend, -⟩ := piece_mem_interior c k
    have hout := fun {y : ℝ × ℝ} (hy : y ∈ interior (convexHull ℝ (corners D c))) =>
      notMem_of_mem_interior hA.1.convex hA.2.2.1 (hDf.2.2.1 c (lt_of_lt_of_eq c.2 hm)) hy
    rcases hend with q | q
    exacts [hout q hj₁, hout q hj₂]

/-- **Empty insides are rigid.** -/
theorem isRigid_of_forall_not_inDisc (hN : 0 < N) (hA : AgreeOutside D D' U m)
    (hm : D.numCrossings = m) (hm' : D'.numCrossings = m) (h : ∀ i, ¬ InDisc D U i)
    (h' : ∀ i, ¬ InDisc D' U i) : IsRigid N D D' U m d :=
  isRigid_of_hasOnePigmentInside hm hm' fun _ _ _ hE hs hs' r r' _ _ _ _ _ _ =>
    ⟨⟨0, hN⟩,
      fun i h₁ h₂ => (not_inner_of_forall_not_inDisc hE hm hA.2.2.2.1 hA.2.2.2.2.2.1 hs h r i
        ⟨h₁, h₂⟩).elim,
      fun i h₁ h₂ => (not_inner_of_forall_not_inDisc (AgreeOutside.symm hE) hm' hA.2.2.2.2.1
        hA.2.2.2.2.2.2.1 hs' h' r' i ⟨h₁, h₂⟩).elim⟩

end FloerLinks.Locality

end
