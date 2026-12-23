/-
Chain maps of diagrams that are linear over what lies outside a region.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.EdgeDots

/-!
# Maps that are linear over an outside

An outside between two diagrams matches some crossings and some possible pieces of resolutions of
the one with those of the other.  A chain map is linear over it when it joins only states that
choose alike at matched crossings and commutes with the dot on matched pieces.  Such maps compose,
and they stay linear when the outside shrinks, that is when the region where they act grows.

## Main definitions

* `FloerLinks.Window.dotMap`: the dot on a segment, as a map of the state space of a web.
* `FloerLinks.Window.pieceDot`: the dot on a piece in the state space of a resolution.
* `FloerLinks.Window.Outside`, `FloerLinks.Window.IsOutsideLinear`.

## Main results

* `FloerLinks.Window.isOutsideLinear_identity`, `IsOutsideLinear.compose`, `IsOutsideLinear.mono`.
-/

open GlFoam GlFoam.FoamBetween FoamCat MvPolynomial

noncomputable section

namespace FloerLinks.Window

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ : PlaneWeb}

/-- The diagonal of the sum of the variables of the pigments at a segment. -/
def dotDiagonal (N : ℕ) (e : Fin Γ.numEdges) :
    Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ)) :=
  Matrix.diagonal fun γ => algebraMap _ _ (∑ i ∈ γ e, (X i : MvPolynomial (Fin N) ℤ))

/-- A dot carries the colour vector of a foam to that of the foam with the dot. -/
theorem vecMul_dotDiagonal (F : FoamBetween PlaneWeb.empty Γ) (e : Fin Γ.numEdges) :
    Matrix.vecMul (colourVector N F) (dotDiagonal N e) = colourVector N (F.withTopDot e) := by
  funext γ
  rw [dotDiagonal, Matrix.vecMul_diagonal, F.colourVector_withTopDot]

/-- A dot carries the lattice to itself. -/
theorem carriesLattice_dotDiagonal (e : Fin Γ.numEdges) : CarriesLattice (dotDiagonal N e) :=
  fun F => vecMul_dotDiagonal F e ▸ colourVector_mem_colourLattice _

/-- The dot on a segment of a web whose covectors separate. -/
def dotMap (h : CovectorsSeparate N Γ) (e : Fin Γ.numEdges) :
    StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ :=
  StateSpace.matrixMap h (dotDiagonal N e) (carriesLattice_dotDiagonal e)

/-- The dot sends the class of a foam to that of the foam with one more dot. -/
theorem dotMap_foamClass (h : CovectorsSeparate N Γ) (e : Fin Γ.numEdges)
    (F : FoamBetween PlaneWeb.empty Γ) :
    dotMap h e (StateSpace.foamClass N ℤ F) = StateSpace.foamClass N ℤ (F.withTopDot e) := by
  rw [dotMap, StateSpace.matrixMap_foamClass, ← classOfVector_colourVector]
  congr 1
  exact Subtype.ext (vecMul_dotDiagonal F e)

open Classical in
/-- The dot on a piece in a resolution, zero if the piece is absent. -/
def pieceDot (N : ℕ) (D : DrawnDiagram) (r : D.State) (x : D.Piece) :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r) :=
  ∑ i ∈ Finset.univ.filter (fun i => D.pieceAt r i = x), dotMap (D.isDualWeb_resolution N r).separate i

variable {D D' D'' : DrawnDiagram} {d d' : ℤ}

/-- A matching of crossings and pieces of two diagrams: what lies outside a region. -/
structure Outside (D D' : DrawnDiagram) where
  /-- The matched crossings. -/
  crossings : Set (Fin D.numCrossings × Fin D'.numCrossings)
  /-- The matched pieces. -/
  pieces : Set (D.Piece × D'.Piece)

namespace Outside

/-- Everything, matched with itself. -/
def whole (D : DrawnDiagram) : Outside D D :=
  ⟨{c | c.1 = c.2}, {x | x.1 = x.2}⟩

/-- The outside common to two steps. -/
def trans (O : Outside D D') (O' : Outside D' D'') : Outside D D'' :=
  ⟨{c | ∃ c', (c.1, c') ∈ O.crossings ∧ (c', c.2) ∈ O'.crossings},
    {x | ∃ x', (x.1, x') ∈ O.pieces ∧ (x', x.2) ∈ O'.pieces}⟩

/-- The matching the other way round. -/
def symm (O : Outside D D') : Outside D' D :=
  ⟨{c | c.swap ∈ O.crossings}, {x | x.swap ∈ O.pieces}⟩

instance : LE (Outside D D') where
  le O O' := O.crossings ⊆ O'.crossings ∧ O.pieces ⊆ O'.pieces

theorem le_def {O O' : Outside D D'} :
    O ≤ O' ↔ O.crossings ⊆ O'.crossings ∧ O.pieces ⊆ O'.pieces :=
  Iff.rfl

end Outside

/-- The states choose alike at the matched crossings. -/
def SameOutside (O : Outside D D') (r : D.State) (r' : D'.State) : Prop :=
  ∀ c ∈ O.crossings, (r c.1 : ℕ) = r' c.2

/-- The chain map joins only states that choose alike at the matched crossings, and commutes with
the dots on matched pieces. -/
def IsOutsideLinear (O : Outside D D') (f : GradedChainMap N D D' d) : Prop :=
  ∀ (r : D.State) (r' : D'.State),
    (¬SameOutside O r r' → f.component r r' = 0) ∧
    ∀ x ∈ O.pieces,
      (pieceDot N D' r' x.2).comp (f.component r r') = (f.component r r').comp (pieceDot N D r x.1)

/-- The value of a chain map at a state is the sum of the components into it. -/
theorem toFun_apply (f : GradedChainMap N D D' d) (i : ℤ) (x : D.Chain N ℤ i)
    (r' : {r : D'.State // D'.stateDegree r = i}) :
    f.toFun i x r' = ∑ r : {r : D.State // D.stateDegree r = i}, f.component r.1 r'.1 (x r) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨r, rfl⟩ := r
  rw [GradedChainMap.component, dif_pos r'.2]
  rfl

/-- Between states of different degree a chain map has no component. -/
theorem component_eq_zero (f : GradedChainMap N D D' d) {r : D.State} {r' : D'.State}
    (h : D'.stateDegree r' ≠ D.stateDegree r) : f.component r r' = 0 :=
  dif_neg h

open Classical in
/-- The components of a composite. -/
theorem component_compose (f : GradedChainMap N D D' d) (g : GradedChainMap N D' D'' d')
    (r : D.State) (r'' : D''.State) :
    (FoamKom.compose f g).component r r'' = ∑ r', (g.component r' r'').comp (f.component r r') := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  by_cases h : D''.stateDegree r'' = D.stateDegree r
  · rw [GradedChainMap.component, dif_pos h]
    refine (toFun_apply g _ _ ⟨r'', h⟩).trans (Fintype.sum_of_injective (fun r' => r'.1)
      Subtype.val_injective _ _ (fun r' hr' => ?_) fun r' => ?_)
    · rw [component_eq_zero f fun e => hr' ⟨⟨r', e⟩, rfl⟩, LinearMap.comp_zero, LinearMap.zero_apply]
    · rw [LinearMap.comp_apply, toFun_apply, Finset.sum_eq_single ⟨r, rfl⟩]
      · rw [LinearMap.single_apply, Pi.single_eq_same]
      · intro s _ hs
        rw [LinearMap.single_apply, Pi.single_eq_of_ne hs, map_zero]
      · simp
  · rw [component_eq_zero _ h]
    refine (Finset.sum_eq_zero fun r' _ => ?_).symm
    by_cases h' : D'.stateDegree r' = D.stateDegree r
    · rw [component_eq_zero g (r' := r'') (h' ▸ h), LinearMap.zero_comp, LinearMap.zero_apply]
    · rw [component_eq_zero f h', LinearMap.comp_zero, LinearMap.zero_apply]

open Classical in
/-- The components of the identity. -/
theorem component_identity (r r' : D.State) :
    (FoamKom.identity N D).component r r' =
      if h : r = r' then h ▸ LinearMap.id else 0 := by
  refine LinearMap.ext fun x => ?_
  by_cases h : D.stateDegree r' = D.stateDegree r
  · rw [GradedChainMap.component, dif_pos h]
    show (Pi.single (M := fun s : {s : D.State // D.stateDegree s = D.stateDegree r} =>
      StateSpace N ℤ (D.resolution s.1)) ⟨r, rfl⟩ x) ⟨r', h⟩ = _
    rcases eq_or_ne r r' with rfl | hr
    · rw [dif_pos rfl, Pi.single_eq_same]
      rfl
    · rw [dif_neg hr, Pi.single_eq_of_ne fun e => hr (congrArg Subtype.val e).symm]
      rfl
  · rw [component_eq_zero _ h, dif_neg fun e => h (by rw [e])]

/-- The identity is linear over everything. -/
theorem isOutsideLinear_identity : IsOutsideLinear (Outside.whole D) (FoamKom.identity N D) := by
  intro r r'
  rw [component_identity]
  rcases eq_or_ne r r' with rfl | hr
  · refine ⟨fun h => absurd (fun c hc => ?_) h, fun x hx => ?_⟩
    · rw [show c.1 = c.2 from hc]
    · rw [show x.1 = x.2 from hx, dif_pos rfl, LinearMap.comp_id, LinearMap.id_comp]
  · rw [dif_neg hr]
    exact ⟨fun _ => rfl, fun x _ => by rw [LinearMap.comp_zero, LinearMap.zero_comp]⟩

/-- Composites are linear over the common outside. -/
theorem IsOutsideLinear.compose {O : Outside D D'} {O' : Outside D' D''}
    {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D'' d'} (hf : IsOutsideLinear O f)
    (hg : IsOutsideLinear O' g) : IsOutsideLinear (O.trans O') (FoamKom.compose f g) := by
  intro r r''
  rw [component_compose]
  refine ⟨fun h => Finset.sum_eq_zero fun r' _ => ?_, fun x hx => ?_⟩
  · by_cases h₁ : SameOutside O r r'
    · rw [(hg r' r'').1 fun h₂ => h fun c hc => ?_, LinearMap.zero_comp]
      obtain ⟨c', hc₁, hc₂⟩ := hc
      exact (h₁ (c.1, c') hc₁).trans (h₂ (c', c.2) hc₂)
    · rw [(hf r r').1 h₁, LinearMap.comp_zero]
  · obtain ⟨x', hx₁, hx₂⟩ := hx
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    have e₁ := LinearMap.congr_fun ((hf r r').2 (x.1, x') hx₁) v
    have e₂ := LinearMap.congr_fun ((hg r' r'').2 (x', x.2) hx₂) (f.component r r' v)
    simp only [LinearMap.comp_apply] at e₁ e₂
    rw [e₂, e₁]

/-- A map stays linear when the outside shrinks. -/
theorem IsOutsideLinear.mono {O O' : Outside D D'} {f : GradedChainMap N D D' d}
    (hf : IsOutsideLinear O f) (h : O' ≤ O) : IsOutsideLinear O' f := fun r r' =>
  ⟨fun hs => (hf r r').1 fun hs' => hs fun c hc => hs' c (h.1 hc),
    fun x hx => (hf r r').2 x (h.2 hx)⟩

end FloerLinks.Window
