/-
The maps of the model of a third move as sums of pieces of foam in the disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveAtoms
import Canon.Lemmas.FloerLinks.Reidemeister.RenamedWebs

/-!
# Maps that are pieces in the disc

A family of maps between webs of the model over the placed diagrams has terms when one list of
pieces in the disc, with walls outside, gives it in every placed diagram over every outer choice.
Such families compose and add, the identities have terms, and so do the chains of the model all
of whose steps are atoms, hence the membranes and the pinches at the local choices.

* `FloerLinks.ThirdMove.HasTerms`: the families, closed under composites and sums.
* `FloerLinks.ThirdMove.hasTerms_id`: the identities.
* `FloerLinks.ThirdMove.hasTerms_modelMap`: the chains.
* `FloerLinks.ThirdMove.hasTerms_riseMap`, `FloerLinks.ThirdMove.hasTerms_fallMap`,
  `FloerLinks.ThirdMove.hasTerms_pinchMap`: the membranes and the pinches.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The four crossings of the word are positive. -/
theorem Placed.isPositive (P : Placed) (j : Fin 4) :
    P.E.IsPositive (P.split (.inr j.castSucc)) :=
  (node_inside P.inside _).2.2 (by simp)

/-- The three crossings of a cube are positive. -/
theorem Placed.isPositive_three (P : Placed) (l : Bool) (i : Fin 3) :
    P.E.IsPositive (P.split (.inr (braidThree l i))) :=
  (node_inside P.inside _).2.2 (by cases l <;> fin_cases i <;> decide)

/-- A web of the model over the placed diagrams. -/
def IsPlacedWeb (Γ : ∀ P : Placed, (Fin P.m → Fin 2) → PlaneWeb) : Prop :=
  ∃ (g : List ℕ) (hg : isWeb g = true), ∀ P o, P.web o hg = Γ P o

/-- Webs of the model over one outer choice agree off the interior of the disc. -/
theorem IsPlacedWeb.sdiff_eq {Γ Γ' : ∀ P : Placed, (Fin P.m → Fin 2) → PlaneWeb}
    (h : IsPlacedWeb Γ) (h' : IsPlacedWeb Γ') (P : Placed) (o : Fin P.m → Fin 2) :
    webSupport (Γ P o) \ interior disc = webSupport (Γ' P o) \ interior disc := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := h'
  rw [← e, ← e']
  exact P.webSupport_web_sdiff o hg hg'

/-- One list of pieces gives the maps in all placed diagrams. -/
def HasTerms {Γ Γ' : ∀ P : Placed, (Fin P.m → Fin 2) → PlaneWeb}
    (φ : ∀ P o, StateSpace N ℤ (Γ P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ' P o)) : Prop :=
  IsPlacedWeb Γ ∧ IsPlacedWeb Γ' ∧ ∃ L, ∀ P o, IsPieceSum disc L (φ P o)

section Closed

variable {Γ Γ' Γ'' : ∀ P : Placed, (Fin P.m → Fin 2) → PlaneWeb}
  {φ φ' : ∀ P o, StateSpace N ℤ (Γ P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ' P o)}
  {ψ : ∀ P o, StateSpace N ℤ (Γ' P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ'' P o)}

/-- Composites of maps with terms have terms. -/
theorem HasTerms.comp (hψ : HasTerms ψ) (hφ : HasTerms φ) :
    HasTerms fun P o => (ψ P o).comp (φ P o) := by
  obtain ⟨h, h', L, hL⟩ := hφ
  obtain ⟨-, h'', L', hL'⟩ := hψ
  exact ⟨h, h'', _, fun P o => (hL P o).comp (hL' P o) (h'.sdiff_eq h P o)⟩

/-- Sums of maps with terms have terms. -/
theorem HasTerms.add (hφ : HasTerms φ) (hφ' : HasTerms φ') :
    HasTerms fun P o => φ P o + φ' P o := by
  obtain ⟨h, h', L, hL⟩ := hφ
  obtain ⟨-, -, L', hL'⟩ := hφ'
  exact ⟨h, h', _, fun P o => (hL P o).add (hL' P o)⟩

/-- The negative of a map with terms has terms. -/
theorem HasTerms.neg (hφ : HasTerms φ) : HasTerms fun P o => -φ P o := by
  obtain ⟨h, h', L, hL⟩ := hφ
  exact ⟨h, h', _, fun P o => (hL P o).neg⟩

/-- Differences of maps with terms have terms. -/
theorem HasTerms.sub (hφ : HasTerms φ) (hφ' : HasTerms φ') :
    HasTerms fun P o => φ P o - φ' P o := by
  simpa only [sub_eq_add_neg] using hφ.add hφ'.neg

/-- Maps that are equal have the same terms. -/
theorem HasTerms.congr (hφ : HasTerms φ) (h : ∀ P o, φ' P o = φ P o) : HasTerms φ' := by
  rwa [show φ' = φ from funext fun P => funext (h P)]

/-- **The identity is one piece.** -/
theorem exists_idTerm (hΓ : IsPlacedWeb Γ) : ∃ T : LocalTerm N,
    ∀ P o, IsPieceSum disc (stackTerms [T] [T])
      (LinearMap.id : StateSpace N ℤ (Γ P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ P o)) := by
  obtain ⟨g, hg, e⟩ := hΓ
  let W₀ := (IsSubdivision.refl (standardPlaced.web (fun _ => 0) hg)).downFoam
  refine ⟨(1, localPieces disc W₀, []), fun P o => ?_⟩
  rw [← e P o]
  set W := (IsSubdivision.refl (P.web o hg)).downFoam
  have hW : IsPieceSum disc [((1, localPieces disc W₀, []) : LocalTerm N)]
      (StateSpace.foamMap N ℤ W) := by
    simpa [LocalTerm.coeff] using IsPieceSum.single (U := disc)
      (T := ((1, localPieces disc W₀, []) : LocalTerm N))
      (by simp [HasInnerDots, LocalTerm.dots])
      (isRealizedBy_of_localPieces _ rfl
        (localPieces_downFoam_congr _ (fun _ => ⟨rfl, rfl⟩) convex_disc
          (standardPlaced.isClearOutside_web _ hg) _ (fun _ => ⟨rfl, rfl⟩)
          (P.isClearOutside_web o hg)
          (by rw [standardPlaced.innerSegments_web, P.innerSegments_web]))
        (isWallsOutside_downFoam _ (fun _ => ⟨rfl, rfl⟩) convex_disc (P.isClearOutside_web o hg))
        fun f => ((IsSubdivision.refl (P.web o hg)).carriesColourings_down
          (N := N)).decoration_eq_one f)
  rw [← foamMap_stack_self (k := ℤ) (IsSubdivision.refl (P.web o hg)).carriesColourings_down,
    foamMap_stack]
  exact hW.comp hW rfl

/-- **The identities have terms.** -/
theorem hasTerms_id (hΓ : IsPlacedWeb Γ) :
    HasTerms fun P o =>
      (LinearMap.id : StateSpace N ℤ (Γ P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ P o)) :=
  ⟨hΓ, hΓ, _, (exists_idTerm hΓ).choose_spec⟩

end Closed

/-! ### Chains -/

/-- All steps of a chain are atoms. -/
def Atoms : List Step → List ℕ → Prop
  | [], _ => True
  | s :: L, g => IsAtom s g ∧ Atoms L (s.web g)

/-- Atoms fit. -/
theorem chainFits_of_atoms : ∀ (s : Step) (L : List Step) {g : List ℕ},
    Atoms (s :: L) g → chainFits (s :: L) g = true
  | s, [], g, ⟨⟨h₁, h₂, h₃, _⟩, _⟩ => by simp [chainFits, h₁, h₂, h₃]
  | s, t :: L, g, ⟨⟨h₁, h₂, _⟩, h⟩ => by
    have := chainFits_of_atoms t L h
    simp only [chainFits] at this ⊢
    simp [h₁, h₂, this]

/-- **A chain of atoms is made of pieces.** -/
theorem exists_chainTerms : ∀ (s : Step) (Q : List Step) {g : List ℕ}
    (hP : chainFits (s :: Q) g = true), Atoms (s :: Q) g → ∃ L : List (LocalTerm N),
    ∀ (P : Placed) o, IsPieceSum disc L (P.word.chainMap P.uncoloured (P.base o) N s Q hP) := by
  intro s Q
  induction Q generalizing s with
  | nil =>
    intro g hP ha
    obtain ⟨T, hT⟩ := exists_atomTerm N ha.1
    refine ⟨[T], fun P o => ?_⟩
    have := P.word.neZero_edgeWalk (fits_of_chainFits hP)
    rw [P.word.chainMap_singleton]
    exact hT P o _ _ _
  | cons t Q ih =>
    intro g hP ha
    obtain ⟨T, hT⟩ := exists_atomTerm N ha.1
    obtain ⟨L, hL⟩ := ih t (chainFits_tail hP) ha.2
    refine ⟨stackTerms [T] L, fun P o => ?_⟩
    have := P.word.neZero_edgeWalk (fits_of_chainFits hP)
    rw [P.word.chainMap_cons]
    exact (hT P o (isWeb_of_chainFits hP) (fits_of_chainFits hP)
      (isWeb_of_chainFits (chainFits_tail hP))).comp (hL P o) (P.webSupport_web_sdiff o _ _)

/-- Pieces of a map are pieces of it between equal webs. -/
theorem isPieceSum_webEquiv {U : Set (ℝ × ℝ)} {Γ Δ Γ' Δ' : PlaneWeb} {L : List (LocalTerm N)}
    {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'} (h : IsPieceSum U L φ)
    (e : Γ = Δ) (e' : Γ' = Δ') : IsPieceSum U L ((webEquiv (N := N) e').toLinearMap ∘ₗ φ ∘ₗ
      (webEquiv (N := N) e).symm.toLinearMap) := by
  subst e e'
  exact h

/-- **The map of a chain of atoms has terms.** -/
theorem hasTerms_modelMap {s : Step} {Q : List Step} {g : List ℕ} (ha : Atoms (s :: Q) g)
    (hP : chainFits (s :: Q) g = true) {Γ Γ' : ∀ P : Placed, (Fin P.m → Fin 2) → PlaneWeb}
    (e : ∀ P o, P.web o (isWeb_of_chainFits hP) = Γ P o)
    (e' : ∀ P o, P.web o (isWeb_lastWeb hP) = Γ' P o) :
    HasTerms fun P o => P.word.modelMap P.uncoloured N (P.base o) s Q hP (e P o) (e' P o) :=
  ⟨⟨g, _, e⟩, ⟨_, _, e'⟩, _, fun P o =>
    isPieceSum_webEquiv ((exists_chainTerms s Q hP ha).choose_spec P o) (e P o) (e' P o)⟩

/-! ### Local choices -/

/-- The choice at the five crossings is the state `s` of the model. -/
def IsLocal (c : Fin 5 → Fin 2) (s : ℕ) : Prop :=
  s < 16 ∧ (∀ A : Fin 5, (c A : ℕ) = if hasBit s A.val then 1 else 0) ∧ c 4 = 0

instance (c : Fin 5 → Fin 2) (s : ℕ) : Decidable (IsLocal c s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The corners of the cubes are states of the model. -/
theorem isLocal_corner (l : Bool) (x : BraidCorner) :
    IsLocal (x.choice (braidThree l)) (cornerState l x) := by
  cases l <;> cases x <;>
    simp only [Bool.false_eq_true, if_false, if_true, braidThree, BraidCorner.choice_lowerThree,
      BraidCorner.choice_upperThree] <;> decide

variable {c c' : Fin 5 → Fin 2} {s s' : ℕ}

/-- The resolution of a local choice is a web of the model. -/
theorem web_local (hc : IsLocal c s) {g : List ℕ} (eg : g = stateWeb s) (hg : isWeb g = true)
    (P : Placed) (o : Fin P.m → Fin 2) :
    P.web o hg = P.E.resolution (localState P.uncoloured P.split o c) :=
  P.word.modelWeb_localState (fun _ => rfl) P.uncoloured o hc.1 eg hg hc.2.1 hc.2.2

/-- The local choices are webs of the model. -/
theorem isPlacedWeb_local (hc : IsLocal c s) :
    IsPlacedWeb fun P o => P.E.resolution (localState P.uncoloured P.split o c) :=
  ⟨_, _, web_local hc rfl (isWeb_stateWeb hc.1)⟩

/-- The steps lead by atoms from the state `s` to the state `s'`. -/
def Leads (L : List Step) (s s' : ℕ) : Prop :=
  Atoms L (stateWeb s) ∧ lastWeb L (stateWeb s) = stateWeb s'

/-- **The membrane up at a crossing has terms.** -/
theorem hasTerms_riseMap (hc : IsLocal c s) (hc' : IsLocal c' s') {j : Fin 4} {a : Fin 5}
    (ha : a = j.castSucc) (h : Leads [⟨riseWalk j, 1, false⟩] s s')
    (hne : ∀ (P : Placed) o x, x ≠ P.split (.inr a) →
      localState P.uncoloured P.split o c' x = localState P.uncoloured P.split o c x)
    (hval : ∀ (P : Placed) o, (localState P.uncoloured P.split o c' (P.split (.inr a)) : ℕ) =
      localState P.uncoloured P.split o c (P.split (.inr a)) + 1) :
    HasTerms fun P o => riseMap N (hne P o) (hval P o) := by
  subst ha
  have hP := chainFits_of_atoms _ _ h.1
  refine (hasTerms_modelMap h.1 hP (web_local hc rfl _) (web_local hc' h.2 _)).congr fun P o => ?_
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (webEquiv (N := N) (web_local hc rfl (isWeb_of_chainFits hP) P o)).surjective x
  have := P.word.neZero_edgeWalk (fits_of_chainFits hP)
  rw [P.word.modelMap_apply, P.word.chainMap_singleton]
  exact P.word.riseMap_webEquiv P.uncoloured (P.base o) (hne P o) (hval P o) _ _ _ _ _ y

/-- **The membrane down at a crossing has terms.** -/
theorem hasTerms_fallMap (hc : IsLocal c s) (hc' : IsLocal c' s') {j : Fin 4} {a : Fin 5}
    (ha : a = j.castSucc) (h : Leads [dropStep j] s s')
    (hne : ∀ (P : Placed) o x, x ≠ P.split (.inr a) →
      localState P.uncoloured P.split o c x = localState P.uncoloured P.split o c' x)
    (hval : ∀ (P : Placed) o, (localState P.uncoloured P.split o c (P.split (.inr a)) : ℕ) =
      localState P.uncoloured P.split o c' (P.split (.inr a)) + 1) :
    HasTerms fun P o => fallMap N (hne P o) (hval P o) := by
  subst ha
  have hP := chainFits_of_atoms _ _ h.1
  refine (hasTerms_modelMap h.1 hP (web_local hc rfl _) (web_local hc' h.2 _)).congr fun P o => ?_
  have u : P.E.IsStepAt (P.split (.inr j.castSucc)) (localState P.uncoloured P.split o c)
      (localState P.uncoloured P.split o c') :=
    ⟨fun x hx => (hne P o x hx).symm, (if_pos (P.isPositive j)).mpr (hval P o)⟩
  rw [← foamMap_stepFoam_eq_fallMap (P.isPositive j) u]
  exact P.word.foamMap_eq_modelMap P.uncoloured (P.base o) (P.isPositive j) u hP _ _

/-- **The pinch has terms.** -/
theorem hasTerms_pinchMap (hc : IsLocal c s) (l : Bool)
    (h : Leads [digonStep l, (digonStep l).back] s s)
    (hr : ∀ (P : Placed) o, IsMiddleCorner (fun i => P.split (.inr (braidThree l i)))
      (localState P.uncoloured P.split o c)) :
    HasTerms fun P o => (P.word.triangle l).pinchMap N (hr P o) P.uncoloured := by
  have hP := chainFits_of_atoms _ _ h.1
  refine (hasTerms_modelMap h.1 hP (web_local hc rfl _) (web_local hc h.2 _)).congr fun P o => ?_
  exact P.word.pinchMap_eq_modelMap P.uncoloured (P.base o) (P.word.triangle l)
    (P.word.edgeWalk_triangle l) (hr P o) hc.1
    (P.word.modelState_localState (fun _ => rfl) P.uncoloured o hc.2.1 hc.2.2) rfl hP _ _

end FloerLinks.ThirdMove
