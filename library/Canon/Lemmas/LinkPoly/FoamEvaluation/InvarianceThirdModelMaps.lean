/-
The maps of the steps of the local model of two braid-like triangles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality

/-!
# The maps of the local model

The webs of the model are dual webs, those of the resolutions among them, so its steps give maps
of state spaces.  These maps commute with the steps at the other crossings, and their degrees are
sums over the corners of the walks.

* `GlFoam.DrawnDiagram.IsBraidWord.modelWeb_stateWeb`: the resolutions among the webs.
* `GlFoam.DrawnDiagram.IsBraidWord.exists_outerStep`: the steps at the other crossings.
* `GlFoam.DrawnDiagram.IsBraidWord.outerMap_stepMap`: naturality.
* `GlFoam.DrawnDiagram.IsBraidWord.stepMap_mem_part`: the degrees.
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

namespace BraidModel

/-- The sum of `F` over the neighbours along a list. -/
def pathSum (F : ℤ → ℤ → ℤ) (l : List ℤ) : ℤ :=
  ((l.zip l.tail).map fun p => F p.1 p.2).sum

/-- The flows along the steps of the walk of a step before it. -/
def Step.flows (s : Step) (g : List ℕ) : List ℤ :=
  s.walk.map fun e => if e.2 then (g.getD e.1 0 : ℤ) else -(g.getD e.1 0 : ℤ)

/-- The sum of the weights of the corners of a step. -/
def Step.cornerWeight (s : Step) (g : List ℕ) (N : ℕ) : ℤ :=
  pathSum (legWeight N s.m) (s.flows g ++ (s.flows g).take 1)

/-- A repeated first value adds nothing. -/
theorem pathSum_cons_self {F : ℤ → ℤ → ℤ} (hF : ∀ a, F a a = 0) (a : ℤ) (l : List ℤ) :
    pathSum F (a :: a :: l) = pathSum F (a :: l) := by
  simp [pathSum, hF]

/-- Repeated values add nothing. -/
theorem pathSum_blocks {F : ℤ → ℤ → ℤ} (hF : ∀ a, F a a = 0) {α β : Type*} (v : α → ℤ)
    (blk : β → List α) (val : β → ℤ) (x : ℤ) :
    ∀ w : List β, (∀ e ∈ w, blk e ≠ [] ∧ ∀ y ∈ blk e, v y = val e) → ∀ a : ℤ,
      pathSum F (a :: ((w.flatMap blk).map v ++ [x])) = pathSum F (a :: (w.map val ++ [x]))
  | [], _, _ => rfl
  | e :: w, hw, a => by
    obtain ⟨hne, hy⟩ := hw _ List.mem_cons_self
    have hrep : (blk e).map v = List.replicate (blk e).length (val e) := List.eq_replicate_iff.2
      ⟨List.length_map .., fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
        exact hy u hu⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 => hne (List.length_eq_zero_iff.1 h0)
    have key : ∀ n (R : List ℤ),
        pathSum F (List.replicate (n + 1) (val e) ++ R) = pathSum F (val e :: R) := by
      intro n R
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
          pathSum_cons_self hF]
    have step : ∀ R, pathSum F (a :: val e :: R) = F a (val e) + pathSum F (val e :: R) := by
      intro R
      simp [pathSum]
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.cons_append,
      List.append_assoc, hrep, hn]
    rw [step, ← pathSum_blocks hF v blk val x w (fun f hf => hw f (List.mem_cons_of_mem _ hf))
      (val e), ← key n, List.replicate_succ, List.cons_append, step]

/-- A sum over the corners of a cycle is the sum along the closed list. -/
theorem sum_corners (F : ℤ → ℤ → ℤ) {n : ℕ} [NeZero n] (f : Fin n → ℤ) :
    ∑ j, F (f (j - 1)) (f j) = pathSum F (List.ofFn f ++ [f 0]) := by
  rw [← Equiv.sum_comp (Equiv.addRight 1)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [← List.sum_ofFn, pathSum]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_zip, List.getElem_tail,
    List.getElem_append_left, List.length_ofFn, h₁]
  congr 1
  by_cases hi : i + 1 < n
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
    congr 1
    simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt hi]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp only [List.getElem_singleton]
    congr 1
    simp [Fin.ext_iff, Fin.val_add, show i + 1 = n by omega]

/-- The walk of the square step at a crossing, from thick to smoothed. -/
def squareWalk (i : Fin 4) : List (ℕ × Bool) :=
  [(4 * i.val + 3, false), (4 * i.val, false), (4 * i.val + 2, false), (4 * i.val + 1, true)]

end BraidModel

/-- Equal webs have the same state space. -/
noncomputable def webEquiv {N : ℕ} {Γ Γ' : PlaneWeb} (e : Γ = Γ') :
    StateSpace N ℤ Γ ≃ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  e ▸ LinearEquiv.refl _ _

/-- The identification of a web with itself changes no map. -/
theorem webEquiv_comp {N : ℕ} {Γ : PlaneWeb} {M : Type} [AddCommGroup M] [Module (SymPoly N ℤ) M]
    (e : Γ = Γ) (φ : M →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) :
    (webEquiv (N := N) e).toLinearMap ∘ₗ φ = φ :=
  LinearMap.ext fun _ => rfl

/-- The identification of equal webs keeps the degrees. -/
theorem webEquiv_mem_part_iff {N : ℕ} {Γ Γ' : PlaneWeb} (e : Γ = Γ') {j : ℤ}
    {x : StateSpace N ℤ Γ} :
    webEquiv (N := N) e x ∈ StateSpace.part N ℤ Γ' j ↔ x ∈ StateSpace.part N ℤ Γ j := by
  subst e
  rfl

/-- A step between equal webs has the same map. -/
theorem exists_map_webEquiv {N n m : ℕ} [NeZero n] {Γ Γ' Δ Δ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
    {a : Bool} (eΓ : Γ = Γ') (eΔ : Δ = Δ') (k : IsCycleStep Γ Δ m P a) (hΓ : IsDualWeb N Γ)
    (hΔ : IsDualWeb N Δ) :
    ∃ (k' : IsCycleStep Γ' Δ' m P a) (hΓ' : IsDualWeb N Γ') (hΔ' : IsDualWeb N Δ'),
      ∀ x, (k'.slab 1).map hΓ' hΔ' (webEquiv (N := N) eΓ x) =
        webEquiv (N := N) eΔ ((k.slab 1).map hΓ hΔ x) := by
  subst eΓ eΔ
  exact ⟨k, hΓ, hΔ, fun _ => rfl⟩

namespace DrawnDiagram

variable {D : DrawnDiagram}

/-- Thicknesses alone determine a web on the pieces. -/
theorem pieceWeb_congr {r r' : D.State} {g g' : D.Piece → ℕ} (hg : D.IsThinning r g)
    (hg' : D.IsThinning r' g') (e : g = g') : D.pieceWeb hg = D.pieceWeb hg' := by
  subst e
  rfl

namespace IsBraidWord

variable {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c) (hD : D.IsUncoloured)
  (r : D.State) {N : ℕ}
include h hD

/-- The webs of the model are dual webs. -/
theorem isDualWeb_modelWeb {g : List ℕ} (hg : isWeb g = true) (N : ℕ) :
    IsDualWeb N (h.modelWeb hD r hg) :=
  isDualWeb_pieceWeb _ N

/-- **The resolutions among the webs.** -/
theorem modelWeb_stateWeb {g : List ℕ} {s : ℕ} (hs : s < 16) (e : g = stateWeb s)
    (hg : isWeb g = true) : h.modelWeb hD r hg = D.resolution (D.modelState c r s) := by
  subst e
  exact (pieceWeb_congr _ (D.isThinning_pieceThickness _)
    (funext fun x => (h.pieceThickness_modelState hD r s hs x).symm)).trans
      (D.pieceWeb_pieceThickness _)

/-- The thicknesses of a web of the model are a thinning below a state given by the web alone. -/
theorem isThinning_modelState {g : List ℕ} (hg : isWeb g = true) {s : ℕ} (hs : s < 16)
    (hS : ∀ k < 27, g.getD k 0 ≠ 0 → (stateWeb s).getD k 0 ≠ 0) :
    D.IsThinning (D.modelState c r s) (D.modelThickness c r g) := by
  refine ⟨fun x hx => ?_, (h.isThinning_model hD r hg).choose_spec.flow⟩
  rw [h.pieceThickness_modelState hD r s hs] at hx
  by_cases hm : ∃ k < 27, x ∈ D.edgePath c k
  · obtain ⟨k, hk, hm⟩ := hm
    rw [h.modelThickness_edge r _ hk hm] at hx ⊢
    by_contra hne
    exact hS k hk hne hx
  · simp only [not_exists, not_and] at hm
    rwa [modelThickness_outer r _ hm] at hx ⊢

omit hD in
/-- The pieces along an edge are pieces of the four crossings or plain. -/
theorem piece_of_edge {k : ℕ} (hk : k < 27) {x : D.Piece} (hx : x ∈ D.edgePath c k) :
    (∃ i j, x = .inr (c i, j)) ∨ ∃ e, x = .inl e := by
  rcases h.mem_edgePath hk hx with ⟨s, -, rfl⟩ | ⟨-, n, -, rfl⟩
  exacts [.inl ⟨_, _, rfl⟩, .inr ⟨_, rfl⟩]

omit hD in
/-- A walk of the model passes no inner point of another crossing. -/
theorem stepStart_ne_node {w : List (ℕ × Bool)} (hw : ∀ e ∈ w, e.1 < 21)
    {u : D.Piece × Bool} (hu : u ∈ D.edgeWalk c w) {d : Fin D.numCrossings}
    (hd : ∀ i, c i ≠ d) {j : Fin 8} (hj : 4 ≤ j) : D.stepStart u ≠ D.node d j := by
  have ne : ∀ i l, D.node (c i) l ≠ D.node d j := by
    intro i l e
    obtain rfl | rfl | rfl | rfl | hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ 4 ≤ l := by omega
    exacts [(D.inner_ne_end d hj _).1 e.symm, (D.inner_ne_end d hj _).1 e.symm,
      (D.inner_ne_end d hj _).2 e.symm, (D.inner_ne_end d hj _).2 e.symm,
      hd i (D.inner_inj hl e).1]
  simp only [edgeWalk, List.mem_flatMap] at hu
  obtain ⟨⟨k, b⟩, hkb, hu⟩ := hu
  have hk : k < 27 := (hw _ hkb).trans (by norm_num)
  have hx : ∃ x, x ∈ D.edgePath c k ∧ u = (x, b) := by
    cases b <;>
      simp only [edgeSteps, Bool.false_eq_true, if_false, if_true, List.mem_map,
        List.mem_reverse] at hu <;>
      obtain ⟨x, hx, rfl⟩ := hu <;> exact ⟨x, hx, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hx
  rcases h.piece_of_edge hk hx with ⟨i, l, rfl⟩ | ⟨e, rfl⟩ <;> cases b
  exacts [ne _ _, ne _ _, (D.inner_ne_end d hj e).2.symm, (D.inner_ne_end d hj e).1.symm]

omit hD in
/-- The walk of a step that fits is closed. -/
theorem edgeWalk_closed {s : Step} {g : List ℕ} (hs : s.fits g = true)
    [NeZero (D.edgeWalk c s.walk).length] (j : Fin (D.edgeWalk c s.walk).length) :
    D.stepEnd ((D.edgeWalk c s.walk).get j) = D.stepStart ((D.edgeWalk c s.walk).get (j + 1)) := by
  obtain ⟨hne, -, -, hw, hchain, -⟩ := fits_spec hs
  have hnil : ∀ e ∈ s.walk, D.edgeSteps c e ≠ [] := fun e he h0 =>
    h.edgeWalk_ne_nil (w := [e]) (by simp) (fun f hf => by
      rw [List.mem_singleton.1 hf]; exact (hw e he).1) (by simp [edgeWalk, h0])
  have hlt : ∀ e ∈ s.walk ++ s.walk.take 1, e.1 < 21 ∧ D.edgeSteps c e ≠ [] := fun e he =>
    have he' : e ∈ s.walk := (List.mem_append.1 he).elim id List.mem_of_mem_take
    ⟨(hw e he').1, hnil e he'⟩
  have hflat : ((s.walk ++ s.walk.take 1).map (D.edgeSteps c)).flatten.IsChain
      fun a b => D.stepEnd a = D.stepStart b := by
    rw [List.isChain_flatten fun h0 => by
      obtain ⟨e, he, h0⟩ := List.mem_map.1 h0
      exact (hlt e he).2 h0]
    refine ⟨fun l hl => ?_, (List.isChain_map _).2 (List.isChain_iff_getElem.2 fun i hi => ?_)⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      exact (h.isChain_edgeSteps (S := fun _ => False) (left := true) (fun _ hz => hz.elim)
        (hlt e he).1).imp fun a b hab => hab.1
    · have hfit := (List.isChain_iff_getElem.1 hchain) i hi
      have hto : stepTo (s.walk ++ s.walk.take 1)[i] = stepFrom (s.walk ++ s.walk.take 1)[i + 1] ∧
          stepTo (s.walk ++ s.walk.take 1)[i] < 16 := by
        simp only [cornerFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
        exact ⟨hfit.1.1.1, hfit.1.1.2⟩
      obtain ⟨a, ha, -, ha', -⟩ :=
        (h.edgeSteps_ends (hlt _ (List.getElem_mem _)).1).2 ⟨_, hto.2⟩ rfl
      obtain ⟨b, hb, -, hb', -⟩ :=
        (h.edgeSteps_ends (hlt _ (List.getElem_mem _)).1).1 ⟨_, hto.2⟩ hto.1
      rw [ha, hb]
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      exact ha'.trans hb'.symm
  rw [List.map_append, List.flatten_append, List.isChain_append] at hflat
  obtain ⟨h₁, -, h₂⟩ := hflat
  refine rel_get_of_isChain (R := fun a b => D.stepEnd a = D.stepStart b)
    (by simpa [edgeWalk, List.flatMap] using h₁) (fun a ha b hb => ?_) j
  refine h₂ a (by simpa [edgeWalk, List.flatMap] using ha) b ?_
  obtain ⟨e, w, he⟩ := List.exists_cons_of_ne_nil hne
  have hne' := hnil e (by rw [he]; exact List.mem_cons_self)
  simp only [edgeWalk, he, List.flatMap_cons, List.take_succ_cons, List.take_zero, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.head?_append_of_ne_nil _ hne'] at hb ⊢
  exact hb

omit hD in
/-- A step both ways along edges gives a cycle with exits on all webs on the pieces. -/
theorem hasExits_edgeWalk {s : Step} {g : List ℕ} (hs : s.fits g = true)
    [NeZero (D.edgeWalk c s.walk).length] (hup : ∃ e ∈ s.walk, e.2 = true)
    (hdown : ∃ e ∈ s.walk, e.2 = false) {p p' : D.State} {f f' : D.Piece → ℕ}
    (hf : D.IsThinning p f) (hf' : D.IsThinning p' f') :
    HasExits (D.pieceWeb hf) (D.pieceWeb hf')
      fun j => D.stepStart ((D.edgeWalk c s.walk).get j) := by
  obtain ⟨-, -, -, hw, -, -⟩ := fits_spec hs
  have get : ∀ b, (∃ e ∈ s.walk, e.2 = b) → ∃ j, ∃ x : D.Piece,
      (D.edgeWalk c s.walk).get j = (x, b) ∧ D.IsValidPiece x := by
    rintro b ⟨⟨k, b'⟩, hkb, rfl⟩
    have hk : k < 21 := (hw _ hkb).1
    obtain ⟨u, v, -, -, hrun⟩ := h.exists_edgeRun hk
    obtain ⟨x, hx, -⟩ := hrun.first
    have hx := List.mem_of_mem_head? hx
    obtain ⟨j, hj⟩ := List.get_of_mem (show (x, b') ∈ D.edgeWalk c s.walk from
      List.mem_flatMap.2 ⟨_, hkb, by cases b' <;> simp [edgeSteps, hx]⟩)
    exact ⟨j, x, hj, hrun.valid x hx⟩
  obtain ⟨i, x, hi, hx⟩ := get true hup
  obtain ⟨j, y, hj, hy⟩ := get false hdown
  refine hasExits_pieceWeb hf hf' (i := i) (j := j) hx hy ?_ ?_
  · rw [← h.edgeWalk_closed hs i, hi]
    exact ⟨rfl, rfl⟩
  · rw [← h.edgeWalk_closed hs j, hj]
    exact ⟨rfl, rfl⟩

variable {r' : D.State} {d : Fin D.numCrossings}

omit h hD in
/-- States alike at the four crossings follow a step at another. -/
theorem isStepAt_modelState (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r r') (s : ℕ) :
    D.IsStepAt d (D.modelState c r s) (D.modelState c r' s) := by
  obtain ⟨h₁, h₂⟩ := u
  have hdd : ∀ t : D.State, D.modelState c t s d = t d := fun t => dif_neg (not_exists.2 hd)
  refine ⟨fun e he => ?_, by rw [hdd, hdd]; exact h₂⟩
  simp only [modelState]
  by_cases hex : ∃ i, c i = e
  · simp only [dif_pos hex]
  · simp only [dif_neg hex]
    exact h₁ e he

/-- **The steps at the other crossings.** -/
theorem exists_outerStep (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r r') {g : List ℕ}
    (hg : isWeb g = true) :
    ∃ left, IsCycleStep (h.modelWeb hD r hg) (h.modelWeb hD r' hg) 1 (D.squareCycle d) left := by
  obtain ⟨-, -, -, s, hs, hS⟩ := isWeb_spec hg
  have t := h.isThinning_modelState hD r hg hs hS
  have t' := h.isThinning_modelState hD r' hg hs hS
  obtain ⟨left, k⟩ := isCycleStep_squareCycle (isStepAt_modelState r hd u s) t t' fun x => by
    rw [h.pieceThickness_modelState hD r' s hs, h.pieceThickness_modelState hD r s hs]
    by_cases hm : ∃ k < 27, x ∈ D.edgePath c k
    · obtain ⟨k, hk, hm⟩ := hm
      simp only [h.modelThickness_edge _ _ hk hm, sub_self]
    · simp only [not_exists, not_and] at hm
      simp only [modelThickness_outer _ _ hm]
  exact ⟨left, k⟩

variable (N) in
/-- The map of a step at another crossing between the webs of the model. -/
noncomputable def outerMap (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r r') {g : List ℕ}
    (hg : isWeb g = true) :
    StateSpace N ℤ (h.modelWeb hD r hg) →ₗ[SymPoly N ℤ] StateSpace N ℤ (h.modelWeb hD r' hg) :=
  ((h.exists_outerStep hD r hd u hg).choose_spec.slab 1).map (h.isDualWeb_modelWeb hD r hg N)
    (h.isDualWeb_modelWeb hD r' hg N)

variable (N) in
/-- The map of a step of the model. -/
noncomputable def stepMap {s : Step} {g : List ℕ} (hg : isWeb g = true) (hs : s.fits g = true)
    (hg' : isWeb (s.web g) = true) [NeZero (D.edgeWalk c s.walk).length] :
    StateSpace N ℤ (h.modelWeb hD r hg) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (h.modelWeb hD r hg') :=
  ((h.isCycleStep hD r hg hs hg').slab 1).map (h.isDualWeb_modelWeb hD r hg N)
    (h.isDualWeb_modelWeb hD r hg' N)

/-- **The steps of the model are natural.** -/
theorem outerMap_stepMap (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r r') {s : Step} {g : List ℕ}
    (hg : isWeb g = true) (hs : s.fits g = true) (hg' : isWeb (s.web g) = true)
    [NeZero (D.edgeWalk c s.walk).length] (hup : ∃ e ∈ s.walk, e.2 = true)
    (hdown : ∃ e ∈ s.walk, e.2 = false) (x : StateSpace N ℤ (h.modelWeb hD r hg)) :
    h.outerMap hD r N hd u hg' (h.stepMap hD r N hg hs hg' x) =
      h.stepMap hD r' N hg hs hg' (h.outerMap hD r N hd u hg x) :=
  map_comm_squareCycle (h.isCycleStep hD r hg hs hg') (h.isCycleStep hD r' hg hs hg')
    (h.exists_outerStep hD r hd u hg).choose_spec (h.exists_outerStep hD r hd u hg').choose_spec 1
    (fun i _ hj => h.stepStart_ne_node (fun e he => ((fits_spec hs).2.2.2.1 e he).1)
      (List.get_mem _ i) hd hj)
    (h.hasExits_edgeWalk hs hup hdown _ _) _ _ _ _ x

/-- Between resolutions the steps at other crossings are those of the complex. -/
theorem webEquiv_outerMap (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r r') {g : List ℕ}
    (hg : isWeb g = true) {z z' : D.State} (e : h.modelWeb hD r hg = D.resolution z)
    (e' : h.modelWeb hD r' hg = D.resolution z') (v : D.IsStepAt d z z')
    (x : StateSpace N ℤ (h.modelWeb hD r hg)) :
    webEquiv (N := N) e' (h.outerMap hD r N hd u hg x) =
      StateSpace.foamMap N ℤ (D.stepFoam v) (webEquiv (N := N) e x) := by
  obtain ⟨k, i₁, i₂, e⟩ := exists_map_webEquiv e e' (h.exists_outerStep hD r hd u hg).choose_spec
    (h.isDualWeb_modelWeb hD r hg N) (h.isDualWeb_modelWeb hD r' hg N)
  rw [← map_squareCycle v k i₁ i₂]
  exact (e x).symm

omit h hD in
/-- The square walk at a crossing is the square of a positive crossing. -/
theorem edgeWalk_squareWalk {i : Fin 4} (hpos : D.IsPositive (c i)) :
    ∃ hlen : (D.edgeWalk c (squareWalk i)).length = 4,
      ∀ j, D.stepStart ((D.edgeWalk c (squareWalk i)).get j) =
        D.squareCycle (c i) (Fin.cast hlen j) := by
  fin_cases i <;> refine ⟨rfl, fun j => ?_⟩ <;>
    simp only [squareCycle, hpos, if_true] <;> fin_cases j <;> rfl

/-- **The square steps of the model** are the steps of the complex. -/
theorem webEquiv_stepMap {i : Fin 4} (hpos : D.IsPositive (c i)) {b : Bool} {z z' : D.State}
    (u : D.IsStepAt (c i) z z') {g : List ℕ} (hg : isWeb g = true)
    (hfit : (⟨squareWalk i, 1, b⟩ : Step).fits g = true)
    (hg' : isWeb ((⟨squareWalk i, 1, b⟩ : Step).web g) = true)
    [NeZero (D.edgeWalk c (⟨squareWalk i, 1, b⟩ : Step).walk).length]
    (e : h.modelWeb hD r hg = D.resolution z) (e' : h.modelWeb hD r hg' = D.resolution z')
    (x : StateSpace N ℤ (h.modelWeb hD r hg)) :
    StateSpace.foamMap N ℤ (D.stepFoam u) (webEquiv (N := N) e x) =
      webEquiv (N := N) e' (h.stepMap hD r N hg hfit hg' x) := by
  obtain ⟨k, i₁, i₂, ek⟩ := exists_map_webEquiv e e' (h.isCycleStep hD r hg hfit hg')
    (h.isDualWeb_modelWeb hD r hg N) (h.isDualWeb_modelWeb hD r hg' N)
  refine Eq.trans ?_ (ek x)
  obtain ⟨hlen, hP⟩ := edgeWalk_squareWalk (c := c) hpos
  suffices key : ∀ {n : ℕ} [NeZero n] (P : Fin n → ℝ × ℝ) (hn : n = 4)
      (hP : ∀ j, P j = D.squareCycle (c i) (Fin.cast hn j)) {left : Bool}
      (k : IsCycleStep (D.resolution z) (D.resolution z') 1 P left),
      (k.slab 1).map i₁ i₂ = StateSpace.foamMap N ℤ (D.stepFoam u) by
    rw [key _ hlen hP k]
  intro n _ P hn hP left k
  subst hn
  obtain rfl : P = D.squareCycle (c i) := funext hP
  exact map_squareCycle u k i₁ i₂

/-- The flow along the walk of a step before it. -/
theorem netFlow_edgeWalk {s : Step} {g : List ℕ} (hg : isWeb g = true) (hs : s.fits g = true)
    [NeZero (D.edgeWalk c s.walk).length] (j : Fin (D.edgeWalk c s.walk).length) :
    (h.modelWeb hD r hg).netFlow (D.stepStart ((D.edgeWalk c s.walk).get j))
      (D.stepStart ((D.edgeWalk c s.walk).get (j + 1))) =
      (if ((D.edgeWalk c s.walk).get j).2 then 1 else -1) *
        (D.modelThickness c r g ((D.edgeWalk c s.walk).get j).1 : ℤ) := by
  classical
  obtain ⟨-, -, -, hw, -, -⟩ := fits_spec hs
  have hv : D.IsValidPiece ((D.edgeWalk c s.walk).get j).1 := by
    have hm := List.get_mem (D.edgeWalk c s.walk) j
    generalize (D.edgeWalk c s.walk).get j = z at hm ⊢
    simp only [edgeWalk, List.mem_flatMap] at hm
    obtain ⟨⟨k, b⟩, hk, hm⟩ := hm
    have hk' : k < 27 := (hw _ hk).1.trans (by norm_num)
    cases b <;>
      simp only [edgeSteps, Bool.false_eq_true, if_false, if_true, List.mem_map,
        List.mem_reverse] at hm <;>
      obtain ⟨a, ha, rfl⟩ := hm <;> exact h.isValidPiece hk' ha
  have t := (h.isThinning_model hD r hg).choose_spec
  have key := D.sum_pieceSign (f := fun x => (D.modelThickness c r g x : ℤ))
    (fun y hy => by simp [t.vanish y (D.pieceThickness_of_not_valid hy)]) hv
  rw [show h.modelWeb hD r hg = D.pieceWeb t from rfl, netFlow_pieceWeb, ← h.edgeWalk_closed hs j]
  generalize (D.edgeWalk c s.walk).get j = u at key ⊢
  obtain ⟨x, b⟩ := u
  cases b
  · refine Eq.trans ?_ ((congrArg Neg.neg key).trans (neg_one_mul _).symm)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_neg, pieceSign, neg_sub]
    rfl
  · exact key.trans (one_mul _).symm

/-- The weights of the corners of the walk of a step are those of the model. -/
theorem sum_legWeight_edgeWalk {s : Step} {g : List ℕ} (hg : isWeb g = true)
    (hs : s.fits g = true) [NeZero (D.edgeWalk c s.walk).length] :
    ∑ j, legWeight N s.m
      ((h.modelWeb hD r hg).netFlow (D.stepStart ((D.edgeWalk c s.walk).get (j - 1)))
        (D.stepStart ((D.edgeWalk c s.walk).get j)))
      ((h.modelWeb hD r hg).netFlow (D.stepStart ((D.edgeWalk c s.walk).get j))
        (D.stepStart ((D.edgeWalk c s.walk).get (j + 1)))) = s.cornerWeight g N := by
  obtain ⟨hne, -, -, hw, -, -⟩ := fits_spec hs
  let v : D.Piece × Bool → ℤ := fun u =>
    (if u.2 then 1 else -1) * (D.modelThickness c r g u.1 : ℤ)
  set f := fun j => (h.modelWeb hD r hg).netFlow (D.stepStart ((D.edgeWalk c s.walk).get j))
    (D.stepStart ((D.edgeWalk c s.walk).get (j + 1))) with hf
  calc _ = ∑ j, legWeight N s.m (f (j - 1)) (f j) := by simp only [hf, sub_add_cancel]
    _ = pathSum (legWeight N s.m) (List.ofFn f ++ [f 0]) := sum_corners _ f
    _ = _ := by
      have hv : f = fun j => v ((D.edgeWalk c s.walk).get j) :=
        funext fun j => h.netFlow_edgeWalk hD r hg hs j
      have hval : ∀ e ∈ s.walk, D.edgeSteps c e ≠ [] ∧ ∀ u ∈ D.edgeSteps c e,
          v u = if e.2 then (g.getD e.1 0 : ℤ) else -(g.getD e.1 0 : ℤ) := by
        rintro ⟨k, b⟩ hk
        refine ⟨fun h0 => h.edgeWalk_ne_nil (w := [(k, b)]) (by simp)
          (fun f hf => by rw [List.mem_singleton.1 hf]; exact (hw _ hk).1) (by simp [edgeWalk, h0]),
          fun u hu => ?_⟩
        cases b <;>
          simp only [edgeSteps, Bool.false_eq_true, if_false, if_true, List.mem_map,
            List.mem_reverse] at hu <;>
          obtain ⟨x, hx, rfl⟩ := hu <;>
          simp [v, h.modelThickness_edge r g ((hw _ hk).1.trans (by norm_num)) hx]
      obtain ⟨e, w, hew⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨y, L, hyL⟩ := List.exists_cons_of_ne_nil (hval e (by simp [hew])).1
      have hhead : f 0 = if e.2 then (g.getD e.1 0 : ℤ) else -(g.getD e.1 0 : ℤ) := by
        rw [hv, ← (hval e (by simp [hew])).2 y (by simp [hyL])]
        have h0 : (D.edgeWalk c s.walk).head? = some y := by simp [edgeWalk, hew, hyL]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
          (Nat.pos_of_ne_zero (NeZero.ne _))] at h0
        exact congrArg v (Option.some.inj h0)
      rw [hhead, hv, List.ofFn_comp' (D.edgeWalk c s.walk).get v, List.ofFn_get]
      have B := pathSum_blocks (F := legWeight N s.m) (fun a => by simp [legWeight]) v
        (D.edgeSteps c) (fun e => if e.2 then (g.getD e.1 0 : ℤ) else -(g.getD e.1 0 : ℤ))
        (if e.2 then (g.getD e.1 0 : ℤ) else -(g.getD e.1 0 : ℤ)) s.walk hval
        (if e.2 then (g.getD e.1 0 : ℤ) else -(g.getD e.1 0 : ℤ))
      simp only [Step.cornerWeight, Step.flows, edgeWalk, hew, List.take_succ_cons, List.take_zero,
        List.map_cons, List.flatMap_cons, hyL, List.map_append, List.cons_append,
        (hval e (by simp [hew])).2 y (by simp [hyL])] at B ⊢
      rwa [pathSum_cons_self fun a => by simp [legWeight],
        pathSum_cons_self fun a => by simp [legWeight]] at B

/-- **The degree of a step of the model.** -/
theorem stepMap_mem_part {s : Step} {g : List ℕ} (hg : isWeb g = true) (hs : s.fits g = true)
    (hg' : isWeb (s.web g) = true) [NeZero (D.edgeWalk c s.walk).length] {δ : ℤ}
    (hδ : 2 * δ = s.cornerWeight g N - 2 * ((s.m : ℤ) * ((N : ℤ) - s.m))) {j : ℤ}
    {x : StateSpace N ℤ (h.modelWeb hD r hg)}
    (hx : x ∈ StateSpace.part N ℤ (h.modelWeb hD r hg) j) :
    h.stepMap hD r N hg hs hg' x ∈ StateSpace.part N ℤ (h.modelWeb hD r hg') (j + δ) :=
  (h.isCycleStep hD r hg hs hg').map_mem_part _ _ (MvPolynomial.isHomogeneous_one _ _) (by
    rw [h.sum_legWeight_edgeWalk hD r hg hs, hδ]
    push_cast
    ring) hx

end IsBraidWord

end DrawnDiagram

end GlFoam
