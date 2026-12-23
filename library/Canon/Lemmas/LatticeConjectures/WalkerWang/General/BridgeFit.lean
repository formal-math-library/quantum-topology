import Canon.Lemmas.LatticeConjectures.Modular.LoopChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgePassage
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.RawChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TimeJunctions

/-!
# The junctions of fitting visits at a dart in the order of time

Where the fitted visits at a vertex have a non-zero factor, the junctions with which the curve
leaves and enters at a dart of the vertex follow one another along its points in the order of
time: the junctions of one visit lead from the label of the dart after the visit to that before
it, so that all lead from the label of the new configuration to that of the old one.

## Main results

* `LatticeConjectures.PlaquetteCurves.exists_timeChain`: they form a chain between the labels of
  the configurations.
-/

open CombinatorialMapB FusionTheory

open LatticeConjectures.Modular (Chain Junction Step chainAppend chainJunctions exists_raw_eq
  edgePoint exitWord entryWord timeWord pointLabel visitExitJunctions visitEntryJunctions
  timeJunctions)

universe w u

namespace LatticeConjectures

namespace Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}
  {pt : α → M × Bool}

/-- A junction at a point as a chain between its two gaps. -/
theorem exists_chain_singleton (a : α) {z : Σ a b c, T.V a b c} {g h : M} (hz : z.1 = (pt a).1)
    (hg : g = rawLeft (pt a) z) (hh : h = rawRight (pt a) z) :
    ∃ c : Chain T pt [a] g h, chainJunctions c = [z] := by
  obtain ⟨g', h', φ, rfl⟩ := exists_raw_eq (pt a) hz
  obtain rfl := hg.trans (rawLeft_raw (pt a) φ).1
  obtain rfl := hh.trans (rawLeft_raw (pt a) φ).2
  exact ⟨⟨h, φ, ⟨⟨⟩, rfl⟩⟩, rfl⟩

/-- The chains of layers as one chain of their stack. -/
theorem exists_chain_stackWord : ∀ {m : ℕ} (w : Fin m → List α)
    (js : Fin m → List (Σ a b c, T.V a b c)) (G : Fin (m + 1) → M),
    (∀ i, ∃ c : Chain T pt (w i) (G i.succ) (G i.castSucc), chainJunctions c = js i) →
      ∃ c : Chain T pt (stackWord w) (G (Fin.last m)) (G 0), chainJunctions c = stackWord js
  | 0, _, _, _, _ => ⟨⟨⟨⟩, rfl⟩, rfl⟩
  | m + 1, w, js, G, H => by
    obtain ⟨c, hc⟩ := H (Fin.last m)
    obtain ⟨d, hd⟩ := exists_chain_stackWord (fun i => w i.castSucc) (fun i => js i.castSucc)
      (fun t => G t.castSucc) fun i => H i.castSucc
    refine ⟨chainAppend T pt (w (Fin.last m)) (stackWord fun i => w i.castSucc)
      (G (Fin.last (m + 1))) (G 0) ⟨_, c, d⟩, ?_⟩
    exact (chainJunctions_chainAppend c d).trans (congrArg₂ (· ++ ·) hc hd)

end Modular

namespace PlaquetteCurves

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} (L : PlaquetteCurves Γ P)

variable {L} (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq V] in
/-- **The junctions of one visit at a dart of its vertex** lead from the label after the visit to
that before it. -/
theorem exists_visitChain {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} {i : Fin (L.visitCount p)}
    {y' y : Σ a b c, T.V a b c} (h : L.fittedFactor T B b p s dep arr i y' y ≠ 0) {d : D}
    (hd : Γ.vert d = Γ.vert (L.entryPoint p i).1) :
    ∃ c : Chain T (pointLabel L fun _ => s) (exitWord L b.1 p d i ++ entryWord L b.1 p d i)
        (stateLabel Γ b.1 y' d) (stateLabel Γ b.1 y d),
      chainJunctions c = visitExitJunctions L arr d i ++ visitEntryJunctions L dep d i := by
  obtain ⟨hfit, hne⟩ := of_fittedFactor_ne_zero h
  rw [visitFactor, Matrix.of_apply] at hne
  have hside := L.entryPoint_side p i
  obtain ⟨hiff, -, hframe⟩ := fits_of_visitMatrix_ne_zero hΓ hside hne
  obtain ⟨hx₁, hx₂⟩ := (fits_dart_iff _ _ _).1 hfit
  obtain ⟨hz₁, hz₂⟩ := (fits_dart_iff _ _ _).1 (hiff.1 hfit)
  have hm := hframe d hd
  simp only [frameLabel, outerLabel_dart] at hm
  -- the tail of the edge is on the other side of the next entry
  have htail : b.1 (Γ.edge (L.exitPoint (L.entryPoint p i)).1) =
      (L.exitPoint (L.entryPoint p i)).1 ↔
        b.1 (Γ.edge (L.entryPoint p (i + 1)).1) ≠ (L.entryPoint p (i + 1)).1 := by
    have hz : (L.exitPoint (L.entryPoint p i)).1 = Γ.flip (L.entryPoint p (i + 1)).1 := by
      rw [L.entryPoint_succ, L.nextEntry_dart hside, Γ.flip_flip]
    rw [hz, Γ.edge_flip_apply]
    exact ⟨fun e => e ▸ Γ.flip_ne _, b.2.dir_edge_eq_flip⟩
  obtain ⟨ce, hce⟩ : ∃ c : Chain T (pointLabel L fun _ => s) (entryWord L b.1 p d i)
      (if d = (L.entryPoint p i).1 then
        (if b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1 then (dep i).2.1
          else (dep i).2.2.1) else stateLabel Γ b.1 y d) (stateLabel Γ b.1 y d),
      chainJunctions c = visitEntryJunctions L dep d i := by
    rw [entryWord, visitEntryJunctions]
    by_cases hxd : (L.entryPoint p i).1 = d
    · subst hxd
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      apply Modular.exists_chain_singleton <;> rw [pointLabel_edgePoint_entryPoint]
      · exact hx₁
      all_goals
        by_cases ho : b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1 <;>
          simp [Modular.rawLeft, Modular.rawRight, visitPoint, ho, hx₂]
    · rw [if_neg hxd, if_neg hxd, if_neg (Ne.symm hxd)]
      exact ⟨⟨⟨⟩, rfl⟩, rfl⟩
  obtain ⟨cz, hcz⟩ : ∃ c : Chain T (pointLabel L fun _ => s) (exitWord L b.1 p d i)
      (stateLabel Γ b.1 y' d)
      (if d = (L.entryPoint p i).1 then
        (if b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1 then (dep i).2.1
          else (dep i).2.2.1) else stateLabel Γ b.1 y d),
      chainJunctions c = visitExitJunctions L arr d i := by
    rw [exitWord, visitExitJunctions]
    by_cases hzd : (L.exitPoint (L.entryPoint p i)).1 = d
    · rw [if_pos hzd, if_pos hzd]
      rw [← hm, if_pos hzd.symm]
      subst hzd
      apply Modular.exists_chain_singleton <;>
        rw [Modular.edgePoint_exitPoint L b.2, pointLabel_edgePoint_entryPoint]
      · exact hz₁
      all_goals
        by_cases ho : b.1 (Γ.edge (L.entryPoint p (i + 1)).1) = (L.entryPoint p (i + 1)).1
        · simp [Modular.rawLeft, Modular.rawRight, visitPoint, ho, hz₂, htail]
        · simp [Modular.rawLeft, Modular.rawRight, visitPoint, ho, hz₂, htail]
    · rw [if_neg hzd, if_neg hzd, ← hm, if_neg (Ne.symm hzd)]
      exact ⟨⟨⟨⟩, rfl⟩, rfl⟩
  exact ⟨chainAppend T (pointLabel L fun _ => s) (exitWord L b.1 p d i) (entryWord L b.1 p d i)
      (stateLabel Γ b.1 y' d) (stateLabel Γ b.1 y d) ⟨_, cz, ce⟩, by
    rw [Modular.chainJunctions_chainAppend, hcz, hce]⟩

/-- **The junctions of fitting visits chain at every dart**, from the label of the new
configuration to that of the old one. -/
theorem exists_timeChain {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (d : D) (h : L.siteTensor T b p (L.fittedFactor T B b p s dep arr) (Γ.vert d)
      (localConfig Γ b.1 c' (Γ.vert d)) (localConfig Γ b.1 c (Γ.vert d)) ≠ 0) :
    ∃ ch : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p d)
        (T.dartLabel Γ c' (b.1 (Γ.edge d))) (T.dartLabel Γ c (b.1 (Γ.edge d))),
      chainJunctions ch = timeJunctions L dep arr d := by
  -- the labels of the dart between the visits
  obtain ⟨G, hfirst, hlast, hG⟩ : ∃ G : Fin (L.visitCount p + 1) → M,
      G 0 = T.dartLabel Γ c (b.1 (Γ.edge d)) ∧
      G (Fin.last _) = T.dartLabel Γ c' (b.1 (Γ.edge d)) ∧
      ∀ i : Fin (L.visitCount p), ∃ ch : Chain T (pointLabel L fun _ => s)
          (exitWord L b.1 p d i ++ entryWord L b.1 p d i) (G i.succ) (G i.castSucc),
        chainJunctions ch = visitExitJunctions L arr d i ++ visitEntryJunctions L dep d i := by
    have off : ∀ i : Fin (L.visitCount p), Γ.vert (L.entryPoint p i).1 ≠ Γ.vert d → ∀ a : M,
        ∃ ch : Chain T (pointLabel L fun _ => s)
            (exitWord L b.1 p d i ++ entryWord L b.1 p d i) a a,
          chainJunctions ch = visitExitJunctions L arr d i ++ visitEntryJunctions L dep d i := by
      intro i hi a
      have h1 : (L.exitPoint (L.entryPoint p i)).1 ≠ d := fun e =>
        hi (by rw [← L.vert_exitPoint (L.entryPoint_side p i), e])
      have h2 : (L.entryPoint p i).1 ≠ d := fun e => hi (by rw [e])
      rw [exitWord, entryWord, visitExitJunctions, visitEntryJunctions, if_neg h1, if_neg h2,
        if_neg h1, if_neg h2]
      exact ⟨⟨⟨⟩, rfl⟩, rfl⟩
    by_cases hv : Γ.vert d ∈ L.plaquetteVertices p
    · obtain ⟨Y, h0, h1, hY⟩ := exists_path_of_fitted_ne_zero hv h
      refine ⟨fun t => stateLabel Γ b.1 (Y t) d, congrFun (congrArg Prod.fst h0) ⟨d, rfl⟩,
        congrFun (congrArg Prod.fst h1) ⟨d, rfl⟩, fun i => ?_⟩
      by_cases hi : Γ.vert (L.entryPoint p i).1 = Γ.vert d
      · exact exists_visitChain hΓ ((hY i).1 hi) hi.symm
      · have e : stateLabel Γ b.1 (Y i.succ) d = stateLabel Γ b.1 (Y i.castSucc) d := by
          rw [(hY i).2 hi]
        beta_reduce
        rw [e]
        exact off i hi _
    · rw [siteTensor, if_neg hv] at h
      have e := congrFun (congrArg Prod.fst (ite_ne_right_iff.1 h).1) ⟨d, rfl⟩
      exact ⟨fun _ => T.dartLabel Γ c (b.1 (Γ.edge d)), rfl, e.symm, fun i =>
        off i (fun hi => hv (hi ▸ vert_entryPoint_mem p i)) _⟩
  rw [← hfirst, ← hlast]
  exact Modular.exists_chain_stackWord _ _ G hG

end PlaquetteCurves

end LatticeConjectures
