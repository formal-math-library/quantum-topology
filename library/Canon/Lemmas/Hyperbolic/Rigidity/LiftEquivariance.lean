/-
Lifts of two maps that induce the same homomorphism of fundamental groups.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps inducing the same homomorphism have equally equivariant lifts

Let `p : E → M` and `q : F → N` be covering maps with `E` simply connected and let `f, g : M → N`
carry the loops at `p e₀` to the same classes at `y`, after transport along paths `γf` and `γg`
from the images of the base point to `y`.  Then `f` and `g` have lifts `E → F` that intertwine
every deck transformation of `p` with the same deck transformations of `q`
(`IsCoveringMap.exists_lifts_comp_eq_of_conj`).
-/

open Function

namespace IsCoveringMap

variable {E M F N : Type*} [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace F]
  [TopologicalSpace N] {p : E → M} {q : F → N}

/-- The monodromy of a covering map commutes with its deck transformations. -/
theorem monodromy_apply_deck (hq : IsCoveringMap q) (T : C(F, F)) (hT : q ∘ T = q) {x y : N}
    (γ : Path x y) (e : q ⁻¹' {x}) :
    (hq.monodromy (Path.Homotopic.Quotient.mk γ) ⟨T e, (congrFun hT e).trans e.2⟩ : F) =
      T (hq.monodromy (Path.Homotopic.Quotient.mk γ) e) := by
  have h0 : γ.toContinuousMap 0 = q e := γ.source.trans e.2.symm
  have h0' : γ.toContinuousMap 0 = q (T e) := h0.trans (congrFun hT e).symm
  have h : T.comp (hq.liftPath γ e h0) = hq.liftPath γ (T e) h0' := by
    rw [hq.eq_liftPath_iff']
    refine ⟨?_, congrArg T (hq.liftPath_zero γ e h0)⟩
    funext t
    exact (congrFun hT _).trans (congrFun (hq.liftPath_lifts γ e h0) t)
  exact (congrArg (fun Γ : C(unitInterval, F) => Γ 1) h).symm

/-- The monodromy along the image of a path under `f` moves a lift of `f` along that lift. -/
theorem monodromy_map_of_comp_eq (hq : IsCoveringMap q) (p : C(E, M)) (f : C(M, N)) (G : C(E, F))
    (hG : q ∘ G = f ∘ p) {e e' : E} (β : Path e e') {x x' : M} (hx : x = p e) (hx' : x' = p e')
    (c : q ⁻¹' {f x}) (hc : (c : F) = G e) :
    (hq.monodromy (Path.Homotopic.Quotient.mk (((β.map p.continuous).cast hx hx').map f.continuous))
      c : F) = G e' := by
  obtain rfl : c = ⟨G e, (congrFun hG e).trans (congrArg f hx.symm)⟩ := Subtype.ext hc
  have h0 : (((β.map p.continuous).cast hx hx').map f.continuous).toContinuousMap 0 = q (G e) :=
    (Path.source _).trans ((congrArg f hx).trans (congrFun hG e).symm)
  have h : G.comp β.toContinuousMap =
      hq.liftPath ((((β.map p.continuous).cast hx hx').map f.continuous).toContinuousMap)
        (G e) h0 := by
    rw [hq.eq_liftPath_iff']
    refine ⟨?_, congrArg G β.source⟩
    funext t
    exact congrFun hG (β t)
  exact (congrArg (fun Γ : C(unitInterval, F) => Γ 1) h).symm.trans (congrArg G β.target)

/-- Two maps that induce, after transport along paths to `y`, the same map on the loops at the
base point have lifts to the covering spaces with the same equivariance: a deck transformation of
the target that corresponds through one lift to a deck transformation of the source corresponds
to it through the other. -/
theorem exists_lifts_comp_eq_of_conj [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hq : IsCoveringMap q) (hqs : Surjective q) (p : C(E, M)) (f g : C(M, N)) (e₀ : E) {y : N}
    (γf : Path (f (p e₀)) y) (γg : Path (g (p e₀)) y)
    (h : ∀ α : Path (p e₀) (p e₀), ∃ β : Path y y,
      ((α.map f.continuous).trans γf).Homotopic (γf.trans β) ∧
        ((α.map g.continuous).trans γg).Homotopic (γg.trans β)) :
    ∃ lf lg : C(E, F), q ∘ lf = f ∘ p ∧ q ∘ lg = g ∘ p ∧
      ∀ S : C(E, E), p ∘ S = p → ∀ T : C(F, F), q ∘ T = q → T ∘ lf = lf ∘ S →
        T ∘ lg = lg ∘ S := by
  obtain ⟨y₀, hy₀⟩ := hqs y
  obtain ⟨a, ha⟩ := (hq.monodromy_bijective (Path.Homotopic.Quotient.mk γf)).2 ⟨y₀, hy₀⟩
  obtain ⟨b, hb⟩ := (hq.monodromy_bijective (Path.Homotopic.Quotient.mk γg)).2 ⟨y₀, hy₀⟩
  obtain ⟨lf, ⟨hlf0, hlf⟩, -⟩ := hq.existsUnique_continuousMap_lifts (f.comp p) e₀ a a.2
  obtain ⟨lg, ⟨hlg0, hlg⟩, -⟩ := hq.existsUnique_continuousMap_lifts (g.comp p) e₀ b b.2
  refine ⟨lf, lg, hlf, hlg, fun S hS T hT hTS => ?_⟩
  refine hq.eq_of_comp_eq (T.continuous.comp lg.continuous) (lg.continuous.comp S.continuous)
    ?_ e₀ ?_
  · funext e
    show q (T (lg e)) = q (lg (S e))
    rw [show q (T (lg e)) = q (lg e) from congrFun hT _,
      show q (lg e) = g (p e) from congrFun hlg e,
      show q (lg (S e)) = g (p (S e)) from congrFun hlg (S e),
      show p (S e) = p e from congrFun hS e]
  · have hS0 : p e₀ = p (S e₀) := (congrFun hS e₀).symm
    set δ : Path e₀ (S e₀) := PathConnectedSpace.somePath e₀ (S e₀) with hδ
    set α : Path (p e₀) (p e₀) := (δ.map p.continuous).cast rfl hS0 with hα
    obtain ⟨β, hβf, hβg⟩ := h α
    have hmf := monodromy_map_of_comp_eq hq p f lf hlf δ rfl hS0 a hlf0.symm
    have hmg := monodromy_map_of_comp_eq hq p g lg hlg δ rfl hS0 b hlg0.symm
    have key : ∀ (k : C(M, N)) (l : C(E, F)) (γ : Path (k (p e₀)) y) (c : q ⁻¹' {k (p e₀)})
        (_ : l e₀ = (c : F)) (_ : hq.monodromy (Path.Homotopic.Quotient.mk γ) c = ⟨y₀, hy₀⟩)
        (_ : ((α.map k.continuous).trans γ).Homotopic (γ.trans β))
        (d : q ⁻¹' {k (p e₀)})
        (_ : hq.monodromy (Path.Homotopic.Quotient.mk (α.map k.continuous)) c = d),
        hq.monodromy (Path.Homotopic.Quotient.mk γ) d = hq.monodromy (Path.Homotopic.Quotient.mk β) ⟨y₀, hy₀⟩ := by
      intro k l γ c _ hc hhom d hd
      rw [← hd, ← monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hhom,
        Path.Homotopic.Quotient.mk_trans, monodromy_trans_apply, hc]
    let df : q ⁻¹' {f (p e₀)} := ⟨lf (S e₀), by
      rw [Set.mem_preimage, Set.mem_singleton_iff, show q (lf (S e₀)) = f (p (S e₀)) from
        congrFun hlf _, ← hS0]⟩
    let dg : q ⁻¹' {g (p e₀)} := ⟨lg (S e₀), by
      rw [Set.mem_preimage, Set.mem_singleton_iff, show q (lg (S e₀)) = g (p (S e₀)) from
        congrFun hlg _, ← hS0]⟩
    have hf := key f lf γf a hlf0 ha hβf df (Subtype.ext hmf)
    have hg := key g lg γg b hlg0 hb hβg dg (Subtype.ext hmg)
    have hTa : (T (a : F)) = df := by
      rw [← hlf0]
      exact congrFun hTS e₀
    have hTy : (hq.monodromy (Path.Homotopic.Quotient.mk γf) df : F) = T y₀ := by
      have := monodromy_apply_deck hq T hT γf a
      rw [ha] at this
      rw [← this]
      exact congrArg (fun z => (hq.monodromy (Path.Homotopic.Quotient.mk γf) z : F)) (Subtype.ext hTa.symm)
    have hTg : (hq.monodromy (Path.Homotopic.Quotient.mk γg) ⟨T b, (congrFun hT b).trans b.2⟩ : F) = T y₀ := by
      rw [monodromy_apply_deck hq T hT γg b, hb]
    have : (⟨T b, (congrFun hT b).trans b.2⟩ : q ⁻¹' {g (p e₀)}) = dg := by
      apply (hq.monodromy_bijective (Path.Homotopic.Quotient.mk γg)).1
      apply Subtype.ext
      rw [hTg, ← hTy, hf, ← hg]
    show T (lg e₀) = lg (S e₀)
    rw [hlg0]
    exact congrArg Subtype.val this

end IsCoveringMap
