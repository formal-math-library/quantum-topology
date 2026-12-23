import Canon.Lemmas.HigherFusion.Ribbon.Framings.Basic

/-!
# Operators on solidly framed constructible bundles

Solid framings of constructible bundles over the simplex pull back along smooth maps of the
parameters and along the operators of the simplex.

## Main definitions

* `HigherFusion.WalledBundle.SolidFraming.pull`, `HigherFusion.WalledBundle.SolidFraming.reindex`:
  the two kinds of operators on framings.
* `HigherFusion.WalledBundle.Chain.SolidFraming.pull`,
  `HigherFusion.WalledBundle.Chain.SolidFraming.reindex`: those on framings of chains.
-/

open Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (lower unzipMap_mem_Ioc unzipMap_mem_face lower_mem_face)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam unzipPoint unzipPoint_lower)

variable {P Q Q' : ParameterSpace} {m n q : ℕ}

namespace WalledFamily.IsTangentMap

variable {W : WalledFamily Q} {φ : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}

/-- Maps of the tangent spaces pull back along maps of the parameters. -/
theorem pull (h : W.IsTangentMap φ) {g : Q'.Point → Q.Point} (hg : IsSmooth g) :
    (W.pull g).IsTangentMap fun x => φ ((x.1.1, g x.1.2), x.2) where
  eq_zero x := h.eq_zero ((x.1.1, g x.1.2), x.2)
  continuousOn := h.continuousOn.comp (((continuous_fst.comp' continuous_fst).prodMk
    (hg.continuous.comp' (continuous_snd.comp' continuous_fst))).prodMk
      continuous_snd).continuousOn fun _ hx => hx
  exists_matrix w := h.exists_matrix (w.1, g w.2)

/-- Maps of the tangent spaces restrict to the part of the family over a set of parameters. -/
theorem over (h : W.IsTangentMap φ) (D : Set Q.Point) :
    (W.inter {w | w.2 ∈ D}).IsTangentMap
      ({x : Q.Points W.dim × (Fin W.dim → ℝ) | x.1.2 ∈ D}.indicator φ) := by
  have e {x : Q.Points W.dim × (Fin W.dim → ℝ)} (hx : x.1.2 ∈ D) :
      x ∈ (W.inter {w | w.2 ∈ D}).tangents ↔ x ∈ W.tangents := by
    simp [tangents, hx]
  have hD {x : Q.Points W.dim × (Fin W.dim → ℝ)} (hx : x ∈ (W.inter {w | w.2 ∈ D}).tangents) :=
    indicator_of_mem (s := {x : Q.Points W.dim × (Fin W.dim → ℝ) | x.1.2 ∈ D}) hx.1.2 φ
  refine ⟨fun x hx => indicator_apply_eq_zero.2 fun hD => h.eq_zero x fun h => hx ((e hD).2 h),
    (h.continuousOn.mono fun x hx => (e hx.1.2).1 hx).congr fun x hx => hD hx, fun w => ?_⟩
  obtain ⟨A, hA⟩ := h.exists_matrix w
  exact ⟨A, fun v hv => (hD hv).trans (hA v ((e hv.1.2).1 hv))⟩

end WalledFamily.IsTangentMap

namespace WalledBundle

namespace SolidFraming

/-- The solid framing over the parameters `P` given by one over `Q`. -/
def pull {B : WalledBundle Q n} (φ : B.SolidFraming) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    (B.pull g hg).SolidFraming where
  map j x := φ.map j ((x.1.1, g x.1.2.1, x.1.2.2), x.2)
  isTangentMap j := (φ.isTangentMap j).pull (isSmooth_pullParam hg j)
  injOn j w := φ.injOn j (w.1, g w.2.1, w.2.2)
  link i j h x := φ.link i j h ((x.1.1, g x.1.2.1, x.1.2.2), x.2)

variable {B : WalledBundle P n} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : B.SolidFraming)

/-- The images of the tangent vectors of a restriction. -/
def reindexMap (j : Fin (m + 1)) : (P.prod (cube j)).Points (B.unzip (θ j)).dim ×
    (Fin (B.unzip (θ j)).dim → ℝ) → Fin 3 → ℝ :=
  {x | x.1.2 ∈ overCube P j}.indicator fun x => φ.map (θ j) (unzipPoint θ j x.1, x.2)

/-- They are those of the vectors under them. -/
theorem reindexMap_of_mem {j : Fin (m + 1)} {x : (P.prod (cube j)).Points (B.unzip (θ j)).dim ×
    (Fin (B.unzip (θ j)).dim → ℝ)} (hx : x.1.2 ∈ overCube P j) :
    φ.reindexMap θ j x = φ.map (θ j) (unzipPoint θ j x.1, x.2) := by
  rw [reindexMap, indicator_of_mem]
  exact hx

/-- Elsewhere they are zero. -/
theorem reindexMap_of_notMem {j : Fin (m + 1)} {x : (P.prod (cube j)).Points (B.unzip (θ j)).dim ×
    (Fin (B.unzip (θ j)).dim → ℝ)} (hx : x.1.2 ∉ overCube P j) : φ.reindexMap θ j x = 0 := by
  rw [reindexMap, indicator_of_notMem]
  exact hx

/-- The restriction of a solid framing along an operator of the simplex. -/
def reindex : (B.reindex θ).SolidFraming where
  map := φ.reindexMap θ
  isTangentMap j := ((φ.isTangentMap (θ j)).pull (isSmooth_unzipParam θ j)).over (overCube P j)
  injOn j w hw hj := by
    have h := φ.injOn (θ j) (unzipPoint θ j w) hw.1 (unzipMap_mem_Ioc θ j hj)
    have e : ((B.reindex θ).unzip j).tangent w = (B.unzip (θ j)).tangent (unzipPoint θ j w) :=
      WalledFamily.tangent_over (W := B.reindexFamily θ j) hw.2
    exact e ▸ h.congr fun v _ => (φ.reindexMap_of_mem θ (x := (w, v)) hw.2).symm
  link i j h x hx hi L hL := by
    have hl := fun y (hy : (y, x.1.2) ∈ ((B.reindex θ).unzip j).space) =>
      B.reindex_of_mem θ h (w := (y, x.1.2)) ⟨hy.1, hi⟩
    have H := φ.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x.1, x.2)
      ⟨hx.1.1, tangentConeAt_mono (fun y hy => hy.1) hx.2⟩ (unzipMap_mem_face θ h hi) L
        ((hL.congr (fun y hy => (hl y hy).symm) (hl x.1.1 hx.1).symm).mono fun y hy => ⟨hy, hx.1.2⟩)
    rw [φ.reindexMap_of_mem θ hx.1.2, H, φ.reindexMap_of_mem θ (j := i)
      (x := ((_, x.1.2.1, lower h x.1.2.2), L x.2)) (lower_mem_face h hi).1, unzipPoint_lower]
    exact congrArg (fun y => φ.map (θ i) ((y, _), L x.2)) (hl x.1.1 hx.1).symm

end SolidFraming

namespace Chain.SolidFraming

/-- The solid framing of a chain over the parameters `P` given by one over `Q`. -/
def pull {c : Chain Q q n} (φ : c.SolidFraming) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    (c.pull g hg).SolidFraming where
  framing a := (φ.framing a).pull g hg
  iso a b j x := φ.iso a b j ((x.1.1, g x.1.2.1, x.1.2.2), x.2)

variable {c : Chain P q n} (φ : c.SolidFraming)

/-- The solid framings of some of the bundles of a chain. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) : (c.select β).SolidFraming where
  framing a := φ.framing (β a)
  iso a b := φ.iso (β a) (β b)

variable (θ : Fin (m + 1) →o Fin (n + 1))

/-- The restriction of a solid framing of a chain along an operator of the simplex. -/
def reindex : (c.reindex θ).SolidFraming where
  framing a := (φ.framing a).reindex θ
  iso a b j x hx L hL := by
    have hl := fun y (hy : (y, x.1.2) ∈ c.reindexSpace θ a j) => c.reindexIso_of_mem θ a b hy
    have H := φ.iso a b (θ j) (unzipPoint θ j x.1, x.2)
      ⟨hx.1.1, tangentConeAt_mono (fun y hy => hy.1) hx.2⟩ L
        ((hL.congr (fun y hy => (hl y hy).symm) (hl x.1.1 hx.1).symm).mono fun y hy => ⟨hy, hx.1.2⟩)
    refine ((φ.framing a).reindexMap_of_mem θ hx.1.2).trans (H.trans ?_)
    refine .trans ?_ ((φ.framing b).reindexMap_of_mem θ (j := j)
      (x := ((_, x.1.2), L x.2)) hx.1.2).symm
    exact congrArg (fun y => (φ.framing b).map (θ j) ((y, _), L x.2)) (hl x.1.1 hx.1).symm

end Chain.SolidFraming

end WalledBundle

end HigherFusion

end
