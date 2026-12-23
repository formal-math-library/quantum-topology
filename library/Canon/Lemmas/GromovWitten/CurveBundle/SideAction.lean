/-
Torus actions on the vectors at all vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.FibreMap
import Canon.Lemmas.GromovWitten.CurveBundle.TorusAction
import Canon.Lemmas.GromovWitten.Orbibundle.ActionSum

/-!
# Torus actions at all vertices

Torus actions on curve bundles at the vertices of a fixed map give a linear action on the orbibundle
of the families of vectors.  Its Euler class is multiplicative in direct sums.

## Main definitions

* `GromovWitten.CurveBundle.torusAction`: the action on the vectors at all vertices.
* `GromovWitten.CurveBundle.sidesMap`: maps of the vectors at every vertex together.

## Main results

* `GromovWitten.CurveBundle.mem_range_zero_of_torusAction`: the unit circle fixes only the zero
  vectors if no weight is zero.
* `GromovWitten.CurveBundle.euler_torusAction_sum`: the Euler class of a direct sum.
* `GromovWitten.CurveBundle.torusAction_dilation`: the action of the scalars on the vectors at the
  vertices over `0` and `∞`.
-/

open Set StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

/-- A linear action is determined by the maps of the total space. -/
theorem Orbibundle.LinearAction.ext_act {D r : ℕ} {B : Type} [TopologicalSpace B]
    {chart : B → OrbifoldChart D B} {w : Fin r → ℕ} {E : Orbibundle chart w}
    {ρ σ : E.LinearAction} (h : ∀ t x, ρ.act t x = σ.act t x) : ρ = σ := by
  obtain ⟨act, _, _, _, _⟩ := ρ
  obtain ⟨act', _, _, _, _⟩ := σ
  obtain rfl : act = act' := funext fun t => funext (h t)
  rfl

namespace CurveBundle

variable {a b : ℕ} {g n : Fin a ⊕ Fin b → ℕ} {ι ι' : Fin a ⊕ Fin b → Type} [∀ v, Fintype (ι v)]
  [∀ v, Fintype (ι' v)] {w : ∀ v, ι v → ℕ} {w' : ∀ v, ι' v → ℕ}
  {V : ∀ v, CurveBundle (g v) (n v) (w v)} {V' : ∀ v, CurveBundle (g v) (n v) (w' v)}
  (hw : ∀ v i, 0 < w v i) (hw' : ∀ v i, 0 < w' v i) (hg : ∀ v, 2 < 2 * g v + n v)

/-! ### Maps at every vertex -/

section sidesMap

variable (φ : ∀ v, C((V v).Total, (V' v).Total))

/-- Maps of the vectors at every vertex, as a map of the families of vectors. -/
def sidesMap : C((sides V hw hg).Total, (sides V' hw' hg).Total) where
  toFun x := sidesTotal V' hw' hg fun v => φ v ((sidesTotal V hw hg).symm x v)
  continuous_toFun := by fun_prop

theorem sidesMap_sidesTotal (y : ∀ v, (V v).Total) :
    sidesMap hw hw' hg φ (sidesTotal V hw hg y) = sidesTotal V' hw' hg fun v => φ v (y v) :=
  congrArg (fun y : ∀ v, (V v).Total => sidesTotal V' hw' hg fun v => φ v (y v))
    ((sidesTotal V hw hg).symm_apply_apply y)

variable {φ}

theorem proj_sidesMap (h : ∀ v x, (φ v x).proj = x.proj) (x : (sides V hw hg).Total) :
    (sides V' hw' hg).proj (sidesMap hw hw' hg φ x) = (sides V hw hg).proj x := by
  obtain ⟨y, rfl⟩ := (sidesTotal V hw hg).surjective x
  rw [sidesMap_sidesTotal, proj_sidesTotal, proj_sidesTotal]
  exact congrArg (VertexChart.toSmallSides g n) (funext fun v => h v (y v))

/-- Linear maps of the fibres at every vertex are linear on the fibres of the orbibundles. -/
theorem isFibreLinear_sidesMap {f : ∀ v C, (V v).fibre C →ₗ[ℂ] (V' v).fibre C}
    (h : ∀ v {C} (x : (V v).fibre C), φ v (.mk x) = .mk (f v C x)) :
    Orbibundle.IsFibreLinear (sides V hw hg) (sides V' hw' hg) (sidesMap hw hw' hg φ) := by
  have h1 v : Orbibundle.IsFibreLinear ((V v).small (hw v) (hg v)) ((V' v).small (hw' v) (hg v))
      fun x => (V' v).smallTotal (hw' v) (hg v) (φ v (((V v).smallTotal (hw v) (hg v)).symm x)) :=
    isFibreLinear_small _ fun x => by
      rw [Homeomorph.symm_apply_apply, h]
  exact ((Orbibundle.IsFibreLinear.piMk fun i => (h1 (.inl i)).comp (.eval _ i)).comp
    (.fst _ _)).prodMk ((Orbibundle.IsFibreLinear.piMk fun i => (h1 (.inr i)).comp
      (.eval _ i)).comp (.snd _ _))

end sidesMap

/-! ### Actions at every vertex -/

variable {k : ∀ v, ι v → ℤ} {k' : ∀ v, ι' v → ℤ} (A : ∀ v, (V v).TorusAction (k v))
  (A' : ∀ v, (V' v).TorusAction (k' v))

/-- **The action on the vectors at all vertices.** -/
def torusAction : (sides V hw hg).LinearAction :=
  (Orbibundle.LinearAction.pi fun i => (A (.inl i)).toLinearAction (hw _) (hg _)).prod
    (Orbibundle.LinearAction.pi fun i => (A (.inr i)).toLinearAction (hw _) (hg _))

/-- It acts on each vector of a family. -/
theorem torusAction_sidesTotal (t : ℂˣ) (x : ∀ v, (V v).Total) :
    (torusAction hw hg A).act t (sidesTotal V hw hg x) =
      sidesTotal V hw hg fun v => (A v).total t (x v) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg (fun y => (V (.inl i)).smallTotal _ _ ((A _).total t y))
      (((V (.inl i)).smallTotal _ _).symm_apply_apply _)
  · exact congrArg (fun y => (V (.inr i)).smallTotal _ _ ((A _).total t y))
      (((V (.inr i)).smallTotal _ _).symm_apply_apply _)

/-- Equivariant maps at every vertex are equivariant. -/
theorem sidesMap_torusAction {φ : ∀ v, C((V v).Total, (V' v).Total)} {t : ℂˣ}
    (h : ∀ v x, φ v ((A v).total t x) = (A' v).total t (φ v x)) (x : (sides V hw hg).Total) :
    sidesMap hw hw' hg φ ((torusAction hw hg A).act t x) =
      (torusAction hw' hg A').act t (sidesMap hw hw' hg φ x) := by
  obtain ⟨y, rfl⟩ := (sidesTotal V hw hg).surjective x
  rw [torusAction_sidesTotal, sidesMap_sidesTotal, sidesMap_sidesTotal, torusAction_sidesTotal]
  exact congrArg (sidesTotal V' hw' hg) (funext fun v => h v (y v))

/-- **Only the zero vectors** are fixed by the unit circle when no weight is zero. -/
theorem mem_range_zero_of_torusAction (hk : ∀ v i, k v i ≠ 0) {x : (sides V hw hg).Total}
    (h : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → (torusAction hw hg A).act t x = x) :
    x ∈ range (sides V hw hg).zero := by
  obtain ⟨y, rfl⟩ := (sidesTotal V hw hg).surjective x
  exact (sidesTotal_mem_range_zero V hw hg).2 fun v => (A v).mem_range_zeroSection (hk v) (hg v)
    fun t ht => congrFun ((sidesTotal V hw hg).injective
      ((torusAction_sidesTotal hw hg A t y).symm.trans (h t ht))) v

/-- **The action of the scalars** on the vectors at the vertices over `0`, and by the inverse on
those at the vertices over `∞`. -/
theorem torusAction_dilation : torusAction hw hg (fun v => TorusAction.dilation (V v)
    (if v.isRight then -1 else 1)) = sidesAction V hw hg := by
  refine Orbibundle.LinearAction.ext_act fun t x => ?_
  obtain ⟨y, rfl⟩ := (sidesTotal V hw hg).surjective x
  rw [torusAction_sidesTotal, sidesAction_sidesTotal]
  refine congrArg (sidesTotal V hw hg) (funext fun v => ?_)
  obtain ⟨C, y, hy⟩ := (y v).exists_mk
  rw [← hy]
  refine congrArg (fun t : ℂˣ => Total.mk ((V v).dilate C t y)) ?_
  unfold FixedMaps.vertexScalar
  split_ifs
  exacts [zpow_neg_one t, zpow_one t]

/-! ### Direct sums -/

omit [∀ v, Fintype (ι v)] [∀ v, Fintype (ι' v)] in
include hw hw' in
/-- The weights of a direct sum are positive. -/
theorem sum_weight_pos (v : Fin a ⊕ Fin b) (i : ι v ⊕ ι' v) : 0 < Sum.elim (w v) (w' v) i := by
  rcases i with i | i
  exacts [hw v i, hw' v i]

variable (V V') in
/-- The vectors of the first summand. -/
abbrev sidesFst : C((sides (fun v => (V v).sum (V' v)) (sum_weight_pos hw hw') hg).Total,
    (sides V hw hg).Total) :=
  sidesMap _ hw hg fun _ => ⟨Total.fst, Total.continuous_fst⟩

variable (V V') in
/-- The vectors of the second summand. -/
abbrev sidesSnd : C((sides (fun v => (V v).sum (V' v)) (sum_weight_pos hw hw') hg).Total,
    (sides V' hw' hg).Total) :=
  sidesMap _ hw' hg fun _ => ⟨Total.snd, Total.continuous_snd⟩

/-- The vectors of a direct sum are pairs. -/
theorem isFibrewise_sidesFst_prodMk : Orbibundle.IsFibrewise
    (sides (fun v => (V v).sum (V' v)) (sum_weight_pos hw hw') hg)
    ((sides V hw hg).prod (sides V' hw' hg)) ((ContinuousMap.id _).prodMk (.id _))
    ((sidesFst V V' hw hw' hg).prodMk (sidesSnd V V' hw hw' hg)) where
  rank_eq := by
    simp only [Fintype.card_sum, Finset.sum_add_distrib]
    omega
  proj_apply x := Prod.ext
    (proj_sidesMap _ hw hg (fun _ x => Quotient.inductionOn x fun _ => rfl) x)
    (proj_sidesMap _ hw' hg (fun _ x => Quotient.inductionOn x fun _ => rfl) x)
  isFibreLinear := (isFibreLinear_sidesMap _ hw hg (f := fun _ _ => LinearMap.fst ℂ _ _)
    fun _ _ _ => rfl).prodMk (isFibreLinear_sidesMap _ hw' hg
      (f := fun _ _ => LinearMap.snd ℂ _ _) fun _ _ _ => rfl)
  mem_range_zero x hx := by
    obtain ⟨y, rfl⟩ := (sidesTotal _ (sum_weight_pos hw hw') hg).surjective x
    obtain ⟨c, hc⟩ := hx
    have h1 := (sidesTotal_mem_range_zero V hw hg).1
      ⟨c.1, (congrArg Prod.fst hc).trans (sidesMap_sidesTotal _ hw hg _ y)⟩
    have h2 := (sidesTotal_mem_range_zero V' hw' hg).1
      ⟨c.2, (congrArg Prod.snd hc).trans (sidesMap_sidesTotal _ hw' hg _ y)⟩
    refine (sidesTotal_mem_range_zero _ _ hg).2 fun v => ?_
    obtain ⟨C, x, hx⟩ := (y v).exists_mk
    have h3 := h1 v
    have h4 := h2 v
    rw [← hx] at h3 h4 ⊢
    exact Total.mk_mem_range_zeroSection.2 (Prod.ext (Total.mk_mem_range_zeroSection.1 h3)
      (Total.mk_mem_range_zeroSection.1 h4))

/-- **The Euler class of a direct sum** is the product of those of the summands. -/
theorem euler_torusAction_sum [∀ v, Nonempty (SmallModuli (g v) (n v))] :
    (torusAction (sum_weight_pos hw hw') hg fun v => (A v).sum (A' v)).euler =
      (torusAction hw hg A).euler * (torusAction hw' hg A').euler :=
  Orbibundle.euler_eq_mul (isFibrewise_sidesFst_prodMk hw hw' hg)
    (fun _ x => sidesMap_torusAction _ hw hg _ A (fun _ x => Quotient.inductionOn x fun _ => rfl) x)
    fun _ x => sidesMap_torusAction _ hw' hg _ A' (fun _ x => Quotient.inductionOn x fun _ => rfl) x

end CurveBundle

end GromovWitten
