/-
The exchange of two copies of a representation acts on Thom classes by a sign.
-/
import Canon.Lemmas.KTheory.CoordinateSigns
import Canon.Lemmas.KTheory.PushForward.Values
import Canon.Lemmas.KTheory.SpinorSum
import Canon.Lemmas.FurtherProofs.PushForward.ThomForm

/-!
# The exchange of two copies of a representation

Let `V × W` and `V × ℝ^d` be representations of a compact group with spinors, `ℝ^d` with the trivial
action.  The exchange of the two copies of `V` multiplies the Thom class of the sum by the sign
`(-1)^d`, which is the sign of the dimension of `V`.  For the exchange is isotopic to minus one on
the second copy of `V`.  Minus one on `V × ℝ^d` keeps the Thom class, and minus one on `ℝ^d`
multiplies every class by `(-1)^d`.

## Main results

* `KTheory.CompactOperatorBundle.push_flipCoordinates`: signs of trivial coordinates.
* `KTheory.CompactOperatorBundle.push_exchangeCopies`: the isotopy.
* `KTheory.SpinorModule.push_neg_thomClass`: minus one on a representation with spinors.
* `KTheory.SpinorModule.push_exchange_thomClass`: the exchange of two copies.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- An equivariant map is a map of the trivial twistings. -/
theorem isBundleMap_equivariantMap (f : EquivariantMap G X Y) :
    IsBundleMap (trivialTwisting G X ℂ) (trivialTwisting G Y ℂ) f.1 fun r => (f.1 r.1, r.2) where
  continuous_map := (f.1.continuous.comp continuous_fst).prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g r := Prod.ext (f.2 g r.1) rfl

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- An equivariant involution is a homeomorphism. -/
theorem isHomeomorph_of_involutive {f : EquivariantMap G X X} (hf : Function.Involutive f.1) :
    IsHomeomorph f.1 :=
  (Homeomorph.mk ⟨f.1, f.1, hf, hf⟩ f.1.continuous f.1.continuous).isHomeomorph

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The push-forward along a composite of maps of trivial twistings. -/
theorem push_push_equivariantMap [T2Space Y] {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] {f : EquivariantMap G Y Z} {g : EquivariantMap G X Y}
    {h : EquivariantMap G X Z} [T2Space Z] (hf : IsOpenEmbedding f.1) (hg : IsOpenEmbedding g.1)
    (hh : IsOpenEmbedding h.1) (e : ∀ x, f.1 (g.1 x) = h.1 x)
    (z : equivariantK0 (trivialTwisting G X ℂ).action) :
    (isBundleMap_equivariantMap f).push hf ((isBundleMap_equivariantMap g).push hg z) =
      (isBundleMap_equivariantMap h).push hh z :=
  ((isBundleMap_equivariantMap f).push_push hf (isBundleMap_equivariantMap g) hg z).trans
    (((isBundleMap_equivariantMap f).comp (isBundleMap_equivariantMap g)).push_congr (hf.comp hg)
      (isBundleMap_equivariantMap h) hh (fun r => Prod.ext (e r.1) rfl) z)

variable [T2Space X]

/-- A reflection of trivial coordinates takes an untwisted class to the opposite class. -/
theorem push_reflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}
    (hv : ‖v‖ = 1) (j : EquivariantMap G (X × WithTrivialAction G E) (X × WithTrivialAction G E))
    (hj : ∀ y, j.1 y = (y.1, WithTrivialAction.mk (y.2.out - (2 * inner ℝ v y.2.out) • v)))
    (ho : IsOpenEmbedding j.1)
    {z : equivariantK0 (trivialTwisting G (X × WithTrivialAction G E) ℂ).action}
    (hz : z ∈ (trivialTwisting G (X × WithTrivialAction G E) ℂ).twistedK) :
    (isBundleMap_equivariantMap j).push ho z = -z := by
  let τ := trivialTwisting G X ℂ
  let a : EquivariantMap G (X × WithTrivialAction G E) X := EquivariantMap.fst
  have hab : ∀ y, a.1 (j.1 y) = a.1 y := fun y => by rw [hj]; rfl
  have hβ : IsBundleMap (trivialTwisting G (X × WithTrivialAction G E) ℂ) (τ.pullback a) id
      fun r => ⟨(r.1, (r.1.1, r.2)), rfl⟩ :=
    ⟨Continuous.subtype_mk (by fun_prop) _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hγ : IsBundleMap (τ.pullback a) (trivialTwisting G (X × WithTrivialAction G E) ℂ) id
      fun q => (q.1.1, q.1.2.2) :=
    ⟨(continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)),
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hγβ : ∀ w, hγ.push .id (hβ.push .id w) = w := fun w =>
    (hγ.push_push .id hβ .id w).trans ((hγ.comp hβ).push_eq_self _ (fun _ => rfl) w)
  have h := congrArg (hγ.push .id) (τ.pushOpen_reflection hv j hj hab ho
    (hβ.push_mem_twistedK .id hz))
  rw [map_neg, hγβ, pushOpen_eq_push] at h
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (congrArg (hγ.push .id)
    ((τ.isBundleMap_frameMap a a j hab).push_push ho hβ .id z)).symm
  refine Eq.trans ?_ (hγ.push_push .id ((τ.isBundleMap_frameMap a a j hab).comp hβ) ho z).symm
  exact (isBundleMap_equivariantMap j).push_congr ho
    (hγ.comp ((τ.isBundleMap_frameMap a a j hab).comp hβ)) ho (fun _ => rfl) z

variable (G X) in
/-- The change of the signs of some coordinates. -/
def flipCoordinates {d : ℕ} (s : Finset (Fin d)) :
    EquivariantMap G (Suspended G X d) (Suspended G X d) :=
  ⟨⟨fun y => (y.1, WithTrivialAction.mk
    (WithLp.toLp 2 fun i => if i ∈ s then -y.2.out i else y.2.out i)), by
      refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      have h : Continuous fun y : Suspended G X d => y.2.out i :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
      split_ifs
      exacts [h.neg, h]⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [ContinuousSMul G X] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space X] in
/-- The change of signs is an involution. -/
theorem involutive_flipCoordinates {d : ℕ} (s : Finset (Fin d)) :
    Function.Involutive (flipCoordinates G X s).1 := fun y => by
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  change (if i ∈ s then -(if i ∈ s then -y.2.out i else y.2.out i) else
    if i ∈ s then -y.2.out i else y.2.out i) = y.2.out i
  split_ifs
  exacts [neg_neg _, rfl]

/-- **The change of the signs of some coordinates** multiplies a class by the sign of their
number. -/
theorem push_flipCoordinates {d : ℕ} (s : Finset (Fin d))
    {z : equivariantK0 (trivialTwisting G (Suspended G X d) ℂ).action}
    (hz : z ∈ (trivialTwisting G (Suspended G X d) ℂ).twistedK) :
    (isBundleMap_equivariantMap (flipCoordinates G X s)).push
      (isHomeomorph_of_involutive (involutive_flipCoordinates s)).isOpenEmbedding z =
        (-1 : ℤ) ^ s.card • z := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_smul]
    exact (isBundleMap_equivariantMap (flipCoordinates G X ∅)).push_eq_self _
      (fun r => Prod.ext (Prod.ext rfl (PiLp.ext fun i => if_neg (Finset.notMem_empty i))) rfl) z
  | insert i s hi ih =>
    have hr : ∀ y : Suspended G X d, (flipCoordinates G X {i}).1 y = (y.1, WithTrivialAction.mk
        (y.2.out - (2 * inner ℝ (EuclideanSpace.single i (1 : ℝ)) y.2.out) •
          EuclideanSpace.single i 1)) := fun y => by
      refine Prod.ext rfl (PiLp.ext fun k => ?_)
      change (if k ∈ ({i} : Finset (Fin d)) then -y.2.out k else y.2.out k) = (y.2.out - (2 *
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) y.2.out) • EuclideanSpace.single i (1 : ℝ)) k
      by_cases h : k = i
      · subst h
        simp [EuclideanSpace.inner_single_left]
        ring
      · simp [h]
    have h := push_reflection (v := EuclideanSpace.single i (1 : ℝ)) (by simp)
      (flipCoordinates G X {i}) hr
      (isHomeomorph_of_involutive (involutive_flipCoordinates {i})).isOpenEmbedding
      (zsmul_mem hz ((-1 : ℤ) ^ s.card))
    rw [Finset.card_insert_of_notMem hi, pow_succ', neg_one_mul, neg_smul, ← h, ← ih]
    refine (push_push_equivariantMap _ _ _ (fun y => ?_) z).symm
    refine Prod.ext rfl (PiLp.ext fun k => ?_)
    change (if k ∈ ({i} : Finset (Fin d)) then -(if k ∈ s then -y.2.out k else y.2.out k) else
      if k ∈ s then -y.2.out k else y.2.out k) = if k ∈ insert i s then -y.2.out k else y.2.out k
    by_cases h : k = i
    · subst h
      simp [hi]
    · simp [h]

section exchange

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [TopologicalSpace W] [MulAction G W] [TopologicalSpace Z] [MulAction G Z]

variable (G V W Z) in
/-- The exchange of the two copies of `V` in `(V × W) × (V × Z)`. -/
def exchangeCopies : EquivariantMap G ((V × W) × (V × Z)) ((V × W) × (V × Z)) :=
  ⟨⟨fun y => ((y.2.1, y.1.2), (y.1.1, y.2.2)), by fun_prop⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup V]
  [Module ℝ V] in
/-- The exchange is an involution. -/
theorem involutive_exchangeCopies : Function.Involutive (exchangeCopies G V W Z).1 := fun _ => rfl

/-- A reflection of the plane of the two copies. -/
def reflectCopies (u : Circle) (y : (V × W) × (V × Z)) : (V × W) × (V × Z) :=
  (((u : ℂ).re • y.1.1 + (u : ℂ).im • y.2.1, y.1.2),
    ((u : ℂ).im • y.1.1 + (-(u : ℂ).re) • y.2.1, y.2.2))

omit [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Z] in
/-- The reflections are involutions. -/
theorem involutive_reflectCopies (u : Circle) :
    Function.Involutive (reflectCopies u : (V × W) × (V × Z) → _) := fun y => by
  have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · change (u : ℂ).re • ((u : ℂ).re • y.1.1 + (u : ℂ).im • y.2.1) +
      (u : ℂ).im • ((u : ℂ).im • y.1.1 + (-(u : ℂ).re) • y.2.1) = y.1.1
    linear_combination (norm := module) hu • y.1.1
  · change (u : ℂ).im • ((u : ℂ).re • y.1.1 + (u : ℂ).im • y.2.1) +
      (-(u : ℂ).re) • ((u : ℂ).im • y.1.1 + (-(u : ℂ).re) • y.2.1) = y.2.1
    linear_combination (norm := module) hu • y.2.1

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- The reflections depend continuously on the angle. -/
theorem continuous_reflectCopies :
    Continuous fun q : ((V × W) × (V × Z)) × Circle => reflectCopies q.2 q.1 := by
  have h : Continuous fun q : ((V × W) × (V × Z)) × Circle => (q.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hr := Complex.continuous_re.comp h
  have hi := Complex.continuous_im.comp h
  have h₁ : Continuous fun q : ((V × W) × (V × Z)) × Circle => q.1.1.1 := by fun_prop
  have h₂ : Continuous fun q : ((V × W) × (V × Z)) × Circle => q.1.2.1 := by fun_prop
  exact (((hr.smul h₁).add (hi.smul h₂)).prodMk (by fun_prop)).prodMk
    (((hi.smul h₁).add (hr.neg.smul h₂)).prodMk (by fun_prop))

variable [ContinuousSMul G V] [ContinuousSMul G W] [ContinuousSMul G Z] [T2Space V] [T2Space W]
  [T2Space Z]

/-- **The exchange of two copies of a representation is isotopic to minus one on the second
copy.** -/
theorem push_exchangeCopies
    (hG : ∀ (g : G) (a b : ℝ) (v w : V), a • g • v + b • g • w = g • (a • v + b • w))
    {f : EquivariantMap G ((V × W) × (V × Z)) ((V × W) × (V × Z))}
    (hf : ∀ y, f.1 y = (y.1, (-y.2.1, y.2.2))) (ho : IsOpenEmbedding f.1)
    {z : equivariantK0 (trivialTwisting G ((V × W) × (V × Z)) ℂ).action}
    (hz : z ∈ (trivialTwisting G ((V × W) × (V × Z)) ℂ).twistedK) :
    (isBundleMap_equivariantMap (exchangeCopies G V W Z)).push
        (isHomeomorph_of_involutive involutive_exchangeCopies).isOpenEmbedding z =
      (isBundleMap_equivariantMap f).push ho z := by
  have hm := continuous_reflectCopies (V := V) (W := W) (Z := Z)
  let j (u : Circle) : EquivariantMap G ((V × W) × (V × Z)) ((V × W) × (V × Z)) :=
    ⟨⟨reflectCopies u, hm.comp (continuous_id.prodMk continuous_const)⟩, fun g y =>
      Prod.ext (Prod.ext (hG g _ _ _ _) rfl) (Prod.ext (hG g _ _ _ _) rfl)⟩
  have hj (u : Circle) : IsOpenEmbedding (j u).1 :=
    (isHomeomorph_of_involutive (f := j u) (involutive_reflectCopies u)).isOpenEmbedding
  have hJ : IsOpenEmbedding fun q : ((V × W) × (V × Z)) × Circle => ((j q.2).1 q.1, q.2) :=
    (Homeomorph.mk ⟨fun q => (reflectCopies q.2 q.1, q.2), fun q => (reflectCopies q.2 q.1, q.2),
      fun q => Prod.ext (involutive_reflectCopies q.2 q.1) rfl,
      fun q => Prod.ext (involutive_reflectCopies q.2 q.1) rfl⟩
        (hm.prodMk continuous_snd) (hm.prodMk continuous_snd)).isOpenEmbedding
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hiso := IsBundleMap.push_eq_of_isotopy (fun u => isBundleMap_equivariantMap (j u)) hj
    ((hm.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)) hJ hz ⟨Complex.I, by simp [Submonoid.unitSphere]⟩ 1
  have hi (y : (V × W) × (V × Z)) : (exchangeCopies G V W Z).1 y =
      (j ⟨Complex.I, by simp [Submonoid.unitSphere]⟩).1 y := by
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
    · change y.2.1 = Complex.I.re • y.1.1 + Complex.I.im • y.2.1
      simp
    · change y.1.1 = Complex.I.im • y.1.1 + (-Complex.I.re) • y.2.1
      simp
  have h₁ (y : (V × W) × (V × Z)) : (j 1).1 y = f.1 y := by
    rw [hf]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
    · change (1 : ℂ).re • y.1.1 + (1 : ℂ).im • y.2.1 = y.1.1
      simp
    · change (1 : ℂ).im • y.1.1 + (-(1 : ℂ).re) • y.2.1 = -y.2.1
      simp
  exact ((isBundleMap_equivariantMap (exchangeCopies G V W Z)).push_congr _
    (isBundleMap_equivariantMap (j ⟨Complex.I, _⟩)) (hj _) (fun q => Prod.ext (hi q.1) rfl)
      z).trans (hiso.trans ((isBundleMap_equivariantMap (j 1)).push_congr (hj 1)
        (isBundleMap_equivariantMap f) ho (fun q => Prod.ext (h₁ q.1) rfl) z))

end exchange

end CompactOperatorBundle

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)

open Matrix in
/-- **Minus one on a representation with spinors** takes the Thom class to itself. -/
theorem push_neg_thomClass {f : EquivariantMap G V V} (hf : ∀ v, f.1 v = -v)
    (ho : IsOpenEmbedding f.1) :
    (isBundleMap_equivariantMap f).push ho S.thomClass = S.thomClass := by
  have hh : IsHomeomorph f.1 := isHomeomorph_of_involutive fun v => by rw [hf, hf, neg_neg]
  let e : V ≃L[ℝ] V :=
    { LinearEquiv.neg ℝ with
      continuous_toFun := f.1.continuous.congr hf
      continuous_invFun := f.1.continuous.congr hf }
  have he : ∀ (g : G) v, e (g • v) = ContinuousMonoidHom.id G g • e v := fun g v => by
    have h := f.2 g v
    rwa [hf, hf] at h
  have hc : IsProperSymbol S.evenRep S.oddRep (fun v => -S.halfClifford v) q := by
    refine ⟨S.isProperSymbol.continuous_symbol.neg, S.continuous_form, S.form_nonneg,
      S.isProperSymbol.tendsto, fun v => ?_, fun v => ?_, fun g v => ?_, S.form_smul⟩
    · rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        S.isProperSymbol.conjTranspose_mul]
    · rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        S.isProperSymbol.mul_conjTranspose]
    · rw [Matrix.mul_neg, Matrix.neg_mul, S.isProperSymbol.equivariant]
  have hT : (S.transport (.id G) e he).thomClass = S.thomClass := by
    refine injective_map_scalarValues ((S.transport (.id G) e he).map_thomClass.trans
      (Eq.trans ?_ S.map_thomClass.symm))
    refine Eq.trans ?_ (S.isProperSymbol.symbolClass_conj hc 1 (-1) (by simp) (by simp) (by simp)
      (by simp) (fun _ => by rw [mul_one, one_mul]) (fun _ => by rw [mul_neg, neg_mul, mul_one,
        one_mul]) (fun v => by rw [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.one_mul]) S.continuous_evenRep
          S.continuous_oddRep S.continuous_evenRep S.continuous_oddRep)
    exact symbolClass_congr (ρ := S.evenRep) (π := S.oddRep) (c := fun v => S.halfClifford (-v))
      (q := fun v => q (-v)) (S.transport (.id G) e he).isProperSymbol hc
      (funext fun v => by rw [halfClifford, map_neg]; rfl)
      (funext fun v => by rw [← S.norm_rowCoord_sq, map_neg, norm_neg, S.norm_rowCoord_sq]) _ _
  have h := (isBundleMap_equivariantMap f).push_k0Map hh (isBundleMap_trivial f) hh.isProperMap
    (fun _ => rfl) S.thomClass
  rwa [S.k0Map_thomClass (.id G) e he (isBundleMap_trivial f) hh.isProperMap fun v => hf v,
    hT] at h

section exchange

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [MulAction G W] {d : ℕ}
  {r : V × W → ℝ} {r' : Suspended G V d → ℝ} (T : SpinorModule G (V × W) r)
  (T' : SpinorModule G (Suspended G V d) r')

/-- Minus one on `V` multiplies the Thom class of spinors of `V × ℝ^d` by the sign of `d`. -/
theorem push_neg_fst_thomClass {f : EquivariantMap G (Suspended G V d) (Suspended G V d)}
    (hf : ∀ y, f.1 y = (-y.1, y.2)) (ho : IsOpenEmbedding f.1) :
    (isBundleMap_equivariantMap f).push ho T'.thomClass = (-1 : ℤ) ^ d • T'.thomClass := by
  let k := flipCoordinates G V (Finset.univ : Finset (Fin d))
  have hk := (isHomeomorph_of_involutive
    (involutive_flipCoordinates (G := G) (X := V) (Finset.univ : Finset (Fin d)))).isOpenEmbedding
  have hk' : ∀ y, k.1 y = (y.1, -y.2) := fun y => Prod.ext rfl (PiLp.ext fun i => by
    change (if i ∈ (Finset.univ : Finset (Fin d)) then -y.2.out i else y.2.out i) = -y.2.out i
    rw [if_pos (Finset.mem_univ i)])
  let g : EquivariantMap G (Suspended G V d) (Suspended G V d) := ⟨f.1.comp k.1, fun a y =>
    (congrArg f.1 (k.2 a y)).trans (f.2 a _)⟩
  have hg : ∀ y, g.1 y = -y := fun y => by
    change f.1 (k.1 y) = -y
    rw [hf, hk']
    rfl
  have h := push_push_equivariantMap (h := f) (isHomeomorph_of_involutive fun y => by
    rw [hg, hg, neg_neg]).isOpenEmbedding hk ho (fun y => by
      rw [hg, hk', hf]
      exact Prod.ext rfl (neg_neg y.2)) T'.thomClass
  rw [← h, push_flipCoordinates _ T'.augmentation_thomClass_eq_zero, map_zsmul,
    T'.push_neg_thomClass hg, Finset.card_univ, Fintype.card_fin]

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space W] [ContinuousSMul G W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]

include T in
omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G V] [ContinuousSMul G W] in
/-- The group acts linearly on a summand of a representation with spinors. -/
theorem exists_linearMap_smul_fst (g : G) : ∃ f : V →ₗ[ℝ] V, ∀ v, f v = g • v := by
  obtain ⟨f, hf⟩ := T.exists_linearMap_smul g
  exact ⟨LinearMap.fst ℝ V W ∘ₗ f ∘ₗ LinearMap.inl ℝ V W, fun v => congrArg Prod.fst (hf (v, 0))⟩

/-- **The exchange of two copies of a representation** multiplies the Thom class of the sum by the
sign of the dimension. -/
theorem push_exchange_thomClass :
    (isBundleMap_equivariantMap
          (exchangeCopies G V W (WithTrivialAction G (EuclideanSpace ℝ (Fin d))))).push
        (isHomeomorph_of_involutive involutive_exchangeCopies).isOpenEmbedding
        (T.prod T').thomClass =
      (-1 : ℤ) ^ d • (T.prod T').thomClass := by
  have := T.finiteDimensional
  have : FiniteDimensional ℝ V := .of_injective (LinearMap.inl ℝ V W) LinearMap.inl_injective
  have : FiniteDimensional ℝ W := .of_injective (LinearMap.inr ℝ V W) LinearMap.inr_injective
  have : LocallyCompactSpace V :=
    (toEuclidean (E := V)).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace W :=
    (toEuclidean (E := W)).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin d)))
  have hG (g : G) (a b : ℝ) (v w : V) : a • g • v + b • g • w = g • (a • v + b • w) := by
    obtain ⟨f, hf⟩ := T.exists_linearMap_smul_fst g
    rw [← hf, ← hf, ← hf, map_add, map_smul, map_smul]
  let r : EquivariantMap G (Suspended G V d) (Suspended G V d) :=
    ⟨⟨fun y => (-y.1, y.2), by fun_prop⟩, fun g y => Prod.ext (by
      have h := hG g (-1) 0 y.1 0
      simp only [neg_smul, one_smul, zero_smul, add_zero] at h
      exact h) rfl⟩
  have hr : IsOpenEmbedding r.1 :=
    (isHomeomorph_of_involutive (f := r) fun y => Prod.ext (neg_neg _) rfl).isOpenEmbedding
  let f : EquivariantMap G ((V × W) × Suspended G V d) ((V × W) × Suspended G V d) :=
    ⟨⟨fun y => (y.1, r.1 y.2), by fun_prop⟩, fun g y => Prod.ext rfl (r.2 g y.2)⟩
  have hf : IsOpenEmbedding f.1 := IsOpenEmbedding.id.prodMap hr
  have hid : IsBundleMap (trivialTwisting G (V × W) ℂ) (trivialTwisting G (V × W) ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := T.isProduct_thomClass T'
  have h := hp.push (μ' := trivialPairing G (V × W) (Suspended G V d)) hid
    (isBundleMap_equivariantMap r) (isBundleMap_equivariantMap f) .id hr hf rfl rfl
    (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [push_id, T'.push_neg_fst_thomClass (fun _ => rfl)] at h
  exact (push_exchangeCopies hG (fun _ => rfl) hf
    (T.prod T').augmentation_thomClass_eq_zero).trans (h.unique (hp.zsmul_snd ((-1) ^ d)))

end exchange

end SpinorModule

end KTheory
