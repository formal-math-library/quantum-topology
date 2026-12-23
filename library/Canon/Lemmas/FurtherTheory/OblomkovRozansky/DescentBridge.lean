import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictForm
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrictCochains
import Canon.OblomkovRozansky.ClosureInvariants
import Canon.OblomkovRozansky.ClosurePullback
import Canon.OblomkovRozansky.Descent.Sections
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# The strict form and the invariants of the Borel subgroup

A factorization `R` of zero on the points `((X, Y, v), Y')` has a complex of invariants of the Borel
subgroup `B`: the forms on the points `(b, ((X, Y, v), Y'))`.  If the regular maps `Y' ↦ R` are the
values of a factorization on the triples `(X, Y, v)`, then the sections of the strict form of that
factorization are the same complex.

## Main results

* `FurtherTheory.nonempty_strictSections_iso`: the isomorphism of the complexes.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

/-! ### The invariants -/

variable {n : ℕ} {P : MixedFactorization (freeTripleSpace n) fun _ => 0}
  {R : MixedFactorization (restrictedSpace n) fun _ => 0}
  (e : P.carrier ≃ₗ[ℂ] fibreMaps n R.carrier)

/-- The matrix `Y'` of a point `((X, Y, v), Y')`, in `𝔫`. -/
def strictPart (p : RestrictedPoint n) : (sliceFibre n).Point :=
  p.2

theorem strictPart_smul (h : EquivGroup Unit n 1) (p : RestrictedPoint n) :
    strictPart (h • p) = diagonalHom n h • strictPart p := Subtype.ext (by
  refine ((smul_Y' h p).trans ?_).trans (coe_smul_strictUpper (diagonalHom n h) p.2).symm
  simp [diagonalHom, FreeTriple.pairFactor, FreeTriple.matrixPart])

/-- The value at a matrix of `𝔫`. -/
def valueAt (A : (sliceFibre n).Point) : P.carrier →ₗ[ℂ] R.carrier where
  toFun u := (e u).1 A
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

/-- The form on the points `(b, ((X, Y, v), Y'))` of a section of the strict form. -/
def closureForm (m : (freeTripleSpace n).regularModule (strictObj P).carrier) :
    Finset (Root n 1) → (closureSpace n).Point → R.carrier :=
  fun V y => valueAt e (strictPart y.point) ((m.1 (moved y)).1 V y.b)

theorem b_comp_mem_closureRing {a : borelSubgroup n → ℂ} (ha : a ∈ borelRing n) :
    (fun y : ClosurePoint n => a y.b) ∈ closureRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | ⟨i, rfl⟩
    exacts [b_mem_closureRing p.1 p.2, bInv_mem_closureRing i]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem strict_comp_mem_closureRing {a : strictUpper n → ℂ} (ha : a ∈ strictRing n) :
    (fun y : ClosurePoint n => a (strictPart y.point)) ∈ closureRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact point_mem_closureRing (Y'_mem_restrictedRing p.1 p.2)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem closureForm_mem_cochains (m : (freeTripleSpace n).regularModule (strictObj P).carrier) :
    closureForm e m ∈ (closureSpace n).cochains R.carrier := fun V => by
  refine regularMaps_induction (P := fun f : FreeTriple n → (strictObj P).carrier =>
    (fun y : (closureSpace n).Point => valueAt e (strictPart y.point) ((f (moved y)).1 V y.b)) ∈
      regularMaps (closureRing n) R.carrier) m.2 (fun a ha w => ?_) fun f g hf hg => ?_
  · refine (congrArg (· ∈ regularMaps (closureRing n) R.carrier) (funext fun y =>
      map_smul (valueAt e (strictPart y.point)) (a (moved y)) (w.1 V y.b))).mpr
      (smul_mem_regularMaps (moved_mem ha) ?_)
    refine regularMaps_induction (P := fun f : borelSubgroup n → P.carrier =>
      (fun y : (closureSpace n).Point => valueAt e (strictPart y.point) (f y.b)) ∈
        regularMaps (closureRing n) R.carrier) (w.2.1 V) (fun c hc u => ?_) fun f g hf hg => ?_
    · refine (congrArg (· ∈ regularMaps (closureRing n) R.carrier) (funext fun y =>
        map_smul (valueAt e (strictPart y.point)) (c y.b) u)).mpr
        (smul_mem_regularMaps (b_comp_mem_closureRing hc) ?_)
      exact comp_mem_regularMaps (fun y : ClosurePoint n => strictPart y.point)
        (fun _ => strict_comp_mem_closureRing) (e u).2
    · refine (congrArg (· ∈ regularMaps (closureRing n) R.carrier) (funext fun y =>
        map_add (valueAt e (strictPart y.point)) (f y.b) (g y.b))).mpr (add_mem hf hg)
  · refine (congrArg (· ∈ regularMaps (closureRing n) R.carrier) (funext fun y =>
      map_add (valueAt e (strictPart y.point)) ((f (moved y)).1 V y.b) ((g (moved y)).1 V y.b))).mpr
      (add_mem hf hg)

variable {e} (hrep : ∀ h u A, (e (P.rep h u)).1 A = R.rep h ((e u).1 ((diagonalHom n h)⁻¹ • A)))

include hrep in
theorem valueAt_rep (h : EquivGroup Unit n 1) (u : P.carrier) (p : RestrictedPoint n) :
    valueAt e (strictPart p) (P.rep h u) = R.rep h (valueAt e (strictPart (h⁻¹ • p)) u) := by
  refine (hrep h u (strictPart p)).trans ?_
  rw [← map_inv, ← strictPart_smul]
  rfl

theorem moved_rootSubgroup (a : Root n 1) (t : ℂ) (y : (closureSpace n).Point) :
    moved ((rootSubgroup a t : EquivGroup Unit n 1)⁻¹ • y) = moved y := by
  rw [rootSubgroup_inv, moved_smul,
    show scalingPart n (rootSubgroup a (-t)) = 1 from rfl, one_smul]

/-- The second copy acts on the Borel subgroup as on the closure. -/
theorem translate_inv_eq {h : EquivGroup Unit n 2} (h₀ : h.2.1 0 = 1) (y : (closureSpace n).Point) :
    translate h⁻¹ y.b = ((restrictHom Unit n (innerCopy (1 : Fin 2)) h)⁻¹ • y).b := by
  show (h.2.1 0)⁻¹ * y.b * (h.2.1 1)⁻¹⁻¹ = y.b * (h.2.1 1)⁻¹⁻¹
  rw [h₀, inv_one, one_mul]

theorem translate_rootSubgroup (a : Root n 1) (t : ℂ) (y : (closureSpace n).Point) :
    translate (rootSubgroup (Root.inner (1 : Fin 2) a) t : EquivGroup Unit n 2)⁻¹ y.b =
      ((rootSubgroup a t : EquivGroup Unit n 1)⁻¹ • y).b := by
  have hc : (Root.inner (1 : Fin 2) a).copy = 1 := rfl
  rw [translate_inv_eq (by simp [rootSubgroup, hc]), restrictHom_rootSubgroup_map]

include hrep in
theorem mapRep_closureForm (m : (freeTripleSpace n).regularModule (strictObj P).carrier)
    (y : (closureSpace n).Point) (V : Finset (Root n 1)) (a : Root n 1) (t : ℂ) :
    valueAt e (strictPart y.point) (P.rep (restrictHom Unit n (innerCopy (1 : Fin 2))
        (rootSubgroup (Root.inner 1 a) t)) ((m.1 (moved y)).1 V
          (translate (rootSubgroup (Root.inner (1 : Fin 2) a) t : EquivGroup Unit n 2)⁻¹ y.b))) =
      R.rep (rootSubgroup a t)
        (closureForm e m V ((rootSubgroup a t : EquivGroup Unit n 1)⁻¹ • y)) := by
  have h := valueAt_rep hrep (rootSubgroup a t) ((m.1 (moved y)).1 V
    (translate (rootSubgroup (Root.inner (1 : Fin 2) a) t : EquivGroup Unit n 2)⁻¹ y.b)) y.point
  rw [translate_rootSubgroup] at h
  rw [closureForm, moved_rootSubgroup, translate_rootSubgroup]
  exact (congrArg (fun g => valueAt e (strictPart y.point) (P.rep g _))
    (restrictHom_rootSubgroup_map (innerCopy 1) a t)).trans h

theorem inv_smul_moved (y : (closureSpace n).Point) :
    borelIncl Unit n y.b⁻¹ • moved y = y.point.triple :=
  borelIncl_inv_smul (freeTripleSpace n) y.b y.point.triple

theorem forgetBorel_comap (T : Finset (Root n 1)) (y : (closureSpace n).Point) :
    (forgetBorel (freeTripleSpace n)).comap P.diff (T.map (Root.inner (1 : Fin 2)))
        ((actionProjection (freeTripleSpace n)).equiv.symm (moved y, y.b)) =
      P.diff T y.point.triple := by
  refine (congrFun (Forms.comap_apply_map _ P.diff T) _).trans ?_
  exact congrArg (P.diff T) (inv_smul_moved y)

theorem forgetElement_comap (T : Finset (Root n 1)) (y : (closureSpace n).Point) :
    (forgetElement n).comap R.diff T y = R.diff T y.point := by
  have hT : T = T.map (Root.mapCopy (forgetElement n).copies) := by
    refine (Finset.map_refl (s := T)).symm.trans (congrArg (fun f => T.map f) ?_)
    exact Function.Embedding.ext fun _ => rfl
  conv_lhs => rw [hT]
  exact congrFun (Forms.comap_apply_map _ R.diff T) _

theorem moved_torusPart (c : Fin n → ℂˣ) (y : (closureSpace n).Point) :
    moved ((strongIncl Unit n 1 (torusPart n c))⁻¹ • y) = moved y := by
  rw [← map_inv, moved_smul]
  exact one_smul (EquivGroup Unit n 1) (moved y)

include hrep in
/-- The torus of the second copy acts on the values as that of the closure. -/
theorem valueAt_torusAction (w : Finset (Root n 1) → borelSubgroup n → P.carrier) (c : Fin n → ℂˣ)
    (V : Finset (Root n 1)) (y : (closureSpace n).Point) :
    valueAt e (strictPart y.point) ((actionProjection (freeTripleSpace n)).torusAction
        ((forgetBorel (freeTripleSpace n)).pullRep P.rep) c w V y.b) =
      (monomialWeight Unit V (torusPart n c) : ℂ) • R.rep (strongIncl Unit n 1 (torusPart n c))
        (valueAt e (strictPart ((strongIncl Unit n 1 (torusPart n c))⁻¹ • y.point))
          (w V ((strongIncl Unit n 1 (torusPart n c))⁻¹ • y).b)) := by
  have h₂ : translate (strongIncl Unit n 2 (copyTorus Unit 1 c))⁻¹ y.b =
      ((strongIncl Unit n 1 (torusPart n c))⁻¹ • y).b := by
    rw [translate_inv_eq (by simp [copyTorus, strongIncl]), restrictHom_copyTorus_inner]
  have h := valueAt_rep hrep (strongIncl Unit n 1 (torusPart n c))
    (w V ((strongIncl Unit n 1 (torusPart n c))⁻¹ • y).b) y.point
  refine (map_smul (valueAt e (strictPart y.point)) _ _).trans (congrArg₂ (· • ·)
    (congrArg Units.val (monomialWeight_copyTorus_inner V c)) (Eq.trans ?_ h))
  show valueAt e (strictPart y.point) (P.rep (restrictHom Unit n (innerCopy (1 : Fin 2))
    (strongIncl Unit n 2 (copyTorus Unit 1 c)))
      (w V (translate (strongIncl Unit n 2 (copyTorus Unit 1 c))⁻¹ y.b))) = _
  rw [h₂, restrictHom_copyTorus_inner]

include hrep in
theorem closureForm_mem (m : (freeTripleSpace n).regularModule (strictObj P).carrier) :
    closureForm e m ∈ invariantSections R := by
  refine ⟨closureForm_mem_cochains e m, fun t => funext fun V => funext fun y => ?_⟩
  have ht : ((), t, 1) = torusPart n (t 0) :=
    Prod.ext rfl (Prod.ext (funext fun k => congrArg t (Subsingleton.elim k 0)) rfl)
  have hw : (actionProjection (freeTripleSpace n)).torusAction
      ((forgetBorel (freeTripleSpace n)).pullRep P.rep) (t 0) (m.1 (moved y)).1 =
        (m.1 (moved y)).1 := (m.1 (moved y)).2.2 (t 0)
  refine Eq.trans ?_ ((valueAt_torusAction hrep (m.1 (moved y)).1 (t 0) V y).symm.trans
    (congrArg (fun w : Finset (Root n 1) → borelSubgroup n → P.carrier =>
      valueAt e (strictPart y.point) (w V y.b)) hw))
  show (monomialWeight Unit V ((), t, 1) : ℂ) • R.rep (strongIncl Unit n 1 ((), t, 1))
    (closureForm e m V ((strongIncl Unit n 1 ((), t, 1))⁻¹ • y)) = _
  rw [ht, closureForm, moved_torusPart]
  rfl

/-! ### The inverse -/

/-- The point `(b, ((X, Y, v), Y'))` of `(b, (X, Y, v))` and `Y'`. -/
def joinPoint (q : (borelProduct (freeTripleSpace n)).Point) (A : (sliceFibre n).Point) :
    (closureSpace n).Point :=
  (q.1, (q.2, A))

theorem comp_joinPoint_mem {a : (closureSpace n).Point → ℂ} (ha : a ∈ closureRing n) :
    (fun q : (borelProduct (freeTripleSpace n)).Point × (sliceFibre n).Point =>
      a (joinPoint q.1 q.2)) ∈
        prodRing (borelProduct (freeTripleSpace n)).ring (sliceFibre n).ring := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩
    · exact fst_mem_prodRing (fst_mem_prodRing (entry_mem_borelRing p.1 p.2))
    · exact fst_mem_prodRing (fst_mem_prodRing (inv_entry_mem_borelRing i))
    · induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨g, hg, rfl⟩ | ⟨p, rfl⟩
        · exact fst_mem_prodRing (snd_mem_prodRing hg)
        · exact snd_mem_prodRing (entry_mem_strictRing p.1 p.2)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable (e) in
/-- The form on `B × (X, Y, v)` of an invariant form on the points `(b, ((X, Y, v), Y'))`. -/
def borelForm {m : Finset (Root n 1) → (closureSpace n).Point → R.carrier}
    (hm : m ∈ (closureSpace n).cochains R.carrier) :
    Finset (Root n 1) → (borelProduct (freeTripleSpace n)).Point → P.carrier :=
  fun V q => e.symm ⟨fun A => m V (joinPoint q A), section_vec_mem_regularMaps
    (f := fun q : (borelProduct (freeTripleSpace n)).Point × (sliceFibre n).Point =>
      m V (joinPoint q.1 q.2)) (comp_mem_regularMaps _ (fun _ => comp_joinPoint_mem) (hm V)) q⟩

theorem valueAt_borelForm {m : Finset (Root n 1) → (closureSpace n).Point → R.carrier}
    (hm : m ∈ (closureSpace n).cochains R.carrier) (V : Finset (Root n 1))
    (q : (borelProduct (freeTripleSpace n)).Point) (A : (sliceFibre n).Point) :
    valueAt e A (borelForm e hm V q) = m V (joinPoint q A) :=
  congrArg (fun u : fibreMaps n R.carrier => u.1 A) (e.apply_symm_apply _)

theorem borelForm_regular {m : Finset (Root n 1) → (closureSpace n).Point → R.carrier}
    (hm : m ∈ (closureSpace n).cochains R.carrier) (V : Finset (Root n 1)) :
    (fun q : FreeTriple n × borelSubgroup n =>
      borelForm e hm V ((actionProjection (freeTripleSpace n)).equiv.symm q)) ∈
        regularMaps (prodRing (FreeTriple.functions n) (borelRing n)) P.carrier :=
  comp_mem_regularMaps (actionProjection (freeTripleSpace n)).equiv.symm
    (fun a ha => ((actionProjection (freeTripleSpace n)).ring_iff a).1 ha)
    (linearMap_comp_mem_regularMaps e.symm.toLinearMap (codRestrict_mem_regularMaps
      (curry_vec_mem_regularMaps
        (f := fun q : (borelProduct (freeTripleSpace n)).Point × (sliceFibre n).Point =>
          m V (joinPoint q.1 q.2))
        (comp_mem_regularMaps _ (fun _ => comp_joinPoint_mem) (hm V))) _))

theorem joinPoint_actionProjection (y : (closureSpace n).Point) :
    joinPoint ((actionProjection (freeTripleSpace n)).equiv.symm (moved y, y.b))
      (strictPart y.point) = y :=
  ClosurePoint.ext rfl (RestrictedPoint.ext (inv_smul_moved y) rfl)

theorem moved_joinPoint (z : FreeTriple n) (b : borelSubgroup n) (A : (sliceFibre n).Point) :
    moved (joinPoint ((actionProjection (freeTripleSpace n)).equiv.symm (z, b)) A) = z :=
  borelIncl_smul_inv (freeTripleSpace n) b z

include hrep in
theorem borelForm_mem {m : Finset (Root n 1) → (closureSpace n).Point → R.carrier}
    (hm : m ∈ invariantSections R) (z : FreeTriple n) :
    (fun V b => borelForm e hm.1 V ((actionProjection (freeTripleSpace n)).equiv.symm (z, b))) ∈
      (actionProjection (freeTripleSpace n)).fibreModule
        ((forgetBorel (freeTripleSpace n)).pullRep P.rep) := by
  refine ⟨fun V => section_vec_mem_regularMaps (borelForm_regular hm.1 V) z, fun c => ?_⟩
  funext V b
  refine e.injective (Subtype.ext (funext fun A => ?_))
  let y := joinPoint ((actionProjection (freeTripleSpace n)).equiv.symm (z, b)) A
  have hy : moved ((strongIncl Unit n 1 (torusPart n c))⁻¹ • y) = z := by
    rw [moved_torusPart]
    exact moved_joinPoint z b A
  refine (valueAt_torusAction hrep (fun V b =>
    borelForm e hm.1 V ((actionProjection (freeTripleSpace n)).equiv.symm (z, b))) c V y).trans ?_
  refine Eq.trans ?_ ((congrFun (congrFun (hm.2 fun _ => c) V) y).trans
    (valueAt_borelForm hm.1 V _ A).symm)
  refine congrArg (fun u => (monomialWeight Unit V (torusPart n c) : ℂ) •
    R.rep (strongIncl Unit n 1 (torusPart n c)) u) ((valueAt_borelForm hm.1 V _ _).trans ?_)
  refine congrArg (m V) ?_
  rw [← hy]
  exact joinPoint_actionProjection ((strongIncl Unit n 1 (torusPart n c))⁻¹ • y)

/-- The sections of the strict form are the invariant forms. -/
def closureEquiv :
    (freeTripleSpace n).regularModule (strictObj P).carrier ≃ₗ[FreeTriple.functions n]
      invariantSections R where
  toFun m := ⟨closureForm e m, closureForm_mem hrep m⟩
  map_add' m m' := Subtype.ext (funext fun V => funext fun y =>
    map_add (valueAt e (strictPart y.point)) ((m.1 (moved y)).1 V y.b) ((m'.1 (moved y)).1 V y.b))
  map_smul' _ m := Subtype.ext (funext fun V => funext fun y =>
    map_smul (valueAt e (strictPart y.point)) _ ((m.1 (moved y)).1 V y.b))
  invFun m := ⟨fun z => ⟨fun V b => borelForm e m.2.1 V
      ((actionProjection (freeTripleSpace n)).equiv.symm (z, b)), borelForm_mem hrep m.2 z⟩,
    codRestrict_mem_regularMaps (f := fun z V b => borelForm e m.2.1 V
      ((actionProjection (freeTripleSpace n)).equiv.symm (z, b)))
      (regularMaps_pi fun V => curry_vec_mem_regularMaps (borelForm_regular m.2.1 V)) _⟩
  left_inv m := Subtype.ext (funext fun z => Subtype.ext (funext fun V => funext fun b =>
    e.injective (Subtype.ext (funext fun A =>
      (valueAt_borelForm (closureForm_mem hrep m).1 V _ A).trans
        (congrArg (fun z => valueAt e A ((m.1 z).1 V b)) (moved_joinPoint z b A))))))
  right_inv m := Subtype.ext (funext fun V => funext fun y =>
    (valueAt_borelForm m.2.1 V _ _).trans (congrArg (m.1 V) (joinPoint_actionProjection y)))

variable (hdiff : ∀ T p u A, (e (P.diff T p u)).1 A = R.diff T (p, A) ((e u).1 A))
  (hsign : ∀ u A, (e (P.sign u)).1 A = R.sign ((e u).1 A))

include hrep hdiff hsign in
/-- The differentials correspond. -/
theorem closureForm_diff (m : (freeTripleSpace n).regularModule (strictObj P).carrier)
    (V : Finset (Root n 1)) (y : (closureSpace n).Point) :
    valueAt e (strictPart y.point) (((strictObj P).diff ∅ (moved y) (m.1 (moved y))).1 V y.b) =
      (elementPullback R).total (closureForm e m) V y := by
  refine (congrArg (valueAt e (strictPart y.point))
    (diff_strictObj_apply (P := P) (m.1 (moved y)) (moved y) V y.b)).trans ?_
  refine (map_add (valueAt e (strictPart y.point)) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine ceOn_inner_apply (S := closureSpace n) (ρ' := (elementPullback R).rep)
      (valueAt e (strictPart y.point)) 1
      ((forgetBorel (freeTripleSpace n)).isRationalRep_pullRep P.rational)
      (elementPullback R).rational (Projection.fibreConst_mem _) (closureForm_mem_cochains e m)
      (fun T => ?_) (fun T a t => ?_) V
    · exact congrArg (valueAt e (strictPart y.point)) (fibreConst_inner _ _ _ _)
    · refine (congrArg (valueAt e (strictPart y.point))
        (mapRep_fibreConst_inner _ _ _ _ _)).trans ?_
      exact mapRep_closureForm hrep m y T a t
  · refine act_inner_apply (S := closureSpace n) (valueAt e (strictPart y.point)) 1
      (valueAt e (strictPart y.point)) (fun w => hsign w _) (fun w => hsign w _) (fun T w => ?_)
      (fun T => ?_) V
    · refine (congrArg (fun d : P.carrier →ₗ[ℂ] P.carrier => valueAt e (strictPart y.point) (d w))
        (forgetBorel_comap T y)).trans ?_
      refine (hdiff T _ w _).trans ?_
      exact (congrArg (fun d : R.carrier →ₗ[ℂ] R.carrier => d (valueAt e (strictPart y.point) w))
        (forgetElement_comap T y)).symm
    · exact congrArg (valueAt e (strictPart y.point)) (fibreConst_inner _ _ _ _)

theorem moved_actPoint (h : EquivGroup Unit n 1) (y : (closureSpace n).Point) :
    moved (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart n h)⁻¹ • y)) =
      h⁻¹ • moved y := by
  rw [moved_leftTranslate, ← map_inv, moved_smul, ← mul_smul]
  refine congrArg (· • moved y) (Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_))
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [scalingPart]
  · simp [scalingPart]

theorem restrictHom_extendHom_inner (h : EquivGroup Unit n 1) :
    restrictHom Unit n (innerCopy (1 : Fin 2)) (extendHom Unit n 1 h) = scalingPart n h := by
  refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) rfl)
  show (1 : Fin 2).insertNth (α := fun _ => borelSubgroup n) 1 h.2.1 1 = 1
  exact Fin.insertNth_apply_same _ _ _

theorem monomialWeight_scalingStrong (V : Finset (Root n 1)) (h : EquivGroup Unit n 1) :
    (monomialWeight Unit V (scalingStrong n h) : ℂ) = (h.2.2.2 : ℂ)⁻¹ ^ V.card := by
  simp [monomialWeight, rootWeight, scalingStrong]

include hrep in
/-- The actions correspond. -/
theorem closureForm_rep (h : EquivGroup Unit n 1)
    (m : (freeTripleSpace n).regularModule (strictObj P).carrier) :
    closureForm e ((sectionsComplex _ (isStrict_strictObj P)).rep h m) =
      actCochain (S := restrictedSpace n) R.rep h (closureForm e m) := by
  funext V y
  have hy : OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart n h)⁻¹ • y) =
      ((h.2.1 0)⁻¹ * y.b, (scalingPart n h)⁻¹ • y.point) := by
    refine Prod.ext ?_ rfl
    show (h.2.1 0)⁻¹ * (y.b * ((1 : borelSubgroup n)⁻¹)⁻¹) = _
    simp
  have e₁ := valueAt_rep hrep (scalingPart n h)
    ((m.1 (h⁻¹ • moved y)).1 V ((h.2.1 0)⁻¹ * y.b)) y.point
  show valueAt e (strictPart y.point) (((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
      P.rep (restrictHom Unit n (innerCopy (1 : Fin 2)) (extendHom Unit n 1 h))
        ((m.1 (h⁻¹ • moved y)).1 V (translate (extendHom Unit n 1 h)⁻¹ y.b))) =
    (monomialWeight Unit V (scalingStrong n h) : ℂ) •
      R.rep (strongIncl Unit n 1 (scalingStrong n h)) (closureForm e m V
        (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹
          ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • y)))
  rw [map_smul, restrictHom_extendHom_inner, translate_extendHom, e₁, strongIncl_scalingStrong,
    monomialWeight_scalingStrong, closureForm, moved_actPoint, hy]

theorem closureForm_sign (m : (freeTripleSpace n).regularModule (strictObj P).carrier)
    (hsign : ∀ u A, (e (P.sign u)).1 A = R.sign ((e u).1 A)) (V : Finset (Root n 1))
    (y : (closureSpace n).Point) :
    valueAt e (strictPart y.point) (((strictObj P).sign (m.1 (moved y))).1 V y.b) =
      Forms.totalSign (elementPullback R).sign (closureForm e m) V y :=
  (map_smul (valueAt e (strictPart y.point)) _ _).trans (congrArg _ (hsign _ _))

/-- Let the values of a factorization `P` of zero on the triples `(X, Y, v)` be the regular maps
from `𝔫` to those of a factorization `R` on the points `((X, Y, v), Y')`.  The sections of the
strict form of `P` are the complex of the invariants of `R`. -/
theorem nonempty_strictSections_iso (e : P.carrier ≃ₗ[ℂ] fibreMaps n R.carrier)
    (hdiff : ∀ T p u A, (e (P.diff T p u)).1 A = R.diff T (p, A) ((e u).1 A))
    (hsign : ∀ u A, (e (P.sign u)).1 A = R.sign ((e u).1 A))
    (hrep : ∀ h u A, (e (P.rep h u)).1 A = R.rep h ((e u).1 ((diagonalHom n h)⁻¹ • A))) :
    Nonempty (sectionsComplex (strictObj P) (isStrict_strictObj P) ≅ invariantComplex R) :=
  ⟨isoOfEquiv (Q := sectionsComplex (strictObj P) (isStrict_strictObj P))
    (Q' := invariantComplex R) (closureEquiv hrep)
    (fun h m => Subtype.ext (closureForm_rep hrep h m))
    (fun m => Subtype.ext (funext fun V => funext fun y => closureForm_sign m hsign V y))
    fun m => Subtype.ext (funext fun V => funext fun y => closureForm_diff hrep hdiff hsign m V y)⟩

end FurtherTheory
