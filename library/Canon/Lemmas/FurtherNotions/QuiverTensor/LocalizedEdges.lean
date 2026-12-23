/-
The localised quantized algebra of a quiver is the braided tensor product of those of its arrows.
-/
import Canon.Lemmas.FurtherNotions.QuiverTensor.ArrowFamily
import Canon.Lemmas.FurtherNotions.QuiverTensor.GaugedMaps
import Canon.Lemmas.FurtherNotions.QuiverTensor.QuiverFamily

/-!
# The localised algebra of a quiver is the braided tensor product of those of its arrows

* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.exists_iso_tensor_edges`: in `Rep_q(GL_d)` the
  algebra `D_q(Mat(Q, d))°` is the braided tensor product, over the arrows in increasing order, of
  the localised algebras of the quivers with one arrow; pure tensors correspond to ordered products.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup
open QuantumGroup.QuiverFrobenius hiding isQuiverFamily_gen isLocalizedFamily_gen
open FurtherProofs.QuiverAzumaya

namespace FurtherNotions.QuiverTensor

open DetLocalizedQuantumQuiverAlgebra

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {B : Type}
  [Ring B] [Algebra ℂ B]

/-- The inverted elements of an arrow are those of the quiver at this arrow. -/
theorem factorQDet_arrowFamily (G : Q.MatrixFamily d B) (a : Q.I₁) :
    ∀ x, factorQDet q (Q := arrowQuiver a) (arrowFamily G a) x =
      factorQDet q G (x.map (fun _ => a) fun _ => a)
  | .inl _ => rfl
  | .inr _ => rfl

variable [LinearOrder Q.I₁]

variable (q d) in
/-- The localised algebra of an arrow maps to that of the quiver: generators go to generators. -/
def localizedArrowMap (a : Q.I₁) : DetLocalizedQuantumQuiverAlgebra q (arrowQuiver a) d →ₐ[ℂ]
    DetLocalizedQuantumQuiverAlgebra q Q d :=
  lift _ ((isQuiverFamily_iff.1 isQuiverFamily_gen).1 a) fun x => by
    rw [factorQDet_arrowFamily]
    exact isUnit_factorQDet _

theorem gen_map_localizedArrowMap (a : Q.I₁) (x) :
    (gen q (arrowQuiver a) d x).map (localizedArrowMap q d a) = arrowFamily (gen q Q d) a x :=
  Matrix.ext fun i j => lift_gen _ _ _ x i j

/-- **The localised algebra of a quiver is universal** for homomorphisms from those of its arrows
whose matrices exchange. -/
theorem existsUnique_comp_localizedArrowMap
    (g : ∀ a : Q.I₁, DetLocalizedQuantumQuiverAlgebra q (arrowQuiver a) d →ₐ[ℂ] B)
    (h : ∀ a b, a < b → ∀ x y, IsBraidPair q d ((gen q (arrowQuiver a) d x).map (g a))
      ((gen q (arrowQuiver b) d y).map (g b))) :
    ∃! f : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] B,
      ∀ a x, f (localizedArrowMap q d a x) = g a x := by
  let G : Q.MatrixFamily d B := joinFamily fun a x => (gen q (arrowQuiver a) d x).map (g a)
  have hG : IsQuiverFamily q G :=
    isQuiverFamily_joinFamily (fun a => isQuiverFamily_gen.map (g a)) h
  have hu' (a x) : IsUnit (factorQDet q (Q := arrowQuiver a) (arrowFamily G a) x) := by
    rw [arrowFamily_joinFamily, ← map_factorQDet]
    exact (isUnit_factorQDet x).map (g a)
  have hu : ∀ x, IsUnit (factorQDet q G x) := Sum.rec (fun a => hu' a (.inl ())) fun a =>
    hu' a (.inr ())
  have hf (f : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] B) (a x i j) :=
    congrArg f (congrFun (congrFun (gen_map_localizedArrowMap a x) i) j)
  refine ⟨lift G hG hu, fun a => DFunLike.congr_fun (f := (lift G hG hu).comp
    (localizedArrowMap q d a)) (algHom_ext fun x i j => (hf _ a x i j).trans ?_), fun f h' =>
      algHom_ext fun x i j => Eq.trans ?_ (lift_gen G hG hu x i j).symm⟩
  · rcases x with x | x
    exacts [lift_gen G hG hu (.inl a) i j, lift_gen G hG hu (.inr a) i j]
  · rcases x with a | a
    exacts [(hf f a (.inl ()) i j).symm.trans (h' a _), (hf f a (.inr ()) i j).symm.trans (h' a _)]

section Exchange

variable {g : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] B} {r c : Q.I₀}
  {P : Matrix (Fin (d r)) (Fin (d c)) B}

/-- The inverse factors exchange with what the generators exchange with. -/
theorem isBraidPair_quiverMatrix_left (h : ∀ x, IsBraidPair q d ((gen q Q d x).map g) P) (n) :
    IsBraidPair q d ((quiverMatrix Q d q n).map g) P := by
  have hG := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).map g
  have hF := fun e => isBraidPair_factors_left (G := fun x => (gen q Q d x).map g) P (h (.inl e))
    (h (.inr e))
  rcases n with x | e | e
  exacts [h x, (hF e).1.inv_left (hG.source_mul e) (hG.mul_source e),
    (hF e).2.inv_left (hG.target_mul e) (hG.mul_target e)]

/-- What exchanges with the generators exchanges with the inverse factors. -/
theorem isBraidPair_quiverMatrix_right (h : ∀ x, IsBraidPair q d P ((gen q Q d x).map g)) (n) :
    IsBraidPair q d P ((quiverMatrix Q d q n).map g) := by
  have hG := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).map g
  have hF := fun e => isBraidPair_factors_right (G := fun x => (gen q Q d x).map g) P (h (.inl e))
    (h (.inr e))
  rcases n with x | e | e
  exacts [h x, (hF e).1.inv_right (hG.source_mul e) (hG.mul_source e),
    (hF e).2.inv_right (hG.target_mul e) (hG.mul_target e)]

end Exchange

end FurtherNotions.QuiverTensor

namespace QuantumGroup.DetLocalizedQuantumQuiverAlgebra

open FurtherNotions.QuiverTensor

attribute [local instance] vertexBraided

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- **`D_q(Mat(Q, d))°` is the braided tensor product of the localised algebras of its arrows.**  In
`Rep_q(GL_d)`, the locally finite representations of Lusztig's quantum group of `∏ GL_(d v)` with
the braiding of the R-matrix, let `(localizedFamily q Q d).mon` be the algebra
`DetLocalizedQuantumQuiverAlgebra`, where the matrix of generators of an arrow from `r` to `c`
transforms as the tensor product of the vector representation at `r` and the dual of that at `c`
(`GaugedFamily.action_entry`).  If `l = [a₁, …, aₙ]` are the arrows in increasing order, it is
isomorphic to the braided tensor product of the localised algebras of the quivers with the one arrow
`aᵢ`, and `x₁ ⊗ … ⊗ xₙ` corresponds to the product `x₁ ⋯ xₙ`, where `localizedArrowMap` takes
generators to generators. -/
theorem exists_iso_tensor_edges {l : List Q.I₁} (hl : l.SortedLT) (h : ∀ a, a ∈ l) :
    ∃ Φ : (l.map fun a => (localizedFamily q (arrowQuiver a) d).mon).foldr (· ⊗ ·) (𝟙_ _) ≅
        (localizedFamily q Q d).mon,
      ∀ x : ∀ a, DetLocalizedQuantumQuiverAlgebra q (arrowQuiver a) d,
        carrierMap Φ.hom.hom
            (pureTmul _ (fun a => (localizedFamily q (arrowQuiver a) d).equiv (x a)) l) =
          (localizedFamily q Q d).equiv (l.map fun a => localizedArrowMap q d a (x a)).prod := by
  refine GaugedFamily.exists_iso_tensor _ _ (fun a n => ?_) (fun a b hab n m => ?_)
    (fun B _ _ g hg => existsUnique_comp_localizedArrowMap g fun a b hab x y =>
      hg a b hab (.inl x) (.inl y)) hl h
  · have h := (isLocalizedFamily_gen (q := q) (Q := arrowQuiver a) (d := d)).map
      (localizedArrowMap q d a)
    rw [funext (gen_map_localizedArrowMap a)] at h
    have hQ := isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
    have hF := (localizedFamily q Q d).exists_hasEntryMatrix
    have he {r c : Q.I₀} {P P' : Matrix (Fin (d r)) (Fin (d c)) _} (e : P = P') :=
      congrArg (fun P => P.map (localizedFamily q Q d).equiv) e
    rcases n with (x | x) | (x | x)
    exacts [he (gen_map_localizedArrowMap a (.inl ())) ▸ hF (.inl (.inl a)),
      he (gen_map_localizedArrowMap a (.inr ())) ▸ hF (.inl (.inr a)),
      he (left_inv_eq_right_inv (hQ.mul_source a) (h.source_mul ())) ▸ hF (.inr (.inl a)),
      he (left_inv_eq_right_inv (hQ.mul_target a) (h.target_mul ())) ▸ hF (.inr (.inr a))]
  · refine isBraidPair_quiverMatrix_left (Q := arrowQuiver a) (fun x =>
      isBraidPair_quiverMatrix_right (Q := arrowQuiver b) (fun y => ?_) m) n
    rw [gen_map_localizedArrowMap, gen_map_localizedArrowMap]
    exact (isQuiverFamily_iff.1 isQuiverFamily_gen).2 a b hab x y

end QuantumGroup.DetLocalizedQuantumQuiverAlgebra

end
