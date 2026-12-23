/-
The quantized algebra of a quiver is the braided tensor product of those of its arrows.
-/
import Canon.Lemmas.FurtherTheorems.QuiverCentre.Descent
import Canon.Lemmas.FurtherNotions.QuiverTensor.ArrowFamily
import Canon.Lemmas.FurtherNotions.QuiverTensor.GaugedMaps
import Canon.Lemmas.FurtherNotions.QuiverTensor.QuiverFamily

/-!
# The algebra of a quiver is the braided tensor product of the algebras of its arrows

* `QuantumGroup.QuantumQuiverAlgebra.exists_iso_tensor_edges`: in `Rep_q(GL_d)` the algebra
  `D_q(Mat(Q, d))` is the braided tensor product, over the arrows in increasing order, of the
  algebras of the quivers with one arrow; pure tensors correspond to ordered products.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.QuiverFrobenius
open FurtherTheorems.QuiverCentre

namespace FurtherNotions.QuiverTensor

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ}

variable (q d) in
/-- The algebra of an arrow maps to that of the quiver: generators go to generators. -/
def arrowMap (a : Q.I₁) :
    QuantumQuiverAlgebra q (arrowQuiver a) d →ₐ[ℂ] QuantumQuiverAlgebra q Q d :=
  quiverLift _ ((isQuiverFamily_iff.1 isQuiverFamily_gen).1 a)

theorem gen_map_arrowMap (a : Q.I₁) (x) :
    (QuantumQuiverAlgebra.gen q (arrowQuiver a) d x).map (arrowMap q d a) =
      arrowFamily (QuantumQuiverAlgebra.gen q Q d) a x :=
  Matrix.ext fun i j => quiverLift_gen _ _ x i j

/-- **The algebra of a quiver is universal** for homomorphisms from the algebras of its arrows whose
matrices exchange. -/
theorem existsUnique_comp_arrowMap {B : Type} [Ring B] [Algebra ℂ B]
    (g : ∀ a : Q.I₁, QuantumQuiverAlgebra q (arrowQuiver a) d →ₐ[ℂ] B)
    (h : ∀ a b, a < b → ∀ x y,
      IsBraidPair q d ((QuantumQuiverAlgebra.gen q (arrowQuiver a) d x).map (g a))
        ((QuantumQuiverAlgebra.gen q (arrowQuiver b) d y).map (g b))) :
    ∃! f : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B, ∀ a x, f (arrowMap q d a x) = g a x := by
  have hG := isQuiverFamily_joinFamily (fun a => isQuiverFamily_gen.map (g a)) h
  have hf (f : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B) (a x i j) :=
    congrArg f (congrFun (congrFun (gen_map_arrowMap a x) i) j)
  refine ⟨quiverLift _ hG, fun a => DFunLike.congr_fun (f := (quiverLift _ hG).comp
    (arrowMap q d a)) (quiverAlgHom_ext fun x i j => (hf _ a x i j).trans ?_), fun f h' =>
      quiverAlgHom_ext fun x i j => Eq.trans ?_ (quiverLift_gen _ hG x i j).symm⟩
  · rcases x with x | x
    exacts [quiverLift_gen _ hG (.inl a) i j, quiverLift_gen _ hG (.inr a) i j]
  · rcases x with a | a
    exacts [(hf f a (.inl ()) i j).symm.trans (h' a _), (hf f a (.inr ()) i j).symm.trans (h' a _)]

end FurtherNotions.QuiverTensor

namespace QuantumGroup.QuantumQuiverAlgebra

open FurtherNotions.QuiverTensor

attribute [local instance] vertexBraided

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- **`D_q(Mat(Q, d))` is the braided tensor product of the algebras of its arrows.**  In
`Rep_q(GL_d)`, the locally finite representations of Lusztig's quantum group of `∏ GL_(d v)` with
the braiding of the R-matrix, let `(quiverFamily q Q d).mon` be the algebra `QuantumQuiverAlgebra`,
where the matrix of generators of an arrow from `r` to `c` transforms as the tensor product of the
vector representation at `r` and the dual of that at `c` (`GaugedFamily.action_entry`).  If
`l = [a₁, …, aₙ]` are the arrows in increasing order, it is isomorphic to the braided tensor product
of the algebras of the quivers with the one arrow `aᵢ`, and `x₁ ⊗ … ⊗ xₙ` corresponds to the product
`x₁ ⋯ xₙ`, where `arrowMap` takes generators to generators. -/
theorem exists_iso_tensor_edges {l : List Q.I₁} (hl : l.SortedLT) (h : ∀ a, a ∈ l) :
    ∃ Φ : (l.map fun a => (quiverFamily q (arrowQuiver a) d).mon).foldr (· ⊗ ·) (𝟙_ _) ≅
        (quiverFamily q Q d).mon,
      ∀ x : ∀ a, QuantumQuiverAlgebra q (arrowQuiver a) d,
        carrierMap Φ.hom.hom
            (pureTmul _ (fun a => (quiverFamily q (arrowQuiver a) d).equiv (x a)) l) =
          (quiverFamily q Q d).equiv (l.map fun a => arrowMap q d a (x a)).prod := by
  refine GaugedFamily.exists_iso_tensor _ _ (fun a x => ?_) (fun a b hab x y => ?_)
    (fun B _ _ => existsUnique_comp_arrowMap) hl h
  · have e := congrArg (fun P => P.map (quiverFamily q Q d).equiv) (gen_map_arrowMap (d := d) a x)
    rcases x with x | x
    exacts [e ▸ (quiverFamily q Q d).exists_hasEntryMatrix (.inl a),
      e ▸ (quiverFamily q Q d).exists_hasEntryMatrix (.inr a)]
  · rw [gen_map_arrowMap, gen_map_arrowMap]
    exact (isQuiverFamily_iff.1 isQuiverFamily_gen).2 a b hab x y

end QuantumGroup.QuantumQuiverAlgebra

end
