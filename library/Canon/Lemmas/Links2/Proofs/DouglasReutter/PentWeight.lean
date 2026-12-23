import Canon.Lemmas.DouglasReutter.LineState
import Canon.Lemmas.DouglasReutter.Locality.StateSum
import Canon.Lemmas.Links2.Proofs.DouglasReutter.SimplexLabel

/-!
# The weight of a 4-simplex and the 10j symbol

In the proof that the state sum of Douglas and Reutter is local, the weight
`DouglasReutter.Locality.pentWeight` of a 4-simplex is a function of the labels of its five
tetrahedra.  If the labels come from a state, with the number of a basis vector at every
tetrahedron, it is the 10j symbol `DouglasReutter.State.tenJ` of the state on these basis vectors
and on the vectors dual to them.  If they come from no state, it is zero
(`DouglasReutter.Locality.pentWeight_eq_zero`).

## Main results

* `Published2.Links.DouglasReutter.pentWeight_eq_tenJ`: the weight for the state of a triangulation.
* `Published2.Links.DouglasReutter.pentWeight_true`,
  `Published2.Links.DouglasReutter.pentWeight_false`: the weight for any labels of a 4-simplex, as
  the 10j symbol of the two signs.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open DouglasReutter DouglasReutter.Locality

universe w' w v u u₁

namespace Published2.Links.DouglasReutter

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P) {ω : Palette M}

section Triangulation

variable {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}
  {Γ : State M T.complex.toPreAbstractSimplicialComplex} (hΓ : IsInPalette Γ ω)
  (oT : T.Orientation 4) (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
  (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ)))

/-- For every state `Γ` of an oriented triangulation with values in the palette, every 4-simplex `ξ`
and every choice `c` of basis vectors at the tetrahedra, the weight of the labels of the five faces
of `ξ` is the official 10j symbol of `Γ` at `ξ` on the chosen basis and dual vectors. -/
theorem pentWeight_eq_tenJ :
    pentWeight h S (agreesWithOrder oT ξ)
        ![.ofTet (tetLabelAt hΓ ξ.face0) (c ξ.face0), .ofTet (tetLabelAt hΓ ξ.face1) (c ξ.face1),
          .ofTet (tetLabelAt hΓ ξ.face2) (c ξ.face2), .ofTet (tetLabelAt hΓ ξ.face3) (c ξ.face3),
          .ofTet (tetLabelAt hΓ ξ.face4) (c ξ.face4)] =
      let x := Γ.assocVector (fun κ => Γ.posBasis h κ (c κ))
        fun κ => Γ.dualFamily h S κ (Γ.posBasis h κ) (c κ)
      Γ.tenJ h S oT ξ (x _ ξ.face0) (x _ ξ.face1) (x _ ξ.face2) (x _ ξ.face3) (x _ ξ.face4) := by
  refine (pentWeight_eq h S _ (pentLabelAt hΓ ξ) (c ξ.face0) (c ξ.face1) (c ξ.face2) (c ξ.face3)
    (c ξ.face4) rfl).trans ((pentValue_pentLabelAt h S hΓ _ ξ c).trans ?_)
  unfold State.tenJ
  cases agreesWithOrder oT ξ <;> rfl

end Triangulation

/-- A labelling of a simplex as a state of the complex of all its faces. -/
def simplexState {n : ℕ} (σ : SimplexLabel M n) :
    State M (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) where
  obj e := (σ.obj e.1.1 e.1.2 e.2.1).1
  hom t := (σ.hom t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1).1
  isSimple_obj e := (σ.obj e.1.1 e.1.2 e.2.1).2
  simple_hom t := (σ.hom t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1).2

variable (Q : PentLabel ω)
  (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
  (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
  (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
  (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
  (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right)))

/-- For the sign `+1` the weight of any labels that fit together on a 4-simplex is the branch of the
official 10j symbol for that sign, of the state that they form. -/
theorem pentWeight_true :
    pentWeight h S true ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂,
        .ofTet Q.face₃ c₃, .ofTet Q.face₄ c₄] =
      (simplexState (pentLabelEquiv ω Q).1).tenJOfSign h S fourSimplex true
        (Q.face₀.posBasis h c₀) (Q.face₁.dualFamily h S c₁) (Q.face₂.posBasis h c₂)
        (Q.face₃.dualFamily h S c₃) (Q.face₄.posBasis h c₄) :=
  pentWeight_eq h S true Q c₀ c₁ c₂ c₃ c₄ rfl

/-- For the sign `-1` the weight of any labels that fit together on a 4-simplex is the branch of the
official 10j symbol for that sign, of the state that they form. -/
theorem pentWeight_false :
    pentWeight h S false ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂,
        .ofTet Q.face₃ c₃, .ofTet Q.face₄ c₄] =
      (simplexState (pentLabelEquiv ω Q).1).tenJOfSign h S fourSimplex false
        (Q.face₀.dualFamily h S c₀) (Q.face₁.posBasis h c₁) (Q.face₂.dualFamily h S c₂)
        (Q.face₃.posBasis h c₃) (Q.face₄.dualFamily h S c₄) :=
  pentWeight_eq h S false Q c₀ c₁ c₂ c₃ c₄ rfl

end Published2.Links.DouglasReutter
