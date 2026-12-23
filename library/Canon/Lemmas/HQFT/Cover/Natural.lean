import Canon.Lemmas.HQFT.Cover.Lifts

/-!
# The homomorphism of an X-cobordism on lifts is natural

An X-homeomorphism `F : W → W'` of X-cobordisms carries the lifts of the characteristic map of
`W` through `p` bijectively onto those of `W'`, and this bijection commutes with the restrictions
to the two bases and the transports along the restrictions of `F` to the bases. Hence the
homomorphisms `coverTau` of `W` and `W'` correspond under the isomorphisms `coverAct` of the
bases.

## Main results

* `HQFT.Model.liftsCongrCob`: transport of lifts along an X-homeomorphism of X-cobordisms.
* `HQFT.Model.coverTau_natural`: naturality of `coverTau`.
-/

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)}

variable (p) in
/-- Transport of the lifts of the characteristic map along an X-homeomorphism `F : W → W'` of
X-cobordisms: a lift `G` on `W` goes to the lift `G ∘ F⁻¹` on `W'`. -/
def liftsCongrCob {W W' : XCobordism.{0} X x n} (F : W.XHomeomorph W') :
    Lifts p W.charMap ≃ Lifts p W'.charMap where
  toFun := Lifts.pull ⟨F.toDiffeomorph.symm, F.toDiffeomorph.symm.continuous⟩ fun z => by
    simpa using (F.charMap_comp (F.toDiffeomorph.symm z)).symm
  invFun := Lifts.pull ⟨F.toDiffeomorph, F.toDiffeomorph.continuous⟩ F.charMap_comp
  left_inv G := Lifts.ext fun z => by simp
  right_inv G := Lifts.ext fun z => by simp

theorem liftsCongrCob_apply {W W' : XCobordism.{0} X x n} (F : W.XHomeomorph W')
    (G : Lifts p W.charMap) (w : W.W) : (liftsCongrCob p F G).1 (F.toDiffeomorph w) = G.1 w := by
  simp [liftsCongrCob]

/-- Transport along an X-homeomorphism of X-cobordisms commutes with the restriction to the
incoming bases. -/
theorem res₀_liftsCongrCob {W W' : XCobordism.{0} X x n} (F : W.XHomeomorph W')
    (G : Lifts p W.charMap) : (liftsCongrCob p F G).res₀ = liftsCongr p F.base₀ G.res₀ := by
  refine Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, F.base₀.toDiffeomorph m = z :=
    ⟨F.base₀.toDiffeomorph.symm z, F.base₀.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply]
  exact (congrArg (liftsCongrCob p F G).1 (F.incl₀_comp m).symm).trans
    (liftsCongrCob_apply F G (W.incl₀ m))

/-- Transport along an X-homeomorphism of X-cobordisms commutes with the restriction to the
outgoing bases. -/
theorem res₁_liftsCongrCob {W W' : XCobordism.{0} X x n} (F : W.XHomeomorph W')
    (G : Lifts p W.charMap) : (liftsCongrCob p F G).res₁ = liftsCongr p F.base₁ G.res₁ := by
  refine Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, F.base₁.toDiffeomorph m = z :=
    ⟨F.base₁.toDiffeomorph.symm z, F.base₁.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply]
  exact (congrArg (liftsCongrCob p F G).1 (F.incl₁_comp m).symm).trans
    (liftsCongrCob_apply F G (W.incl₁ m))

/-- The homomorphisms `coverTau` of two X-cobordisms related by an X-homeomorphism correspond
under the isomorphisms given by its restrictions to the bases. -/
theorem coverTau_natural (K : Type w) [CommRing K] {W W' : XCobordism.{0} X x n}
    (F : W.XHomeomorph W') :
    coverTau p K W' ∘ₗ (coverAct p K F.base₀).toLinearMap =
      (coverAct p K F.base₁).toLinearMap ∘ₗ coverTau p K W := by
  refine Finsupp.lhom_ext fun a r => ?_
  let e : {G : Lifts p W.charMap // G.res₀ = a} ≃
      {G : Lifts p W'.charMap // G.res₀ = liftsCongr p F.base₀ a} :=
    (liftsCongrCob p F).subtypeEquiv fun G => by
      rw [res₀_liftsCongrCob, (liftsCongr p F.base₀).apply_eq_iff_eq]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coverAct_single, coverTau_single,
    map_smul]
  congr 1
  rw [coverTauVec, coverTauVec, AddEquivClass.map_finsum, ← finsum_comp_equiv e]
  refine finsum_congr fun G => ?_
  rw [coverAct_single, ← res₁_liftsCongrCob]
  rfl

end HQFT.Model
