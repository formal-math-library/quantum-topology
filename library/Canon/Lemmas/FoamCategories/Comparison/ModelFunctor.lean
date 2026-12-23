/-
The homology of factorizations as a functor on gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Comparison.FoamHomologyMap
import Canon.Lemmas.FoamCategories.Comparison.FoamLinear
import Canon.Lemmas.FoamCategories.Comparison.RangeFunctor

/-!
# The functor of the factorizations

A foamation for `M` pigments takes a 1-morphism between two weights to formal sums of webs, and
these have pieces of homology of their factorizations for `sl_n`.  A word through a weight with an
entry above `n` goes to webs with a label above `n`, which have none, so the pieces make a functor
on the hom categories without the weights that are not `n`-bounded.

* `FoamCat.completedExtension`: a functor on shifted webs extended to summands of formal sums.
* `FoamCat.completedPiece`: the pieces on summands of formal sums of webs.
* `FoamCat.IsFoamation.isZero_completedPiece`: the unbounded weights die.
* `FoamCat.IsFoamation.modelPiece`: the functor.
-/

open CategoryTheory CategoryTheory.Bicategory MvPolynomial PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {m M : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k M)} {lam mu : Fin m → ℤ} {l l' : List ℕ}
  (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) = some l)
  (hb : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k mu)))) = some l') (n : ℕ)
  (J : Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k))
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M) (ε : ZMod 2) (j : ℤ)

/-- A functor on shifted webs extended to summands of formal sums of webs. -/
def completedExtension (F : Shifted.Hom (Shifted.mk (underObj (Φ.obj (glWeight k lam))))
    (Shifted.mk (underObj (Φ.obj (glWeight k mu)))) ⥤ ModuleCat.{0} k) (hF : F.Additive) :
    (completedObj Φ lam ⟶ completedObj Φ mu) ⥤ ModuleCat.{0} k :=
  @rangeFunctor k _ _ _ _ F hF

/-- The pieces of a parity and degree on summands of formal sums of webs. -/
def completedPiece : (completedObj Φ lam ⟶ completedObj Φ mu) ⥤ ModuleCat.{0} k :=
  completedExtension (homologyPieceFunctor ha hb n J hx hl ε j)
    (homologyPieceFunctor_additive ha hb n J hx hl ε j)

instance completedPiece_additive : (completedPiece ha hb n J hx hl ε j).Additive :=
  @rangeFunctor_additive k _ _ _ _ (homologyPieceFunctor ha hb n J hx hl ε j)
    (homologyPieceFunctor_additive ha hb n J hx hl ε j)

include ha in
/-- The web of a word through a weight that is not `n`-bounded has no piece. -/
theorem IsFoamation.subsingleton_piece_webSum (h : IsFoamation M Φ)
    (u v : List (Letter (Fin (m - 1)))) (hv : ¬ IsBounded n (wordAct (act (glRoot m)) v lam))
    (t : ℤ) (p : (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))
      (rungWord M (u ++ v) lam) t).ι) :
    Subsingleton ((homologyPieceFunctor ha hb n J hx hl ε j).obj
      ((webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))
        (rungWord M (u ++ v) lam) t).X p)) := by
  revert p
  suffices ∀ W, webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))
      (rungWord M (u ++ v) lam) t = W → ∀ p : W.ι,
        Subsingleton ((homologyPieceFunctor ha hb n J hx hl ε j).obj (W.X p)) from this _ rfl
  intro W hW
  rw [webSum] at hW
  split_ifs at hW with hw
  swap; · subst hW; exact fun p => p.elim
  subst hW
  intro p
  have hl₀ : (if IsBounded M lam then some (eraseZeros (labels lam)) else none) = some l := by
    have e := ha
    rw [h.obj_weight lam] at e
    exact (eraseObject_foamObj M k lam).symm.trans e
  have hV : wordAct (webAct M) (rungWord M v lam) (some l) =
      some (eraseZeros (labels (wordAct (act (glRoot m)) v lam))) ∧
      IsBounded M (wordAct (act (glRoot m)) v lam) := by
    have hne : wordAct (webAct M) (rungWord M v lam) (some l) ≠ none := fun e => by
      have h' := hw.1
      rw [rungWord_append, wordAct_append, ha, e, wordAct_webAct_none] at h'
      exact hw.2 h'.symm
    rcases wordAct_rungWord M v lam with e | e <;> rw [hl₀] at e
    · exact absurd e hne
    · split_ifs at e with hb'
      · exact ⟨e, hb'⟩
      · exact absurd e hne
  obtain ⟨a, hna⟩ : ∃ a, (n : ℤ) < wordAct (act (glRoot m)) v lam a := by
    simp only [IsBounded, not_forall] at hv
    obtain ⟨a, hna⟩ := hv
    have := hV.2 a
    exact ⟨a, by omega⟩
  let r : Fin ((rungWord M (u ++ v) lam).length + 1) :=
    ⟨(rungWord M u (wordAct (act (glRoot m)) v lam)).length, by simp [rungWord_append]⟩
  have hr : regionLabels M (rungWord M (u ++ v) lam) l r =
      eraseZeros (labels (wordAct (act (glRoot m)) v lam)) := by
    show regionLabels M _ l (rungWord M u (wordAct (act (glRoot m)) v lam)).length = _
    rw [regionLabels, rungWord_append, List.drop_left, hV.1, Option.getD_some]
  have hmem : (wordAct (act (glRoot m)) v lam a).toNat ∈
      regionLabels M (rungWord M (u ++ v) lam) l r := by
    rw [hr]
    exact List.mem_filter.2 ⟨List.mem_ofFn.2 ⟨a, rfl⟩, by simp; omega⟩
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem hmem
  exact ModuleCat.subsingleton_of_isZero (homologyPieceFunctor_isZero ha hb n J hx hl ε j r
    ⟨i, hi⟩ (by
      show n < (regionLabels M (rungWord M (u ++ v) lam) l r)[i]
      rw [hia]
      omega))

/-- **The words through weights that are not `n`-bounded die.** -/
theorem IsFoamation.isZero_completedPiece (h : IsFoamation M Φ)
    {z : GlCompletedHom (k := k) lam mu}
    (hz : killedObjects {nu | ¬ IsBounded n nu} lam mu z) :
    𝟙 ((completedFunctor Φ lam mu ⋙ completedPiece ha hb n J hx hl ε j).obj z) = 0 := by
  obtain ⟨⟨w, hw⟩, t, ⟨u, v, he, hv⟩, rfl⟩ := hz
  obtain ⟨ι, -⟩ := h.images
  obtain rfl : w = u ++ v := he
  let e := ι (u ++ v) lam mu hw t
  let F := homologyPieceFunctor ha hb n J hx hl ε j
  have hs := h.subsingleton_piece_webSum ha hb n J hx hl ε j u v hv t
  have hzero : ∀ y : ∀ i, F.obj ((Φ.map (glWord k (u ++ v) lam mu hw t)).X i), y = 0 :=
    fun y => by
    have h1 : sumMap F e.inv (sumMap F e.hom y) = y := by
      rw [← LinearMap.comp_apply, ← sumMap_comp, e.hom_inv_id, sumMap_id, LinearMap.id_apply]
    rw [show sumMap F e.hom y = 0 from funext fun p => (hs p).elim _ _, map_zero] at h1
    exact h1.symm
  refine ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext ?_)
  exact (hzero y.1).trans (hzero 0).symm

/-- Matrices of foams act additively on the pieces. -/
theorem completedComp_additive (h : IsFoamation M Φ) :
    (completedFunctor Φ lam mu ⋙ completedPiece ha hb n J hx hl ε j).Additive := by
  have := completedFunctor_additive Φ h.additive lam mu
  infer_instance

omit [CharZero k] in
/-- If a functor on shifted webs is linear, then so is its extension. -/
theorem completedExtension_map_smul
    {F : Shifted.Hom (Shifted.mk (underObj (Φ.obj (glWeight k lam))))
      (Shifted.mk (underObj (Φ.obj (glWeight k mu)))) ⥤ ModuleCat.{0} k} (hF : F.Additive)
    (hs : ∀ {u v : Shifted.Hom (Shifted.mk (underObj (Φ.obj (glWeight k lam))))
      (Shifted.mk (underObj (Φ.obj (glWeight k mu))))} (c : k) {η θ : u ⟶ v}, θ.1 = c • η.1 →
        F.map θ = c • F.map η)
    {P Q : completedObj Φ lam ⟶ completedObj Φ mu} (r : k) (f g : P ⟶ Q)
    (hfg : ∀ p q, (g.f p q).1 = r • (f.f p q).1) :
    (completedExtension F hF).map g = r • (completedExtension F hF).map f :=
  @rangeFunctor_map_smul k _ _ _ _ F hF _ _ r f g fun p q => hs r (hfg p q)

/-- Entrywise multiples of matrices of foams act as multiples. -/
theorem completedPiece_map_smul {P Q : completedObj Φ lam ⟶ completedObj Φ mu} (r : k)
    (f g : P ⟶ Q) (hfg : ∀ p q, (g.f p q).1 = r • (f.f p q).1) :
    (completedPiece ha hb n J hx hl ε j).map g =
      r • (completedPiece ha hb n J hx hl ε j).map f :=
  completedExtension_map_smul (homologyPieceFunctor_additive ha hb n J hx hl ε j)
    (homologyPieceFunctor_map_smul ha hb n J hx hl ε j) r f g hfg

variable {n}

/-- **The pieces as a functor without the unbounded weights.** -/
def IsFoamation.modelPiece (h : IsFoamation M Φ) :
    KilledHom (k := k) (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
      (Q := glQ k m) (c := glBubble k m) {nu | ¬ IsBounded n nu} lam mu ⥤ ModuleCat.{0} k :=
  @liftObjectQuotient (GlCompletedHom (k := k) lam mu) _ _
    (killedObjects {nu | ¬ IsBounded n nu} lam mu) (ModuleCat.{0} k) _ _
    (completedFunctor Φ lam mu ⋙ completedPiece ha hb n J hx hl ε j)
    (completedComp_additive ha hb n J hx hl ε j h)
    (fun z (hz : killedObjects {nu | ¬ IsBounded n nu} lam mu z) =>
      h.isZero_completedPiece ha hb n J hx hl ε j (z := z) hz)

/-- The functor is linear. -/
theorem IsFoamation.modelPiece_map_smul (h : IsFoamation M Φ)
    (X Z : killedWeight (k := k) n lam ⟶ killedWeight n mu) (r : k) (f : X ⟶ Z) :
    (h.modelPiece (n := n) ha hb J hx hl ε j).map (r • f) =
      r • (h.modelPiece (n := n) ha hb J hx hl ε j).map f := by
  obtain ⟨X⟩ := X
  obtain ⟨Z⟩ := Z
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
  exact completedPiece_map_smul ha hb n J hx hl ε j r _ _
    fun p q => h.map₂_smul r g.f _ (fun _ _ => rfl) p q

end FoamCat

end
