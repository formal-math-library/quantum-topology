import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.InfinityCat.RelativeFibre
import Canon.Lemmas.InfinityCat.VertexRestriction

/-!
# Maps of relative fibres of left fibrations

For a left fibration `q : X ⟶ B` and an edge of `B`, the edges of `X` over it with a given end form
the fibre of the Kan fibration from the maps over the edge to the fibre at its end.  A map of left
fibrations over a map of bases that is a weak equivalence on every fibre is one on these spaces, so
it is bijective on their components.  The components are described by homotopies of edges that
are stationary at the end.

## Main definitions and results

* `InfinityCat.mapOver.pushforward`, `InfinityCat.mapOver.fibrePushforward`: maps over a map of
  bases.
* `InfinityCat.mapOver.relativePoint`: an edge with the given end, as a point.
* `InfinityCat.mapOver.exists_relativePoint_of_pushforward`,
  `InfinityCat.mapOver.relativePoint_pushforward_eq_iff`: bijectivity on components.
* `InfinityCat.mapOver.relativePoint_eq_of_homotopy`: components by homotopies.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mapOver

/-- The value at a vertex is evaluation there. -/
theorem evalTo_fst {B K W : SSet.{u}} {p : K ⟶ B} (q : W ⟶ B) {v : K _⦋0⦌} {b : B _⦋0⦌}
    (hv : p.app _ v = b) :
    evalTo q hv ≫ pullback.fst q (SSet.const (X := Δ[0]) b) =
      lift (SSet.const v) (𝟙 _) ≫ ev p q :=
  restrictVertex_fst p q v (const_comp_eq hv)

variable {A B K : SSet.{u}} {P : Over A} {F : Over B} {w : A ⟶ B}

/-- Maps over a base, pushed forward along a map over a map of bases. -/
def pushforward (f : P.left ⟶ F.left) (hf : f ≫ F.hom = P.hom ≫ w) {e : K ⟶ A} {e' : K ⟶ B} (he : e ≫ w = e') :
    mapOver e P.hom ⟶ mapOver e' F.hom :=
  curry e' F.hom (ev e P.hom ≫ f) (by rw [Category.assoc, hf, ← Category.assoc, ev_comp, Category.assoc,
    he])

/-- The map of fibres given by a map over a map of bases. -/
abbrev fibrePushforward (f : P.left ⟶ F.left) (hf : f ≫ F.hom = P.hom ≫ w) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (hb : w.app _ a = b) :
    pullback P.hom (SSet.const (X := Δ[0]) a) ⟶ pullback F.hom (SSet.const (X := Δ[0]) b) :=
  pullback.map P.hom _ F.hom _ f (𝟙 _) w hf.symm
    ((SSet.const_comp _ _).trans ((congrArg SSet.const hb).trans (Category.id_comp _).symm))

variable (f : P.left ⟶ F.left) (hf : f ≫ F.hom = P.hom ≫ w) {e : K ⟶ A} {e' : K ⟶ B} (he : e ≫ w = e')

/-- Evaluating a pushforward. -/
theorem whiskerLeft_pushforward_ev :
    (K ◁ pushforward f hf he) ≫ ev e' F.hom = ev e P.hom ≫ f :=
  whiskerLeft_curry_ev _ _ _ _

/-- **A fibrewise weak equivalence over a map of bases gives weak equivalences of the maps over the
bases.** -/
theorem isWeakEquivalence_pushforward (hp : SSet.leftFibrations P.hom) (hq : SSet.leftFibrations F.hom)
    (hfib : ∀ a : A _⦋0⦌, HigherCat.IsWeakEquivalence (fibrePushforward f hf (rfl : w.app _ a = _))) :
    HigherCat.IsWeakEquivalence (pushforward f hf he) := by
  subst he
  have sq := IsPullback.of_hasPullback F.hom w
  let g : P.left ⟶ pullback F.hom w := pullback.lift f P.hom hf
  have hg : g ≫ pullback.snd F.hom w = P.hom := pullback.lift_snd _ _ _
  have h : HigherCat.IsWeakEquivalence (postcomp e g hg) := by
    refine isWeakEquivalence_postcomp_of_fibrewise e hp
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hq) g hg fun s => ?_
    have hc : SSet.const (X := Δ[0]) (e.app _ s) ≫ w = SSet.const (w.app _ (e.app _ s)) :=
      SSet.const_comp _ _
    let i : pullback (pullback.snd F.hom w) (SSet.const (X := Δ[0]) (e.app _ s)) ≅
        pullback F.hom (SSet.const (X := Δ[0]) (w.app _ (e.app _ s))) :=
      pullbackLeftPullbackSndIso F.hom w _ ≪≫ pullback.congrHom rfl hc
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso i.hom) ?_
    convert hfib (e.app _ s) using 1
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [i, g, fibrePushforward, Iso.trans_hom, pullback.congrHom_hom, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      pullbackLeftPullbackSndIso_hom_fst]
  have e₁ : pushforward f hf rfl =
      postcomp e g hg ≫ (mapOverIsoOfIsPullback sq e).hom := by
    apply hom_ext
    rw [whiskerLeft_pushforward_ev, mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, whiskerLeft_curry_ev, reassoc_of% (whiskerLeft_postcomp_ev e g hg),
      pullback.lift_fst]
  rw [e₁]
  exact h.comp (HigherCat.isWeakEquivalence_of_isIso _)

variable (v : K _⦋0⦌) {a : A _⦋0⦌} {b : B _⦋0⦌} (hv : e.app _ v = a) (hv' : e'.app _ v = b)
  (hb : w.app _ a = b)

/-- Pushing forward commutes with restriction to a vertex. -/
theorem evalTo_fibrePushforward :
    evalTo P.hom hv ≫ fibrePushforward f hf hb =
      pushforward f hf he ≫ evalTo F.hom hv' := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc, fibrePushforward, pullback.lift_fst, evalTo_fst,
    ← Category.assoc, evalTo_fst, Category.assoc, ← whiskerLeft_pushforward_ev f hf he,
    ← Category.assoc, ← Category.assoc, lift_whiskerLeft, Category.id_comp, comp_lift,
    SSet.comp_const, Category.comp_id]

end InfinityCat.mapOver

namespace InfinityCat.mapOver

variable {A B K : SSet.{u}} {P : Over A} {F : Over B} {w : A ⟶ B} {e : K ⟶ A} {e' : K ⟶ B}
  {v : K _⦋0⦌} {a : A _⦋0⦌} {b : B _⦋0⦌} (hv : e.app _ v = a) (hv' : e'.app _ v = b)
  (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b))
  (y : Δ[0] ⟶ pullback P.hom (SSet.const (X := Δ[0]) a))

/-- A family of maps over `e'` with the given value at the vertex, in the relative fibre. -/
def relativeLift {L : SSet.{u}} (H : K ⊗ L ⟶ F.left) (hH : H ≫ F.hom = fst K L ≫ e')
    (hend : lift (SSet.const v) (𝟙 L) ≫ H =
      SSet.stdSimplex.isTerminalObj₀.from L ≫ x ≫ pullback.fst _ _) :
    L ⟶ relFibre hv' F x :=
  pullback.lift (curry e' F.hom H hH) (SSet.stdSimplex.isTerminalObj₀.from L) (by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, evalTo_fst, ← Category.assoc, comp_lift,
      SSet.comp_const, Category.comp_id, ← hend]
    conv_rhs => rw [← whiskerLeft_curry_ev e' F.hom H hH]
    rw [← Category.assoc, lift_whiskerLeft, Category.id_comp])

/-- A map over `e'` with the given value at the vertex, as a point of the relative fibre. -/
def relativePoint (σ : K ⟶ F.left) (hσ : σ ≫ F.hom = e')
    (hx : SSet.const v ≫ σ = x ≫ pullback.fst _ _) :
    (relFibre hv' F x) _⦋0⦌ :=
  SSet.yonedaEquiv (relativeLift hv' x (fst K Δ[0] ≫ σ) (by rw [Category.assoc, hσ]) (by
    rw [lift_fst_assoc, hx, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _), Category.id_comp]))

/-- Every point of the relative fibre is a map over `e'`. -/
theorem exists_relativePoint_eq (z : (relFibre hv' F x) _⦋0⦌) :
    ∃ σ hσ hx, relativePoint hv' x σ hσ hx = z := by
  let g : Δ[0] ⟶ mapOver e' F.hom := SSet.yonedaEquiv.symm z ≫ pullback.fst _ _
  have hσ : (lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ g) ≫ ev e' F.hom) ≫ F.hom = e' := by
    rw [Category.assoc, Category.assoc, ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  have hfst : fst K Δ[0] ≫ lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hx : SSet.const v ≫ lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ g) ≫ ev e' F.hom =
      x ≫ pullback.fst _ _ := by
    rw [comp_lift_assoc, Category.comp_id, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.const v ≫ SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 _), ← Category.assoc,
      lift_whiskerLeft, Category.id_comp]
    have h := congrArg (· ≫ pullback.fst F.hom _) (congrArg (SSet.yonedaEquiv.symm z ≫ ·)
      (pullback.condition (f := evalTo F.hom hv') (g := x)))
    simp only [Category.assoc, evalTo_fst] at h
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.yonedaEquiv.symm z ≫ pullback.snd _ _) (𝟙 _)
      |> fun k => (by rw [← Category.assoc, k, Category.id_comp] :
        SSet.yonedaEquiv.symm z ≫ pullback.snd _ _ ≫ x ≫ pullback.fst F.hom _ = x ≫ pullback.fst F.hom _)]
      at h
    rw [← h]
    simp only [g]
    rw [← Category.assoc (SSet.yonedaEquiv.symm z), ← Category.assoc _ (lift _ _), comp_lift,
      SSet.comp_const, Category.comp_id]
  refine ⟨_, hσ, hx, SSet.yonedaEquiv.symm.injective ?_⟩
  rw [relativePoint, Equiv.symm_apply_apply]
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (hom_ext _ _ ?_))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [whiskerLeft_curry_ev, reassoc_of% hfst]

include hv' in
/-- **Homotopic maps over `e'`, stationary at the vertex, give one component.** -/
theorem relativePoint_eq_of_homotopy {σ σ' : K ⟶ F.left} {hσ : σ ≫ F.hom = e'} {hσ' : σ' ≫ F.hom = e'}
    {hx : SSet.const v ≫ σ = x ≫ pullback.fst _ _}
    {hx' : SSet.const v ≫ σ' = x ≫ pullback.fst _ _} (H : K ⊗ Δ[1] ⟶ F.left)
    (hH : H ≫ F.hom = fst _ _ ≫ e') (h₀ : SSet.ι₀ ≫ H = σ) (h₁ : SSet.ι₁ ≫ H = σ')
    (hend : lift (SSet.const v) (𝟙 Δ[1]) ≫ H =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ x ≫ pullback.fst _ _) :
    SSet.π₀.mk (relativePoint hv' x σ hσ hx) = SSet.π₀.mk (relativePoint hv' x σ' hσ' hx') := by
  let γ := relativeLift hv' x H hH hend
  have key : ∀ (i : Fin 2) (τ : K ⟶ F.left) (hτ : τ ≫ F.hom = e')
      (hτx : SSet.const v ≫ τ = x ≫ pullback.fst _ _),
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = τ →
      SSet.yonedaEquiv (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ γ) =
        relativePoint hv' x τ hτ hτx := by
    intro i τ hτ hτx h
    refine congrArg SSet.yonedaEquiv (pullback.hom_ext ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    simp only [γ, Category.assoc, relativeLift, pullback.lift_fst]
    refine hom_ext _ _ ?_
    rw [whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_curry_ev, ← h, ← Category.assoc (fst K Δ[0]), comp_lift, Category.comp_id,
      SSet.comp_const]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by rw [whiskerLeft_snd, lift_snd, SSet.comp_const]))
  rw [← key 0 σ hσ hx h₀, ← key 1 σ' hσ' hx' h₁]
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv γ)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg (fun z => SSet.yonedaEquiv (z ≫ γ))
          (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)))
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg (fun z => SSet.yonedaEquiv (z ≫ γ))
          (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))))

/-- **Maps over `e'` in one component are homotopic, stationary at the vertex.** -/
theorem exists_homotopy_of_relativePoint_eq (hq : SSet.leftFibrations F.hom) {σ σ' : K ⟶ F.left}
    {hσ : σ ≫ F.hom = e'} {hσ' : σ' ≫ F.hom = e'} {hx : SSet.const v ≫ σ = x ≫ pullback.fst _ _}
    {hx' : SSet.const v ≫ σ' = x ≫ pullback.fst _ _}
    (h : SSet.π₀.mk (relativePoint hv' x σ hσ hx) = SSet.π₀.mk (relativePoint hv' x σ' hσ' hx')) :
    ∃ H : K ⊗ Δ[1] ⟶ F.left, H ≫ F.hom = fst _ _ ≫ e' ∧ SSet.ι₀ ≫ H = σ ∧ SSet.ι₁ ≫ H = σ' ∧
      lift (SSet.const v) (𝟙 Δ[1]) ≫ H =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ x ≫ pullback.fst _ _ := by
  have := relFibre.kanComplex hv' x hq
  obtain ⟨γ⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  let g : Δ[1] ⟶ mapOver e' F.hom := SSet.yonedaEquiv.symm γ.edge ≫ pullback.fst _ _
  have hg : ∀ (i : Fin 2) (τ : K ⟶ F.left) (hτ : τ ≫ F.hom = e')
      (hτx : SSet.const v ≫ τ = x ≫ pullback.fst _ _),
      SSet.yonedaEquiv (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫
          SSet.yonedaEquiv.symm γ.edge) = relativePoint hv' x τ hτ hτx →
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ (K ◁ g) ≫ ev e' F.hom = τ := by
    intro i τ hτ hτx h
    have h' := congrArg (· ≫ pullback.fst (evalTo F.hom hv') x)
      (SSet.yonedaEquiv.injective h)
    rw [Category.assoc, relativeLift, pullback.lift_fst] at h'
    have h'' := congrArg (fun z => lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫
      (K ◁ z) ≫ ev e' F.hom) h'
    rw [whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp] at h''
    refine Eq.trans ?_ h''
    simp only [g, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]
  refine ⟨(K ◁ g) ≫ ev e' F.hom, by rw [Category.assoc, ev_comp, whiskerLeft_fst_assoc],
    hg 0 σ hσ hx ?_, hg 1 σ' hσ' hx' ?_, ?_⟩
  · refine Eq.trans ?_ γ.src_eq
    conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply γ.edge, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg (fun z => SSet.yonedaEquiv (z ≫ _))
      (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
  · refine Eq.trans ?_ γ.tgt_eq
    conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply γ.edge, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg (fun z => SSet.yonedaEquiv (z ≫ _))
      (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
  · have h := congrArg (fun z => SSet.yonedaEquiv.symm γ.edge ≫ z ≫ pullback.fst F.hom _)
      (pullback.condition (f := evalTo F.hom hv') (g := x))
    simp only [Category.assoc, evalTo_fst] at h
    rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
    refine Eq.trans ?_ (h.trans (by rw [← Category.assoc _ (pullback.snd _ _),
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm γ.edge ≫ pullback.snd _ _)
        (SSet.stdSimplex.isTerminalObj₀.from Δ[1])]))
    simp only [g, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]

variable (f : P.left ⟶ F.left) (hf : f ≫ F.hom = P.hom ≫ w) (he : e ≫ w = e') (hb : w.app _ a = b)

/-- The map of relative fibres given by a map over a map of bases. -/
abbrev relativeMap :
    relFibre hv P y ⟶
      relFibre hv' F (y ≫ fibrePushforward f hf hb) :=
  pullback.map _ _ _ _ (pushforward f hf he) (𝟙 _) (fibrePushforward f hf hb)
    (evalTo_fibrePushforward f hf he v hv hv' hb) (Category.id_comp _).symm

/-- The map of relative fibres composes maps over the bases with the given map. -/
theorem relativeMap_relativePoint (σ : K ⟶ P.left) (hσ : σ ≫ P.hom = e)
    (hy : SSet.const v ≫ σ = y ≫ pullback.fst _ _) :
    (relativeMap hv hv' y f hf he hb).app _ (relativePoint hv y σ hσ hy) =
      relativePoint hv' (y ≫ fibrePushforward f hf hb) (σ ≫ f)
        (by rw [Category.assoc, hf, reassoc_of% hσ, he]) (by
          rw [reassoc_of% hy, Category.assoc, fibrePushforward, pullback.lift_fst]) := by
  rw [relativePoint, relativePoint]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, relativeLift, pullback.lift_fst,
    relativeLift, pullback.lift_fst]
  refine hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_pushforward_ev,
    reassoc_of% (whiskerLeft_curry_ev e P.hom (fst K Δ[0] ≫ σ) (by rw [Category.assoc, hσ])),
    whiskerLeft_curry_ev]

variable (hp : SSet.leftFibrations P.hom) (hq : SSet.leftFibrations F.hom)
  (hfib : ∀ c : A _⦋0⦌, HigherCat.IsWeakEquivalence (fibrePushforward f hf (rfl : w.app _ c = _)))

include hp hq hfib in
/-- **A fibrewise weak equivalence is one on relative fibres.** -/
theorem isWeakEquivalence_relativeMap :
    HigherCat.IsWeakEquivalence (relativeMap hv hv' y f hf he hb) := by
  have := hp.kanComplex_mapOver e
  have := hq.kanComplex_mapOver e'
  have := kanComplex_fibre_of_leftFibration hp a
  have := kanComplex_fibre_of_leftFibration hq b
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := fibration_evalTo hp hv
  have := fibration_evalTo hq hv'
  subst hb
  exact Export.isWeakEquivalence_pullback_map (isWeakEquivalence_pushforward f hf he hp hq hfib)
    (HigherCat.isWeakEquivalence_id _) (hfib a)
    (evalTo_fibrePushforward f hf he v hv hv' rfl) (Category.id_comp _).symm

include hv he hp hq hfib in
/-- **Every component of the relative fibre downstairs comes from a map over `e`.** -/
theorem exists_relativePoint_of_pushforward
    (z : (relFibre hv' F (y ≫ fibrePushforward f hf hb)) _⦋0⦌) :
    ∃ (σ : K ⟶ P.left) (hσ : σ ≫ P.hom = e) (hy : SSet.const v ≫ σ = y ≫ pullback.fst _ _),
      SSet.π₀.mk (relativePoint hv' (y ≫ fibrePushforward f hf hb) (σ ≫ f)
        (by rw [Category.assoc, hf, reassoc_of% hσ, he]) (by
          rw [reassoc_of% hy, Category.assoc, fibrePushforward, pullback.lift_fst])) =
        SSet.π₀.mk z := by
  obtain ⟨c, hc⟩ :=
    (isWeakEquivalence_relativeMap hv hv' y f hf he hb hp hq hfib).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨σ, hσ, hy, rfl⟩ := exists_relativePoint_eq hv y c
  exact ⟨σ, hσ, hy, by rw [← relativeMap_relativePoint hv hv' y f hf he hb σ hσ hy]; exact hc⟩

include hp hq hfib in
/-- **Maps over `e` give one component downstairs when they give one upstairs.** -/
theorem relativePoint_pushforward_eq_iff {σ σ' : K ⟶ P.left} (hσ : σ ≫ P.hom = e) (hσ' : σ' ≫ P.hom = e)
    (hy : SSet.const v ≫ σ = y ≫ pullback.fst _ _)
    (hy' : SSet.const v ≫ σ' = y ≫ pullback.fst _ _) :
    SSet.π₀.mk (relativePoint hv' (y ≫ fibrePushforward f hf hb) (σ ≫ f)
        (by rw [Category.assoc, hf, reassoc_of% hσ, he]) (by
          rw [reassoc_of% hy, Category.assoc, fibrePushforward, pullback.lift_fst])) =
      SSet.π₀.mk (relativePoint hv' (y ≫ fibrePushforward f hf hb) (σ' ≫ f)
        (by rw [Category.assoc, hf, reassoc_of% hσ', he]) (by
          rw [reassoc_of% hy', Category.assoc, fibrePushforward, pullback.lift_fst])) ↔
      SSet.π₀.mk (relativePoint hv y σ hσ hy) = SSet.π₀.mk (relativePoint hv y σ' hσ' hy') := by
  rw [← relativeMap_relativePoint hv hv' y f hf he hb σ hσ hy,
    ← relativeMap_relativePoint hv hv' y f hf he hb σ' hσ' hy']
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact (isWeakEquivalence_relativeMap hv hv' y f hf he hb hp hq hfib).bijective_mapπ₀.1.eq_iff

end InfinityCat.mapOver
