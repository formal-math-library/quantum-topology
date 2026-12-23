import Canon.Lemmas.InfinityCat.CatLimits.ConeSections
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.SectionsSmall.SectionClasses
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.IntegralTransform.TotalisationConservative
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Small sets of isomorphism classes of coCartesian sections

For a coCartesian fibration whose fibres have small fillers, coCartesian sections over a small
quasicategory with values isomorphic to members of small sets fall into a small set of isomorphism
classes.  A homotopy of sections over the base with invertible values is an isomorphism of
coCartesian sections, and a section homotopic in this way to a coCartesian one is coCartesian.

See more: Lurie, *Higher topos theory*, Proposition 5.4.7.11.

## Main results

* `InfinityCat.isCoCartesianEdge_app_of_invertible_homotopy`: coCartesian values pass along homotopies.
* `InfinityCat.nonempty_hoObj_iso_coCartesianSections`: homotopies give isomorphisms.
* `InfinityCat.exists_small_coCartesianSection_classes`: the small set of classes.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S} {M : K ⟶ S} {g : K ⊗ Δ[0] ⟶ S}

/-- The map of a coCartesian section lies over the map to the base. -/
theorem homVertexEquiv_symm_coCartesianSections_comp (hg : g = fst _ _ ≫ M)
    (s : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K X).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ s) ≫ q = M := by
  have h : ((coCartesianSections q g).ι ≫ fst _ _) ≫ (ihom K).map q =
      coCartesianSectionsProj q g ≫ MonoidalClosed.curry g :=
    (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp q g)
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, h, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  subst hg
  rw [whiskerLeft_fst_assoc, lift_fst_assoc, Category.id_comp]

/-- An edge sent to a coCartesian edge by the start of a homotopy with invertible values is sent to
one by its end. -/
theorem isCoCartesianEdge_app_of_invertible_homotopy [Quasicategory S] (hq : InnerFibration q)
    {L : K ⊗ Δ[1] ⟶ X} (hL : ∀ k, Nonempty (Edge.mk' (homotopyTrace L k)).InvStruct)
    {e : K _⦋1⦌} (he : IsCoCartesianEdge q ((ι₀ ≫ L).app _ e)) :
    IsCoCartesianEdge q ((ι₁ ≫ L).app _ e) := by
  have := hq
  have hj : ∀ j : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u})) ≫
      lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) =
        lift (SSet.yonedaEquiv.symm e) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun j => by
    rw [comp_lift, lift_snd_assoc, lift_fst, Category.id_comp]
  have he' : IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.yonedaEquiv.symm e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ L)) := by
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr he
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (fun z => L.app _ (z, (SSet.const (X := (Δ[1] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)).app _ (SSet.yonedaEquiv (𝟙 _))))
      (yonedaEquiv_symm_app_id e)
  have key := isCoCartesianEdge_of_square hq
    (lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) ≫ L)
    (by rw [← Category.assoc, hj]; exact he') fun j => by
      refine isCoCartesianEdge_of_invStruct q ?_
      obtain ⟨k, hk⟩ : ∃ k : K _⦋0⦌, (SSet.const (stdSimplex.obj₀Equiv.symm j) :
          (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm e = SSet.const k :=
        ⟨_, SSet.const_comp _ _⟩
      rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, hk]
      exact hL k
  rw [← Category.assoc, hj] at key
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr key
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (fun z => L.app _ (z, (SSet.const (X := (Δ[1] : SSet.{u}))
    (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)).app _ (SSet.yonedaEquiv (𝟙 _))))
    (yonedaEquiv_symm_app_id e).symm

/-- **A homotopy of coCartesian sections over the base with invertible values is an
isomorphism.** -/
theorem nonempty_hoObj_iso_coCartesianSections [Quasicategory S] [InnerFibration q]
    (hg : g = fst _ _ ≫ M) {s t : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (L : K ⊗ Δ[1] ⟶ X)
    (L₀ : ι₀ ≫ L = (homVertexEquiv K X).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ s))
    (L₁ : ι₁ ≫ L = (homVertexEquiv K X).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ t))
    (hLq : L ≫ q = fst _ _ ≫ M) (hL : ∀ k, X.IsInvertibleEdge (homotopyTrace L k)) :
    Nonempty (hoObj s ≅ hoObj t) := by
  have hv : ∀ (y : (Δ[1] : SSet.{u}) _⦋0⦌) (e : K _⦋1⦌),
      IsCoCartesianEdge q (L.app _ (e, (Δ[1] : SSet.{u}).σ 0 y)) := fun y e => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have key : ∀ (w : (coCartesianSections q g : SSet.{u}) _⦋0⦌) (j : K ⟶ K ⊗ Δ[1]),
        j ≫ L = (homVertexEquiv K X).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ w) →
          IsCoCartesianEdge q ((j ≫ L).app _ e) := fun w j h =>
      h ▸ (vertex_mem_fullSubcomplex_iff _).1 w.2.2 e
    fin_cases i
    · refine (congrArg (IsCoCartesianEdge q) (congrArg (fun z => L.app _ (e, z)) ?_)).mpr
        (key s _ L₀)
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
    · refine (congrArg (IsCoCartesianEdge q) (congrArg (fun z => L.app _ (e, z)) ?_)).mpr
        (key t _ L₁)
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  let φ : (Δ[1] : SSet.{u}) ⟶ (coCartesianSections q g : SSet.{u}) :=
    Subcomplex.lift _ (range_curry_le_coCartesianSections L
      (by rw [hLq, hg, whiskerLeft_fst_assoc]) hv)
  have hend : ∀ (i : Fin 2) (w : (coCartesianSections q g : SSet.{u}) _⦋0⦌),
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ L =
        (homVertexEquiv K X).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ w) →
      φ.app _ (stdSimplex.obj₀Equiv.symm i) = w := fun i w h => by
    refine Subtype.ext (Prod.ext ?_
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
    apply (homVertexEquiv K X).symm.injective
    refine Eq.trans ?_ h
    change (homVertexEquiv K X).symm ((MonoidalClosed.curry L).app _ _) = _
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
    rfl
  let ε : Edge s t := Edge.mk (SSet.yonedaEquiv φ)
    (by rw [← yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]; exact (congrArg (φ.app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)).trans (hend 0 s L₀))
    (by rw [← yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]; exact (congrArg (φ.app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)).trans (hend 1 t L₁))
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have hε : (coCartesianSections q g : SSet.{u}).IsInvertibleEdge ε.edge := by
    refine isInvertibleEdge_coCartesianSections_of_forall ε
      (z := stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _) fun k => ?_
    refine (congrArg X.IsInvertibleEdge ?_).mpr (hL k)
    rw [homotopyTrace, coCartesianSectionsEval]
    change (lift (SSet.const k) (𝟙 _) ≫
      MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _ (SSet.yonedaEquiv φ) = _
    rw [← SSet.yonedaEquiv_comp, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
      Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  exact nonempty_hoIso_of_edge ε ((isInvertibleEdge_iff_edge ε).2 hε)

/-- **CoCartesian sections over a small quasicategory with values in small sets up to isomorphism
have a small set of isomorphism classes.** -/
theorem exists_small_coCartesianSection_classes [Quasicategory S] [Quasicategory K]
    (hq : IsCoCartesianFibration q) (hg : g = fst _ _ ≫ M) (hK : ∀ d, Small.{w} (K.obj d))
    (hfill : ∀ k, HasSmallFillers.{w} (fibre q (M.app _ k) : SSet.{u}))
    (ev : ∀ k, (coCartesianSections q g : SSet.{u}) ⟶ (fibre q (M.app _ k) : SSet.{u}))
    (hev : ∀ k, ev k ≫ (fibre q (M.app _ k)).ι = coCartesianSectionsEval q g k)
    (P : ∀ k, Set ((fibre q (M.app _ k) : SSet.{u}) _⦋0⦌)) [∀ k, Small.{w} (P k)] :
    ∃ T : Set ((coCartesianSections q g : SSet.{u}) _⦋0⦌), Small.{w} T ∧
      ∀ s, (∀ k, ∃ x ∈ P k, Nonempty (hoObj ((ev k).app _ s) ≅ hoObj x)) →
        ∃ t ∈ T, Nonempty (hoObj s ≅ hoObj t) := by
  classical
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have sq := IsPullback.of_hasPullback q M
  let E : SSet.{u} := pullback q M
  let p : E ⟶ K := pullback.snd q M
  let θ : E ⟶ X := pullback.fst q M
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hp.1
  have : Quasicategory E := quasicategory_of_innerFibration p
  have hpfib : ∀ k, HasSmallFillers.{w} (fibre p k : SSet.{u}) := fun k =>
    HasSmallFillers.of_iso (fibreIsoOfIsPullback sq k) (hfill _)
  have hE := hp.hasSmallFillers hK hpfib
  let P' : ∀ k, Set (E _⦋0⦌) := fun k =>
    (fun x => ((fibreIsoOfIsPullback sq k).inv.app _ x).1) '' P k
  obtain ⟨R, hR, hRp, hRcov⟩ := exists_small_sections (p := p) hE hK P'
  let σ : (coCartesianSections q g : SSet.{u}) _⦋0⦌ → (K ⟶ X) := fun s =>
    (homVertexEquiv K X).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ s)
  let T : Set ((coCartesianSections q g : SSet.{u}) _⦋0⦌) := {t | ∃ r ∈ R, σ t = r ≫ θ}
  have hσ : Function.Injective σ := fun a b h => Subtype.ext (Prod.ext
    ((homVertexEquiv K X).symm.injective h)
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
  have hT : Small.{w} T := by
    refine small_of_injective (β := (fun r => r ≫ θ) '' R) (f := fun t => ⟨σ t.1, ?_⟩)
      fun a b h => Subtype.ext (hσ (congrArg Subtype.val h))
    obtain ⟨r, hr, h⟩ := t.2
    exact ⟨r, hr, h.symm⟩
  refine ⟨T, hT, fun s hs => ?_⟩
  choose x hx hiso using hs
  have hevσ : ∀ k, ((ev k).app _ s).1 = (σ s).app _ k := fun k => by
    refine (congrArg (fun φ : (coCartesianSections q g : SSet.{u}) ⟶ X => φ.app _ s) (hev k)).trans
      ?_
    show _ = ((homVertexEquiv K X).symm (((coCartesianSections q g).ι ≫ fst _ _).app _ s)).app _ k
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, coCartesianSectionsEval]
    exact congrArg₂ (fun a b => (MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app
      (op ⦋0⦌) (a, b)) (const_app_vertex k s) (const_app_vertex (X := K) s k).symm
  let s' : K ⟶ E :=
    sq.lift (σ s) (𝟙 K)
      (by rw [Category.id_comp]; exact homVertexEquiv_symm_coCartesianSections_comp hg s)
  have hs'p : s' ≫ p = 𝟙 K := sq.lift_snd _ _ _
  have hs'θ : s' ≫ θ = σ s := sq.lift_fst _ _ _
  -- edges over the vertices to the chosen values
  have hedge : ∀ k, ∃ c : E _⦋1⦌, E.δ 1 c = s'.app _ k ∧
      E.δ 0 c = ((fibreIsoOfIsPullback sq k).inv.app _ (x k)).1 ∧ p.app _ c = K.σ 0 k ∧
      Nonempty (Edge.mk' c).InvStruct := fun k => by
    let f := fibreIsoOfIsPullback sq k
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (hiso k).some
    let e' := (e.map f.inv).map (fibre p k).ι
    have he' : E.IsInvertibleEdge e'.edge :=
      (isInvertibleEdge_iff_edge _).1 ((he.map f.inv).map (fibre p k).ι)
    have hsrc : (f.inv.app _ ((ev k).app _ s)).1 = s'.app _ k := by
      refine app_ext_of_isPullback sq ?_ ?_
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (fibreIsoOfIsPullback_inv_ι sq k) _) _).trans ((hevσ k).trans ?_)
        exact (congrArg (fun φ : K ⟶ X => φ.app _ k) hs'θ).symm
      · refine ((vertex_mem_fibre_iff p k _).1 (f.inv.app _ _).2).trans ?_
        exact (congrArg (fun φ : K ⟶ K => φ.app _ k) hs'p).symm
    refine ⟨e'.edge, e'.src_eq.trans hsrc, e'.tgt_eq, ?_, he'⟩
    exact (congrArg (fun φ : (fibre p k : SSet.{u}) ⟶ K => φ.app _ (e.map f.inv).edge)
      (fibre_ι_comp p k)).trans (const_app_one k _)
  choose c hc₁ hc₀ hcp hc using hedge
  obtain ⟨H, H₀, Hp, Hc⟩ := exists_section_move hs'p c hc₁ hcp hc
  let swap : K ⊗ Δ[1] ⟶ Δ[1] ⊗ K := lift (snd _ _) (fst _ _)
  have hswap : ∀ k, homotopyTrace (swap ≫ H) k = c k := fun k => by
    rw [homotopyTrace, ← Category.assoc, comp_lift, lift_snd, lift_fst]
    exact Hc k
  let s₁ : K ⟶ E := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ H
  have hs₁p : s₁ ≫ p = 𝟙 K := by rw [Category.assoc, Hp, lift_snd]
  have hs₁v : ∀ k, s₁.app _ k ∈ P' k := fun k => by
    refine ⟨x k, hx k, ?_⟩
    refine (hc₀ k).symm.trans ?_
    rw [← Hc k, ← yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl
    · exact const_app_vertex (X := (Δ[1] : SSet.{u})) k _
  obtain ⟨r, hr, L, L₀, L₁, Lp, hLinv⟩ := hRcov s₁ hs₁p hs₁v
  have hSf : ∀ {A B : K ⟶ E} {G : K ⊗ Δ[1] ⟶ E} (_ : ι₀ ≫ G = A) (_ : ι₁ ≫ G = B)
      (_ : G ≫ p = fst _ _) (_ : ∀ k, Nonempty (Edge.mk' (homotopyTrace G k)).InvStruct)
      (a : (coCartesianSections q g : SSet.{u}) _⦋0⦌), σ a = A ≫ θ →
        ∃ b, σ b = B ≫ θ ∧ Nonempty (hoObj a ≅ hoObj b) := by
    intro A B G hA hB hGp hG a ha
    have htr : ∀ k, X.IsInvertibleEdge (homotopyTrace (G ≫ θ) k) := fun k => by
      obtain ⟨I⟩ := hG k
      rw [homotopyTrace, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact ⟨(I.map θ).ofEq rfl⟩
    have hBq : (B ≫ θ) ≫ q = M := by
      have hBp : B ≫ p = 𝟙 K := by rw [← hB, Category.assoc, hGp, ι₁_fst]
      rw [Category.assoc, sq.w, ← Category.assoc]
      exact (congrArg (· ≫ M) hBp).trans (Category.id_comp _)
    have hBc : ∀ e, IsCoCartesianEdge q ((B ≫ θ).app _ e) := fun e => by
      rw [← hB, Category.assoc]
      refine isCoCartesianEdge_app_of_invertible_homotopy hq.1
        htr ?_
      rw [← Category.assoc, hA, ← ha]
      exact (vertex_mem_fullSubcomplex_iff _).1 a.2.2 e
    let b₀ : ((ihom K).obj X ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ :=
      (homVertexEquiv K X (B ≫ θ), stdSimplex.obj₀Equiv.symm 0)
    have hb : b₀ ∈ (coCartesianSections q g).obj _ := by
      refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 fun e => ?_⟩
      · apply (homVertexEquiv K S).symm.injective
        change (homVertexEquiv K S).symm (((ihom K).map q).app _ (homVertexEquiv K X (B ≫ θ))) =
          (homVertexEquiv K S).symm ((MonoidalClosed.curry g).app _ (stdSimplex.obj₀Equiv.symm 0))
        rw [← HigherCat.homVertexEquiv_comp, Equiv.symm_apply_apply, hBq,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry, hg,
          lift_fst_assoc, Category.id_comp]
      · change IsCoCartesianEdge q
          (((homVertexEquiv K X).symm (homVertexEquiv K X (B ≫ θ))).app _ e)
        rw [Equiv.symm_apply_apply]
        exact hBc e
    have hb' : σ ⟨b₀, hb⟩ = B ≫ θ := Equiv.symm_apply_apply _ _
    refine ⟨⟨b₀, hb⟩, hb', nonempty_hoObj_iso_coCartesianSections hg (G ≫ θ)
      (by rw [← Category.assoc, hA]; exact ha.symm) (by rw [← Category.assoc, hB]; exact hb'.symm)
      ?_ htr⟩
    rw [Category.assoc, sq.w, ← Category.assoc, hGp]
  obtain ⟨b, hb, ⟨i₁⟩⟩ := hSf (G := swap ≫ H) (A := s') (B := s₁)
    (by rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]; exact H₀)
    (by rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst])
    (by rw [Category.assoc, Hp, lift_snd]) (fun k => by rw [hswap]; exact hc k) s hs'θ.symm
  obtain ⟨t, ht, ⟨i₂⟩⟩ := hSf L₀ L₁ Lp hLinv b hb
  exact ⟨t, ⟨r, hr, ht⟩, ⟨i₁ ≪≫ i₂⟩⟩

end InfinityCat
