import Canon.AlgebraicTopology.Quasicategory.Joyal
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.FoundationalLemmas.Joyal.RestrictionBijective
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# The interval of the Joyal model structure and isofibrations

A map out of Cisinski's interval `J` names an invertible edge, and along an isofibration of
quasicategories every invertible edge over it lifts to such a map.  Hence the two ends of `J` lift
against isofibrations, and `J`-homotopic maps into a quasicategory are exactly the naturally
equivalent ones.

## Main results

* `FoundationalLemmas.Joyal.exists_lift_freeInversionInterval`
* `FoundationalLemmas.Joyal.llp_isofibrations_end₀`, `FoundationalLemmas.Joyal.llp_isofibrations_end₁`
* `FoundationalLemmas.Joyal.homotopic_iff_natEquiv`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace FoundationalLemmas.Joyal

open InfinityCat CobordismGeneral.Localisation

variable {A X Y Z : SSet.{u}}

/-- The collapsed face of the generating triangle of a collapsed triangle. -/
theorem δ_one_σ {W : SSet.{u}} (g : collapsedTriangle.{u} ⟶ W) :
    stdSimplex.δ 1 ≫ collapsedTriangle.σ ≫ g =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ pushout.inr _ _ ≫ g :=
  pushout.condition_assoc g

/-- The collapsed face of a triangle out of a collapsed triangle is degenerate. -/
theorem δ_one_yonedaEquiv_σ (g : collapsedTriangle.{u} ⟶ Y) :
    Y.δ 1 (SSet.yonedaEquiv (collapsedTriangle.σ ≫ g)) =
      Y.σ 0 (SSet.yonedaEquiv (pushout.inr _ _ ≫ g)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, δ_one_σ,
    ← (SSet.yonedaEquiv (X := Y)).symm_apply_apply (pushout.inr _ _ ≫ g), yonedaEquiv_symm_zero,
    comp_const, ← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  exact SSet.yonedaEquiv_const_one _

/-- The edge `01` of the left triangle of a map out of `J` is its edge. -/
theorem δ_two_yonedaEquiv_inl (v : freeInversionInterval.{u} ⟶ Y) :
    Y.δ 2 (SSet.yonedaEquiv (collapsedTriangle.σ ≫ pushout.inl _ _ ≫ v)) =
      SSet.yonedaEquiv (freeInversionInterval.edge ≫ v) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg SSet.yonedaEquiv ((congrArg (stdSimplex.δ 2 ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)

/-- The edge `12` of the right triangle of a map out of `J` is its edge. -/
theorem δ_zero_yonedaEquiv_inr (v : freeInversionInterval.{u} ⟶ Y) :
    Y.δ 0 (SSet.yonedaEquiv (collapsedTriangle.σ ≫ pushout.inr _ _ ≫ v)) =
      SSet.yonedaEquiv (freeInversionInterval.edge ≫ v) := by
  rw [← δ_two_yonedaEquiv_inl, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    ((pushout.condition_assoc v).symm.trans (Category.assoc _ _ _)))

/-- A triangle with degenerate long edge at `x` names a map out of a collapsed triangle. -/
theorem exists_collapsedTriangle_map (s : X _⦋2⦌) (x : X _⦋0⦌) (h : X.δ 1 s = X.σ 0 x) :
    ∃ g : collapsedTriangle.{u} ⟶ X,
      collapsedTriangle.σ ≫ g = SSet.yonedaEquiv.symm s ∧ pushout.inr _ _ ≫ g = SSet.yonedaEquiv.symm x := by
  have w : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm x := by
    rw [InfinityCat.yonedaEquiv_symm_δ, h, yonedaEquiv_symm_zero, comp_const,
      ← SSet.yonedaEquiv_const_one, Equiv.symm_apply_apply]
  exact ⟨pushout.desc _ _ w, pushout.inl_desc _ _ w, pushout.inr_desc _ _ w⟩

/-- The edge named by a map out of `J` into a quasicategory is invertible. -/
theorem isInvertibleEdge_edge_comp [Quasicategory Y] (v : freeInversionInterval.{u} ⟶ Y) :
    Y.IsInvertibleEdge (SSet.yonedaEquiv (freeInversionInterval.edge ≫ v)) := by
  let G := SSet.yonedaEquiv (collapsedTriangle.σ ≫ pushout.inl _ _ ≫ v)
  let H := SSet.yonedaEquiv (collapsedTriangle.σ ≫ pushout.inr _ _ ≫ v)
  let e := SSet.yonedaEquiv (freeInversionInterval.edge ≫ v)
  have hG₂ : Y.δ 2 G = e := δ_two_yonedaEquiv_inl v
  have hH₀ : Y.δ 0 H = e := δ_zero_yonedaEquiv_inr v
  have deg : ∀ (W : Y _⦋2⦌) (z : Y _⦋0⦌), Y.δ 1 W = Y.σ 0 z →
      Y.δ 1 (Y.δ 1 W) = z ∧ Y.δ 0 (Y.δ 1 W) = z := fun W z h =>
    ⟨(congrArg (Y.δ 1) h).trans (δ_comp_σ_succ_apply (0 : Fin 1) z),
      (congrArg (Y.δ 0) h).trans (δ_comp_σ_self_apply (0 : Fin 1) z)⟩
  obtain ⟨hG, hG'⟩ := deg G _ (δ_one_yonedaEquiv_σ _)
  obtain ⟨hH, hH'⟩ := deg H _ (δ_one_yonedaEquiv_σ _)
  have hs : Y.δ 1 e = Y.δ 1 (Y.δ 1 G) :=
    ((congrArg _ hG₂).symm).trans (δ_comp_δ_self_apply (i := (1 : Fin 2)) G).symm
  have ht : Y.δ 0 e = Y.δ 0 (Y.δ 1 H) :=
    ((congrArg _ hH₀).symm).trans (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl H).symm
  exact isInvertibleEdge_of_left_right (Edge.mk' e)
    (g := Edge.mk (Y.δ 0 G)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) G).symm.trans (congrArg _ hG₂))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl G).symm.trans
        (hG'.trans (hG.symm.trans hs.symm))))
    (h := Edge.mk (Y.δ 2 H)
      ((δ_comp_δ_self_apply (i := (1 : Fin 2)) H).symm.trans (hH.trans (hH'.symm.trans ht.symm)))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) H).trans (congrArg _ hH₀)))
    (Edge.CompStruct.mk G hG₂ rfl ((δ_one_yonedaEquiv_σ _).trans
      (congrArg (Y.σ 0) (hG.symm.trans hs.symm))))
    (Edge.CompStruct.mk H rfl hH₀ ((δ_one_yonedaEquiv_σ _).trans
      (congrArg (Y.σ 0) (hH'.symm.trans ht.symm))))

/-- Along an isofibration of quasicategories an invertible edge over the edge of a map out of `J`
extends to a map out of `J` over it. -/
theorem exists_lift_freeInversionInterval {q : X ⟶ Y} (hq : InfinityCat.IsIsofibration q)
    (v : freeInversionInterval.{u} ⟶ Y) {e : X _⦋1⦌} (he : X.IsInvertibleEdge e)
    (heq : q.app _ e = SSet.yonedaEquiv (freeInversionInterval.edge ≫ v)) :
    ∃ l : freeInversionInterval.{u} ⟶ X,
      SSet.yonedaEquiv (freeInversionInterval.edge ≫ l) = e ∧ l ≫ q = v := by
  obtain ⟨hX, hY, hqi, -⟩ := hq
  have hco := isCoCartesianEdge_of_isInvertibleEdge hqi (Edge.mk' e) he
  have hca := isCartesianEdge_of_isInvertibleEdge hqi (Edge.mk' e)
    ((isInvertibleEdge_iff_edge _).2 he)
  let G := SSet.yonedaEquiv (collapsedTriangle.σ ≫ pushout.inl _ _ ≫ v)
  let H := SSet.yonedaEquiv (collapsedTriangle.σ ≫ pushout.inr _ _ ≫ v)
  have hG₂ : Y.δ 2 G = q.app _ e := (δ_two_yonedaEquiv_inl v).trans heq.symm
  have hH₀ : Y.δ 0 H = q.app _ e := (δ_zero_yonedaEquiv_inr v).trans heq.symm
  have eG : q.app _ (X.δ 1 e) = SSet.yonedaEquiv (pushout.inr _ _ ≫ pushout.inl _ _ ≫ v) :=
    (δ_naturality_apply q 1 e).trans ((congrArg _ hG₂).symm.trans
      ((δ_comp_δ_self_apply (i := (1 : Fin 2)) G).symm.trans
        ((congrArg (Y.δ 1) (δ_one_yonedaEquiv_σ _)).trans
          (δ_comp_σ_succ_apply (0 : Fin 1) _))))
  have eH : q.app _ (X.δ 0 e) = SSet.yonedaEquiv (pushout.inr _ _ ≫ pushout.inr _ _ ≫ v) :=
    (δ_naturality_apply q 0 e).trans ((congrArg _ hH₀).symm.trans
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl H).symm.trans
        ((congrArg (Y.δ 0) (δ_one_yonedaEquiv_σ _)).trans
          (δ_comp_σ_self_apply (0 : Fin 1) _))))
  obtain ⟨G', hG'₂, hG'₁, hG'q⟩ := hco.exists_two_simplex (X.σ 0 (X.δ 1 e))
    (δ_comp_σ_succ_apply (0 : Fin 1) _) G hG₂
    (by rw [σ_naturality_apply, eG]; exact δ_one_yonedaEquiv_σ _)
  obtain ⟨H', hH'₀, hH'₁, hH'q⟩ := InfinityCat.IsCartesianEdge.exists_two_simplex hca (X.σ 0 (X.δ 0 e))
    (δ_comp_σ_self_apply (0 : Fin 1) _) H hH₀
    (by rw [σ_naturality_apply, eH]; exact δ_one_yonedaEquiv_σ _)
  obtain ⟨cG, hcG, hcG'⟩ := exists_collapsedTriangle_map G' _ hG'₁
  obtain ⟨cH, hcH, hcH'⟩ := exists_collapsedTriangle_map H' _ hH'₁
  have w : (stdSimplex.δ 2 ≫ collapsedTriangle.σ : Δ[1] ⟶ _) ≫ cG =
      (stdSimplex.δ 0 ≫ collapsedTriangle.σ) ≫ cH := by
    rw [Category.assoc, Category.assoc, hcG, hcH, InfinityCat.yonedaEquiv_symm_δ,
      InfinityCat.yonedaEquiv_symm_δ, hG'₂, hH'₀]
  refine ⟨pushout.desc cG cH w, ?_, ?_⟩
  · exact (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ 2 ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (collapsedTriangle.σ ≫ ·)
        (pushout.inl_desc _ _ _)).trans hcG))).trans (InfinityCat.yonedaEquiv_symm_δ _ _)))).trans
      ((SSet.yonedaEquiv.apply_symm_apply _).trans hG'₂)
  · have hG : cG ≫ q = pushout.inl _ _ ≫ v := pushout.hom_ext
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hcG).trans
        ((InfinityCat.yonedaEquiv_symm_app q _).trans ((congrArg SSet.yonedaEquiv.symm hG'q).trans
          (SSet.yonedaEquiv.symm_apply_apply _)))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hcG').trans
        ((InfinityCat.yonedaEquiv_symm_app q _).trans ((congrArg SSet.yonedaEquiv.symm eG).trans
          (SSet.yonedaEquiv.symm_apply_apply _)))))
    have hH : cH ≫ q = pushout.inr _ _ ≫ v := pushout.hom_ext
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hcH).trans
        ((InfinityCat.yonedaEquiv_symm_app q _).trans ((congrArg SSet.yonedaEquiv.symm hH'q).trans
          (SSet.yonedaEquiv.symm_apply_apply _)))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hcH').trans
        ((InfinityCat.yonedaEquiv_symm_app q _).trans ((congrArg SSet.yonedaEquiv.symm eH).trans
          (SSet.yonedaEquiv.symm_apply_apply _)))))
    exact pushout.hom_ext
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (pushout.inl_desc _ _ _)).trans hG))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (pushout.inr_desc _ _ _)).trans hH))

/-- An invertible edge of a quasicategory is named by a map out of `J`. -/
theorem exists_map_of_isInvertibleEdge [Quasicategory X] {e : X _⦋1⦌} (he : X.IsInvertibleEdge e) :
    ∃ l : freeInversionInterval.{u} ⟶ X, SSet.yonedaEquiv (freeInversionInterval.edge ≫ l) = e := by
  have := InfinityCat.HomInitial.quasicategory_point.{u}
  obtain ⟨l, hl, -⟩ := exists_lift_freeInversionInterval
    ((SSet.isIsofibration_iff_infinityCat (stdSimplex.isTerminalObj₀.from X)).1
      ((SSet.isIsofibration_iff_quasicategory_of_isTerminal stdSimplex.isTerminalObj₀ _).2
        inferInstance))
    (stdSimplex.isTerminalObj₀.from _) he
    (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact ⟨l, hl⟩

/-- The end `0` of `J` lifts against isofibrations of quasicategories. -/
theorem llp_isofibrations_end₀ :
    isofibrations.{u}.llp (stdSimplex.δ 1 ≫ freeInversionInterval.edge) := by
  intro X Y q hq
  obtain ⟨hX, hY, -, hlift⟩ := id hq
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨I⟩ := isInvertibleEdge_edge_comp v
  have hs : Y.δ 1 (SSet.yonedaEquiv (freeInversionInterval.edge ≫ v)) = q.app _ (SSet.yonedaEquiv u) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← sq.w, SSet.yonedaEquiv_comp]
  obtain ⟨x', e, ⟨J⟩, he⟩ := hlift (SSet.yonedaEquiv u) _ (Edge.mk _ hs rfl) ⟨I.ofEq rfl⟩
  obtain ⟨l, hl, hlq⟩ := exists_lift_freeInversionInterval hq v (e := e.edge) ⟨J.ofEq rfl⟩ he
  refine ⟨⟨{ l := l, fac_left := SSet.yonedaEquiv.injective ?_, fac_right := hlq }⟩⟩
  rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, hl]
  exact e.src_eq

/-- The end `1` of `J` lifts against isofibrations of quasicategories. -/
theorem llp_isofibrations_end₁ :
    isofibrations.{u}.llp (stdSimplex.δ 0 ≫ freeInversionInterval.edge) := by
  intro X Y q hq
  obtain ⟨hX, hY, -, -⟩ := id hq
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨I⟩ := isInvertibleEdge_edge_comp v
  have ht : Y.δ 0 (SSet.yonedaEquiv (freeInversionInterval.edge ≫ v)) = q.app _ (SSet.yonedaEquiv u) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← sq.w, SSet.yonedaEquiv_comp]
  obtain ⟨x', e, ⟨J⟩, he⟩ := InfinityCat.IsIsofibration.exists_lift_to hq (SSet.yonedaEquiv u)
    (Edge.mk _ rfl ht) ⟨I.ofEq rfl⟩
  obtain ⟨l, hl, hlq⟩ := exists_lift_freeInversionInterval hq v (e := e.edge) ⟨J.ofEq rfl⟩ he
  refine ⟨⟨{ l := l, fac_left := SSet.yonedaEquiv.injective ?_, fac_right := hlq }⟩⟩
  rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, hl]
  exact e.tgt_eq

/-- Two distinct points give a monomorphism out of two points. -/
theorem mono_coprod_desc_points {W : SSet.{u}} (a b : Δ[0] ⟶ W)
    (hab : SSet.yonedaEquiv a ≠ SSet.yonedaEquiv b) : Mono (coprod.desc a b) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  obtain ⟨-, -, hcompl⟩ := (Types.binaryCofan_isColimit_iff _).1
    ⟨isColimitMapCoconeBinaryCofanEquiv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌))
      coprod.inl coprod.inr (isColimitOfPreserves _ (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0]))⟩
  have hsub : ∀ x y : (Δ[0] : SSet.{u}) _⦋n⦌, x = y := fun x y =>
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hne : ∀ x y : (Δ[0] : SSet.{u}) _⦋n⦌, a.app _ x ≠ b.app _ y := fun x y h => hab (by
    have e := congrArg (W.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) h
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at e
    refine Eq.trans ?_ (e.trans ?_) <;>
      exact congrArg _ (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
  have hl : ∀ x, (coprod.desc a b).app _ ((coprod.inl : _ ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]).app
      (op ⦋n⦌) x) = a.app _ x := fun x =>
    congrArg (fun φ => φ.app _ x) (coprod.inl_desc a b)
  have hr : ∀ x, (coprod.desc a b).app _ ((coprod.inr : _ ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]).app
      (op ⦋n⦌) x) = b.app _ x := fun x =>
    congrArg (fun φ => φ.app _ x) (coprod.inr_desc a b)
  intro x x' e
  rcases (Set.ext_iff.1 hcompl.codisjoint.eq_top x).2 (Set.mem_univ x) with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases (Set.ext_iff.1 hcompl.codisjoint.eq_top x').2 (Set.mem_univ x') with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact congrArg _ (hsub p r)
  · exact absurd ((hl p).symm.trans (e.trans (hr r))) (hne p r)
  · exact absurd ((hl r).symm.trans (e.symm.trans (hr p))) (hne r p)
  · exact congrArg _ (hsub p r)

/-- The two ends of `J` are distinct. -/
theorem mono_ends :
    Mono (coprod.desc (stdSimplex.δ 1 ≫ freeInversionInterval.edge)
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge.{u})) := by
  have : Quasicategory (coherentIso : SSet.{u}) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨φ, hφ⟩ := exists_map_of_isInvertibleEdge (X := coherentIso.{u})
    (e := coherentIso.hom.edge) ⟨coherentIso.invStructHom.ofEq rfl⟩
  refine mono_coprod_desc_points _ _ fun h => ?_
  have h' := congrArg (φ.app _) h
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
    stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, hφ, coherentIso.hom.src_eq,
    coherentIso.hom.tgt_eq] at h'
  exact absurd (congrArg (fun x : ComposableArrows WalkingIso.{u} 0 => (x.obj 0).as.down) h')
    Bool.false_ne_true

/-- Maps into a quasicategory that a `J`-homotopy joins are naturally equivalent, and
conversely. -/
theorem homotopic_iff_natEquiv [Quasicategory Z] {f g : A ⟶ Z} :
    freeInversionInterval.Homotopic f g ↔ NatEquiv f g := by
  constructor
  · rintro ⟨h, h₀, h₁⟩
    let k : freeInversionInterval.{u} ⟶ (ihom A).obj Z := curry ((β_ _ _).hom ≫ h)
    have hend : ∀ (j : Fin 2) (f : A ⟶ Z),
        lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ j ≫ freeInversionInterval.edge)
          (𝟙 A) ≫ h = f →
        ((ihom A).obj Z).δ j (SSet.yonedaEquiv (freeInversionInterval.edge ≫ k)) = diagramVertex f := by
      intro j f hf
      rw [← stdSimplex.yonedaEquiv_δ_comp, diagramVertex, ← Category.assoc, ← curry_natural_left]
      refine congrArg (fun φ => SSet.yonedaEquiv (curry φ)) ?_
      rw [← hf, ← Category.assoc (fst A _), ← Category.assoc]
      refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp only [Category.assoc, whiskerLeft_snd, braiding_hom_fst, lift_fst, comp_lift]
        rw [← Category.assoc (fst A Δ[0]), stdSimplex.isTerminalObj₀.hom_ext
          (fst A Δ[0] ≫ stdSimplex.isTerminalObj₀.from A) (snd A Δ[0])]
      · simp
    obtain ⟨I⟩ := isInvertibleEdge_edge_comp k
    let ε : Edge (X := (ihom A).obj Z) (diagramVertex f) (diagramVertex g) :=
      Edge.mk _ (hend 1 f h₀) (hend 0 g h₁)
    exact ⟨@asIso _ _ _ _ (SSet.Truncated.HomotopyCategory.homMk ε.toTruncated)
      ((SSet.isInvertibleEdge_iff_isIso_homMk ε).1 ⟨I.ofEq rfl⟩)⟩
  · rintro ⟨m⟩
    obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (E := (ihom A).obj Z) (x := diagramVertex f)
      (y := diagramVertex g) m.hom
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk ε (by rw [hε]; exact m.isIso_hom)
    obtain ⟨k, hk⟩ := exists_map_of_isInvertibleEdge (X := (ihom A).obj Z)
      (e := ε.edge) ⟨I.ofEq rfl⟩
    have hend : ∀ (j : Fin 2) (f : A ⟶ Z), ((ihom A).obj Z).δ j ε.edge = diagramVertex f →
        lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ j ≫ freeInversionInterval.edge)
          (𝟙 A) ≫ (β_ _ _).hom ≫ uncurry k = f := by
      intro j f hj
      rw [← homOfVertex_diagramVertex_eq f, ← hj, ← hk, ← stdSimplex.yonedaEquiv_δ_comp,
        homOfVertex, Equiv.symm_apply_apply, ← Category.assoc (stdSimplex.δ j),
        uncurry_natural_left, ← Category.assoc (lift _ _), ← Category.assoc (lift _ _)]
      refine congrArg (· ≫ uncurry k) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
    exact ⟨(β_ _ _).hom ≫ uncurry k, hend 1 f ε.src_eq, hend 0 g ε.tgt_eq⟩

end FoundationalLemmas.Joyal
