import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily
import Canon.Lemmas.InfinityCat.UnitalLifts.SectionHomotopy

/-!
# Modules over an algebra with values in a set with unital lifts

Let `P` have unital lifts and let `A` be an algebra with values in `P` whose unit is coCartesian
relative to `P`.  Then forgetting the action is a trivial fibration over the objects in `P`: a
module with underlying objects in `P` is the relative left Kan extension of its underlying object
along the identity of `⟨1⟩`, whose values at null maps are forced to be those of `A` up to an
invertible homotopy (Lurie, *Higher algebra*, Proposition 4.8.2.10).

## Main results

* `InfinityCat.HasUnitalLifts.exists_moduleFamily`: the extension of families of modules.
* `InfinityCat.HasUnitalLifts.exists_lift_moduleForget`: the lifting property of forgetting.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace MarkedPointed

/-- Pointed sets marked at the base point. -/
def atNull : FinPtd.{u} ⥤ MarkedPointed.{u} where
  obj n := Under.mk (Y := n) fun _ => none
  map g := Under.homMk g rfl

/-- The identity of `⟨1⟩` is initial among pointed sets with a marked point. -/
noncomputable def isInitialBase : IsInitial (Under.mk (𝟙 (FinPtd.of.{u} 1)) : MarkedPointed.{u}) :=
  Under.mkIdInitial

theorem atNull_comp_target : nerveMap atNull.{u} ≫ target = 𝟙 _ :=
  rfl

/-- A chain marked at the base point comes from its targets. -/
theorem eq_atNull_of_mem_null {d : SimplexCategoryᵒᵖ} {x : (nerve MarkedPointed.{u}).obj d}
    (hx : x ∈ null.obj d) : (nerveMap atNull).app d (target.app d x) = x := by
  have key : ∀ {a a' b b' : MarkedPointed.{u}} {g : a ⟶ b} {g' : a' ⟶ b'}, a = a' → b = b' →
      HEq g.right g'.right → HEq g g' := by
    rintro a _ b _ g g' rfl rfl h
    exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))
  have hobj : ∀ i, atNull.obj ((x : ComposableArrows _ d.unop.len).obj i).right =
      (x : ComposableArrows _ d.unop.len).obj i := fun i =>
    congrArg (Under.mk (X := FinPtd.of.{u} 1)) (funext fun k => (hx i k).symm)
  exact CategoryTheory.Functor.hext hobj fun i j g => key (hobj i) (hobj j) HEq.rfl

/-- The identity of `⟨1⟩` is not marked at the base point. -/
theorem atNull_app_ne_const {d : SimplexCategoryᵒᵖ} (n : (nerve FinPtd.{u}).obj d) :
    (nerveMap atNull).app d n ≠ (nerve MarkedPointed.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op base := fun e => by
  have h := congrArg (fun x : ComposableArrows MarkedPointed.{u} d.unop.len =>
    Option.isNone ((x.obj 0).hom (0 : Fin 1))) e
  exact Bool.noConfusion h

/-- A map out of `⟨1⟩` to itself marks the point or the base point. -/
theorem eq_base_or_eq_atNull (f : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) :
    Under.mk f = Under.mk (𝟙 (FinPtd.of 1)) ∨ Under.mk f = atNull.obj (FinPtd.of 1) := by
  rcases hf : f (0 : Fin 1) with _ | y
  · exact Or.inr (congrArg Under.mk (funext fun l =>
      (congrArg f (Subsingleton.elim (α := Fin 1) l 0)).trans hf))
  · exact Or.inl (congrArg Under.mk (funext fun l =>
      (congrArg f (Subsingleton.elim (α := Fin 1) l 0)).trans
        (hf.trans (congrArg some (Subsingleton.elim (α := Fin 1) y l)))))

end MarkedPointed

namespace HasUnitalLifts

open MarkedPointed

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- **Families of modules extend.**  For a section `F` with values in `P` that sends every map to
an edge coCartesian relative to `P`, a family of objects in `P` over `⟨1⟩` extends to a family on
the maps out of `⟨1⟩` with the values of `F` at null maps, extending one given on a part of the
parameters. -/
theorem exists_moduleFamily [Quasicategory C] (h : HasUnitalLifts q P) {T : SSet.{u}}
    (A : T.Subcomplex) (F : NFin.{u} ⟶ (fullSubcomplex C P : SSet.{u}))
    (hF : F ≫ restrictTo q P = 𝟙 _)
    (hFc : ∀ e, IsCoCartesianEdge (restrictTo q P) (F.app (op ⦋1⦌) e))
    (x : T ⟶ (fullSubcomplex C P : SSet.{u}))
    (hx : x ≫ restrictTo q P = SSet.const (NFin.pt 1))
    (s : nerve MarkedPointed.{u} ⊗ (A : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u}))
    (hs : s ≫ restrictTo q P = fst _ _ ≫ target)
    (hsx : atInitial (Under.mk (𝟙 (FinPtd.of.{u} 1))) _ ≫ s = A.ι ≫ x)
    (hsF : nerveMap atNull ▷ (A : SSet.{u}) ≫ s = fst _ _ ≫ F)
    (hsc : ∀ (j : MarkedPointed.{u}) (t : (A : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge (restrictTo q P)
        (s.app _ (((nerve.edgeMk (isInitialBase.to j)).edge, (A : SSet.{u}).σ 0 t) :
          (nerve MarkedPointed.{u} ⊗ (A : SSet.{u})) _⦋1⦌))) :
    ∃ w : nerve MarkedPointed.{u} ⊗ T ⟶ (fullSubcomplex C P : SSet.{u}),
      w ≫ restrictTo q P = fst _ _ ≫ target ∧ nerve MarkedPointed.{u} ◁ A.ι ≫ w = s ∧
      atInitial (Under.mk (𝟙 (FinPtd.of.{u} 1))) T ≫ w = x ∧
      nerveMap atNull ▷ T ≫ w = fst _ _ ≫ F ∧
      ∀ (e : (nerve MarkedPointed.{u}) _⦋1⦌) (t : T _⦋0⦌),
        IsCoCartesianEdge (restrictTo q P)
          (w.app _ ((e, T.σ 0 t) : (nerve MarkedPointed.{u} ⊗ T) _⦋1⦌)) := by
  let M := nerve MarkedPointed.{u}
  let X : SSet.{u} := (fullSubcomplex C P : SSet.{u})
  let p : X ⟶ nerve FinPtd.{u} := restrictTo q P
  have hp : InnerFibration p := innerFibration_of_quasicategory_nerve _
  -- the extension without the condition on null maps
  have hlift : ∀ (y : X _⦋0⦌) (j : MarkedPointed.{u}), p.app _ y = NFin.pt 1 →
      ∃ e : X _⦋1⦌, X.δ 1 e = y ∧
        p.app _ e = target.app _ (nerve.edgeMk (isInitialBase.to j)).edge ∧
        IsCoCartesianEdge p e := fun y j hy => by
    obtain ⟨e, he₁, he₂, he₃⟩ := h.lift y 1 (target.app _ (nerve.edgeMk (isInitialBase.to j)).edge)
      le_rfl hy (((nerve.edgeMk (isInitialBase.to j)).map target).src_eq.trans hy.symm)
      fun i i' _ _ => Subsingleton.elim (α := Fin 1) i i'
    exact ⟨e, he₁, he₂, he₃⟩
  obtain ⟨w₀, hw₀, hw₀A, hw₀x, hw₀c⟩ := exists_family_of_isInitial (p := p) isInitialBase target A
    x hx s hs hsx hsc hlift
  -- its homotopy to the section on the null maps
  have hnc : ∀ (n : FinPtd.{u}) (t : T _⦋0⦌), IsCoCartesianEdge p
      ((nerveMap atNull ▷ T ≫ w₀).app _
        (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, T.σ 0 t) :
          (nerve FinPtd.{u} ⊗ T) _⦋1⦌)) := fun n t => hw₀c _ t
  have hnp : (nerveMap atNull ▷ T ≫ w₀) ≫ p = fst _ _ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨n, t⟩ => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hw₀ d)
      (((nerveMap atNull).app d n, t) : (M ⊗ T).obj d)
  have hnA : nerve FinPtd.{u} ◁ A.ι ≫ nerveMap atNull ▷ T ≫ w₀ =
      nerve FinPtd.{u} ◁ A.ι ≫ fst _ _ ≫ F := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨n, a⟩ => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw₀A d)
      (((nerveMap atNull).app d n, a) : (M ⊗ (A : SSet.{u})).obj d)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hsF d)
          ((n, a) : (nerve FinPtd.{u} ⊗ (A : SSet.{u})).obj d))
  obtain ⟨K, hK₀, hK₁, hKp, hKA, hKi⟩ := h.exists_homotopy A (nerveMap atNull ▷ T ≫ w₀)
    (fst _ _ ≫ F) hnp
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF).trans (Category.comp_id _))) hnc
    (fun n t => hFc _) hnA
  -- glue it with the constant homotopy on the other given parts
  let f₁ := M ◁ A.ι
  let f₂ := atInitial (Under.mk (𝟙 (FinPtd.of.{u} 1))) T
  let f₃ := nerveMap atNull.{u} ▷ T
  have : Mono f₁ := mono_whiskerLeft_of_mono _ _
  have : IsSplitMono f₃ := IsSplitMono.mk'
    ⟨target ▷ T, NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩
  let V : (M ⊗ T).Subcomplex := Subcomplex.range f₁ ⊔ Subcomplex.range f₂
  let U : (M ⊗ T).Subcomplex := V ⊔ Subcomplex.range f₃
  let i₁ : (V : SSet.{u}) ⊗ Δ[1] ⟶ (M ⊗ T) ⊗ Δ[1] := V.ι ▷ Δ[1]
  let i₂ : (nerve FinPtd.{u} ⊗ T) ⊗ Δ[1] ⟶ (M ⊗ T) ⊗ Δ[1] := f₃ ▷ Δ[1]
  have hmono : ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i], Mono (i ▷ (Δ[1] : SSet.{u})) :=
    fun {K L} i _ => ⟨fun a b e => CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono i).1 (by simpa using congrArg (· ≫ fst L Δ[1]) e))
      (by simpa using congrArg (· ≫ snd L Δ[1]) e)⟩
  have : Mono i₁ := hmono _
  have : Mono i₂ := hmono _
  have hcompat : ∀ d (a : ((V : SSet.{u}) ⊗ Δ[1]).obj d)
      (b : ((nerve FinPtd.{u} ⊗ T) ⊗ Δ[1]).obj d), i₁.app d a = i₂.app d b →
        (fst _ _ ≫ V.ι ≫ w₀).app d a = K.app d b := by
    rintro d ⟨⟨z, hz⟩, e⟩ ⟨⟨n, t⟩, e'⟩ hab
    obtain rfl : z = f₃.app d (n, t) := congrArg Prod.fst hab
    obtain rfl : e = e' := congrArg Prod.snd hab
    rcases hz with ⟨a, ha⟩ | ⟨b, hb⟩
    · obtain rfl : a.2.1 = t := congrArg Prod.snd ha
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hKA d)
        (((n, a.2), e) : ((nerve FinPtd.{u} ⊗ (A : SSet.{u})) ⊗ Δ[1]).obj d)).symm
    · exact absurd (congrArg Prod.fst hb).symm (atNull_app_ne_const n)
  obtain ⟨g', hg'₁, hg'₂⟩ := exists_map_on_union i₁ i₂ (fst _ _ ≫ V.ι ≫ w₀) K hcompat
  have hle : Subcomplex.range (U.ι ▷ (Δ[1] : SSet.{u})) ≤
      Subcomplex.range i₁ ⊔ Subcomplex.range i₂ := by
    rintro d _ ⟨⟨⟨z, hz | ⟨a, rfl⟩⟩, e⟩, rfl⟩
    · exact Or.inl ⟨(⟨z, hz⟩, e), rfl⟩
    · exact Or.inr ⟨(a, e), rfl⟩
  let g : (U : SSet.{u}) ⊗ Δ[1] ⟶ X := Subcomplex.lift _ hle ≫ g'
  have hgV : ∀ {d} (z : (M ⊗ T).obj d) (hz : z ∈ V.obj d) (e : (Δ[1] : SSet.{u}).obj d),
      g.app d ((⟨z, Or.inl hz⟩, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj d) = w₀.app d z :=
    fun {d} z hz e => hg'₁ d (⟨z, hz⟩, e) _
  have hgN : ∀ {d} (a : (nerve FinPtd.{u} ⊗ T).obj d) (e : (Δ[1] : SSet.{u}).obj d),
      g.app d ((⟨f₃.app d a, Or.inr ⟨a, rfl⟩⟩, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj d) =
        K.app d (a, e) :=
    fun {d} a e => hg'₂ d (a, e) _
  have hg₀ : ι₀ ≫ g = U.ι ≫ w₀ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨z, hz | ⟨a, rfl⟩⟩
    · exact hgV z hz _
    · exact (hgN a _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hK₀ d) a)
  have hgp : g ≫ p = U.ι ▷ Δ[1] ≫ fst _ _ ≫ fst _ _ ≫ target := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨z, hz | ⟨a, rfl⟩⟩, e⟩
    · exact (congrArg (p.app d) (hgV z hz e)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hw₀ d) z)
    · exact (congrArg (p.app d) (hgN a e)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hKp d)
          ((a, e) : ((nerve FinPtd.{u} ⊗ T) ⊗ Δ[1]).obj d))
  have hedge : ∀ k : (U : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) := by
    rintro ⟨z, hz | ⟨a, rfl⟩⟩
    · refine (congrArg (IsCoCartesianEdge p) ?_).mpr (isCoCartesianEdge_σ_zero hp (w₀.app _ z))
      exact (component_eq_app_σ g _).trans
        ((hgV _ (((V : SSet.{u}).σ 0 ⟨z, hz⟩).2) _).trans (σ_naturality_apply w₀ 0 z))
    · refine (congrArg (IsCoCartesianEdge p) ?_).mpr
        (isCoCartesianEdge_restrictTo_of_isInvertibleEdge (Edge.mk' _) (hKi a))
      exact (component_eq_app_σ g _).trans (((congrArg (fun w => g.app _ (w, _))
        (Subtype.ext (σ_naturality_apply f₃ 0 a).symm)).trans (hgN _ _)).trans
          (component_eq_app_σ K a).symm)
  obtain ⟨G, hG₁, hG₀, hGp, hGc⟩ := exists_coCartesian_homotopy_extension (p := p) U g w₀
    (fst _ _ ≫ fst _ _ ≫ target) hg₀ hgp (hw₀.trans (ι₀_fst_assoc _ _).symm) hedge fun b _ => by
      refine ⟨X.σ 0 (w₀.app _ b), δ_comp_σ_succ_apply (0 : Fin 1) _, ?_,
        isCoCartesianEdge_σ_zero hp _⟩
      refine (σ_naturality_apply p 0 _).trans (Eq.trans ?_
        (component_eq_app_σ (fst (M ⊗ T) Δ[1] ≫ fst M T ≫ target) b).symm)
      exact (congrArg ((nerve FinPtd.{u}).σ 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hw₀ _) b)).trans
          (σ_naturality_apply (fst M T ≫ target) 0 b).symm
  have hGU : ∀ {d} (z : (M ⊗ T).obj d) (hz : z ∈ U.obj d), (ι₁ ≫ G).app d z =
      g.app d ((⟨z, hz⟩, endSimplex d 1) : ((U : SSet.{u}) ⊗ Δ[1]).obj d) := fun {d} z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ d)
      ((⟨z, hz⟩, endSimplex d 1) : ((U : SSet.{u}) ⊗ Δ[1]).obj d)
  refine ⟨ι₁ ≫ G, ?_, ?_, ?_, ?_, fun e t => ?_⟩
  · rw [Category.assoc, hGp, ι₁_fst_assoc]
    rfl
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact ((hGU _ (Or.inl (Or.inl ⟨a, rfl⟩))).trans (hgV _ (Or.inl ⟨a, rfl⟩) _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw₀A d) a)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact ((hGU _ (Or.inl (Or.inr ⟨a, rfl⟩))).trans (hgV _ (Or.inr ⟨a, rfl⟩) _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw₀x d) a)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact ((hGU _ (Or.inr ⟨a, rfl⟩)).trans (hgN a _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hK₁ d) a)
  · refine isCoCartesianEdge_app_of_homotopy hp G hGc _ ?_
    rw [hG₀]
    exact hw₀c e t

/-- **Forgetting the action lifts against monomorphisms into `P`.**  If `A` takes values in `P`
and its unit is coCartesian relative to `P`, then maps into the underlying objects in `P` lift to
modules over `A`, extending any lift given on a part. -/
theorem exists_lift_moduleForget [Quasicategory C] (h : HasUnitalLifts q P)
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (F : NFin.{u} ⟶ (fullSubcomplex C P : SSet.{u}))
    (hFA : F ≫ (fullSubcomplex C P).ι = algebraSection q A)
    (hunit : IsCoCartesianEdge (restrictTo q P) (F.app _ (NFin.fold.{u} 0).edge))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (a : K ⟶ (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
    (b : L ⟶ (underlying q : SSet.{u})) (hb : ∀ v : L _⦋0⦌, (b.app _ v).1 ∈ P)
    (hab : a ≫ moduleForget q A = i ≫ b) :
    ∃ l : L ⟶ (underlying (commutativeModulesOver.proj q A) : SSet.{u}),
      i ≫ l = a ∧ l ≫ moduleForget q A = b := by
  let U₀ := underlying (commutativeModulesOver.proj q A)
  let φ : K ⟶ commutativeModules q := a ≫ U₀.ι ≫ (commutativeModulesOver q A).ι
  have hφ : φ ≫ commutativeModules.toFinPointed q = SSet.const (NFin.pt 1) := by
    change a ≫ U₀.ι ≫ commutativeModulesOver.proj q A = _
    rw [fibre_ι_comp, SSet.comp_const]
  have hφA : φ ≫ commutativeModules.toAlgebras q = SSet.const A := by
    change a ≫ U₀.ι ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.toAlgebras q = _
    rw [fibre_ι_comp, SSet.comp_const, SSet.comp_const]
  obtain ⟨H, hH, hHnull, hHinert, hHfam⟩ := MarkedPointed.exists_toFamily φ hφ
  -- the section
  have hAop := isOperadMap_algebraSection q A
  have hF : F ≫ restrictTo q P = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hFA).trans hAop.1)
  have hF₀ := h.isCoCartesianEdge_app_fromZero hF hunit fun n i => by
    refine (congrArg (IsCoCartesianEdge q)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hFA _) (NFin.rho.{u} n i).edge)).mpr ?_
    exact (hAop.2 _ ⟨NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩).2
  have hFc := isCoCartesianEdge_app hF₀
  have hFP : ∀ z : NFin.{u} _⦋0⦌, (algebraSection q A).app _ z ∈ P := fun z =>
    Eq.subst (motive := fun c => c ∈ P)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hFA _) z)
      ((vertex_mem_fullSubcomplex_iff _).1 (F.app _ z).2)
  -- the given family takes values in `P`
  have hforget : φ ≫ commutativeModules.forget q = i ≫ b ≫ (underlying q).ι :=
    (congrArg (· ≫ (underlying q).ι) hab).trans (Category.assoc _ _ _)
  have hHP : ∀ z, H.app (op ⦋0⦌) z ∈ P := by
    rintro ⟨j, k⟩
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective j
    have hnull : ∀ j' : MarkedPointed.{u}, FinPtd.IsNull j'.hom →
        H.app (op ⦋0⦌) (nerveEquiv.symm j', k) ∈ P := fun j' hj' => by
      have e := hHnull (op ⦋0⦌) (nerveEquiv.symm j') k (fun _ => hj')
      rw [hφA] at e
      exact Eq.subst (motive := fun c => c ∈ P) e.symm (hFP _)
    refine h.mem_of_projections j.right.card _
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH _) _) fun m => ?_
    let g : j ⟶ Under.mk (j.hom ≫ FinPtd.rho j.right.card m) := Under.homMk (FinPtd.rho _ m) rfl
    refine ⟨H.app _ ((nerve.edgeMk g).edge, K.σ 0 k), ?_, ?_, ?_, ?_⟩
    · exact ((LocalizationExistence.pairEdge (nerve.edgeMk g) (Edge.id k)).map H).src_eq
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋1⦌))
        (((nerve.edgeMk g).edge, K.σ 0 k) : (nerve MarkedPointed.{u} ⊗ K) _⦋1⦌)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine (congrArg (fun y => IsCoCartesianEdge q (H.app (op ⦋1⦌) ((nerve.edgeMk g).edge, y)))
        (SSet.const_app_one_eq_σ (K := nerve MarkedPointed.{u}) k (nerve.edgeMk g).edge)).mp ?_
      exact hHinert k _ (NFin.isInertEdge_rho _ m)
    · refine Eq.subst (motive := fun c => c ∈ P)
        ((LocalizationExistence.pairEdge (nerve.edgeMk g) (Edge.id k)).map H).tgt_eq.symm ?_
      rcases eq_base_or_eq_atNull (j.hom ≫ FinPtd.rho j.right.card m) with hm | hm <;> rw [hm]
      swap
      · exact hnull _ fun _ => rfl
      · refine Eq.subst (motive := fun c => c ∈ P) ?_ (hb (i.app _ k))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (hforget.symm.trans (hHfam.forget hφ)) _) k).trans rfl
  let H' : nerve MarkedPointed.{u} ⊗ K ⟶ (fullSubcomplex C P : SSet.{u}) :=
    Subcomplex.lift H (range_le_fullSubcomplex _ hHP)
  -- pass to the image of `i`
  let S := Subcomplex.range i
  let e := asIso (Subcomplex.toRange i)
  let s : nerve MarkedPointed.{u} ⊗ (S : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u}) :=
    nerve MarkedPointed.{u} ◁ e.inv ≫ H'
  let x : L ⟶ (fullSubcomplex C P : SSet.{u}) :=
    Subcomplex.lift (b ≫ (underlying q).ι) (range_le_fullSubcomplex _ hb)
  have hx : x ≫ restrictTo q P = SSet.const (NFin.pt 1) := by
    change b ≫ (underlying q).ι ≫ q = _
    rw [fibre_ι_comp, SSet.comp_const]
  have hS : ∀ {d : SimplexCategoryᵒᵖ} (z : (S : SSet.{u}).obj d),
      i.app d (e.inv.app d z) = z.1 := fun {d} z => by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id d) z
    exact congrArg Subtype.val this
  have hsx : atInitial (Under.mk (𝟙 (FinPtd.of.{u} 1))) _ ≫ s = S.ι ≫ x := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
    refine Eq.trans ?_ (congrArg (fun y => (b.app d y).1) (hS z))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((hHfam.forget hφ).symm.trans hforget) d) (e.inv.app d z))
  have hsF : nerveMap atNull ▷ (S : SSet.{u}) ≫ s = fst _ _ ≫ F := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨n, z⟩ => Subtype.ext ?_)
    change H.app d ((nerveMap atNull).app d n, e.inv.app d z) = (F.app d n).1
    have e₁ := hHnull d ((nerveMap atNull).app d n) (e.inv.app d z) (fun k _ => rfl)
    rw [hφA] at e₁
    exact e₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hFA d) n).symm
  -- its edges out of the identity of `⟨1⟩` are coCartesian relative to `P`
  have hbase : ∀ (k : K _⦋0⦌) (j : MarkedPointed.{u}), IsCoCartesianEdge (restrictTo q P)
      (H'.app _ (((nerve.edgeMk (isInitialBase.to j)).edge, K.σ 0 k) :
        (nerve MarkedPointed.{u} ⊗ K) _⦋1⦌)) := by
    intro k j
    let G : nerve MarkedPointed.{u} ⟶ (fullSubcomplex C P : SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const k) ≫ H'
    have hG : ∀ {d} (z : (nerve MarkedPointed.{u}).obj d), q.app d (G.app d z).1 = target.app d z :=
      fun {d} z => ConcreteCategory.congr_hom (NatTrans.congr_app hH d) _
    have hp : InnerFibration (restrictTo q P) := innerFibration_of_quasicategory_nerve _
    have hGi : ∀ e, NFin.IsInertEdge (target.app _ e) → IsCoCartesianEdge q (G.app (op ⦋1⦌) e).1 :=
      hHinert k
    have hGF : ∀ e, G.app (op ⦋1⦌) ((nerveMap atNull).app _ e) = F.app _ e := fun e =>
      Subtype.ext ((hHnull _ _ _ (fun l _ => rfl)).trans (by
        rw [hφA]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hFA _) e).symm))
    have comp : ∀ {j₁ j₂ j₃ : MarkedPointed.{u}} (f : j₁ ⟶ j₂) (f' : j₂ ⟶ j₃),
        Edge.CompStruct ((nerve.edgeMk f).map G) ((nerve.edgeMk f').map G)
          ((nerve.edgeMk (f ≫ f')).map G) := fun f f' =>
      (Classical.choice ((nerve.nonempty_compStruct_iff (C := MarkedPointed.{u}) f f' _).2 rfl)).map G
    -- to the sets marked at the base point, through `⟨0⟩`
    have hnull : ∀ n : FinPtd.{u}, IsCoCartesianEdge (restrictTo q P)
        ((nerve.edgeMk (isInitialBase.to (atNull.obj n))).map G).edge := fun n => by
      have c := comp (isInitialBase.to (atNull.obj (FinPtd.of.{u} 0)))
        (atNull.map (FinPtd.fromZero n))
      rw [isInitialBase.hom_ext (_ ≫ _) (isInitialBase.to (atNull.obj n))] at c
      refine (congrArg (IsCoCartesianEdge _) c.d₁).mp (IsCoCartesianEdge.long_of_triangle hp
        c.simplex ((congrArg (IsCoCartesianEdge _) c.d₂).mpr ?_)
        ((congrArg (IsCoCartesianEdge _) c.d₀).mpr ?_))
      · exact isCoCartesianEdge_fullSubcomplex_ι_comp q P _
          (hGi (nerve.edgeMk _).edge fun l => (show Fin 0 from l).elim0)
      · refine (congrArg (IsCoCartesianEdge _) ?_).mp (hFc (nerve.edgeMk (FinPtd.fromZero n)).edge)
        exact (hGF _).symm.trans (congrArg (G.app _)
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
    refine (congrArg (IsCoCartesianEdge _) ?_).mp (h.isCoCartesianEdge_of_projections
      (n := j.right.card) ((nerve.edgeMk (isInitialBase.to j)).map G) le_rfl (hG _)
      (hG (d := op ⦋0⦌) (nerveEquiv.symm j))
      ((congrArg (fun z : ComposableArrows FinPtd.{u} 1 => FinPtd.IsSemiInert z.hom)
        (hG (nerve.edgeMk (isInitialBase.to j)).edge)).mpr
          fun l l' _ _ => Subsingleton.elim (α := Fin 1) l l') fun m => ?_)
    · exact congrArg (fun y => H'.app (op ⦋1⦌) ((nerve.edgeMk (isInitialBase.to j)).edge, y))
        (SSet.const_app_one_eq_σ (K := nerve MarkedPointed.{u}) k _)
    · let g : j ⟶ Under.mk (j.hom ≫ FinPtd.rho j.right.card m) := Under.homMk (FinPtd.rho _ m) rfl
      have c := comp (isInitialBase.to j) g
      rw [isInitialBase.hom_ext (_ ≫ _) (isInitialBase.to _)] at c
      refine ⟨_, (nerve.edgeMk g).map G, _, (hG _).trans ?_, hGi _ (NFin.isInertEdge_rho _ m), ?_,
        ⟨c⟩⟩
      · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      rcases eq_base_or_eq_atNull (j.hom ≫ FinPtd.rho j.right.card m) with hm | hm <;> rw [hm]
      swap
      · exact hnull _
      · rw [IsInitial.to_self, nerve.edgeMk_id]
        exact (congrArg (IsCoCartesianEdge _) (σ_naturality_apply G 0 _)).mpr
          (isCoCartesianEdge_σ_zero hp _)
  have hsp : s ≫ restrictTo q P = fst _ _ ≫ target := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨j, z⟩ => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
      ((j, e.inv.app d z) : (nerve MarkedPointed.{u} ⊗ K).obj d)
  have hsc : ∀ (j : MarkedPointed.{u}) (t : (S : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge (restrictTo q P)
        (s.app _ (((nerve.edgeMk (isInitialBase.to j)).edge, (S : SSet.{u}).σ 0 t) :
          (nerve MarkedPointed.{u} ⊗ (S : SSet.{u})) _⦋1⦌)) := fun j t => by
    refine Eq.subst (motive := IsCoCartesianEdge _) ?_ (hbase (e.inv.app _ t) j)
    exact congrArg (fun y => H'.app (op ⦋1⦌) ((nerve.edgeMk (isInitialBase.to j)).edge, y))
      (σ_naturality_apply e.inv 0 t).symm
  obtain ⟨w, hwp, hwS, hwx, hwF, hwc⟩ := h.exists_moduleFamily S F hF hFc x hx s hsp hsx hsF hsc
  -- the modules of the extended family
  have hwq : (w ≫ (fullSubcomplex C P).ι) ≫ q = fst _ _ ≫ target :=
    (Category.assoc _ _ _).trans hwp
  obtain ⟨ψ, hψA, hψ, hψfam⟩ := MarkedPointed.exists_ofFamily (SSet.const A)
    (w ≫ (fullSubcomplex C P).ι) hwq
    (fun d y k hy => by
      have e₁ : w.app d (y, k) = F.app d (target.app d y) := by
        conv_lhs => rw [← eq_atNull_of_mem_null hy]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hwF d)
          ((target.app d y, k) : (nerve FinPtd.{u} ⊗ L).obj d)
      refine (congrArg Subtype.val e₁).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hFA d)
        ((target.app d y : NFin.{u}.obj d))).trans rfl)
    fun t f hf => by
      refine h.isCoCartesianEdge_app_ι ?_ ((congrArg NFin.IsInertEdge
        (ConcreteCategory.congr_hom (NatTrans.congr_app hwq _) _)).mpr hf)
      refine Eq.subst (motive := IsCoCartesianEdge _) ?_ (hwc f t)
      exact congrArg (fun y => w.app (op ⦋1⦌) (f, y))
        (SSet.const_app_one_eq_σ (K := nerve MarkedPointed.{u}) t f).symm
  have hiψ : i ≫ ψ = φ := by
    refine (hψfam.comp i).unique ?_ ?_ hφ ?_
    · have e₁ : nerve MarkedPointed.{u} ◁ i ≫ w ≫ (fullSubcomplex C P).ι = H := by
        refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨j, k⟩ => ?_)
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hwS d)
          ((j, e.hom.app d k) : (nerve MarkedPointed.{u} ⊗ (S : SSet.{u})).obj d)
        refine (congrArg Subtype.val this).trans (congrArg (fun y => H.app d (j, y)) ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id d) k
      exact e₁ ▸ hHfam
    · rw [Category.assoc, hψ, SSet.comp_const]
    · rw [Category.assoc, hψA, hφA, SSet.comp_const]
  have hψU : Subcomplex.range (Subcomplex.lift ψ (range_le_fibre _ A ψ hψA)) ≤ U₀ :=
    range_le_fibre _ _ _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans hψ))
  refine ⟨Subcomplex.lift _ hψU, ?_, ?_⟩
  · exact (cancel_mono U₀.ι).1 ((cancel_mono (commutativeModulesOver q A).ι).1
      ((Category.assoc _ _ _).trans (hiψ.trans (Category.assoc _ _ _).symm)))
  · refine (cancel_mono (underlying q).ι).1 ?_
    exact (hψfam.forget hψ).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (fullSubcomplex C P).ι) hwx))

end HasUnitalLifts

end InfinityCat
