import Canon.Lemmas.FurtherTheory.InfinityCat.RationalAlgebra
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver

/-!
# Endomorphisms of an algebra as a module over itself

In the nerve of a category the endomorphisms of the regular module are the transformations of the
values of the algebra at the targets of semi-inert maps that are the identity at null maps.  For a
commutative algebra over `ℚ` these are the linear maps: they multiply the value at the image of the
point of `⟨1⟩` by an element.

## Main results

* `InfinityCat.FurtherTheory.RationalAlgebra.exists_edge_regularModule_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.FurtherTheory

open commutativeModules commutativeModulesOver

section General

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The values of the regular module are those of the algebra at the targets. -/
theorem value_regularModule {d : SimplexCategoryᵒᵖ} (α : op ⦋0⦌ ⟶ d)
    (s : semiInertArrows.{u}.obj d)
    (h : (toFinPointed q).app d ((commutativeModules q).map α (regularModule q A).1.1) =
      semiInertArrows.source.app d s) :
    value ((commutativeModules q).map α (regularModule q A).1.1) s h =
      (algebraSection q A).app d (semiInertArrows.target.app d s) :=
  rfl

/-- The family of a map that is constant at the regular module. -/
theorem familyOf_of_app_eq {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1)) (k : K _⦋0⦌)
    (hk : φ.app _ k = (regularModule q A).1.1) :
    lift (𝟙 _) (SSet.const k) ≫ SemiInertFrom.familyOf φ hφ =
      SemiInertOver.target _ ≫ algebraSection q A := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  have e : φ.app d ((SSet.const k : nerve (SemiInertFrom.{u} 1) ⟶ K).app d z) =
      (commutativeModules q).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (regularModule q A).1.1 := by
    rw [← hk]
    exact NatTrans.naturality_apply φ _ k
  have h := (SemiInertFrom.familyOf_app φ hφ z _
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) _).trans
      ((SemiInertFrom.toPairs 1 K).app d (z, _)).2)).trans
    (value_congr e rfl _)
  exact h

/-- The value of a module at the identity map is its underlying object. -/
theorem component_familyOf_id {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1)) (k : K _⦋1⦌) :
    (SemiInertFrom.familyOf φ hφ).app _
        ((nerve (SemiInertFrom.{u} 1)).σ 0
          (nerveEquiv.symm (SemiInertFrom.mk (𝟙 _) (FinPtd.isSemiInert_id _))), k) =
      (forget q).app _ (φ.app _ k) := by
  have h : (toFinPointed q).app _ (φ.app _ k) = NFin.{u}.σ 0 (NFin.pt 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) k).trans
      (congrArg (fun α => NFin.{u}.map (Quiver.Hom.op α) (NFin.pt 1))
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
  refine (SemiInertFrom.familyOf_app φ hφ _ k
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) _).trans
      ((SemiInertFrom.toPairs 1 K).app _ (_, k)).2)).trans ?_
  refine value_congr rfl ?_ _
  change _ = semiInertArrows.diagonal.app _ ((toFinPointed q).app _ (φ.app _ k))
  rw [h]
  rfl

/-- A module over `A` with the values of `A` at the targets is the regular module. -/
theorem app_eq_regularModule {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1)) (hA : φ ≫ toAlgebras q = SSet.const A)
    (k : K _⦋0⦌) (hk : lift (𝟙 _) (SSet.const k) ≫ SemiInertFrom.familyOf φ hφ =
      SemiInertOver.target _ ≫ algebraSection q A) :
    φ.app _ k = (regularModule q A).1.1 := by
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let r : Δ[0] ⟶ commutativeModules q := SSet.const (regularModule q A).1.1
  have hr : r ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1) :=
    (const_comp _ _).trans (congrArg SSet.const (yonedaEquiv_const _))
  have hrA : r ≫ toAlgebras q = SSet.const A :=
    (const_comp _ _).trans (congrArg SSet.const (yonedaEquiv_const _))
  have hfst : fst (nerve (SemiInertFrom.{u} 1)) Δ[0] ≫ lift (𝟙 _) (SSet.const t) = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  have h : (SSet.const k : Δ[0] ⟶ K) ≫ φ = r := by
    refine SemiInertFrom.hom_ext_family (by rw [Category.assoc, hφ, comp_const]) hr
      (by rw [Category.assoc, hA, comp_const, hrA]) ?_
    rw [SemiInertFrom.familyOf_precomp (SSet.const k : Δ[0] ⟶ K) φ hφ]
    rw [← Category.id_comp (SemiInertFrom.familyOf r hr), ← hfst, Category.assoc,
      familyOf_of_app_eq r hr t (const_app_vertex _ _), ← hk]
    rfl
  exact (congrArg (φ.app _) (const_app_vertex _ t).symm).trans
    ((congrArg (fun g : Δ[0] ⟶ commutativeModules q => g.app _ t) h).trans (const_app_vertex _ _))

end General

section Nerve

variable {D : Type u} [Category.{0} D] {q : nerve D ⟶ NFin.{u}}
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} (F : FinPtd.{u} ⥤ D)

/-- The values of an algebra at the targets of the semi-inert maps out of `⟨1⟩`. -/
abbrev targetValues : SemiInertFrom.{u} 1 ⥤ D :=
  (ObjectProperty.ι _ ⋙ Comma.snd _ (𝟭 _)) ⋙ F

/-- An endomorphism of the regular module is a transformation of the values at the targets of
semi-inert maps that is the identity on null maps. -/
theorem exists_natTrans_of_edge (hF : algebraSection q A = nerveMap F)
    (e : Edge (regularModule q A) (regularModule q A)) :
    ∃ τ : targetValues F ⟶ targetValues F,
      (∀ b : SemiInertFrom.{u} 1, SemiInertOver.IsNull b → τ.app b = 𝟙 _) ∧
        (forget q).app _ e.edge.1.1 = ComposableArrows.mk₁
          (τ.app (SemiInertFrom.mk (𝟙 _) (FinPtd.isSemiInert_id _))) := by
  let ψ : Δ[1] ⟶ fibreAt q A 1 := SSet.yonedaEquiv.symm e.edge
  have hψ : ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = e.edge :=
    (SSet.yonedaEquiv_comp (𝟙 _) ψ).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp ψ)).trans (SSet.yonedaEquiv.apply_symm_apply _))
  let φ : Δ[1] ⟶ commutativeModules q := ψ ≫ fibreIncl q A 1
  have hφ := comp_fibreIncl_toFinPointed ψ
  have hA := comp_fibreIncl_toAlgebras ψ
  let H := SemiInertFrom.familyOf φ hφ
  have end_eq : ∀ (i j : Fin 2), (Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 Δ[1])) =
      stdSimplex.obj₀Equiv.symm j → (underlying (commutativeModulesOver.proj q A) : SSet.{u}).δ i
        e.edge = regularModule q A →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H = nerveMap (targetValues F) := by
    intro i j hj hi
    have h : ψ.app _ (stdSimplex.obj₀Equiv.symm j) = regularModule q A :=
      (congrArg (ψ.app _) hj.symm).trans ((SSet.δ_naturality_apply ψ i _).trans
        ((congrArg ((fibreAt q A 1).δ i) hψ).trans hi))
    exact (familyOf_of_app_eq φ hφ _ (congrArg (fun x : (fibreAt q A 1) _⦋0⦌ => x.1.1) h)).trans
      (congrArg (SemiInertOver.target _ ≫ ·) hF)
  have h₀ : ι₀ ≫ H = nerveMap (targetValues F) := end_eq 1 0 stdSimplex_δ_one_id e.src_eq
  have h₁ : ι₁ ≫ H = nerveMap (targetValues F) := end_eq 0 1 stdSimplex_δ_zero_id e.tgt_eq
  let τ := homotopyTransformation H h₀ h₁
  have hτ : ∀ b, H.app _ ((nerve (SemiInertFrom.{u} 1)).σ 0 (nerveEquiv.symm b),
      SSet.yonedaEquiv (𝟙 Δ[1])) = ComposableArrows.mk₁ (τ.app b) := fun b => by
    rw [← component_nerveHomotopy, ← eq_nerveHomotopy H h₀ h₁]
    exact (component_eq_app_σ H _).symm
  refine ⟨τ, fun b hb => ?_, ?_⟩
  · have h : ComposableArrows.mk₁ (τ.app b) =
        ComposableArrows.mk₁ (𝟙 ((targetValues F).obj b)) := by
      refine (hτ b).symm.trans ((SemiInertFrom.familyOf_null A φ hφ hA
        ((nerve (SemiInertFrom.{u} 1)).σ 0 (nerveEquiv.symm b)) _ fun _ => hb).trans ?_)
      rw [hF]
      exact ComposableArrows.ext₁ rfl rfl (((targetValues F).map_id b).trans
        ((Category.id_comp _).trans (Category.id_comp _)).symm)
    obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 h
    simpa using h'
  · refine Eq.trans ?_ (hτ _)
    refine Eq.trans ?_ (component_familyOf_id φ hφ _).symm
    exact congrArg (fun x => (forget q).app _ x.1.1) hψ.symm

/-- A transformation of the values at the targets of semi-inert maps over the identity that is the
identity on null maps is an endomorphism of the regular module. -/
theorem exists_edge_of_natTrans (hF : algebraSection q A = nerveMap F)
    (τ : targetValues F ⟶ targetValues F)
    (hq : nerveHomotopy τ ≫ q = fst _ _ ≫ SemiInertOver.target _)
    (hτ : ∀ b : SemiInertFrom.{u} 1, SemiInertOver.IsNull b → τ.app b = 𝟙 _) :
    ∃ e : Edge (regularModule q A) (regularModule q A),
      (forget q).app _ e.edge.1.1 = ComposableArrows.mk₁
        (τ.app (SemiInertFrom.mk (𝟙 _) (FinPtd.isSemiInert_id _))) := by
  have hend : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, lift (𝟙 _) (SSet.const t) ≫ nerveHomotopy τ =
      SemiInertOver.target _ ≫ algebraSection q A := fun t => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [hF]
    fin_cases j
    · exact ι₀_nerveHomotopy τ
    · exact ι₁_nerveHomotopy τ
  obtain ⟨φ, hφ, hA, hH⟩ := SemiInertFrom.exists_of_family A (nerveHomotopy τ) hq
    (fun d z k hz => by
      let z' : (nerve (ObjectProperty.FullSubcategory
          fun b : SemiInertFrom.{u} 1 => SemiInertOver.IsNull b)).obj d :=
        ObjectProperty.lift _ (z : ComposableArrows (SemiInertFrom.{u} 1) _) hz
      have hw : Functor.whiskerLeft (ObjectProperty.ι _) τ =
          𝟙 (ObjectProperty.ι (fun b : SemiInertFrom.{u} 1 => SemiInertOver.IsNull b) ⋙ _) :=
        NatTrans.ext (funext fun b => hτ _ b.property)
      have e := whiskerRight_nerveMap_comp_nerveHomotopy
        (ObjectProperty.ι fun b : SemiInertFrom.{u} 1 => SemiInertOver.IsNull b) τ
      rw [hw, nerveHomotopy_id] at e
      rw [hF]
      exact congrArg (fun G : nerve (ObjectProperty.FullSubcategory
        fun b : SemiInertFrom.{u} 1 => SemiInertOver.IsNull b) ⊗ Δ[1] ⟶ nerve D =>
          G.app d (z', k)) e) fun t => by
      rw [hend]
      refine ⟨by rw [Category.assoc, (isOperadMap_algebraSection q A).1, Category.comp_id],
        fun a b g _ hg => ?_⟩
      exact ((isOperadMap_algebraSection q A).2
        ((SemiInertOver.target _).app _ (nerve.edgeMk g).edge) ⟨hg, isCoCartesianEdge_id _⟩).2
  obtain ⟨ψ, hψ⟩ := exists_fibreLift φ hφ hA
  have hid : SSet.yonedaEquiv ψ = ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) :=
    (congrArg SSet.yonedaEquiv (Category.id_comp ψ)).symm.trans (SSet.yonedaEquiv_comp (𝟙 _) ψ)
  have hv : ∀ i j : Fin 2, (Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 Δ[1])) =
      stdSimplex.obj₀Equiv.symm j →
      (fibreAt q A 1).δ i (SSet.yonedaEquiv ψ) = regularModule q A := fun i j hij => by
    have h := app_eq_regularModule φ hφ hA (stdSimplex.obj₀Equiv.symm j) (hH ▸ hend _)
    rw [← hψ] at h
    rw [hid, ← SSet.δ_naturality_apply, hij]
    exact Subtype.ext (Subtype.ext h)
  refine ⟨Edge.mk (SSet.yonedaEquiv ψ) (hv 1 0 stdSimplex_δ_one_id) (hv 0 1 stdSimplex_δ_zero_id),
    ?_⟩
  refine Eq.trans ?_ ((component_familyOf_id φ hφ (SSet.yonedaEquiv (𝟙 Δ[1]))).symm.trans ?_)
  · rw [← hψ]
    exact congrArg (fun x => (forget q).app _ x.1.1) hid
  · rw [hH, ← component_nerveHomotopy]
    exact (component_eq_app_σ _ _).symm

end Nerve

namespace RationalAlgebra

open FoundationalLemmas.TensorPresentable.RatVect hiding index

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- The map of powers of `R` given by a morphism between families of copies of `R`. -/
def powerMap {m k : ℕ} (f : power R m ⟶ power R k) (x : Fin m → R) (j : Fin k) : R :=
  f.map j fun i => x i.1

omit [Algebra ℚ R] in
/-- A product over a fibre as a product over all points. -/
theorem prod_over {m k : ℕ} (α : Fin m → Option (Fin k)) (j : Fin k) (x : Fin m → R) :
    ∏ i : Over α j, x i.1 = ∏ i, if α i = some j then x i else 1 :=
  (Finset.prod_subtype (Finset.univ.filter fun i => α i = some j) (fun i => by simp) x).symm.trans
    (Finset.prod_filter _ _)

/-- A transformation that is the identity on null maps is linear at the identity map. -/
theorem powerMap_mul (τ : targetValues (powers R) ⟶ targetValues (powers R))
    (h : ∀ b : SemiInertFrom.{1} 1, SemiInertOver.IsNull b → τ.app b = 𝟙 _) (x y : R) :
    powerMap (m := 1) (k := 1) (τ.app (SemiInertFrom.mk (𝟙 _) (FinPtd.isSemiInert_id _)))
      (fun _ => x * y) 0 = powerMap (m := 1) (k := 1)
        (τ.app (SemiInertFrom.mk (𝟙 _) (FinPtd.isSemiInert_id _))) (fun _ => x) 0 * y := by
  let a : SemiInertFrom.{1} 1 := SemiInertFrom.mk (T := FinPtd.of 2) (fun _ => some 0)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  let b : SemiInertFrom.{1} 1 := SemiInertFrom.mk (𝟙 _) (FinPtd.isSemiInert_id _)
  let c : SemiInertFrom.{1} 1 := SemiInertFrom.mk (T := FinPtd.of 1) (fun _ => none)
    fun _ _ _ h => absurd rfl h
  have e : ∀ i : Fin 1, some 0 = some i := fun i => congrArg some (Subsingleton.elim _ _)
  let fold : a ⟶ b := SemiInertFrom.homMk (fun _ => some 0) (funext e)
  let first : a ⟶ b := SemiInertFrom.homMk (![some 0, none] : Fin 2 → Option (Fin 1)) (funext e)
  let second : a ⟶ c := SemiInertFrom.homMk (![none, some 0] : Fin 2 → Option (Fin 1)) rfl
  have key : ∀ {b : SemiInertFrom.{1} 1} (g : a ⟶ b),
      powerMap (τ.app b) (powerMap ((targetValues (powers R)).map g) ![x, y]) =
        powerMap ((targetValues (powers R)).map g) (powerMap (τ.app a) ![x, y]) :=
    fun g => congrArg (powerMap · ![x, y]) (τ.naturality g)
  have value : ∀ {b : SemiInertFrom.{1} 1} (g : a ⟶ b) (z : Fin 2 → R) (j : Fin b.obj.right.card),
      powerMap ((targetValues (powers R)).map g) z j =
        (if g.hom.right 0 = some j then z 0 else 1) * if g.hom.right 1 = some j then z 1 else 1 :=
    fun g z j => (prod_over g.hom.right j z).trans (Fin.prod_univ_two _)
  have v₁ : ∀ z : Fin 2 → R, powerMap ((targetValues (powers R)).map fold) z =
      fun _ => z 0 * z 1 := fun z => funext fun (j : Fin 1) =>
    (value fold z j).trans (congrArg₂ (· * ·) (if_pos (e j)) (if_pos (e j)))
  have v₂ : ∀ z : Fin 2 → R, powerMap ((targetValues (powers R)).map first) z =
      fun _ => z 0 := fun z => funext fun (j : Fin 1) =>
    (value first z j).trans ((congrArg₂ (· * ·) (if_pos (e j)) (if_neg nofun)).trans (mul_one _))
  have v₃ : ∀ z : Fin 2 → R, powerMap ((targetValues (powers R)).map second) z =
      fun _ => z 1 := fun z => funext fun (j : Fin 1) =>
    (value second z j).trans ((congrArg₂ (· * ·) (if_neg nofun) (if_pos (e j))).trans (one_mul _))
  have h₁ := key fold
  have h₂ := key first
  have h₃ := key second
  rw [v₁, v₁] at h₁
  rw [v₂, v₂] at h₂
  rw [v₃, v₃, h c fun _ => rfl] at h₃
  exact (congrFun h₁ (0 : Fin 1)).trans
    (congrArg₂ (· * ·) (congrFun h₂ (0 : Fin 1)).symm (congrFun h₃ (0 : Fin 1)).symm)

/-- The image of the point of `⟨1⟩` under a semi-inert map. -/
def marked (b : SemiInertFrom.{1} 1) : Option (Fin b.obj.right.card) :=
  b.obj.hom (0 : Fin 1)

/-- The factor by which multiplication by `m` changes the coordinate at `j`. -/
def factor (m : R) (b : SemiInertFrom.{1} 1) (j : Fin b.obj.right.card) : R :=
  if marked b = some j then m else 1

omit [Algebra ℚ R] in
/-- The factor at a point is the product of those at its preimages. -/
theorem prod_factor (m : R) {a b : SemiInertFrom.{1} 1} (g : a ⟶ b) (j : Fin b.obj.right.card) :
    ∏ i : Over g.hom.right j, factor m a i.1 = factor m b j := by
  have hb : marked b = (marked a).bind g.hom.right :=
    (congrFun (SemiInertFrom.w g) (0 : Fin 1)).symm
  refine (prod_over g.hom.right j _).trans ?_
  unfold factor
  rw [hb]
  rcases marked a with _ | i₀
  · simp
  · refine (Finset.prod_eq_single i₀ (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h).trans
      ?_
    · rw [if_neg fun h => hi (Option.some.inj h).symm, ite_self]
    · rw [if_pos rfl]
      rfl

/-- Multiplication by an element at the marked point. -/
def multiplication (m : R) : targetValues (powers R) ⟶ targetValues (powers R) where
  app b := ⟨some, fun j => ofUnique ⟨j, rfl⟩ (fun i => Subtype.ext (Option.some.inj i.2))
    (LinearMap.mulRight ℚ (factor m b j))⟩
  naturality _ b g := hom_ext (funext fun _ => Option.bind_fun_some _)
    fun (j : Fin b.obj.right.card) _ =>
      (Finset.prod_mul_distrib.trans (congrArg (_ * ·) (prod_factor m g j))).symm

/-- **The endomorphisms of an algebra as a module over itself** are its linear maps. -/
theorem exists_edge_regularModule_iff (φ : R →ₗ[ℚ] R) :
    (∃ e : Edge (regularModule proj (algebra R)) (regularModule proj (algebra R)),
      (forget proj).app _ e.edge.1.1 =
        ComposableArrows.mk₁ (single.map (ModuleCat.ofHom φ))) ↔ ∀ x y, φ (x * y) = φ x * y := by
  have hF : algebraSection proj (algebra R) = nerveMap (powers R) :=
    (homVertexEquiv _ _).symm_apply_apply _
  constructor
  · rintro ⟨e, he⟩ x y
    obtain ⟨τ, hτ, h⟩ := exists_natTrans_of_edge _ hF e
    obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 (h.symm.trans he)
    have e' : τ.app (SemiInertFrom.mk (𝟙 _) (FinPtd.isSemiInert_id _)) =
        single.map (ModuleCat.ofHom φ) := h'.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hm := powerMap_mul τ hτ x y
    rw [e'] at hm
    exact hm
  · intro h
    have hnull : ∀ b : SemiInertFrom.{1} 1, SemiInertOver.IsNull b →
        (multiplication (φ 1)).app b = 𝟙 _ := fun b hb => hom_ext rfl fun j x =>
      (congrArg (fun m : R => (fun y : R => y * m) (x ⟨j, rfl⟩)) (if_neg fun h =>
        Option.some_ne_none _ (h.symm.trans (hb (0 : Fin 1))))).trans (mul_one (M := R) _)
    have hone : ∀ y : R, y * φ 1 = φ y := fun y =>
      (mul_comm _ _).trans ((h 1 y).symm.trans (congrArg φ (one_mul y)))
    obtain ⟨e, he⟩ := exists_edge_of_natTrans _ hF (multiplication (φ 1))
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).trans
        ((congrArg nerveHomotopy (NatTrans.ext rfl)).trans (nerveHomotopy_id _))) hnull
    refine ⟨e, he.trans (congrArg ComposableArrows.mk₁ (hom_ext rfl fun j x => ?_))⟩
    refine (congrArg (fun m : R => (fun y : R => y * m) (x ⟨j, rfl⟩)) (if_pos ?_)).trans (hone _)
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

end RationalAlgebra

end InfinityCat.FurtherTheory
