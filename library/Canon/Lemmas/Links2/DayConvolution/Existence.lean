import Canon.Lemmas.Links2.DayConvolution.Elements
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Existence of Day convolutions

Any two linear presheaves on a small linear monoidal category have a Day convolution. Its elements
over `W` are the formal combinations of triples of a morphism `w : W ⟶ X ⊗ Y` and elements `f` of
`F(X)` and `g` of `G(Y)`, up to those combinations that go to zero for every bilinear family `φ`
when the triple goes to the restriction of `φ f g` along `w`.
-/

universe v

noncomputable section

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory Opposite TensorProduct
open CategoryTheory.Linear (LeftModule DayConvolution)

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (F G : LeftModule k C)

/-- A morphism `W ⟶ X ⊗ Y` together with an element of `F(X)` and an element of `G(Y)`. -/
abbrev Triple (W : C) : Type v :=
  Σ X Y : C, (W ⟶ X ⊗ Y) × F.obj.obj (op X) × G.obj.obj (op Y)

variable {F G}

/-- The restriction of formal combinations of triples. -/
def restrict {W W' : C} (x : W' ⟶ W) : (Triple F G W →₀ k) →ₗ[k] (Triple F G W' →₀ k) :=
  Finsupp.lmapDomain k k fun t => ⟨t.1, t.2.1, x ≫ t.2.2.1, t.2.2.2⟩

/-- The value of a formal combination of triples under a family `φ` of maps. -/
def eval {P : LeftModule k C}
    (φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y))) (W : C) :
    (Triple F G W →₀ k) →ₗ[k] P.obj.obj (op W) :=
  Finsupp.linearCombination k fun t => res P t.2.2.1 (φ t.2.2.2.1 t.2.2.2.2)

/-- The value of a single triple. -/
theorem eval_single {P : LeftModule k C}
    (φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y))) {W : C}
    (t : Triple F G W) :
    eval φ W (Finsupp.single t 1) = res P t.2.2.1 (φ t.2.2.2.1 t.2.2.2.2) := by
  rw [eval, Finsupp.linearCombination_single, one_smul]

/-- The value of a restricted combination is the restriction of the value. -/
theorem eval_restrict {P : LeftModule k C}
    (φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y))) {W W' : C}
    (x : W' ⟶ W) (t : Triple F G W →₀ k) :
    eval φ W' (restrict x t) = res P x (eval φ W t) := by
  have : eval φ W' ∘ₗ restrict x = res P x ∘ₗ eval φ W := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    change eval φ W' (restrict x (Finsupp.single s 1)) = res P x (eval φ W (Finsupp.single s 1))
    rw [eval_single, restrict, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, eval_single,
      res_comp]
  exact LinearMap.congr_fun this t

variable (F G) in
/-- The formal combinations of triples that go to zero under every bilinear family. -/
def null (W : C) : Submodule k (Triple F G W →₀ k) where
  carrier := {t | ∀ (P : LeftModule k C)
    (φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y))),
    IsBilinear φ → eval φ W t = 0}
  add_mem' := fun {a b} ha hb P φ hφ => by rw [map_add, ha P φ hφ, hb P φ hφ, add_zero]
  zero_mem' := fun P φ hφ => map_zero _
  smul_mem' := fun r a ha P φ hφ => by rw [map_smul, ha P φ hφ, smul_zero]

/-- Restriction takes null combinations to null combinations. -/
theorem restrict_mem {W W' : C} (x : W' ⟶ W) : null F G W ≤ (null F G W').comap (restrict x) :=
  fun t ht P φ hφ => by rw [eval_restrict, ht P φ hφ, map_zero]

variable (F G) in
/-- The linear presheaf of the formal combinations of triples up to the null ones. -/
def quotientPresheaf : LeftModule k C where
  obj :=
    { obj := fun W => ModuleCat.of k ((Triple F G W.unop →₀ k) ⧸ null F G W.unop)
      map := fun x => ModuleCat.ofHom ((null F G _).mapQ _ (restrict x.unop) (restrict_mem x.unop))
      map_id := fun W => by
        refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_))
        refine (Submodule.Quotient.eq _).2 fun P φ hφ => ?_
        change eval φ _ (restrict (𝟙 _) t - t) = 0
        rw [map_sub, eval_restrict, res_id, sub_self]
      map_comp := fun x y => by
        refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_))
        refine (Submodule.Quotient.eq _).2 fun P φ hφ => ?_
        change eval φ _ (restrict (y.unop ≫ x.unop) t - restrict y.unop (restrict x.unop t)) = 0
        rw [map_sub, eval_restrict, eval_restrict, eval_restrict, res_comp, sub_self] }
  property := fun X Y r x y => by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_))
    refine (Submodule.Quotient.eq _).2 fun P φ hφ => ?_
    change eval φ _ (restrict (r • x + y) t - (r • restrict x t + restrict y t)) = 0
    rw [map_sub, map_add, map_smul, eval_restrict, eval_restrict, eval_restrict, res_add, res_smul,
      sub_self]

/-- The class of a triple. -/
def mk {W X Y : C} (w : W ⟶ X ⊗ Y) (f : F.obj.obj (op X)) (g : G.obj.obj (op Y)) :
    (quotientPresheaf F G).obj.obj (op W) :=
  Submodule.Quotient.mk (Finsupp.single ⟨X, Y, w, f, g⟩ 1)

/-- Two formal combinations with the same values under all bilinear families have the same class. -/
theorem mk_eq {W : C} {s t : Triple F G W →₀ k} (h : ∀ (P : LeftModule k C)
    (φ : ∀ ⦃X Y : C⦄, F.obj.obj (op X) → G.obj.obj (op Y) → P.obj.obj (op (X ⊗ Y))),
    IsBilinear φ → eval φ W s = eval φ W t) :
    (Submodule.Quotient.mk s : (quotientPresheaf F G).obj.obj (op W)) = Submodule.Quotient.mk t :=
  (Submodule.Quotient.eq _).2 fun P φ hφ => by rw [map_sub, h P φ hφ, sub_self]

/-- The classes of the triples with an identity form a bilinear family. -/
theorem isBilinear_mk : IsBilinear (F := F) (G := G) (P := quotientPresheaf F G)
    fun _ _ f g => mk (𝟙 _) f g := by
  refine .of (fun f f' g => ?_) (fun r f g => ?_) (fun f g g' => ?_) (fun r f g => ?_) (fun x y f g => ?_)
  · refine mk_eq (t := Finsupp.single _ 1 + Finsupp.single _ 1) fun P φ hφ => ?_
    rw [map_add, eval_single, eval_single, eval_single]
    change res P _ (φ (f + f') g) = res P _ (φ f g) + res P _ (φ f' g)
    exact (congrArg (res P _) ((hφ.1 g).map_add f f')).trans (map_add _ _ _)
  · refine mk_eq (t := r • Finsupp.single _ 1) fun P φ hφ => ?_
    rw [map_smul, eval_single, eval_single]
    change res P _ (φ (r • f) g) = r • res P _ (φ f g)
    exact (congrArg (res P _) ((hφ.1 g).map_smul r f)).trans (map_smul _ _ _)
  · refine mk_eq (t := Finsupp.single _ 1 + Finsupp.single _ 1) fun P φ hφ => ?_
    rw [map_add, eval_single, eval_single, eval_single]
    change res P _ (φ f (g + g')) = res P _ (φ f g) + res P _ (φ f g')
    exact (congrArg (res P _) ((hφ.2.1 f).map_add g g')).trans (map_add _ _ _)
  · refine mk_eq (t := r • Finsupp.single _ 1) fun P φ hφ => ?_
    rw [map_smul, eval_single, eval_single]
    change res P _ (φ f (r • g)) = r • res P _ (φ f g)
    exact (congrArg (res P _) ((hφ.2.1 f).map_smul r g)).trans (map_smul _ _ _)
  · refine mk_eq (t := restrict (x ⊗ₘ y) (Finsupp.single _ 1)) fun P φ hφ => ?_
    rw [eval_restrict, eval_single, eval_single]
    change res P (𝟙 _) (φ (res F x f) (res G y g)) = res P _ (res P (𝟙 _) (φ f g))
    rw [hφ.2.2, res_id, res_id]

/-- The restriction of the class of a triple. -/
theorem res_mk {W W' X Y : C} (x : W' ⟶ W) (w : W ⟶ X ⊗ Y) (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : res (quotientPresheaf F G) x (mk w f g) = mk (x ≫ w) f g :=
  congrArg Submodule.Quotient.mk Finsupp.mapDomain_single

variable (F G) in
/-- Any two linear presheaves on a small linear monoidal category have a Day convolution. -/
theorem exists_dayConvolution : Nonempty (DayConvolution k F G) := by
  refine ⟨⟨quotientPresheaf F G, isBilinear_mk.natTrans,
    isBilinear_mk.existsUnique_desc fun Q ψ hψ => ?_⟩⟩
  refine ⟨homOf (fun W => (null F G W).liftQ (eval ψ W) fun t ht => ht Q ψ hψ)
    (map_add _) (map_smul _) fun x t => ?_, fun X Y f g => ?_, fun b hb => ap_ext fun W t => ?_⟩
  · obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact eval_restrict ψ x t
  · exact (eval_single ψ _).trans (res_id Q _)
  · have key : (ap b : _ →ₗ[k] Q.obj.obj (op W)) ∘ₗ (null F G W).mkQ = eval ψ W := by
      refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
      obtain ⟨X, Y, w, f, g⟩ := s
      have h := ap_res b w (mk (𝟙 _) f g)
      rw [res_mk, Category.comp_id, hb] at h
      exact h.trans (eval_single ψ ⟨X, Y, w, f, g⟩).symm
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact LinearMap.congr_fun key t

end Published2.DayConvolution
