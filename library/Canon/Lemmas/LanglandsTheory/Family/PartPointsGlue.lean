import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtends

/-!
# The points over parts without maps between them

The space of a part maps to the points over the parts of a chain.  Over a set of parts without maps
between distinct ones these maps decompose the points, so a map out of the points over such a set
is given by a map out of each space.

## Main results

* `LanglandsTheory.leftFibrations_partsToBase`
* `LanglandsTheory.exists_factor_toPoints`
* `LanglandsTheory.exists_desc_parts`: maps out of the spaces of the parts glue.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {B W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (σ : ComposableArrows O n)

/-- The points over the parts of a chain, over the parts and the base. -/
abbrev partsToBase : partPoints ω σ ⟶ nerve (SubOperation π σ) ⊗ B :=
  lift (pullback.fst _ _) (pullback.snd _ _ ≫ β)

/-- Their base and positions are those of the points over the parts. -/
theorem partsBase_partsToBase :
    partsBase (partsToBase ω β σ) (𝟙 B) = partPoints.base ω β σ := by
  rw [partsBase, partPoints.base, lift_snd_assoc, Category.comp_id]
  exact congrArg (lift _) (lift_fst_assoc _ _ _)

variable {ω β} in
/-- They form a left fibration when the spaces do over the operations. -/
theorem leftFibrations_partsToBase (hW : leftFibrations (lift ω β)) :
    leftFibrations (partsToBase ω β σ) := by
  intro A A' i hi
  refine ⟨fun {f g} sq => ?_⟩
  have := hW i hi
  have h₁ : f ≫ pullback.fst _ ω = i ≫ g ≫ fst _ _ := by simpa using sq.w =≫ fst _ _
  have h₂ : f ≫ pullback.snd _ ω ≫ β = i ≫ g ≫ snd _ _ := by simpa using sq.w =≫ snd _ _
  have sq' : CommSq (f ≫ pullback.snd _ ω) i (lift ω β)
      (lift (g ≫ fst _ _ ≫ nerveMap (SubOperation.toOperation σ)) (g ≫ snd _ _)) :=
    ⟨CartesianMonoidalCategory.hom_ext _ _ (by
      simp only [Category.assoc, lift_fst, ← pullback.condition]
      rw [reassoc_of% h₁]) (by simpa using h₂)⟩
  have hL₁ : sq'.lift ≫ ω = g ≫ fst _ _ ≫ nerveMap (SubOperation.toOperation σ) := by
    simpa using sq'.fac_right =≫ fst _ _
  have hL₂ : sq'.lift ≫ β = g ≫ snd _ _ := by simpa using sq'.fac_right =≫ snd _ _
  refine ⟨⟨⟨pullback.lift (g ≫ fst _ _) sq'.lift (by rw [Category.assoc, hL₁]), ?_, ?_⟩⟩⟩
  · exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, h₁])
      (by rw [Category.assoc, pullback.lift_snd, sq'.fac_left])
  · exact CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, pullback.lift_fst])
      (by rw [Category.assoc, lift_snd, pullback.lift_snd_assoc, hL₂])

/-- The space of a part, in the points over the parts. -/
def toPoints (x : SubOperation π σ) : partSpace ω x ⟶ partPoints ω σ :=
  pullback.lift (SSet.const (nerveEquiv.symm x)) (pullback.snd _ _) (by
    rw [const_nerveMap_toOperation, ← pullback.condition]
    exact (SSet.comp_const _ _).symm)

variable {ω σ}

/-- All parts of the points from the space of a part are that part. -/
theorem fst_toPoints_obj (x : SubOperation π σ) {d : SimplexCategoryᵒᵖ}
    (v : (partSpace ω x).obj d) (k : Fin (d.unop.len + 1)) :
    ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d
      ((toPoints ω σ x).app d v)).obj k = x :=
  congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω)
      (SSet.const (nerveEquiv.symm x)) (pullback.snd _ _) _) d) v)

/-- A point from the space of a part is the same point. -/
theorem toPoints_snd (x : SubOperation π σ) :
    toPoints ω σ x ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- A point all of whose parts are one part comes from the space of that part. -/
theorem exists_toPoints_eq {x : SubOperation π σ} {d : SimplexCategoryᵒᵖ}
    (z : (partPoints ω σ).obj d)
    (hz : ∀ k, ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z).obj k = x) :
    ∃ v : (partSpace ω x).obj d, (toPoints ω σ x).app d v = z := by
  have hc : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z =
      (SSet.const (nerveEquiv.symm x) : partPoints ω σ ⟶ nerve (SubOperation π σ)).app d z :=
    chain_ext fun k => (hz k).trans rfl
  have hω : (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj x)) :
      partPoints ω σ ⟶ nerve (Operation π)).app d z = (pullback.snd _ ω ≫ ω).app d z := by
    rw [← pullback.condition, NatTrans.comp_app_apply, hc, ← NatTrans.comp_app_apply,
      const_nerveMap_toOperation]
  obtain ⟨v, -, hv₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj x)) :
      Δ[0] ⟶ nerve (Operation π)) ω) ((SSet.stdSimplex.isTerminalObj₀.from _).app d z)
    ((pullback.snd _ ω).app d z) hω
  refine ⟨v, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_⟩
  · exact chain_ext fun k => (fst_toPoints_obj x v k).trans (hz k).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (toPoints_snd x) d) v).trans hv₂

/-- The spaces of parts map injectively. -/
theorem toPoints_app_injective (x : SubOperation π σ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((toPoints ω σ x).app d) := fun v v' h => by
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    ?_
  have e := congrArg ((pullback.snd _ ω).app d) h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (toPoints_snd x) d) v).symm.trans
    (e.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (toPoints_snd x) d) v'))

/-- A map to the points over one part factors through the space of that part. -/
theorem exists_factor_toPoints {K : SSet.{w}} {x : SubOperation π σ} (M : K ⟶ partPoints ω σ)
    (hM : ∀ (d : SimplexCategoryᵒᵖ) (v : K.obj d) (k : Fin (d.unop.len + 1)),
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d (M.app d v)).obj k = x) :
    ∃ f : K ⟶ partSpace ω x, f ≫ toPoints ω σ x = M := by
  choose f hf using fun (d : SimplexCategoryᵒᵖ) (v : K.obj d) => exists_toPoints_eq _ (hM d v)
  refine ⟨{ app d := ↾(f d), naturality d d' θ := ConcreteCategory.hom_ext _ _ fun v => ?_ },
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (hf d))⟩
  refine toPoints_app_injective x d' ((hf d' (K.map θ v)).trans ?_)
  exact ((NatTrans.naturality_apply M θ v).trans (congrArg _ (hf d v).symm)).trans
    (NatTrans.naturality_apply (toPoints ω σ x) θ (f d v)).symm

variable {ι : Type w} {x : ι → SubOperation π σ} (hx : ∀ i j, (x i ⟶ x j) → i = j)

include hx in
/-- **Maps out of the spaces of parts without maps between them glue**: the points over these
parts times a parameter receive one map from maps out of the spaces times the parameter. -/
theorem exists_desc_parts {T Y : SSet.{w}} (φ : ∀ i, partSpace ω (x i) ⊗ T ⟶ Y) :
    ∃ F : (((partsIn σ (Set.range x)).preimage (pullback.fst _ ω) :
        (partPoints ω σ).Subcomplex) : SSet.{w}) ⊗ T ⟶ Y,
      ∀ (i : ι) (d : SimplexCategoryᵒᵖ) (v : (partSpace ω (x i)).obj d) (t : T.obj d)
        (h : (toPoints ω σ (x i)).app d v ∈ _),
        F.app d (⟨(toPoints ω σ (x i)).app d v, h⟩, t) = (φ i).app d (v, t) := by
  let P : (partPoints ω σ).Subcomplex := (partsIn σ (Set.range x)).preimage (pullback.fst _ ω)
  have hcover : ∀ {d : SimplexCategoryᵒᵖ} (z : (P : SSet.{w}).obj d),
      ∃ (i : ι) (v : (partSpace ω (x i)).obj d),
        (toPoints ω σ (x i)).app d v = z.1 := fun {d} z => by
    obtain ⟨i, hi⟩ := z.2 0
    refine ⟨i, exists_toPoints_eq z.1 fun k => ?_⟩
    obtain ⟨j, hj⟩ := z.2 k
    rw [← hj, hx i j (eqToHom hi ≫
      ((pullback.fst _ ω).app d z.1).map (homOfLE (Fin.zero_le k)) ≫ eqToHom hj.symm)]
  choose m v hv using @hcover
  have huniq : ∀ {d : SimplexCategoryᵒᵖ} (z : (P : SSet.{w}).obj d) (t : T.obj d) (i : ι)
      (v' : (partSpace ω (x i)).obj d), (toPoints ω σ (x i)).app d v' = z.1 →
      (φ (m z)).app d (v z, t) = (φ i).app d (v', t) := fun {d} z t i v' h => by
    have hobj : x (m z) = x i := (fst_toPoints_obj _ (v z) 0).symm.trans
      ((congrArg (fun y => ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d y).obj 0)
        ((hv z).trans h.symm)).trans
        (fst_toPoints_obj _ v' 0))
    obtain rfl : m z = i := hx _ _ (eqToHom hobj)
    rw [toPoints_app_injective _ d ((hv z).trans h.symm)]
  let F : (P : SSet.{w}) ⊗ T ⟶ Y :=
    { app d := ↾fun z : ((P : SSet.{w}) ⊗ T).obj d =>
        (φ (m z.1)).app d ((v z.1, z.2) : (partSpace ω (x (m z.1)) ⊗ T).obj d)
      naturality d d' θ := ConcreteCategory.hom_ext _ _ fun z => by
        refine (huniq _ _ _ ((partSpace ω (x (m z.1))).map θ (v z.1)) ?_).trans
          (NatTrans.naturality_apply (φ (m z.1)) θ
            ((v z.1, z.2) : (partSpace ω (x (m z.1)) ⊗ T).obj d))
        exact (NatTrans.naturality_apply (toPoints ω σ (x (m z.1))) θ (v z.1)).trans
          (congrArg ((partPoints ω σ).map θ) (hv z.1)) }
  exact ⟨F, fun i d v t h => huniq ⟨_, h⟩ t i v rfl⟩

end LanglandsTheory
