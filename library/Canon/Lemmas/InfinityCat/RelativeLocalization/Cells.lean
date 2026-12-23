import Canon.Lemmas.InfinityCat.RelativeLocalization.Chain
import Canon.Lemmas.InfinityCat.RelativeLocalization.RelativeExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Localization of relative nerves over any simplicial set

The map of pullbacks of relative nerves along any `b : K ⟶ N(I)` has the lifting property of
localizations at the vertical edges: a solution of a lifting problem is built over the skeleta of
`K`, the step at a simplex being the case of a chain relative to its boundary.

## Main results

* `InfinityCat.RelativeLocalization.liftsInverting_totalMap`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open LocalizationExistence
open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {K : SSet.{u}}


/-- The part of a pullback over a simplicial subset of the base. -/
noncomputable abbrev over (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) (T : K.Subcomplex) :
    (total b F : SSet.{u}).Subcomplex :=
  T.preimage (totalBase b F)

/-- The pullback over a simplicial subset maps onto the part over it. -/
noncomputable def toOver (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) (T : K.Subcomplex) :
    (total (T.ι ≫ b) F : SSet.{u}) ⟶ (over b F T : SSet.{u}) :=
  Subcomplex.lift (totalPullback T.ι b F) (by rintro m _ ⟨x, rfl⟩; exact x.1.1.2)

instance isIso_toOver (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) (T : K.Subcomplex) :
    IsIso (toOver b F T) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h' : ((x.1.1.1, x.1.2) : (K ⊗ relativeNerve F : SSet.{u}).obj m) = (y.1.1.1, y.1.2) :=
      congrArg (fun z : (over b F T : SSet.{u}).obj m => z.1.1) h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :))
  · exact ⟨⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩, rfl⟩

/-- The restricted map has the lifting property when the map over the simplicial subset has. -/
theorem liftsInverting_overMap (L : F ⟶ G) {W : ∀ i, (F.obj i) _⦋1⦌ → Prop} (b : K ⟶ nerve I)
    (T : K.Subcomplex) (h : LiftsInverting (vertical W (T.ι ≫ b)) (totalMap L (T.ι ≫ b))) :
    LiftsInverting (fun e => ∃ c, vertical W (T.ι ≫ b) c ∧ (toOver b F T).app _ c = e)
      (overMap (totalMap L b) (over b G T)) :=
  h.of_isIso (toOver b F T) (toOver b G T) rfl

section Extension

variable (L : F ⟶ G) (b : K ⟶ nerve I) {E : SSet.{u}} {k : ℕ}
  (U : (total b G : SSet.{u}) ⊗ (∂Δ[k] : SSet.{u}) ⟶ E)
  (V : (total b F : SSet.{u}) ⊗ Δ[k] ⟶ E)

/-- A solution of a lifting problem over a simplicial subset of the base. -/
structure Solution (T : K.Subcomplex) where
  /-- the map -/
  map : (over b G T : SSet.{u}) ⊗ Δ[k] ⟶ E
  boundary : ((over b G T : SSet.{u}) ◁ ∂Δ[k].ι) ≫ map = ((over b G T).ι ▷ _) ≫ U
  source : (overMap (totalMap L b) (over b G T) ▷ _) ≫ map =
    ((over b G T).preimage (totalMap L b)).ι ▷ _ ≫ V

/-- The maps over a simplex of the base that solve the problem and extend a solution. -/
def IsStep {T : K.Subcomplex} (Z : Solution L b U V T) {n : ℕ} (σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K)
    (w : (total (σ ≫ b) G : SSet.{u}) ⊗ Δ[k] ⟶ E) : Prop :=
  ((total (σ ≫ b) G : SSet.{u}) ◁ ∂Δ[k].ι) ≫ w = (totalPullback σ b G ▷ _) ≫ U ∧
    (totalMap L (σ ≫ b) ▷ _) ≫ w = (totalPullback σ b F ▷ _) ≫ V ∧
      ∀ (m : SimplexCategoryᵒᵖ) (x : (total (σ ≫ b) G : SSet.{u}).obj m)
        (h : (totalPullback σ b G).app m x ∈ (over b G T).obj m) (t : (Δ[k] : SSet.{u}).obj m),
        x.1.1 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m →
          w.app m (x, t) = Z.map.app m (⟨_, h⟩, t)

/-- A map out of a standard simplex is given by its top simplex. -/
theorem app_eq_map_yonedaEquiv {n : ℕ} (σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K) {l : SimplexCategory}
    (f : (SSet.stdSimplex.{u}.obj ⦋n⦌).obj (op l)) :
    σ.app (op l) f = K.map (SSet.stdSimplex.objEquiv f).op (SSet.yonedaEquiv σ) :=
  (congrArg (σ.app (op l)) (Monadicity.eq_map_topSimplex f).symm).trans
    (NatTrans.naturality_apply σ _ _)

/-- The image of an operated simplex. -/
theorem app_map_of_eq {A B : SSet.{u}} (f : A ⟶ B) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    {y : A.obj m} {x : B.obj m} (h : f.app m y = x) : f.app m' (A.map θ y) = B.map θ x :=
  (NatTrans.naturality_apply f θ y).trans (congrArg (B.map θ) h)

/-- A simplex sends the boundary into the skeleton below its dimension. -/
theorem app_boundary_mem_skeleton {n : ℕ} (σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K)
    {m : SimplexCategoryᵒᵖ} (d : (SSet.stdSimplex.{u}.obj ⦋n⦌).obj m)
    (h : d ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m) :
    σ.app m d ∈ (K.skeleton n).obj m := by
  obtain ⟨m⟩ := m
  obtain ⟨l, f, _, z, hz⟩ := SSet.exists_nonDegenerate (SSet.stdSimplex.obj ⦋n⦌) (n := m.len) d
  have hz' : d = (SSet.stdSimplex.obj ⦋n⦌).map f.op z.1 := hz
  have : SplitEpi f := (isSplitEpi_of_epi f).exists_splitEpi.some
  have hzb : z.1 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋l⦌) := by
    have h' : (SSet.stdSimplex.obj ⦋n⦌).map this.section_.op d ∈
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋l⦌) :=
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map this.section_.op h
    rw [hz', ← Functor.map_comp_apply, ← op_comp, this.id, op_id,
      CategoryTheory.Functor.map_id_apply] at h'
    exact h'
  have hl : l < n := by
    have := (SSet.stdSimplex.mem_nonDegenerate_iff_mono (n := n) z.1).1 z.2
    have hle := SimplexCategory.len_le_of_mono (SSet.stdSimplex.objEquiv z.1)
    refine lt_of_le_of_ne hle fun hln => ?_
    subst hln
    rw [mem_boundary_iff_notMem_range] at hzb
    obtain ⟨j, hj⟩ := hzb
    exact hj (Finite.surjective_of_injective ((SimplexCategory.mono_iff_injective).1 this) j)
  rw [hz', NatTrans.naturality_apply]
  exact (K.skeleton n).map f.op (K.mem_skeleton _ hl)

variable [∀ i, Mono (L.app i)] {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}

/-- The step at a simplex. -/
theorem exists_step [Quasicategory E]
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    (hL : ∀ i, LiftsInverting (W i) (L.app i))
    (hLv : ∀ i, Function.Surjective ((L.app i).app (op ⦋0⦌)))
    (hUV : (totalMap L b ▷ _) ≫ U = ((total b F : SSet.{u}) ◁ ∂Δ[k].ι) ≫ V)
    (hV : ∀ v, InvertsEdges (vertical W b) (lift (𝟙 _) (SSet.const v) ≫ V)) {n : ℕ}
    (hbd : ∀ c : (∂Δ[n] : SSet.{u}) ⟶ nerve I, LiftsInverting (vertical W c) (totalMap L c))
    (Z : Solution L b U V (K.skeleton n)) (σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K) :
    ∃ w, IsStep L b U V Z σ w := by
  let B : (total (σ ≫ b) G : SSet.{u}).Subcomplex := over (σ ≫ b) G ∂Δ[n]
  let r : (B : SSet.{u}) ⟶ (over b G (K.skeleton n) : SSet.{u}) :=
    Subcomplex.lift (B.ι ≫ totalPullback σ b G) (by
      rintro m _ ⟨x, rfl⟩
      exact app_boundary_mem_skeleton σ _ x.2)
  obtain ⟨w, hwU, hwV, hwZ⟩ := exists_extension_rel
    (liftsInverting_totalMap_stdSimplex L hW hL hLv n (σ ≫ b))
    (liftsInverting_overMap L (σ ≫ b) ∂Δ[n] (hbd _))
    (fun e he => by
      obtain ⟨c, hc, rfl⟩ := he
      exact vertical_totalPullback W _ (σ ≫ b) hc)
    (surjective_totalMap_app L hLv (σ ≫ b))
    ((totalPullback σ b G ▷ _) ≫ U) ((r ▷ _) ≫ Z.map) ((totalPullback σ b F ▷ _) ≫ V)
    (by
      rw [← comp_whiskerRight_assoc, ← totalPullback_totalMap, comp_whiskerRight_assoc, hUV,
        whisker_exchange_assoc])
    (by
      ext m ⟨x, d⟩
      exact (congrArg (fun ψ => ψ.app m (r.app m x, d)) Z.boundary).symm)
    (by
      ext m ⟨x, d⟩
      let y : ((over b G (K.skeleton n)).preimage (totalMap L b) : SSet.{u}).obj m :=
        ⟨(totalPullback σ b F).app m x.1, app_boundary_mem_skeleton σ _ x.2⟩
      exact congrArg (fun ψ => ψ.app m (y, d)) Z.source)
    (fun v e he => by
      have hv := hV v _ (vertical_totalPullback W σ b he)
      exact hv)
  exact ⟨w, hwU, hwV, fun m x h t hx => congrArg (fun ψ => ψ.app m (⟨x, hx⟩, t)) hwZ⟩

variable [Quasicategory E]

/-- The solution over the next skeleton. -/
theorem exists_next
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    (hL : ∀ i, LiftsInverting (W i) (L.app i))
    (hLv : ∀ i, Function.Surjective ((L.app i).app (op ⦋0⦌)))
    (hUV : (totalMap L b ▷ _) ≫ U = ((total b F : SSet.{u}) ◁ ∂Δ[k].ι) ≫ V)
    (hV : ∀ v, InvertsEdges (vertical W b) (lift (𝟙 _) (SSet.const v) ≫ V)) {n : ℕ}
    (hbd : ∀ c : (∂Δ[n] : SSet.{u}) ⟶ nerve I, LiftsInverting (vertical W c) (totalMap L c))
    (Z : Solution L b U V (K.skeleton n)) :
    ∃ Z' : Solution L b U V (K.skeleton (n + 1)),
      ∀ (m : SimplexCategoryᵒᵖ) (x : (total b G : SSet.{u}).obj m)
        (h : x ∈ (over b G (K.skeleton n)).obj m)
        (h' : x ∈ (over b G (K.skeleton (n + 1))).obj m) (t : (Δ[k] : SSet.{u}).obj m),
        Z'.map.app m (⟨x, h'⟩, t) = Z.map.app m (⟨x, h⟩, t) := by
  classical
  have hsimplex : ∀ σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K, ∃ w, IsStep L b U V Z σ w :=
    exists_step L b U V hW hL hLv hUV hV hbd Z
  choose w hwU hwV hwZ using hsimplex
  have hdec : ∀ (m : SimplexCategoryᵒᵖ) (d : K.obj m), d ∈ (K.skeleton (n + 1)).obj m →
      d ∉ (K.skeleton n).obj m →
      ∃ (σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K) (f : (SSet.stdSimplex.{u}.obj ⦋n⦌).obj m),
        SSet.yonedaEquiv σ ∈ K.nonDegenerate n ∧ σ.app m f = d := by
    intro m d hd hd'
    rw [skeleton_succ] at hd
    rcases hd with hd | hd
    · exact absurd hd hd'
    · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hd
      obtain ⟨⟨x, hx⟩, f, rfl⟩ := hd
      refine ⟨SSet.yonedaEquiv.symm x, SSet.stdSimplex.objEquiv.symm f.unop, ?_, rfl⟩
      rwa [Equiv.apply_symm_apply]
  choose sig coord hnd hcoord using hdec
  have hepi : ∀ {m : SimplexCategoryᵒᵖ} {σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K}
      {f : (SSet.stdSimplex.{u}.obj ⦋n⦌).obj m}, σ.app m f ∉ (K.skeleton n).obj m →
      Epi (SSet.stdSimplex.objEquiv f) := by
    intro m σ f h
    rw [SimplexCategory.epi_iff_surjective]
    by_contra hs
    exact h (app_boundary_mem_skeleton σ f
      ((mem_boundary_iff_notMem_range (d := m.unop.len) f).2 (not_forall.1 hs)))
  have hindep : ∀ (m : SimplexCategoryᵒᵖ) (σ σ' : SSet.stdSimplex.obj ⦋n⦌ ⟶ K)
      (f f' : (SSet.stdSimplex.{u}.obj ⦋n⦌).obj m), SSet.yonedaEquiv σ ∈ K.nonDegenerate n →
      SSet.yonedaEquiv σ' ∈ K.nonDegenerate n → σ.app m f = σ'.app m f' →
      σ.app m f ∉ (K.skeleton n).obj m → σ = σ' ∧ f = f' := by
    rintro ⟨m⟩ σ σ' f f' hσ hσ' he hd
    have := hepi hd
    have := hepi (he ▸ hd)
    have e₁ := app_eq_map_yonedaEquiv σ f
    have e₂ : σ.app (op m) f = K.map (SSet.stdSimplex.objEquiv f').op (SSet.yonedaEquiv σ') :=
      he.trans (app_eq_map_yonedaEquiv σ' f')
    refine ⟨SSet.yonedaEquiv.injective (congrArg Subtype.val (K.unique_nonDegenerate_simplex
      (n := m.len) _ (SSet.stdSimplex.objEquiv f) ⟨_, hσ⟩ e₁ (SSet.stdSimplex.objEquiv f')
        ⟨_, hσ'⟩ e₂)), ?_⟩
    exact SSet.stdSimplex.objEquiv.injective (K.unique_nonDegenerate_map
      (n := m.len) _ (SSet.stdSimplex.objEquiv f) ⟨_, hσ⟩ e₁ (SSet.stdSimplex.objEquiv f')
        ⟨_, hσ'⟩ e₂)
  let val : ∀ (m : SimplexCategoryᵒᵖ) (x : (total b G : SSet.{u}).obj m),
      x ∈ (over b G (K.skeleton (n + 1))).obj m → (Δ[k] : SSet.{u}).obj m → E.obj m :=
    fun m x h t => if h' : x ∈ (over b G (K.skeleton n)).obj m then Z.map.app m (⟨x, h'⟩, t)
      else (w (sig m _ h h')).app m
        (⟨(coord m _ h h', x.1.2), (congrArg (b.app m) (hcoord m _ h h')).trans x.2⟩, t)
  -- the value may be computed at any presentation
  have hval : ∀ (m : SimplexCategoryᵒᵖ) (σ : SSet.stdSimplex.obj ⦋n⦌ ⟶ K)
      (y : (total (σ ≫ b) G : SSet.{u}).obj m) (h) (t : (Δ[k] : SSet.{u}).obj m),
      SSet.yonedaEquiv σ ∈ K.nonDegenerate n →
      val m ((totalPullback σ b G).app m y) h t = (w σ).app m (y, t) := by
    intro m σ y h t hσ
    by_cases h' : (totalPullback σ b G).app m y ∈ (over b G (K.skeleton n)).obj m
    · refine (dif_pos h').trans (hwZ σ m y h' t ?_).symm
      obtain ⟨m⟩ := m
      by_contra hs
      rw [mem_boundary_iff_notMem_range (d := m.len)] at hs
      push Not at hs
      have hs' : Epi (SSet.stdSimplex.objEquiv y.1.1) := by
        rw [SimplexCategory.epi_iff_surjective]; exact hs
      have hsp : SplitEpi (SSet.stdSimplex.objEquiv y.1.1) :=
        (isSplitEpi_of_epi _).exists_splitEpi.some
      have hmem : K.map hsp.section_.op (σ.app (op m) y.1.1) ∈ (K.skeleton n).obj (op ⦋n⦌) :=
        (K.skeleton n).map hsp.section_.op h'
      rw [app_eq_map_yonedaEquiv, ← Functor.map_comp_apply, ← op_comp, hsp.id, op_id,
        CategoryTheory.Functor.map_id_apply] at hmem
      exact lt_irrefl n ((K.mem_skeleton_obj_iff_of_nonDegenerate ⟨_, hσ⟩ n).1 hmem)
    · refine (dif_neg h').trans ?_
      obtain ⟨he, hf⟩ := hindep m _ _ _ _ (hnd m _ h h') hσ (hcoord m _ h h')
        (fun hh => h' ((congrArg (fun z => z ∈ (K.skeleton n).obj m) (hcoord m _ h h')).mp hh))
      clear_value val
      revert he hf
      generalize_proofs p₁
      revert p₁
      generalize sig m _ h h' = σ'
      generalize coord m _ h h' = f'
      rintro p₁ rfl rfl
      rfl
  let Wm : (over b G (K.skeleton (n + 1)) : SSet.{u}) ⊗ Δ[k] ⟶ E :=
    { app := fun m => ↾fun x => val m x.1.1 x.1.2 x.2
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x => by
        obtain ⟨⟨x, hx⟩, t⟩ := x
        change val m' ((total b G : SSet.{u}).map θ x) _ ((Δ[k] : SSet.{u}).map θ t) =
          E.map θ (val m x hx t)
        by_cases h' : x ∈ (over b G (K.skeleton n)).obj m
        · refine ((dif_pos ((over b G (K.skeleton n)).map θ h')).trans
            (naturality_pair Z.map θ (⟨x, h'⟩ : (over b G (K.skeleton n) : SSet.{u}).obj m) t)).trans ?_
          refine congrArg (E.map θ) ?_
          change _ = val m x hx t
          simp only [val, dif_pos h']
        · let y : (total (sig m _ hx h' ≫ b) G : SSet.{u}).obj m :=
            ⟨(coord m _ hx h', x.1.2), (congrArg (b.app m) (hcoord m _ hx h')).trans x.2⟩
          have hy : (totalPullback (sig m _ hx h') b G).app m y = x :=
            Subtype.ext (Prod.ext (hcoord m _ hx h') rfl)
          have hy' : (totalPullback (sig m _ hx h') b G).app m'
              ((total (sig m _ hx h' ≫ b) G : SSet.{u}).map θ y) =
                (total b G : SSet.{u}).map θ x :=
            app_map_of_eq (totalPullback (sig m _ hx h') b G) θ hy
          have hc : ∀ z h (z' : (total b G : SSet.{u}).obj m') (h'' : z' ∈ _),
              z = z' → val m' z h ((Δ[k] : SSet.{u}).map θ t) =
                val m' z' h'' ((Δ[k] : SSet.{u}).map θ t) := by
            rintro z h z' h'' rfl; rfl
          refine (hc _ _ _ (hy'.symm ▸ (over b G (K.skeleton (n + 1))).map θ hx) hy'.symm).trans ?_
          refine (hval m' _ _ _ _ (hnd m _ hx h')).trans ?_
          refine (naturality_pair (w (sig m _ hx h')) θ y t).trans ?_
          refine congrArg (E.map θ) ?_
          change _ = val m x hx t
          simp only [val, dif_neg h']
          rfl }
  refine ⟨⟨Wm, ?_, ?_⟩, fun m x h h' t => dif_pos h⟩
  · ext m ⟨⟨x, hx⟩, t⟩
    change val m x hx t.1 = U.app m (x, t)
    by_cases h' : x ∈ (over b G (K.skeleton n)).obj m
    · exact (dif_pos h').trans (congrArg (fun ψ => ψ.app m (⟨x, h'⟩, t)) Z.boundary)
    · refine (dif_neg h').trans ((congrArg (fun ψ => ψ.app m
        (⟨(coord m _ hx h', x.1.2), (congrArg (b.app m) (hcoord m _ hx h')).trans x.2⟩, t))
          (hwU (sig m _ hx h'))).trans ?_)
      exact congrArg (fun z => U.app m (z, t)) (Subtype.ext (Prod.ext (hcoord m _ hx h') rfl))
  · ext m ⟨⟨x, hx⟩, t⟩
    change val m ((totalMap L b).app m x) hx t = V.app m (x, t)
    by_cases h' : (totalMap L b).app m x ∈ (over b G (K.skeleton n)).obj m
    · exact (dif_pos h').trans (congrArg (fun ψ => ψ.app m (⟨x, h'⟩, t)) Z.source)
    · let y : (total (sig m _ hx h' ≫ b) F : SSet.{u}).obj m :=
        ⟨(coord m _ hx h', x.1.2), (congrArg (b.app m) (hcoord m _ hx h')).trans x.2⟩
      refine (dif_neg h').trans ((congrArg (fun ψ => ψ.app m (y, t))
        (hwV (sig m _ hx h'))).trans ?_)
      exact congrArg (fun z => V.app m (z, t)) (Subtype.ext (Prod.ext (hcoord m _ hx h') rfl))

end Extension

variable (L : F ⟶ G) [∀ i, Mono (L.app i)] {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}

/-- **Localization of relative nerves.** Over every simplicial set `K` mapping to `N(I)` the map
of pullbacks has the lifting property at the vertical edges. -/
theorem liftsInverting_totalMap
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    (hL : ∀ i, LiftsInverting (W i) (L.app i))
    (hLv : ∀ i, Function.Surjective ((L.app i).app (op ⦋0⦌))) (b : K ⟶ nerve I) :
    LiftsInverting (vertical W b) (totalMap L b) := by
  have key : ∀ (n : ℕ) {K : SSet.{u}} (b : K ⟶ nerve I),
      (∀ m, m < n → ∀ c : (∂Δ[m] : SSet.{u}) ⟶ nerve I,
        LiftsInverting (vertical W c) (totalMap L c)) →
      K.skeleton n = ⊤ → LiftsInverting (vertical W b) (totalMap L b) := by
    intro n K b hbd hn
    refine liftsInverting_of_uncurried fun E _ k U V hUV hV => ?_
    have hsol : ∀ i ≤ n, Nonempty (Solution L b U V (K.skeleton i)) := by
      intro i hi
      induction i with
      | zero =>
        rw [skeleton_zero]
        exact ⟨⟨{ app := fun m => ↾fun x => x.1.2.elim
                  naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim },
          by ext m x; exact x.1.2.elim, by ext m x; exact x.1.2.elim⟩⟩
      | succ i ih =>
        obtain ⟨Z⟩ := ih (Nat.le_of_succ_le hi)
        obtain ⟨Z', -⟩ := exists_next L b U V hW hL hLv hUV hV (hbd i (Nat.lt_of_succ_le hi)) Z
        exact ⟨Z'⟩
    obtain ⟨Z⟩ := hsol n le_rfl
    let c : (total b G : SSet.{u}) ⟶ (over b G (K.skeleton n) : SSet.{u}) :=
      Subcomplex.lift (𝟙 _) (by rw [hn]; exact fun _ _ _ => trivial)
    refine ⟨(c ▷ _) ≫ Z.map, ?_, ?_⟩
    · ext m ⟨x, t⟩
      exact congrArg (fun ψ => ψ.app m (c.app m x, t)) Z.boundary
    · ext m ⟨x, t⟩
      exact congrArg (fun ψ => ψ.app m
        (⟨x, (c.app m ((totalMap L b).app m x)).2⟩, t)) Z.source
  have hbd : ∀ m, ∀ c : (∂Δ[m] : SSet.{u}) ⟶ nerve I,
      LiftsInverting (vertical W c) (totalMap L c) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c
      refine key m c ih (top_le_iff.1 ((Subcomplex.le_iff_contains_nonDegenerate _ _).2
        fun d x _ => SSet.mem_skeleton _ _ (SSet.dim_lt_of_nonDegenerate _ x m)))
  refine liftsInverting_of_uncurried fun E _ k U V hUV hV => ?_
  have hstep := fun i => exists_next L b U V hW hL hLv hUV hV (hbd i)
  choose next hnext using hstep
  let Z : ∀ i, Solution L b U V (K.skeleton i) := fun i => Nat.rec
    (skeleton_zero K ▸
      (⟨{ app := fun m => ↾fun x => x.1.2.elim
          naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim },
        by ext m x; exact x.1.2.elim, by ext m x; exact x.1.2.elim⟩ :
          Solution L b U V (⊥ : K.Subcomplex))) next i
  have hmono : ∀ i j, i ≤ j → ∀ (m : SimplexCategoryᵒᵖ) (x : (total b G : SSet.{u}).obj m)
      (h : x ∈ (over b G (K.skeleton i)).obj m) (h' : x ∈ (over b G (K.skeleton j)).obj m)
      (t : (Δ[k] : SSet.{u}).obj m),
      (Z j).map.app m (⟨x, h'⟩, t) = (Z i).map.app m (⟨x, h⟩, t) := by
    intro i j hij
    induction hij with
    | refl => exact fun _ _ _ _ _ => rfl
    | @step j hij ih =>
      intro m x h h' t
      have hj : x ∈ (over b G (K.skeleton j)).obj m := K.skeleton.monotone hij _ h
      exact (hnext j (Z j) m x hj h' t).trans (ih m x h hj t)
  have hmem : ∀ (m : SimplexCategoryᵒᵖ) (x : (total b G : SSet.{u}).obj m),
      x ∈ (over b G (K.skeleton (m.unop.len + 1))).obj m := fun m x =>
    K.mem_skeleton _ (Nat.lt_succ_self _)
  refine ⟨{ app := fun m => ↾fun x => (Z (m.unop.len + 1)).map.app m (⟨x.1, hmem m x.1⟩, x.2)
            naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x => ?_ }, ?_, ?_⟩
  · obtain ⟨x, t⟩ := x
    let N := max (m.unop.len + 1) (m'.unop.len + 1)
    have h₁ := K.skeleton.monotone (le_max_left (m.unop.len + 1) (m'.unop.len + 1)) _ (hmem m x)
    change (Z _).map.app m' (⟨(total b G : SSet.{u}).map θ x, hmem m' _⟩, (Δ[k] : SSet.{u}).map θ t) =
      E.map θ ((Z (m.unop.len + 1)).map.app m (⟨x, hmem m x⟩, t))
    rw [← hmono _ N (le_max_right _ _) m' _ (hmem m' _) ((over b G (K.skeleton N)).map θ h₁),
      ← hmono _ N (le_max_left _ _) m _ (hmem m x) h₁]
    exact naturality_pair (Z N).map θ (⟨x, h₁⟩ : (over b G (K.skeleton N) : SSet.{u}).obj m) t
  · ext m ⟨x, t⟩
    exact congrArg (fun ψ => ψ.app m (⟨x, hmem m x⟩, t)) (Z (m.unop.len + 1)).boundary
  · ext m ⟨x, t⟩
    exact congrArg (fun ψ => ψ.app m (⟨x, hmem m ((totalMap L b).app m x)⟩, t))
      (Z (m.unop.len + 1)).source

end InfinityCat.RelativeLocalization
