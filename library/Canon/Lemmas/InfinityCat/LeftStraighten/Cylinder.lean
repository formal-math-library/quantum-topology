import Canon.Lemmas.InfinityCat.LeftStraighten.Rigidify
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The cylinder of a map of families

Let `T` be a simplicial set over `Δ[1]`, with part `T₀` over the vertex `0`, let `F` be a family
over `T₀`, `G` one over `T` and `f` a map from `F` to the restriction of `G`.  The cylinder of `f`
has over a simplex a member of `G` and, naturally in the operators that land in `T₀`, members of
`F` lying over its restrictions.  It is left when `F` and `G` are.

## Main definitions and results

* `InfinityCat.LeftStraighten.Family.Hom`: maps of families over a base.
* `Family.cylinder`, with `cylinderToTarget` and `Family.cylinderLift`, maps into it.
* `Family.cylinderZeroIso`: over `T₀` the cylinder is `F`.
* `Family.cylinderTargetBijective`: over a simplex with no vertex over `0` it is `G`.
* `Family.exists_cylinder_lift`: lifting maps of simplices from the target to the cylinder.
* `Family.IsLeft.cylinder`: the cylinder is left.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace InfinityCat.LeftStraighten.Family

variable {B T : SSet.{u}}

/-- A map of families over a base. -/
@[ext]
structure Hom (e e' : Family B) : Type u where
  /-- The map of the members over a simplex. -/
  app {d : SimplexCategoryᵒᵖ} (b : B.obj d) : e.Fibre b → e'.Fibre b
  app_act {d d' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' : B.obj d'} (θ : d ⟶ d')
    (h : B.map θ b = b') (v : e.Fibre b) : app b' (e.act θ h v) = e'.act θ h (app b v)

namespace Hom

variable {e e' : Family B}

/-- The map of total objects of a map of families. -/
def totalMap (f : Hom e e') : e.total ⟶ e'.total where
  app _ := ↾fun p => ⟨p.1, f.app p.1 p.2⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact congrArg (Sigma.mk (B.map θ p.1)) (f.app_act θ rfl p.2)

@[reassoc (attr := simp)]
theorem totalMap_proj (f : Hom e e') : f.totalMap ≫ e'.proj = e.proj := rfl

/-- A map of total objects over the base gives a map of families. -/
def ofTotalMap (g : e.total ⟶ e'.total) (h : g ≫ e'.proj = e.proj) : Hom e e' where
  app {d} b v := e'.ofTotal (g.app d ⟨b, v⟩) (congrArg (fun φ : e.total ⟶ B => φ.app d ⟨b, v⟩) h)
  app_act {d d' b b'} θ hθ v := by
    subst hθ
    have h₁ : (g.app d ⟨b, v⟩).1 = b := congrArg (fun φ : e.total ⟶ B => φ.app d ⟨b, v⟩) h
    have key : ∀ (t : e'.total.obj d') (_ : t = e'.total.map θ (g.app d ⟨b, v⟩))
        (ht : t.1 = B.map θ b), e'.ofTotal t ht =
          e'.act θ rfl (e'.ofTotal (g.app d ⟨b, v⟩) h₁) := by
      rintro _ rfl ht
      simp only [ofTotal, act_transport]
      exact e'.transport_act θ rfl ht _
    exact key _ (NatTrans.naturality_apply g θ _) _

end Hom

/-- The part of a simplicial set over `Δ[1]` that lies over the vertex `0`. -/
def zeroPart (τ : T ⟶ Δ[1]) : T.Subcomplex where
  obj _ := {z | ∀ i, SSet.stdSimplex.asOrderHom (τ.app _ z) i = 0}
  map θ z hz i := by
    rw [NatTrans.naturality_apply]
    exact hz _

variable {τ : T ⟶ Δ[1]}

/-- A simplex whose last vertex lies over `0` lies in the part over `0`. -/
theorem mem_zeroPart_of_last {d : SimplexCategoryᵒᵖ} {z : T.obj d}
    (h : SSet.stdSimplex.asOrderHom (τ.app _ z) (Fin.last _) = 0) : z ∈ (zeroPart τ).obj d :=
  fun i => le_antisymm
    (h ▸ (SSet.stdSimplex.asOrderHom (τ.app _ z)).monotone (Fin.le_last i)) (Fin.zero_le _)

variable {F : Family (zeroPart τ : SSet.{u})} {G : Family T}
  (f : Hom F (G.pull (zeroPart τ).ι))

/-- A member of the cylinder over a simplex: a member of the target, and members of the source
over the restrictions that lie over `0`. -/
@[ext]
structure CylinderFibre {d : SimplexCategoryᵒᵖ} (z : T.obj d) : Type u where
  /-- The member of the target. -/
  top : G.Fibre z
  /-- The members of the source. -/
  base {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : (zeroPart τ : SSet.{u}).obj d') :
    T.map θ z = w.1 → F.Fibre w
  base_act {d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (θ' : d' ⟶ d'')
    (w : (zeroPart τ : SSet.{u}).obj d') (w' : (zeroPart τ : SSet.{u}).obj d'')
    (h : T.map θ z = w.1) (h' : (zeroPart τ : SSet.{u}).map θ' w = w')
    (h'' : T.map (θ ≫ θ') z = w'.1) : F.act θ' h' (base θ w h) = base (θ ≫ θ') w' h''
  app_base {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : (zeroPart τ : SSet.{u}).obj d')
    (h : T.map θ z = w.1) : f.app w (base θ w h) = G.act θ h top

variable {f}

/-- Equal operators give equal members of the source. -/
theorem CylinderFibre.base_congr {d d' : SimplexCategoryᵒᵖ} {z : T.obj d}
    (v : CylinderFibre f z) {θ θ' : d ⟶ d'} (hθ : θ = θ') (w : (zeroPart τ : SSet.{u}).obj d')
    (h : T.map θ z = w.1) : v.base θ w h = v.base θ' w (hθ ▸ h) := by
  subst hθ; rfl

variable (f)

/-- The cylinder of a map of families. -/
def cylinder : Family T where
  Fibre z := CylinderFibre f z
  act {d d' z z'} φ hφ v :=
    { top := G.act φ hφ v.top
      base := fun θ w h => v.base (φ ≫ θ) w (by rw [Functor.map_comp_apply, hφ, h])
      base_act := fun θ θ' w w' h h' h'' => by
        refine (v.base_act (φ ≫ θ) θ' w w' _ h' (by
          rw [Category.assoc, Functor.map_comp_apply, hφ, h''])).trans ?_
        exact v.base_congr (Category.assoc _ _ _) _ _
      app_base := fun θ w h => by rw [v.app_base, G.act_act] }
  act_id h v := by
    ext d' θ w hw
    · exact G.act_id _ _
    · exact v.base_congr (Category.id_comp θ) _ _
  act_act θ h θ' h' v := by
    ext d' φ w hw
    · exact G.act_act _ _ _ _ _
    · exact v.base_congr (Category.assoc θ θ' φ).symm _ _

/-- The map from the cylinder to the target. -/
def cylinderToTarget : Hom (cylinder f) G where
  app _ v := v.top
  app_act _ _ _ := rfl

/-- Maps into the cylinder: a map to the target and, over `0`, a compatible map to the source. -/
def cylinderLift {e : Family T} (a : Hom e G) (b : Hom (e.pull (zeroPart τ).ι) F)
    (hab : ∀ {d} (w : (zeroPart τ : SSet.{u}).obj d) (v : e.Fibre w.1),
      f.app w (b.app w v) = a.app w.1 v) : Hom e (cylinder f) where
  app {d} z v :=
    { top := a.app z v
      base := fun θ w h => b.app w (e.act θ h v)
      base_act := fun θ θ' w w' h h' h'' => by
        rw [← b.app_act θ' h']
        exact congrArg _ (e.act_act θ h θ' (congrArg Subtype.val h') v)
      app_base := fun θ w h => (hab w _).trans (a.app_act θ h v) }
  app_act {d d' z z'} φ h v := by
    refine CylinderFibre.ext (a.app_act φ h v) ?_
    funext d'' θ w hw
    exact congrArg (b.app w) (e.act_act φ h θ hw v)

/-- Over the part over `0` the cylinder is the source. -/
def cylinderZeroIso : Iso ((cylinder f).pull (zeroPart τ).ι) F where
  equiv {d} w :=
    { toFun := fun v => v.base (𝟙 d) w (Functor.map_id_apply T d _)
      invFun := fun x =>
        { top := f.app w x
          base := fun θ w' h => F.act θ (Subtype.ext h) x
          base_act := fun θ θ' _ _ _ _ _ => F.act_act θ _ θ' _ x
          app_base := fun θ w' h => f.app_act θ _ x }
      left_inv := fun v => by
        refine CylinderFibre.ext ((v.app_base (𝟙 d) w _).trans (G.act_id _ _)) ?_
        funext d' θ w' h
        exact (v.base_act (𝟙 d) θ w w' _ _
          (by rw [Category.id_comp]; exact h)).trans (v.base_congr (Category.id_comp θ) _ _)
      right_inv := fun x => F.act_id _ x }
  equiv_act {d d' w w'} φ h v := by
    refine ((v.base_congr ((Category.comp_id φ).trans (Category.id_comp φ).symm) _ _).trans
      (v.base_act (𝟙 d) φ w w' (Functor.map_id_apply T d _) h ?_).symm)
    rw [Category.id_comp]
    exact congrArg Subtype.val h

/-- Over a simplex with no vertex over `0` the cylinder is the target. -/
theorem cylinderTargetBijective {d : SimplexCategoryᵒᵖ} (z : T.obj d)
    (hz : SSet.stdSimplex.asOrderHom (τ.app _ z) 0 ≠ 0) :
    Function.Bijective ((cylinderToTarget f).app z) := by
  have no : ∀ {d'} (θ : d ⟶ d') (w : (zeroPart τ : SSet.{u}).obj d'), T.map θ z ≠ w.1 := by
    intro d' θ w hw
    apply hz
    have h := w.2 0
    rw [← hw, NatTrans.naturality_apply] at h
    exact le_antisymm (h ▸ (SSet.stdSimplex.asOrderHom (τ.app _ z)).monotone (Fin.zero_le _))
      (Fin.zero_le _)
  refine ⟨fun v v' hvv' => CylinderFibre.ext hvv' ?_, fun y =>
    ⟨{ top := y
       base := fun θ w h => (no θ w h).elim
       base_act := fun θ _ w _ h _ _ => (no θ w h).elim
       app_base := fun θ w h => (no θ w h).elim }, rfl⟩⟩
  funext d' θ w h
  exact (no θ w h).elim

variable {f}

/-- A map of families on total objects. -/
theorem cylinder_total_ext {d : SimplexCategoryᵒᵖ} {t t' : (cylinder f).total.obj d}
    (h₁ : t.1 = t'.1) (h₂ : G.transport h₁ t.2.top = t'.2.top)
    (h₃ : ∀ {d'} (θ : d ⟶ d') (w : (zeroPart τ : SSet.{u}).obj d') (h : T.map θ t.1 = w.1),
      t.2.base θ w h = t'.2.base θ w (h₁ ▸ h)) : t = t' := by
  obtain ⟨z, v⟩ := t
  obtain ⟨z', v'⟩ := t'
  dsimp only at h₁
  subst h₁
  rw [transport_self] at h₂
  exact congrArg (Sigma.mk z) (CylinderFibre.ext h₂ (funext fun _ => funext fun θ =>
    funext fun w => funext fun h => h₃ θ w h))

/-- Equal members of the cylinder have equal members of the source. -/
theorem cylinder_base_eq {d d' : SimplexCategoryᵒᵖ} {t t' : (cylinder f).total.obj d} (ht : t = t')
    {θ θ' : d ⟶ d'} (hθ : θ = θ') (w : (zeroPart τ : SSet.{u}).obj d') (h : T.map θ t.1 = w.1) :
    t.2.base θ w h = t'.2.base θ' w (ht ▸ hθ ▸ h) := by
  subst ht hθ
  rfl

/-- Maps of a simplex to the cylinder that does not end over `0`: a map to the target lifts,
relative to a part of the simplex that contains all its faces missing the last vertex. -/
theorem exists_cylinder_lift {L : SSet.{u}} {N : ℕ} (i : L ⟶ Δ[N]) [Mono i]
    (hi : ∀ {d} (s : (Δ[N] : SSet.{u}).obj d),
      (∀ j, SSet.stdSimplex.asOrderHom s j ≠ Fin.last N) → ∃ s', i.app d s' = s)
    (u : L ⟶ (cylinder f).total) (l : Δ[N] ⟶ G.total) (a : Δ[N] ⟶ T)
    (h0 : SSet.yonedaEquiv a ∉ (zeroPart τ).obj (op ⦋N⦌)) (hu : u ≫ (cylinder f).proj = i ≫ a)
    (hl : l ≫ G.proj = a) (hul : u ≫ (cylinderToTarget f).totalMap = i ≫ l) :
    ∃ g : Δ[N] ⟶ (cylinder f).total, i ≫ g = u ∧ g ≫ (cylinder f).proj = a ∧
      g ≫ (cylinderToTarget f).totalMap = l := by
  classical
  let D : SimplexCategoryᵒᵖ := op ⦋N⦌
  let z : T.obj D := SSet.yonedaEquiv a
  have hmap : ∀ {d} (s : (Δ[N] : SSet.{u}).obj d),
      T.map (SSet.stdSimplex.objEquiv s).op z = a.app d s := fun s => by
    refine (NatTrans.naturality_apply a _ _).symm.trans ?_
    exact congrArg (a.app _) (SSet.stdSimplex.objEquiv.injective
      (Category.comp_id (SSet.stdSimplex.objEquiv s)))
  have hu' : ∀ {d} (s : L.obj d), (u.app d s).1 = a.app d (i.app d s) :=
    fun {d} s => congrArg (fun φ : L ⟶ T => φ.app d s) hu
  have hi' : ∀ d, Function.Injective (i.app d) := fun d => (mono_iff_injective _).1 inferInstance
  have hnat : ∀ {d d'} (θ : d ⟶ d') (s : L.obj d) (s' : L.obj d')
      (w : (zeroPart τ : SSet.{u}).obj d')
      (h : T.map (𝟙 d') (u.app d' s').1 = w.1) (h' : T.map θ (u.app d s).1 = w.1),
      L.map θ s = s' → (u.app d' s').2.base (𝟙 d') w h = (u.app d s).2.base θ w h' := by
    rintro d d' θ s _ w h h' rfl
    exact (cylinder_base_eq (NatTrans.naturality_apply u θ s) rfl w h).trans
      ((u.app _ s).2.base_congr (Category.comp_id θ) _ _)
  let y : G.Fibre z := G.ofTotal (SSet.yonedaEquiv l) (congrArg SSet.yonedaEquiv hl)
  have hyl : (⟨z, y⟩ : G.total.obj D) = SSet.yonedaEquiv l := G.mk_transport _ _
  have hy : ∀ {d} (s : L.obj d),
      G.total.map (SSet.stdSimplex.objEquiv (i.app d s)).op ⟨z, y⟩ =
        (⟨(u.app d s).1, (u.app d s).2.top⟩ : G.total.obj d) := fun {d} s => by
    rw [hyl]
    refine (NatTrans.naturality_apply l _ _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun φ : L ⟶ G.total => φ.app d s) hul).symm
    exact congrArg (l.app _) (SSet.stdSimplex.objEquiv.injective
      (Category.comp_id (SSet.stdSimplex.objEquiv (i.app d s))))
  have mem : ∀ {d} (θ : D ⟶ d) (w : (zeroPart τ : SSet.{u}).obj d), T.map θ z = w.1 →
      ∃ s : L.obj d, i.app d s = SSet.stdSimplex.objEquiv.symm θ.unop := by
    intro d θ w hw
    refine hi _ fun j hj => h0 (mem_zeroPart_of_last ?_)
    have h := w.2 j
    rw [← hw, NatTrans.naturality_apply] at h
    change SSet.stdSimplex.asOrderHom (τ.app D z) (θ.unop.toOrderHom j) = 0 at h
    rwa [show θ.unop.toOrderHom j = Fin.last N from hj] at h
  let σ : ∀ {d} (θ : D ⟶ d) (w : (zeroPart τ : SSet.{u}).obj d), T.map θ z = w.1 → L.obj d :=
    fun θ w h => (mem θ w h).choose
  have hσi : ∀ {d} (θ : D ⟶ d) (w : (zeroPart τ : SSet.{u}).obj d) (h : T.map θ z = w.1),
      i.app d (σ θ w h) = SSet.stdSimplex.objEquiv.symm θ.unop := fun θ w h =>
    (mem θ w h).choose_spec
  have hσ : ∀ {d} (θ : D ⟶ d) (w : (zeroPart τ : SSet.{u}).obj d) (h : T.map θ z = w.1),
      T.map (𝟙 d) (u.app d (σ θ w h)).1 = w.1 := fun θ w h => by
    rw [Functor.map_id_apply, hu', hσi θ w h, ← hmap]
    exact h
  let v : CylinderFibre f z :=
    { top := y
      base := fun θ w h => (u.app _ (σ θ w h)).2.base (𝟙 _) w (hσ θ w h)
      base_act := fun {d' d''} θ θ' w w' h h' h'' => by
        have e : T.map θ' (u.app d' (σ θ w h)).1 = w'.1 := by
          rw [← Functor.map_id_apply T d' (u.app d' (σ θ w h)).1, hσ θ w h]
          exact congrArg Subtype.val h'
        refine ((u.app d' (σ θ w h)).2.base_act (𝟙 d') θ' w w' _ h'
          (by rw [Category.id_comp]; exact e)).trans ?_
        refine ((u.app d' (σ θ w h)).2.base_congr (Category.id_comp θ') _ _).trans ?_
        refine (hnat θ' (σ θ w h) (σ (θ ≫ θ') w' h'') w' _ e (hi' _ ?_)).symm
        rw [NatTrans.naturality_apply, hσi θ w h, hσi (θ ≫ θ') w' h'']
        rfl
      app_base := fun {d'} θ w h => by
        rw [(u.app d' (σ θ w h)).2.app_base]
        have key : ∀ (t : G.total.obj d') (e : T.map (𝟙 d') t.1 = w.1),
            t = G.total.map θ ⟨z, y⟩ → G.act (𝟙 d') e t.2 = G.act θ h y := by
          rintro _ e rfl
          exact G.act_act θ rfl (𝟙 d') e y |>.trans (G.act_congr (Category.comp_id θ) _ _)
        refine key _ _ ((hy (σ θ w h)).symm.trans ?_)
        rw [hσi θ w h]
        rfl }
  refine ⟨SSet.yonedaEquiv.symm (⟨z, v⟩ : (cylinder f).total.obj D), ?_,
    (SSet.yonedaEquiv_symm_comp _ _).trans (Equiv.symm_apply_apply _ a), ?_⟩
  · ext d s
    change (cylinder f).total.map (SSet.stdSimplex.objEquiv (i.app d s)).op ⟨z, v⟩ = u.app d s
    refine cylinder_total_ext ((hmap _).trans (hu' s).symm) ?_ fun {d'} θ w h => ?_
    · have key : ∀ (t : G.total.obj d)
          (e : T.map (SSet.stdSimplex.objEquiv (i.app d s)).op z = t.1),
          G.total.map (SSet.stdSimplex.objEquiv (i.app d s)).op ⟨z, y⟩ = t →
            G.transport e (G.act (SSet.stdSimplex.objEquiv (i.app d s)).op rfl y) = t.2 := by
        rintro _ e rfl
        exact G.transport_self _ _
      exact key ⟨(u.app d s).1, (u.app d s).2.top⟩ _ (hy s)
    · have h' : T.map ((SSet.stdSimplex.objEquiv (i.app d s)).op ≫ θ) z = w.1 := by
        rw [Functor.map_comp_apply]
        exact h
      refine hnat θ s (σ _ w h') w (hσ _ w h') _ (hi' _ ?_)
      rw [NatTrans.naturality_apply, hσi _ w h']
      rfl
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm hyl).trans (Equiv.symm_apply_apply _ l))

/-- A map from a simplex over `0` to the cylinder is a map to its part over `0`. -/
theorem exists_zeroPart_factor {N : ℕ} (a : Δ[N] ⟶ T)
    (h0 : SSet.yonedaEquiv a ∈ (zeroPart τ).obj (op ⦋N⦌)) :
    ∃ c : (Δ[N] : SSet.{u}) ⟶ (zeroPart τ : SSet.{u}), c ≫ (zeroPart τ).ι = a :=
  ⟨SSet.yonedaEquiv.symm (⟨_, h0⟩ : (zeroPart τ : SSet.{u}).obj (op ⦋N⦌)),
    (SSet.yonedaEquiv_symm_comp _ _).trans (Equiv.symm_apply_apply _ a)⟩

/-- A horn that is not the last one has all the faces missing the last vertex. -/
theorem exists_horn_of_ne_last {n : ℕ} {k : Fin (n + 2)} (hk : k ≠ Fin.last (n + 1))
    {d : SimplexCategoryᵒᵖ} (s : (Δ[n + 1] : SSet.{u}).obj d)
    (hs : ∀ j, SSet.stdSimplex.asOrderHom s j ≠ Fin.last (n + 1)) :
    ∃ s', (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι.app d s' = s := by
  refine ⟨⟨s, ?_⟩, rfl⟩
  rw [SSet.mem_horn_iff, ne_eq, Set.eq_univ_iff_forall]
  intro hall
  obtain ⟨j, hj⟩ | hlast := hall (Fin.last (n + 1))
  · exact hs j hj
  · exact hk hlast.symm

/-- **The cylinder of a map of left families is left.** -/
theorem IsLeft.cylinder (hF : F.IsLeft) (hG : G.IsLeft) (f : Hom F (G.pull (zeroPart τ).ι)) :
    (Family.cylinder f).IsLeft := by
  rintro _ _ _ ⟨k, hk⟩
  rename_i n
  refine ⟨fun {u a} sq => ?_⟩
  by_cases h0 : SSet.yonedaEquiv a ∈ (zeroPart τ).obj (op ⦋n + 1⦌)
  · -- Everything lies over `0`: lift in the restriction, which is isomorphic to the source.
    obtain ⟨c, hc⟩ := exists_zeroPart_factor a h0
    have := (hF.of_iso (cylinderZeroIso f)) _ (SSet.leftHornInclusions.intro k hk)
    let P := (Family.cylinder f).pull (zeroPart τ).ι
    have sq' : CommSq ((Family.cylinder f).pullLift (zeroPart τ).ι (Λ[n + 1, k].ι ≫ c) u (by
        rw [Category.assoc, hc, sq.w])) Λ[n + 1, k].ι P.proj c :=
      ⟨pullLift_proj _ _ _ _ _⟩
    refine ⟨⟨⟨sq'.lift ≫ (Family.cylinder f).pullMap (zeroPart τ).ι, ?_, ?_⟩⟩⟩
    · rw [← Category.assoc, sq'.fac_left, pullLift_pullMap]
    · rw [Category.assoc, pullMap_proj, ← Category.assoc, sq'.fac_right, hc]
  · -- The part over `0` misses the last vertex, so the horn gives it.
    have := hG _ (SSet.leftHornInclusions.intro k hk)
    have sq' : CommSq (u ≫ (cylinderToTarget f).totalMap) Λ[n + 1, k].ι G.proj a :=
      ⟨by rw [Category.assoc, Hom.totalMap_proj, sq.w]⟩
    obtain ⟨g, hg₁, hg₂, -⟩ := exists_cylinder_lift Λ[n + 1, k].ι
      (exists_horn_of_ne_last (Fin.ne_of_lt hk)) u sq'.lift a h0 sq.w sq'.fac_right
      sq'.fac_left.symm
    exact ⟨⟨⟨g, hg₁, hg₂⟩⟩⟩

end InfinityCat.LeftStraighten.Family
