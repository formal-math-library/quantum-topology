import Canon.Lemmas.InfinityCat.Descent.ArrowsLeftFibration
import Canon.Lemmas.InfinityCat.InitialDegenerateEdge
import Canon.Lemmas.SSet.EdgeExtension.Basic
import Canon.Lemmas.SSet.JoyalHorn.Basic

/-!
# Pointwise coCartesian edges of simplicial sets of functors

Let `p : X ⟶ S` be an inner fibration (of quasicategories, for the horns).  A coCartesian lift of a homotopy that is given on a
simplicial subset with all vertices extends to the whole simplicial set, without any further
hypothesis on `p`.  Since `Λ[n, 0] ⊆ Δ[n]` is a retract of
`(Δ[1] ⊗ Λ[n, 0]) ∪ ({0} ⊗ Δ[n])`, horns `L ⊗ Λ[n, 0]` with coCartesian edges over the first edge
then fill: a pointwise coCartesian edge of `Fun(L, X)` is coCartesian over `Fun(L, S)` (Lurie,
*Higher topos theory*, Proposition 3.1.2.1).

## Main results

* `InfinityCat.exists_transport_of_vertices`: the extension of coCartesian homotopies.
* `InfinityCat.exists_lift_horn_zero_family`: horns of families fill.
* `InfinityCat.isCoCartesianEdge_ihom_map`: pointwise coCartesian edges are coCartesian.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)
open SSet.Subcomplex (unionProd)

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- In positive dimensions the coCartesian arrows lift boundaries over an inner fibration. -/
theorem exists_lift_boundary_succ (hp : InnerFibration p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι p)
    (n : ℕ) (t : (∂Δ[n + 1] : SSet.{u}) ⟶ (coCartesianArrows p : SSet.{u}))
    (b : Δ[n + 1] ⟶ sq₁₃.pt)
    (h : t ≫ (coCartesianArrows p).ι ≫ sq₁₃.π = ∂Δ[n + 1].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ (coCartesianArrows p : SSet.{u}),
      ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ (coCartesianArrows p).ι ≫ sq₁₃.π = b := by
  let sq₁₂ := Subcomplex.unionProd.pushoutObjObj.{u} Λ[1, 0] ∂Δ[n + 1]
  let adj := MonoidalClosed.internalHomAdjunction₂ (C := SSet.{u})
  have hw : (t ≫ (coCartesianArrows p).ι) ≫ sq₁₃.π = ∂Δ[n + 1].ι ≫ b :=
    (Category.assoc _ _ _).trans h
  let β : Arrow.mk (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ⟶ Arrow.mk sq₁₃.π :=
    Arrow.homMk (t ≫ (coCartesianArrows p).ι) b hw
  let α := (adj.arrowHomEquiv sq₁₂ sq₁₃).symm β
  have hinl : unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1] ≫ α.left =
      uncurry (t ≫ (coCartesianArrows p).ι) :=
    adj.inl_arrowHomEquiv_symm_apply_left sq₁₂ sq₁₃ β
  obtain ⟨l', hl₁, hl₂⟩ := exists_lift_unionProd_of_edge hp n α.left α.right (Arrow.w α) (by
    rw [hinl, ← ihomEdge_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ _).2)
  let ls := adj.liftStructEquiv sq₁₂ sq₁₃ α ⟨l', hl₁, hl₂⟩
  have hβ : (adj.arrowHomEquiv sq₁₂ sq₁₃) α = β := Equiv.apply_symm_apply _ _
  have hl : ∂Δ[n + 1].ι ≫ ls.l = t ≫ (coCartesianArrows p).ι :=
    ls.fac_left.trans (congrArg CommaMorphism.left hβ)
  have hlr : ls.l ≫ sq₁₃.π = b := ls.fac_right.trans (congrArg CommaMorphism.right hβ)
  refine ⟨Subcomplex.lift ls.l (range_le_fullSubcomplex ls.l fun k => ?_), ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (boundary_ι_app_bijective n.succ_pos).2 k
    rw [← hz, ← NatTrans.comp_app_apply, hl]
    exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ z).2
  · exact (cancel_mono (coCartesianArrows p).ι).1 ((Category.assoc _ _ _).trans hl)
  · exact (Category.assoc _ _ _).symm.trans hlr

/-- A coCartesian lift of a homotopy on a simplicial subset with all vertices extends, with any
prescribed start. -/
theorem exists_transport_of_vertices (hp : InnerFibration p) {K : SSet.{u}}
    (A : K.Subcomplex) (hA : ∀ v : K _⦋0⦌, v ∈ A.obj (op ⦋0⦌)) (a : K ⟶ X)
    (H : Δ[1] ⊗ K ⟶ S) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X)
    (hH : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H = a ≫ p)
    (hg : g ≫ p = Δ[1] ◁ A.ι ≫ H)
    (hg₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ g = A.ι ≫ a)
    (hedge : ∀ k : (A : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g))) :
    ∃ l : Δ[1] ⊗ K ⟶ X, l ≫ p = H ∧ Δ[1] ◁ A.ι ≫ l = g ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ l = a := by
  let i₀ := (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i₀ p
  let z₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hw : ∀ T : SSet.{u}, i₀ ▷ T = snd (Λ[1, 0] : SSet.{u}) T ≫
      lift (SSet.const z₀) (𝟙 T) := fun T => by
    have hi₀ : i₀ = SSet.const z₀ := horn_one_zero_ι
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, hi₀, comp_const, Category.assoc, lift_fst, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  have hcompat : curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) ≫
      (ihom (Λ[1, 0] : SSet.{u})).map p = curry H ≫ (MonoidalClosed.pre i₀).app S := by
    rw [← MonoidalClosed.curry_natural_right, MonoidalClosed.curry_pre_app, Category.assoc, ← hH,
      hw, Category.assoc]
  let bK : K ⟶ sq₁₃.pt := sq₁₃.isPullback.lift _ _ hcompat
  let t : (A : SSet.{u}) ⟶ (coCartesianArrows p : SSet.{u}) :=
    Subcomplex.lift (curry g) (range_le_fullSubcomplex _ fun k => by
      change IsCoCartesianEdge p (ihomEdge _)
      rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
      exact hedge k)
  have htb : t ≫ (coCartesianArrows p).ι ≫ sq₁₃.π = A.ι ≫ bK := by
    refine (Category.assoc _ _ _).symm.trans ?_
    change curry g ≫ sq₁₃.π = _
    apply sq₁₃.isPullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (curry g ≫ ·) sq₁₃.π_fst).trans ?_
      refine Eq.trans ?_ ((congrArg (A.ι ≫ ·) (sq₁₃.isPullback.lift_fst _ _ hcompat).symm).trans
        (Category.assoc _ _ _).symm)
      exact (MonoidalClosed.curry_pre_app i₀ g).trans (by
        rw [← MonoidalClosed.curry_natural_left, hw, Category.assoc, hg₀, whiskerLeft_snd_assoc])
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (curry g ≫ ·) sq₁₃.π_snd).trans ?_
      refine Eq.trans ?_ ((congrArg (A.ι ≫ ·) (sq₁₃.isPullback.lift_snd _ _ hcompat).symm).trans
        (Category.assoc _ _ _).symm)
      exact (MonoidalClosed.curry_natural_right g p).symm.trans (by
        rw [hg, MonoidalClosed.curry_natural_left])
  obtain ⟨F, hF, hFb⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    ((coCartesianArrows p).ι ≫ sq₁₃.π) hA t bK htb fun n b _ _ s hs _ =>
      exists_lift_boundary_succ hp sq₁₃ n s _ hs
  let G : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X := F ≫ (coCartesianArrows p).ι
  have hG : G ≫ sq₁₃.π = bK := (Category.assoc _ _ _).trans hFb
  have hG₀ : G ≫ (MonoidalClosed.pre i₀).app X = curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) :=
    (congrArg (G ≫ ·) sq₁₃.π_fst.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) hG).trans (sq₁₃.isPullback.lift_fst _ _ hcompat)))
  have hG₁ : G ≫ (ihom (Δ[1] : SSet.{u})).map p = curry H :=
    (congrArg (G ≫ ·) sq₁₃.π_snd.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.snd) hG).trans (sq₁₃.isPullback.lift_snd _ _ hcompat)))
  refine ⟨uncurry G, ?_, ?_, ?_⟩
  · rw [← MonoidalClosed.uncurry_natural_right, hG₁, MonoidalClosed.uncurry_curry]
  · have hgA : A.ι ≫ G = curry g := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (coCartesianArrows p).ι) hF)
    rw [← MonoidalClosed.uncurry_natural_left, hgA, MonoidalClosed.uncurry_curry]
  · have h' : (i₀ ▷ K) ≫ uncurry G = snd (Λ[1, 0] : SSet.{u}) K ≫ a := by
      rw [← MonoidalClosed.uncurry_pre_app, hG₀, MonoidalClosed.uncurry_curry]
    rw [hw, Category.assoc] at h'
    have h₂ := congrArg (lift (SSet.const hornZeroVertex) (𝟙 K) ≫ ·) h'
    simp only [lift_snd_assoc, Category.id_comp] at h₂
    exact h₂

/-- A family of horns `L ⊗ Λ[n + 2, 0] ⟶ X` over simplices of the base, with coCartesian edges
over the first edge of the horn, fills. -/
theorem exists_lift_horn_zero_family [Quasicategory S] (hp : InnerFibration p) {L : SSet.{u}}
    {n : ℕ}
    (σ₀ : L ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : L ⊗ Δ[n + 2] ⟶ S)
    (h : σ₀ ≫ p = L ◁ Λ[n + 2, 0].ι ≫ τ)
    (hedge : ∀ l : L _⦋0⦌, IsCoCartesianEdge p (σ₀.app _ (L.σ 0 l, hornInitialEdge n))) :
    ∃ σ : L ⊗ Δ[n + 2] ⟶ X, L ◁ Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  let z : ∀ m : SimplexCategoryᵒᵖ, (Δ[1] : SSet.{u}).obj m := fun m =>
    (Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 0)
  -- only the vertex formula of the retraction is used, so it is kept opaque
  obtain ⟨r, hr, hmem, hmem₀⟩ : ∃ r : (Δ[1] ⊗ Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2],
      (∀ {d} (s : (Δ[1] : SSet.{u}).obj d) (y : (Δ[n + 2] : SSet.{u}).obj d) (l),
        stdSimplex.asOrderHom (r.app d (s, y)) l =
          if stdSimplex.asOrderHom s l = 0 ∧ stdSimplex.asOrderHom y l = 1 then 0
          else stdSimplex.asOrderHom y l) ∧
      (∀ {d} (s : (Δ[1] : SSet.{u}).obj d) (y : (Δ[n + 2] : SSet.{u}).obj d),
        y ∈ (Λ[n + 2, 0] : Subcomplex.{u} _).obj d →
          r.app d (s, y) ∈ (Λ[n + 2, 0] : Subcomplex.{u} _).obj d) ∧
      ∀ {d} (y : (Δ[n + 2] : SSet.{u}).obj d),
        r.app d (z d, y) ∈ (Λ[n + 2, 0] : Subcomplex.{u} _).obj d :=
    ⟨arrowsHornRetraction (n + 1), arrowsHornRetraction_vertex,
      fun s y hy => arrowsHornRetraction_mem (n + 1) s y hy,
      fun y => endIncl_zero_arrowsHornRetraction_mem (n + 1) y⟩
  let K : SSet.{u} := L ⊗ Δ[n + 2]
  let A : K.Subcomplex := (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).preimage (snd L _)
  let R : Δ[1] ⊗ K ⟶ L ⊗ Δ[n + 2] :=
    lift (snd _ _ ≫ fst _ _) (Δ[1] ◁ snd L _ ≫ r)
  let toA : L ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    { app := fun m => ↾fun x => ⟨(x.1, x.2.1), x.2.2⟩
      naturality := fun _ _ _ => rfl }
  have hnat : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (s : (Δ[1] : SSet.{u}).obj m)
      (y : (Δ[n + 2] : SSet.{u}).obj m),
      r.app m' ((Δ[1] : SSet.{u}).map θ s, (Δ[n + 2] : SSet.{u}).map θ y) =
        (Δ[n + 2] : SSet.{u}).map θ (r.app m (s, y)) := fun {m} _ θ s y =>
    NatTrans.naturality_apply r θ
      ((s, y) : (Δ[1] ⊗ Δ[n + 2] : SSet.{u}).obj m)
  let g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X :=
    { app := fun m => ↾fun x => σ₀.app m (x.2.1.1,
        ⟨r.app m (x.1, x.2.1.2), hmem x.1 x.2.1.2 x.2.2⟩)
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x => by
        refine Eq.trans ?_ (NatTrans.naturality_apply σ₀ θ
          ((x.2.1.1, ⟨r.app m (x.1, x.2.1.2),
            hmem x.1 x.2.1.2 x.2.2⟩) : (L ⊗ (Λ[n + 2, 0] : SSet.{u})).obj m))
        exact congrArg (σ₀.app m') (Prod.ext rfl (Subtype.ext (hnat θ x.1 x.2.1.2))) }
  let a : K ⟶ X :=
    { app := fun m => ↾fun x => σ₀.app m (x.1,
        ⟨r.app m (z m, x.2), hmem₀ x.2⟩)
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x => by
        refine Eq.trans ?_ (NatTrans.naturality_apply σ₀ θ
          ((x.1, ⟨r.app m (z m, x.2),
            hmem₀ x.2⟩) :
              (L ⊗ (Λ[n + 2, 0] : SSet.{u})).obj m))
        exact congrArg (σ₀.app m') (Prod.ext rfl (Subtype.ext (hnat θ (z m) x.2))) }
  have hσ₀ : ∀ m (x : (L ⊗ (Λ[n + 2, 0] : SSet.{u})).obj m),
      p.app m (σ₀.app m x) = τ.app m (x.1, x.2.1) := fun m x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h m) x
  have hA : ∀ v : K _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    change v.2 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    rw [SSet.horn_obj_zero]
    trivial
  have hdeg : ∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, ∀ l : L _⦋0⦌,
      IsCoCartesianEdge p (σ₀.app _ (L.σ 0 l, (Λ[n + 2, 0] : SSet.{u}).σ 0 v)) := fun v l => by
    intro k s t w hd
    have := hp
    refine SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge s t w (hornInitialEdge k)
      rfl rfl ⟨(Edge.InvStruct.invStructId (σ₀.app _ (l, v))).ofEq ?_⟩
    exact (σ_naturality_apply σ₀ 0 ((l, v) : (L ⊗ (Λ[n + 2, 0] : SSet.{u})) _⦋0⦌)).symm.trans hd.symm
  obtain ⟨G, hG, hGA, hG₀⟩ := exists_transport_of_vertices hp A hA a (R ≫ τ) g
    (by
      ext m x
      exact (hσ₀ m (x.1, ⟨r.app m (z m, x.2),
        hmem₀ x.2⟩)).symm)
    (by
      ext m x
      exact hσ₀ m _)
    (by
      ext m x
      rfl)
    fun k => by
      by_cases hv : stdSimplex.asOrderHom k.1.2 0 = 1
      · refine cast (congrArg (IsCoCartesianEdge p) ?_) (hedge k.1.1)
        refine congrArg (σ₀.app _) (Prod.ext ?_ (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)))
        · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => L.map r.op k.1.1) (Subsingleton.elim _ _)
        · change stdSimplex.asOrderHom.{u} (m := op ⦋1⦌) _ j =
            stdSimplex.asOrderHom.{u} (r.app (op ⦋1⦌) (_, _)) j
          rw [hr]
          fin_cases j
          · exact (if_pos ⟨rfl, hv⟩).symm
          · refine Eq.trans ?_ (if_neg fun hc => ?_).symm
            · exact hv.symm
            · exact absurd hc.1 (by
                change ¬ ((1 : Fin 2) = 0)
                decide)
      · refine cast (congrArg (IsCoCartesianEdge p) ?_) (hdeg ⟨k.1.2, k.2⟩ k.1.1)
        refine congrArg (σ₀.app _) (Prod.ext ?_ (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)))
        · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => L.map r.op k.1.1) (Subsingleton.elim _ _)
        · change stdSimplex.asOrderHom.{u} (m := op ⦋1⦌) _ j =
            stdSimplex.asOrderHom.{u} (r.app (op ⦋1⦌) (_, _)) j
          rw [hr]
          fin_cases j <;> exact (if_neg fun hc => hv hc.2).symm
  let one : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hR : ∀ m (x : K.obj m) l, stdSimplex.asOrderHom
      (r.app m (((SSet.const one : K ⟶ Δ[1]).app m x), x.2)) l =
        stdSimplex.asOrderHom x.2 l := fun m x l =>
    (hr _ _ l).trans (if_neg fun hc => absurd hc.1 (by
      change ¬ ((1 : Fin 2) = 0)
      decide))
  refine ⟨lift (SSet.const one) (𝟙 K) ≫ G, ?_, ?_⟩
  · ext m x
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hGA m)
      (((SSet.const one : K ⟶ Δ[1]).app m (x.1, x.2.1), toA.app m x) :
        (Δ[1] ⊗ (A : SSet.{u})).obj m)
    exact h₁.trans (congrArg (σ₀.app m) (Prod.ext rfl (Subtype.ext
      (SSet.stdSimplex.ext _ _ fun l => hR m (x.1, x.2.1) l))))
  · ext m x
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG m) _).trans ?_
    exact congrArg (τ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => hR m x l))

/-- An edge of `Fun(L, X)` with coCartesian values at the vertices of `L` is coCartesian over
`Fun(L, S)`. -/
theorem isCoCartesianEdge_ihom_map [Quasicategory S] (hp : InnerFibration p) {L : SSet.{u}}
    (e : ((ihom L).obj X) _⦋1⦌)
    (he : ∀ l : L _⦋0⦌,
      IsCoCartesianEdge p (((ihom.ev L).app X).app _ (L.σ 0 l, e))) :
    IsCoCartesianEdge ((ihom L).map p) e := by
  intro n σ₀ τ h h₁
  obtain ⟨σ, hσ, hσp⟩ := exists_lift_horn_zero_family hp (uncurry σ₀) (uncurry τ)
    (by
      rw [← MonoidalClosed.uncurry_natural_right, h, MonoidalClosed.uncurry_natural_left])
    fun l => by
      rw [MonoidalClosed.uncurry_eq]
      refine cast (congrArg (IsCoCartesianEdge p) ?_) (he l)
      rw [← h₁]
      rfl
  refine ⟨curry σ, ?_, ?_⟩
  · rw [← MonoidalClosed.curry_natural_left, hσ, MonoidalClosed.curry_uncurry]
  · rw [← MonoidalClosed.curry_natural_right, hσp, MonoidalClosed.curry_uncurry]

end InfinityCat
